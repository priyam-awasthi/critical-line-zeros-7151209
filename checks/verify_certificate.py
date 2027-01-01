#!/usr/bin/env python3
"""Independent exact-arithmetic & static verifier for CriticalLineZeros.

Checks:
1. Trusted Statement.lean and lake-manifest.json byte-for-byte SHA-256 hashes.
2. Full Submission.lean import closure (0 missing, 0 unreachable).
3. Static forbidden-construct scan (sorry, admit, axiom, unsafe, implemented_by, extern, native_decide).
4. Exact consistency of Race.bound and the distinct-zero rational across all 5 edited files
   (Submission.lean, Final.lean, Checker.lean, Block.lean, BP.lean), with 0 stale literals.
5. Exact bigospeedrun/verifier bound rules (reduced p/q, <=40 digits, 0.672500703679412 <= p/q <= 1,
   strictly above live Lean Verified record 178753653264253/250000000000000).
6. Exact dinvOK (15x15 matrix inverse) and checkStatic divisibilities.
7. Exact trN2 + bpLit - eiLit rational verification of finalIneq.
8. Negative controls (next ULP, unreduced fraction, below floor, > 1, mismatched distinct/simple).
"""
from decimal import Decimal, getcontext
from fractions import Fraction
import hashlib
import math
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
EXPECTED_STATEMENT_SHA = "1a523ee678cb8aba01ae292333db6b4c8f0fd43fc951580da5f09ece8f8cf9bb"
EXPECTED_MANIFEST_SHA = "1847b362e15efd927e75aa8b5442e491f998e4a3f730f9dcaca9841f2957c448"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.33.0-rc2"

LIVE_VERIFIED = Fraction(178753653264253, 250000000000000)
UPSTREAM_UNSUBMITTED = Fraction(715120912444453, 1000000000000000)
FLOOR = Fraction(168125175919853, 250000000000000)  # 0.672500703679412

TARGET_SIMP_NUM = 715120912444454491
TARGET_SIMP_DEN = 1000000000000000000
TARGET_DIST_NUM = 1715120912444454491
TARGET_DIST_DEN = 2000000000000000000


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments(text: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments.
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text.startswith("--", i):
            nl = text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            elif text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def eval_nat_expr(expr: str) -> int:
    expr = expr.strip()
    for pat in (r"\(nat_lit (0x[0-9a-fA-F]+|\d+)\)", r"nat_lit (0x[0-9a-fA-F]+|\d+)", r"\((0x[0-9a-fA-F]+|\d+)\)"):
        m = re.fullmatch(pat, expr)
        if m:
            return int(m.group(1), 0)
    if re.fullmatch(r"0x[0-9a-fA-F]+|\d+", expr):
        return int(expr, 0)
    if expr.startswith("(") and expr.endswith(")"):
        depth = 0
        wrapped = True
        for ch in expr[:-1]:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            if depth == 0:
                wrapped = False
                break
        if wrapped:
            return eval_nat_expr(expr[1:-1])
    args, cur, depth = [], [], 0
    for ch in expr:
        if ch == "(":
            depth += 1
            cur.append(ch)
        elif ch == ")":
            depth -= 1
            cur.append(ch)
        elif ch.isspace() and depth == 0:
            if cur:
                args.append("".join(cur))
                cur = []
        else:
            cur.append(ch)
    if cur:
        args.append("".join(cur))
    if len(args) == 3 and args[0] == "Nat.lor":
        return eval_nat_expr(args[1]) | eval_nat_expr(args[2])
    if len(args) == 3 and args[0] == "Nat.shiftLeft":
        return eval_nat_expr(args[1]) << eval_nat_expr(args[2])
    raise ValueError(f"Cannot parse Nat expression: {expr[:120]}")


def parse_nat(text: str, name: str) -> int:
    m = re.search(rf"noncomputable def {name}\s*:\s*Nat\s*:=\s*(.+)", text)
    if not m:
        raise ValueError(f"Missing Nat definition: {name}")
    return eval_nat_expr(m.group(1))


def parse_int_lit(tok: str) -> int:
    m = re.fullmatch(r"\(Int\.ofNat \(nat_lit (0x[0-9a-fA-F]+|\d+)\)\)", tok)
    if m:
        return int(m.group(1), 0)
    m = re.fullmatch(r"\(Int\.negSucc \(nat_lit (0x[0-9a-fA-F]+|\d+)\)\)", tok)
    if m:
        return -int(m.group(1), 0) - 1
    raise ValueError(f"Bad Int literal: {tok}")


def parse_int_mat(text: str, name: str) -> list[list[int]]:
    m = re.search(rf"def {name}\s*:\s*List \(List Int\)\s*:=\s*\[(.*?)\]\n", text, re.S)
    if not m:
        raise ValueError(f"Missing Int matrix: {name}")
    return [
        [parse_int_lit(t) for t in re.findall(r"\(Int\.(?:ofNat|negSucc) \(nat_lit (?:0x[0-9a-fA-F]+|\d+)\)\)", rm.group(1))]
        for rm in re.finditer(r"\[([^\[\]]*)\]", m.group(1))
    ]


def dot_i(u: list[int], v: list[int]) -> int:
    assert len(u) == len(v)
    return sum(a * b for a, b in zip(u, v))


def check_bound_rules(num: int, den: int, exact_dist: Fraction) -> tuple[bool, str]:
    if den <= 0 or num <= 0:
        return False, "nonpositive"
    if math.gcd(num, den) != 1:
        return False, f"not reduced (gcd={math.gcd(num, den)})"
    if len(str(num)) > 40 or len(str(den)) > 40:
        return False, "exceeds 40 digits"
    simp = Fraction(num, den)
    if simp < FLOOR:
        return False, "below floor 0.672500703679412"
    if simp > 1:
        return False, "exceeds 1"
    if simp <= LIVE_VERIFIED:
        return False, "does not beat live Lean Verified record"
    need_dist = (simp + 1) / 2
    if need_dist > exact_dist:
        return False, "exceeds exact certificate distinct bound"
    return True, "ok"


def main() -> int:
    # 1. Pinned files
    stmt_sha = sha256_file(ROOT / "Submission/CriticalLineZerosStatement.lean")
    man_sha = sha256_file(ROOT / "lake-manifest.json")
    tc = (ROOT / "lean-toolchain").read_text().strip()
    assert stmt_sha == EXPECTED_STATEMENT_SHA, f"Statement SHA mismatch: {stmt_sha}"
    assert man_sha == EXPECTED_MANIFEST_SHA, f"Manifest SHA mismatch: {man_sha}"
    assert tc == EXPECTED_TOOLCHAIN, f"Toolchain mismatch: {tc}"
    print("[PASS] Pinned Statement.lean, lake-manifest.json, lean-toolchain match verifier")

    # 2. Import closure
    visited: set[str] = set()
    stack = ["Submission"]
    missing: list[str] = []
    while stack:
        mod = stack.pop()
        if mod in visited:
            continue
        visited.add(mod)
        path = ROOT / (mod.replace(".", "/") + ".lean")
        if not path.exists():
            missing.append(mod)
            continue
        for line in path.read_text(errors="ignore").splitlines():
            m = re.match(r"\s*import\s+([A-Za-z0-9_.]+)", line)
            if m and m.group(1).startswith("Submission"):
                stack.append(m.group(1))
    all_mods = {"Submission"}
    for dirpath, _, files in os.walk(ROOT / "Submission"):
        for f in files:
            if f.endswith(".lean"):
                rel = os.path.relpath(os.path.join(dirpath, f), ROOT)[:-5].replace(os.sep, ".")
                all_mods.add(rel)
    unreachable = sorted(all_mods - visited)
    assert not missing, f"Missing modules: {missing}"
    assert not unreachable, f"Unreachable modules: {unreachable[:10]}"
    print(f"[PASS] Import closure: {len(visited)}/{len(all_mods)} reachable, 0 missing, 0 unreachable")

    # 3. Static forbidden-construct scan (comments stripped)
    bad_pat = re.compile(r"\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide)\b")
    bad_hits: list[str] = []
    partial_hits: list[str] = []
    for mod in sorted(all_mods):
        path = ROOT / (mod.replace(".", "/") + ".lean")
        code = strip_lean_comments(path.read_text(errors="ignore"))
        for lineno, line in enumerate(code.splitlines(), 1):
            m = bad_pat.search(line)
            if m:
                bad_hits.append(f"{mod}:{lineno}: {m.group(1)}")
            if re.search(r"\bpartial\s+def\b", line):
                partial_hits.append(f"{mod}:{lineno}")
    assert not bad_hits, f"Forbidden constructs found: {bad_hits[:20]}"
    print(f"[PASS] Static scan: 0 sorry/admit/axiom/unsafe/implemented_by/extern/native_decide ({len(partial_hits)} meta partial def)")

    # 4. Consistency across the 5 target-literal files & improved_fraction.txt
    sub_txt = (ROOT / "Submission.lean").read_text()
    m_sub = re.search(
        r"theorem bound : BigOSpeedrun\.CriticalLineZeros\.Bound \(\((\d+) : ℚ\) / (\d+)\) := by",
        sub_txt,
    )
    assert m_sub, "Race.bound signature mismatch in Submission.lean"
    p, q = int(m_sub.group(1)), int(m_sub.group(2))
    assert (p, q) == (TARGET_SIMP_NUM, TARGET_SIMP_DEN), f"Unexpected bound {p}/{q}"
    imp_txt = (ROOT / "improved_fraction.txt").read_text().strip()
    assert imp_txt == f"{p}/{q}", f"improved_fraction.txt mismatch: {imp_txt}"

    d_frac = (Fraction(p, q) + 1) / 2
    assert (d_frac.numerator, d_frac.denominator) == (TARGET_DIST_NUM, TARGET_DIST_DEN)

    stale_pat = re.compile(r"\b(?:1715120912444453|715120912444453|2000000000000000|1000000000000000)\b")
    edited_files = [
        "Submission.lean",
        "Submission/Marked/Final.lean",
        "Submission/Marked/Checker.lean",
        "Submission/Marked/Block.lean",
        "Submission/Marked/BP.lean",
    ]
    for rel in edited_files:
        txt = (ROOT / rel).read_text()
        assert not stale_pat.search(txt), f"Stale literal in {rel}"
    for rel in edited_files[1:]:
        txt = (ROOT / rel).read_text()
        assert str(TARGET_DIST_NUM) in txt and str(TARGET_DIST_DEN) in txt, f"Missing target in {rel}"
    print(f"[PASS] All 5 target files and improved_fraction.txt agree on {p}/{q} (distinct {TARGET_DIST_NUM}/{TARGET_DIST_DEN})")

    # 5. Exact certificate verification
    c_txt = (ROOT / "Submission/Marked/Checker.lean").read_text()
    wF = int(re.search(r"def wF\s*:\s*Nat\s*:=\s*(\d+)", c_txt).group(1))
    offF = int(re.search(r"def offF\s*:\s*Nat\s*:=\s*(\d+)", c_txt).group(1))
    WG = int(re.search(r"def WG\s*:\s*Nat\s*:=\s*(\d+)", c_txt).group(1))
    KB = int(re.search(r"def KB\s*:\s*Nat\s*:=\s*(\d+)", c_txt).group(1))
    EB = int(re.search(r"def EB\s*:\s*Nat\s*:=\s*(\d+)", c_txt).group(1))

    d1 = (ROOT / "Submission/Marked/Data1.lean").read_text()
    d3 = (ROOT / "Submission/Marked/Data3.lean").read_text()
    d7 = (ROOT / "Submission/Marked/Data7.lean").read_text()
    r14 = (ROOT / "Submission/Marked/Run14.lean").read_text()

    S = parse_nat(d1, "S")
    Smom = parse_nat(d1, "Smom")
    Sloc = parse_nat(d1, "Sloc")
    DL = parse_nat(d1, "DL")
    QO = parse_nat(d7, "QO")
    QL = parse_nat(d7, "QL")
    QD = parse_nat(d7, "QD")
    QDD = parse_nat(d7, "QDD")
    LN = parse_int_mat(d7, "LN")
    DN = parse_int_mat(d7, "DN")
    DDN = parse_int_mat(d7, "DDN")
    bp = parse_int_lit(re.search(r"def bpLit\s*:\s*Int\s*:=\s*(\(Int\.(?:ofNat|negSucc) \(nat_lit (?:0x[0-9a-fA-F]+|\d+)\)\))", r14).group(1))
    ei = parse_nat(r14, "eiLit")

    T = S << KB
    cl = T // Sloc
    q_sc = Sloc // Smom
    cm = cl * q_sc
    assert S % Smom == 0 and S % Sloc == 0 and Sloc % Smom == 0 and T % Sloc == 0
    assert cm >= 1 and DL % 400 == 0
    print("[PASS] checkStatic divisibility checks (S, Smom, Sloc, T, cm, DL)")

    for i in range(15):
        for j in range(15):
            got = dot_i(DDN[i], [r[j] for r in DN])
            exp = (QDD * QD) if i == j else 0
            assert got == exp, f"dinvOK failed at ({i}, {j})"
    print("[PASS] dinvOK exact 15x15 matrix inverse")

    coords_sec = re.search(r"def coords\s*:\s*List Coord\s*:=\s*(.*?)\nnoncomputable def QL", d7, re.S).group(1)
    n_coords = len(re.findall(r"⟨", coords_sec))
    assert n_coords == 181, f"Expected 181 coords, got {n_coords}"
    rows = [parse_nat(d3, f"Y1M_r{i}") for i in range(n_coords)]

    def rev_val(w: int, nn: int, x: int) -> int:
        acc = 0
        mask = (1 << w) - 1
        for _ in range(nn):
            acc = (acc << w) | (x & mask)
            x >>= w
        return acc

    def spread_val(nn: int, b: int) -> int:
        acc = 0
        mask = (1 << wF) - 1
        for _ in range(nn):
            acc = (acc << WG) | (b & mask)
            b >>= wF
        return acc

    def g_ints(nn: int, li: list[int], ss: list[int]) -> list[int]:
        pos = neg = csum = 0
        for s, c in zip(ss, li):
            if c >= 0:
                pos += c * s
            else:
                neg += (-c) * s
            csum += c
        mask = (1 << WG) - 1
        out = []
        for _ in range(nn):
            out.append(((pos & mask) - (neg & mask)) - offF * csum)
            pos >>= WG
            neg >>= WG
        return out

    ss = [spread_val(n_coords, rev_val(wF, n_coords, a)) for a in rows]
    g_rows = [g_ints(n_coords, li, ss) for li in LN]
    g_mat = [dot_i(gi, gj) for gi in g_rows for gj in g_rows]
    tr = dot_i([x for r in DN for x in r], g_mat)

    d1_den = QD * QL * QL * (1 << 64)
    qo_e = QO << EB
    lhs_den = d1_den * T * qo_e
    rhs_num = tr * (T * qo_e) + bp * (d1_den << EB) - ei * (d1_den * QO)
    exact_dist = Fraction(rhs_num, lhs_den)
    exact_simp = 2 * exact_dist - 1

    # Verify finalIneq literal directly
    assert TARGET_DIST_NUM * lhs_den <= TARGET_DIST_DEN * rhs_num, "finalIneq failed!"

    getcontext().prec = 50
    def fmt(fr: Fraction) -> Decimal:
        return Decimal(fr.numerator) / Decimal(fr.denominator)

    ok, msg = check_bound_rules(p, q, exact_dist)
    assert ok, f"Bound rule check failed: {msg}"
    print(f"[PASS] finalIneq exact integer check: {TARGET_DIST_NUM}/{TARGET_DIST_DEN} PASS")
    print(f"       Exact distinct: {fmt(exact_dist):.30f}")
    print(f"       Exact simple:   {fmt(exact_simp):.30f}")
    print(f"       Claimed simple: {p}/{q} = {fmt(Fraction(p, q)):.30f}")
    print(f"       Slack (simple): +{fmt(exact_simp - Fraction(p, q)):.12e}")
    print(f"       Gain vs live:   +{fmt(Fraction(p, q) - LIVE_VERIFIED):.18f}")
    print(f"       Gain vs f9df6a: +{fmt(Fraction(p, q) - UPSTREAM_UNSUBMITTED):.18e}")

    # 6. Negative controls
    negatives = [
        ("next_reduced_above", TARGET_SIMP_NUM + 2, TARGET_SIMP_DEN, "exceeds exact certificate"),
        ("unreduced", 715120912444454, 10**15, "not reduced"),
        ("below_floor", 2, 3, "below floor"),
        ("above_one", 101, 100, "exceeds 1"),
        ("tie_live", 178753653264253, 250000000000000, "does not beat live"),
    ]
    for label, nn, dd, expect in negatives:
        res, reason = check_bound_rules(nn, dd, exact_dist)
        assert not res and expect in reason, f"Negative control {label} failed: ({res}, {reason})"
        print(f"[PASS] Negative control rejected ({label}): {reason}")

    print("[ALL PASS] 100% of static & exact-arithmetic checks passed (note: Lean kernel compile requires CI).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
