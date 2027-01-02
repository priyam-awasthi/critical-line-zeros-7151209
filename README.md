# Simple zeros on the critical line

`Race.bound` in `Submission.lean` states the following asymptotic lower bound for simple zeros of the Riemann zeta function on the critical line
`715120912444454491 / 1000000000000000000` (71.5120912444454491%, reduced fraction with `gcd = 1`).
For every positive ε and all sufficiently large T, the number of simple zeros on the critical line
with imaginary part in (0, T] is at least this fraction minus ε times the total count of nontrivial
zeros with multiplicity in that interval.

The change is in how the bound is extracted. The certificate data are unchanged from `mvp593/math@f9df6a4a`.

## Comparison

| Source | Bound (simple zeros $\kappa^*$) | Decimal | Status |
|---|---|---|---|
| Lean-verified reference (`bigospeedrun/verifier#360`, `mvp593/math@0fe909c8`) | `178753653264253/250000000000000` | `0.715014613057012` | Lean Verified |
| Unsubmitted upstream (`mvp593/math@f9df6a4a`) | `715120912444453/1000000000000000` | `0.715120912444453` | Unsubmitted |
| **This package (tightened extraction)** | **`715120912444454491/1000000000000000000`** | **`0.715120912444454491`** | **[Lean CI passed at b26f3d5](https://github.com/priyam-awasthi/critical-line-zeros-7151209/actions/runs/53069967506)** |

- Gain over the #360 reference: **`+0.000106299387442491`** (`+1.063 × 10⁻⁴`).
- Gain over `mvp593/math@f9df6a4a`: **`+1.491 × 10⁻¹⁵`** (exact slack extracted from the identical certificate data with zero changes to `Data*.lean` or `Run*.lean`).
- Exact evaluated certificate value (50 decimals):
  - Distinct proportion: `0.85756045622222724556356218090369131710236264072593`
  - Simple proportion: `0.71512091244445449112712436180738263420472528145186`
  - Remaining slack above `715120912444454491/1000000000000000000`: `+1.271 × 10⁻¹⁹`.

## Certificate

This package adapts Max Petersen's (`@mvp593`) unsubmitted Apache-2.0 commit
`f9df6a4ad0384a6e0d3e7e0204888fb0bd2cd2ea` of `mvp593/math`, which adapts Kristian Muri Knausgård's
[marked9m submission](https://github.com/josusanmartin/riemann/tree/612a5e865d20c07b2252214725dc626e586b93ad/submissions/knausgard-rh-marked9m-simple).
It uses six standard tapers and nine marked detectors. Two positive residuals in the constant
coordinate are absorbed by adding columns to Gram factors, supported only on that coordinate so
each contribution is a nonnegative diagonal term and all mixed entries are unchanged.

On the $2^{-32}$ grid the added numerators are `(115405,195,6,3,1,1)` for `Y1M` and
`(93324,265,7,2,1,1,1)` for the class-1 `Z2` factor. `Submission/Marked` contains the resulting
integer data, exact arithmetic checks, and soundness proofs.

The certified distinct proportion is tightened from `1715120912444453 / 2000000000000000` to
`1715120912444454491 / 2000000000000000000` (`gcd = 1`, 19 digits, fits in signed `Int64`) by
updating only the rational literals in five files:

- `Submission.lean`
- `Submission/Marked/Final.lean`
- `Submission/Marked/Checker.lean`
- `Submission/Marked/Block.lean`
- `Submission/Marked/BP.lean`

Twice the distinct count is at most the total count plus the simple count. Applying this with error
ε/2 yields the stated simple proportion. The vendored compact edition of Levent Alpöge's proof of
RH (`Submission/GRH/`) places these zeros on the critical line.

## Verification & Status

The [Lean workflow for b26f3d5](https://github.com/priyam-awasthi/critical-line-zeros-7151209/actions/runs/53069967506) passed both build-grh and build-and-verify on the main branch. This documents the repository build. External leaderboard verification is a separate step.

Run the independent Python exact-arithmetic and static verifier:

```sh
python3 checks/verify_certificate.py
```

With Lean installed through elan, run from the package root:

```sh
lake exe cache get && lake build Submission
lake env lean Submission.lean
```

Pins (matching `bigospeedrun/verifier` `profiles/direct.json` for `critical-line-zeros`):

- Lean: `leanprover/lean4:v4.33.0-rc2`
- Mathlib: `51e6992efd06126df61a496bebf8f49482a4e129` (`lake-manifest.json` SHA-256 `1847b362e15efd927e75aa8b5442e491f998e4a3f730f9dcaca9841f2957c448`)
- Trusted statement: `Submission/CriticalLineZerosStatement.lean` (SHA-256 `1a523ee678cb8aba01ae292333db6b4c8f0fd43fc951580da5f09ece8f8cf9bb`, byte-identical to `challenges/other-critical-line-zeros/Statement.lean`)
- Target theorem: `Race.bound` (only `[propext, Classical.choice, Quot.sound]`)

## Attribution & Disclosure

Primary upstream authors (named first per Big O Speedrun credit rules): Kristian Muri Knausgård
(`@kristianmk`, localized method and marked detectors), Levent Alpöge and `lsernau` (compact Lean 4
edition of GRH/RH), Anthropic PBC (`Zeta23` and trusted statement definitions), and Max Petersen
(`@mvp593`, Lean `v4.33.0-rc2` port, marked certificate corrections, and `f9df6a4ad0` package).
See [`NOTICE`](NOTICE) and [`LICENSE`](LICENSE) for full attribution and license terms.

The exact slack analysis, 5-file rational tightening (`715120912444454491/1000000000000000000`),
independent Python verifier (`checks/verify_certificate.py`), CI workflow, and submission packaging
were prepared with assistance from Antigravity (Google DeepMind).
