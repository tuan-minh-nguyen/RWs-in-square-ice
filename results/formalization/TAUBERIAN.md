# Square-ice Tauberian passage (m7)

## Deliverable and verification

`SquareIceTauberian.lean` is the authoritative standalone file (708 lines,
SHA256 `f0895e4d4d52c0e1be6c171fa69cd541cb57c970b80d9ee582422c7755c0cdec`).
It imports only Mathlib and needs no local `LEAN_PATH` entry or mini-project.
From the repository root:

```bash
lean .ultramath/smwpwshfn/m7/SquareIceTauberian.lean
```

Lean 4.33.1 / installed Mathlib: exit 0; only style-linter warnings. The full
output is in `compile.log`. A placeholder scan finds no `sorry`, `admit`, or
`axiom`. `axioms.log` contains `#print axioms` output for seven central results;
each uses only `propext`, `Classical.choice`, and `Quot.sound`.
`Tauberian.lean` and `GeometricWeights.lean` are the smaller development
sources, already subsumed by the standalone file; they are not additional
imports.

## What is proved

The definitions and proofs follow the final `thm:main` proof at
`attachments/autoformalise-the-lean-code-rnuv/main.tex`, lines 2644--2697.
Here `N : ℝ → ℝ` represents `t ↦ E |X_t|²`, and `laplace N lam` is exactly the
Lebesgue integral on `Ioi 0` of `exp (-lam*t) * N t`.

1. **Upper transfer.** `moment_le_four_div_mul_integral`,
   `integral_le_exp_mul_laplace`, and
   `moment_le_four_exp_div_mul_laplace` prove
   `N(t) ≤ (4/t) ∫₀^t N ≤ (4e/t) D(1/t)`, with explicit local and weighted
   integrability hypotheses. `moment_upper_of_laplace` then converts an upper
   bound on `D(1/t)` into an upper time bound. No monotonicity is used.
2. **Exact block decomposition.** `iUnion_nat_Ico_eq_Ici`,
   `pairwise_disjoint_nat_Ico`, and `hasSum_laplace_nat_blocks` prove a genuine
   `HasSum` decomposition of the weighted integral into the intervals
   `Ico (n*t) (n*t+t)`. Thus the integral/series interchange and its
   summability are checked, not left implicit.
3. **Lower block series.** `laplace_le_block_series` proves
   `D(1/(q*t)) ≤ 2tN(t) S₂(q) + 2(∫₀^tN) S₀(q)`, where
   `S₂(q)=∑ n² exp(-n/q)` and `S₀(q)=∑ exp(-n/q)`, assuming precisely the
   paper's block inequality. `laplace_le_explicit_block_bound` specializes it
   to `D(1/(q*t)) ≤ 36q³tN(t) + 4q ∫₀^tN` for `q ≥ 1`.
4. **Geometric estimates.** The file proves
   `1-exp(-1/q) ≥ 1/(2q)`, `S₀(q) ≤ 2q`, and `S₂(q) ≤ 18q³`. The last uses
   Mathlib's binomial generating functions and
   `n² ≤ 2*choose(n+2,2)+1`; these are proofs, not numerical bounds.
5. **Lower transfer and rearrangement.** If `N(s) ≤ A(1+s)√log(2+s)`,
   `t ≥ 2`, `q ≥ 1`, and `16√2 A ≤ cq`, then
   `moment_lower_of_laplace` proves
   `c/(72q) * t√log t ≤ N t` from
   `c(qt)²√log(qt) ≤ D(1/(qt))`. The condition on `q` absorbs the rough term
   into half of the Laplace lower bound.
6. **Direct main-theorem interface.** `laplace_upper_of_scaled_at_inv` and
   `laplace_lower_of_scaled_at_inv_mul` remove the paper's factor `lam²`.
   `eventual_time_bounds_of_laplace_log_bounds` packages the whole passage:
   from the two-sided small-mass bounds on `lam² D(lam)` and the explicit
   moment/integrability/increment hypotheses it proves one common `K>1` and a
   threshold giving both eventual time bounds `K⁻¹ t√log t ≤ N(t) ≤ K t√log t`.

## Convention and fidelity checks

- The lower mass is exactly `1/(q*t)`, not `q/t`; consequently the lower left
  side has order `q²t²√log(qt)` and the leading upper series order `q³tN(t)`.
- `S₀` and `S₂` start at `n=0`, including the `n=0` term `2N(s)` of the block
  inequality. Nonnegativity is requested on `Ici 0`, so this endpoint is checked.
- `Ioi 0` versus the integral from `0` changes only the Lebesgue-null singleton.
  The block decomposition uses `Ici 0` internally and the proved
  `integral_Ici_eq_integral_Ioi` identity.
- All logarithms are natural logarithms. There is no inserted regular-variation,
  monotonicity, or exact-logarithmic-limit claim.
- The `laplace` definition is textually the same as m3's
  `secondMomentLaplace`. When combining the files in `SquareIce/`, keep one
  definition and rename the other occurrences (or add a trivial compatibility
  alias) to avoid a duplicate declaration.
- No mathematical defect was found in the checked paragraph of the paper. The
  formal lower estimate uses larger but explicit constants, which is harmless
  because `q` is fixed before the final rearrangement.

## Remaining dependencies and non-claims

This is the deterministic analytic transfer, **not** the main square-ice
theorem itself. Its final theorem explicitly retains the following inputs:

- the two small-mass Laplace bounds (whose proof still needs Green--Kubo,
  massive response/cell comparison, the multiplier estimates, and the cited
  statistical-mechanics inputs);
- nonnegativity, interval integrability, and weighted integrability of `N`;
- the increment bound `N(t) ≤ 2N(s)+2N(t-s)` and the block bound
  `N(nt+s) ≤ 2n²N(t)+2N(s)`, which the paper obtains from stationarity of the
  environment seen from the walk and `L²` triangle inequalities; and
- the a priori global rough bound with coefficient `A`. In the intended
  assembly this is obtained after the upper time estimate, by enlarging its
  constant to cover small times; that model-specific extension is not performed
  here.

The quenched walk/environment is not instantiated here. The massive Mikhlin
multiplier theorem, resolvent response comparison, spin/cell estimates, and all
other main analytic bounds remain outside this artifact. None of these inputs
has been converted into an assertion about the square-ice model inside Lean.
