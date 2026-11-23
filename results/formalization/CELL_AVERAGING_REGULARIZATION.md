# Cell averaging and regularization (`celav` / `celreg` infrastructure)

## Scope

These modules formalize deterministic ingredients of the section *Comparison of
different cutoffs* in `attachments/autoformalise-the-lean-code-rnuv/main.tex`.
They do **not** prove `celshort`, `celwide`, `celall`, `celmass2`, the earlier
PDE estimate `celmean`, or `thm:main`.

No project files outside `.ultramath/smwpycwpx/m4/` were modified.

## Proved in `CellAveraging.lean`

* Finite matrix/vector averaging commutes with entries, sums, real scalar
  actions, matrix multiplication, conjugate-transpose congruence, and trace.
  The norm-of-average triangle inequality is proved for real normed spaces.
* A centered cell-average second moment is exactly the double average of the
  pairwise covariances (`average_centered_sq`). The stationary covariance
  formulas and `average_centered_sq_le` contain no independence assertion.
* `total_centered_sq_le_of_covariance` is the finite phase/geometry reduction:
  the required inputs are centering at every fixed phase, entrywise pairwise
  covariance bounds, and a bound for the squared conditional-phase discrepancy.
* `LoewnerLE A B` means positive semidefiniteness of `B - A` (not Mathlib's
  entrywise matrix order). Proved: reflexivity/transitivity, sums and averages,
  nonnegative scalar multiplication, congruence by `Tᴴ · T`, trace/diagonal
  and quadratic-form monotonicity, and positive-semidefinite averaging.
* `phase_mean_le_two_average`: if `M₀,M₁` are positive and their equal average
  is `B`, then `M₀ ≤ 2B` and `M₁ ≤ 2B` in Loewner order.
* On an odd `N × N` grid the checkerboard sum is exactly one. If global phase
  `g ∈ {1,-1}` multiplies that sign and sign `+1` selects `M₀`, then
  `average_checker_select_scaled` gives the conditional cell average
  `(M₀+M₁)/2 + g*(M₀-M₁)/(2*N²)`. Its squared discrepancy is exactly
  `‖M₀-M₁‖²/(4*N⁴)`, with no phase-probability estimate left implicit.

## Proved in `CellRegularization.lean`

For mass-one kernels on a finite additive group:

* normalization, nonnegativity, support vanishing, additive-equivalence
  invariance, convolution linearity, constant preservation, global mass
  preservation, and exact translation equivariance;
* uniform-amplitude contraction and residual bounds;
* `kernelAverage_eq_self_of_goodFiber`: if the stream is constant at every
  point sampled with nonzero kernel weight, regularization changes nothing;
* consequently the residual of any finite sum of cutoff bands vanishes when
  every band has a good fiber (`sum_regularizationResidual_eq_zero`).

The good-fiber predicate is deterministic. It is precisely where a protective
circuit statement can be inserted.

## Inputs still external to these modules

1. A bridge from the actual probability law to the finite uniform-average
   interface (or a measure-theoretic analogue of the same identities).
2. Fixed-phase stationarity/centering of every required matrix entry.
3. The actual entrywise local-mixing estimate and its summation. In the paper
   this includes the factor involving
   `(C*R/(r*(1+|k-l|∞)))^(α/2)`, the shell count, and the derivation of
   `η = min(α/4,1)`. The code accepts the pairwise covariance bound rather
   than asserting uniform independence.
4. Rough matrix moments, control of `M₀-M₁`, and the `L²` to `Lᵖ`
   interpolation used for `celavp`.
5. The actual smooth supported kernels with all square symmetries and the
   zeroth/first/second finite-difference bounds from `celreg`.
6. `celmom`/`celmax`, protective-circuit failure tails, and the probability
   weighted `celreg`/`celregmx` moment bounds.

None of these inputs is assumed as a theorem about square ice.

## Verification

From `.ultramath/smwpycwpx/m4/`:

```bash
mkdir -p .scratch
lean -o .scratch/CellAveraging.olean CellAveraging.lean
lean -o .scratch/CellRegularization.olean CellRegularization.lean
LEAN_PATH="$PWD/.scratch:$LEAN_PATH" lean Verification.lean
```

Environment: Lean 4.33.1. Both modules compile without `sorry`, `admit`,
custom axioms, or `unsafe`. `Verification.lean` prints the axiom dependencies
of nine principal theorems; every printed list contains only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`.
