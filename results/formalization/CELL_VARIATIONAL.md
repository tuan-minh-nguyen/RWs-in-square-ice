# Finite-cell variational layer (member m8, direction d7)

## Verified artifact

`CellVariational.lean` is self-contained apart from Mathlib. Tested from this directory with:

```bash
lean CellVariational.lean
```

Result: exit status 0, no output/warnings. A separate scan found no `sorry`, `axiom`, or `admit` tokens.

## Paper formulas checked

Source: `attachments/autoformalise-the-lean-code-rnuv/main.tex`, Section "Finite-cell estimates", especially `celmin`, `celj`, `celstr`, `celgaug`, and `celosc2`.

* **Residual energy and `celj`.** With `R = residual ν K F J`, the file proves
  `streamEnergy ν K F J = ν * (‖F‖² + ‖R‖²)` for `ν ≠ 0`, and, under skew self-cancellation,
  `ν‖R-F‖² = streamEnergy ν K F J - 2⟪F,J⟫`.
  `dual_peak_eq_energy` gives the exact factor `1/2` in `celj`.
* **Completing the square.** `isGreatest_dualObjective` proves both membership and the global upper bound for the maximizer `w = (2a)⁻¹ • b`. Its value is `‖b‖²/(4a)`. `isGreatest_paperDualObjective` specializes this to `-ν/2‖w‖² + ν⟪v,w⟫`, with value `ν/2‖v‖²`. Taking the vector space to be the adjoint-harmonic gradient subtype is the intended application.
* **Exact gauge `celgaug`.** `cellEnergies_gauge` proves equality of the entire old/new admissible energy sets for `K+C`, datum `(p,q)`, and old datum `(p,q-Cp)`. The sole structural premise is `U.map C ≤ S`, the abstract form of the paper's zero-boundary statement `K_c ∇u ∈ L²_sol,0`. `cellInf_gauge` is the corresponding infimum identity and does not assume minimizer existence.
* **Exact gluing `celstr`.** `weighted_gluing_gap` expands the weighted squares and exposes partition of unity plus the Euler pairing. `weighted_gluing_gap_of_quadratic_min` derives that pairing from global quadratic minimality along the segment to the weighted glued pair. The paired space is `WithLp 2 (E×E)` and `inner_eq_zero_of_quadratic_min` supplies the elementary first-order argument without differentiation.
* **Perturbation mechanism in `celosc2`.** `residualEnergy_add_le` proves
  `E(F,R+P) ≤ (1+ε)²E(F,R)` from `ν‖P‖² ≤ ε²E(F,R)`, with `ν>0`, `ε≥0`. `cellInf_le_of_competitor_comparison` transfers any directed competitor comparison to infima. Applying it in both directions is the correct way to obtain the two-sided matrix comparison; a single fixed pair is not claimed to satisfy both directions.

## Deliberately exposed remaining gaps

This is not a formalization of the whole finite-cell proposition or of `thm:main`.

1. The actual weighted rectangular grid, edge spaces, `L²_pot,0`, `L²_sol,0`, and `K_{h,U}` have not yet been instantiated here.
2. The full `celfree` equality (orthogonal decomposition `Wᗮ = S(C+V)` and the block-matrix inverse argument) remains to be formalized. The file proves the completing-the-square/residual part of Proposition `celdual`, not the equality of the two constrained minima.
3. For gluing, one still must construct the discrete glued pair, verify residual averaging on shared edges, show it is an admissible global competitor, and instantiate the global-minimum hypothesis. Partition weights must sum to one.
4. For the gauge identity, one still must prove the constant-coefficient boundary cancellation `U.map C ≤ S` and encode `C_c=-2cJ` after embedding constant vector data in the edge space.
5. For `celosc2`, the projection competitor, its zero-mean solenoidal membership, and the estimate `ν‖P‖² ≤ (Cδ/ν)² E` (from `‖K_{ψ-c}‖op ≤ Cδ`) remain discrete analytic inputs.
6. No contraction estimate `celdecay`, stochastic homogenization input, square-ice mixing bound, or final superdiffusive estimate is assumed.

## Fidelity notes

No arithmetic or constant mismatch was found in the paper identities formalized here. The abstractions deliberately generalize the paper's constant data `p,q ∈ ℝ²` to vectors in the edge space; applying them requires the constant-field embedding. The infimum statements concern real conditionally complete infima and explicitly track nonemptiness/boundedness where used. They do not silently add a minimizer-existence premise.

No external theorem, repository code, or unproved square-ice result is used. All analytic and combinatorial inputs to the statements are visible as hypotheses of the individual lemmas.
