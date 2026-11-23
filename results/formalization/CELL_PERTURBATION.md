# Finite-cell `celgaug` / `celosc2` (member m4)

## Artifact and verification

`CellPerturbation.lean` is standalone and imports **Mathlib only**. It was checked
with Lean 4.33.1 using:

```bash
lean -o CellPerturbation.olean CellPerturbation.lean
LEAN_PATH=.:$LEAN_PATH lean Axioms.lean
```

The first command exits 0 with no warnings. The second prints the axiom
dependencies of `cellInf_add_le`, `celgaug`, `celosc2`, and
`celosc2_matrixOrder`: only `propext`, `Classical.choice`, and `Quot.sound`.
A source scan finds no `sorry`, `admit`, or `axiom` tokens.

## What is proved

* `cellInf` is the actual infimum over `u ∈ pot0` and `j ∈ potᗮ`, with fields
  `F=p+u`, `J=q+j`. It does not postulate that a minimizer exists.
* `cellEnergies_gauge` is equality of the entire old/new admissible energy
  sets. `celgaug` specializes this to constant data from `Plane = ℝ × ℝ`, with
  `C_c=-2cJ`, `J(p₁,p₂)=(p₂,-p₁)`, and `T_c(p,q)=(p,q-C_cp)`.
* `solenoidalCorrection` is literally `(I-pot.starProjection)(D F)` and is
  proved to lie in `potᗮ`. `residual_projectedFlux` proves the direct
  subtraction identity for the projected flux.
* `projection_residual_bound` proves, with `P=-ν⁻¹ΠD F` and `η=Cδ`,
  ```
  ν‖P‖² = ν⁻¹‖ΠD F‖²
       ≤ ν⁻¹η²‖F‖²
       ≤ (η/ν)² ν(‖F‖²+‖R‖²).
  ```
  There is no missing factor of `ν`, no extra projection factor, and no
  enlarged numerical constant. `cellInf_add_le` inserts this into the exact
  residual-energy triangle estimate.
* `cellInf_add_lower` uses the same construction with `-D`, giving the lower
  factor `((1+η/ν)^2)⁻¹`. This is equivalent to the paper's reversed-stream,
  reversed-shear argument and introduces no second constant.
* `celosc2` and `celosc2_formOrder` package both inequalities for the target
  operator `K+C+D`, with lower factor `(1+η/ν)⁻¹^2` and upper factor
  `(1+η/ν)^2`.
* `shearMatrix` is the explicit `4 × 4` matrix in coordinates
  `(p₁,p₂,q₁,q₂)`, and `shearMatrix_mulVec_datumCoord` verifies its action.
  `celosc2_matrixOrder` proves genuine `Matrix.PosSemidef` statements for
  ```
  B - (1+η/ν)⁻¹^2 • (T_cᴴ A T_c)
  (1+η/ν)^2 • (T_cᴴ A T_c) - B.
  ```
  Over `ℝ`, `T_cᴴ = T_cᵀ`. Thus this is the actual Loewner order, not merely
  scalar comparison at the zero competitor or a one-sided estimate.

## Explicit remaining interfaces

The module does **not** invent the rectangular-grid geometry. The following
are visible hypotheses, to be discharged by the grid construction:

1. `pot0.map C ≤ potᗮ`: boundary solenoidality of the constant-height
   operator. This is the abstract form of `K_{c,U}∇u ∈ L²_sol,0`.
2. `C(const p)=const(C_c p)`: the constant-field identity `K_{c,U}p=C_cp`.
3. `‖D x‖ ≤ η‖x‖`: the bounded-stream operator estimate, with `η=Cδ` and
   `D=K_{ψ-c,U}`. Additivity of the stream operators identifies `K+C+D` with
   `K_{g+ψ,U}`.
4. For `celosc2_matrixOrder`, `A` and `B` are symmetric `4 × 4` matrices whose
   quadratic forms agree with `cellForm`. This is the standard matrix
   representation interface for the coarse matrix; the module does not prove a
   separate canonical extraction of matrix entries from `sInf`.

Consequently, this is a complete finite-dimensional variational perturbation
layer and a complete conversion to matrix order, not yet a standalone proof of
the concrete rectangular-cell proposition. It makes no contraction,
homogenization, mixing, or other probabilistic claim.
