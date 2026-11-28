import SquareIce.Analysis.ReversibleHeightResolvent

/-!
# Unitary transport of reversible and massive resolvents

This file supplies the operator portion of an axis-symmetry argument.  A
complex linear isometry equivalence which intertwines the symmetric part `S`
also intertwines `H = lambda I - S`, its inverse, and hence the reversible
negative-order energy.  Intertwining the full generator gives the analogous
statement for the fixed-mass nonreversible resolvent quadratic form.

The file also records the corresponding termwise Neumann-covariance transport.
It does not construct the square-ice transpose isometry, assume an equality of
energies, or make any small-mass assertion.
-/

open scoped InnerProduct ComplexConjugate Topology
open ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.Analysis.DissipativeSkewPair

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- A linear isometry equivalence commuting with `S` commutes with every
shifted positive operator `H = lambda I - S`. -/
theorem unitary_H (U : E ≃ₗᵢ[ℂ] E)
    (hUS : ∀ v, U (P.S v) = P.S (U v)) (lambda : ℝ) (v : E) :
    U (P.H lambda v) = P.H lambda (U v) := by
  simp only [H, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_sub, map_smul, hUS]

/-- The inverse of `H` is transported by the same unitary conjugation. -/
theorem unitary_hInverse (U : E ≃ₗᵢ[ℂ] E)
    (hUS : ∀ v, U (P.S v) = P.S (U v)) {lambda : ℝ}
    (hlambda : 0 < lambda) (f : E) :
    (P.hEquiv hlambda).symm (U f) = U ((P.hEquiv hlambda).symm f) := by
  apply (P.H_bijective hlambda).1
  rw [P.H_apply_inverse hlambda]
  rw [← P.unitary_H U hUS, P.H_apply_inverse hlambda]

/-- The all-mass reversible resolvent is covariant at every positive mass. -/
theorem unitary_dualResolvent (U : E ≃ₗᵢ[ℂ] E)
    (hUS : ∀ v, U (P.S v) = P.S (U v)) {lambda : ℝ}
    (hlambda : 0 < lambda) (f : E) :
    P.dualResolvent lambda (U f) = U (P.dualResolvent lambda f) := by
  rw [P.dualResolvent_eq_hInverse hlambda]
  exact P.unitary_hInverse U hUS hlambda f

/-- Positive `H`-energy is invariant under a unitary intertwining `S`. -/
theorem unitary_hEnergy (U : E ≃ₗᵢ[ℂ] E)
    (hUS : ∀ v, U (P.S v) = P.S (U v)) (lambda : ℝ) (f : E) :
    P.hEnergy lambda (U f) = P.hEnergy lambda f := by
  rw [hEnergy, hEnergy, ← P.unitary_H U hUS, U.inner_map_map]

/-- Reversible negative-order energy is invariant under a unitary
intertwining `S`.  No skew-part or weighted-norm hypothesis is used. -/
theorem unitary_hMinusEnergy (U : E ≃ₗᵢ[ℂ] E)
    (hUS : ∀ v, U (P.S v) = P.S (U v)) {lambda : ℝ}
    (hlambda : 0 < lambda) (f : E) :
    P.hMinusEnergy hlambda (U f) = P.hMinusEnergy hlambda f := by
  rw [hMinusEnergy, hMinusEnergy, P.unitary_hInverse U hUS hlambda,
    U.inner_map_map]

/-- The canonical all-mass reversible energy has the same covariance at every
positive mass. -/
theorem unitary_dualEnergyAtMass (U : E ≃ₗᵢ[ℂ] E)
    (hUS : ∀ v, U (P.S v) = P.S (U v)) {lambda : ℝ}
    (hlambda : 0 < lambda) (f : E) :
    P.dualEnergyAtMass (U f) lambda = P.dualEnergyAtMass f lambda := by
  rw [dualEnergyAtMass, dualEnergyAtMass,
    P.unitary_dualResolvent U hUS hlambda, U.inner_map_map]

/-- Mapping one source to another by an `S`-intertwining unitary identifies
their reversible negative-order energies. -/
theorem unitary_hMinusEnergy_eq (U : E ≃ₗᵢ[ℂ] E)
    (hUS : ∀ v, U (P.S v) = P.S (U v)) {lambda : ℝ}
    (hlambda : 0 < lambda) {f g : E} (hfg : U f = g) :
    P.hMinusEnergy hlambda f = P.hMinusEnergy hlambda g := by
  rw [← hfg, P.unitary_hMinusEnergy U hUS hlambda]

/-- The analogous source-to-source statement for `dualEnergyAtMass`. -/
theorem unitary_dualEnergyAtMass_eq (U : E ≃ₗᵢ[ℂ] E)
    (hUS : ∀ v, U (P.S v) = P.S (U v)) {lambda : ℝ}
    (hlambda : 0 < lambda) {f g : E} (hfg : U f = g) :
    P.dualEnergyAtMass f lambda = P.dualEnergyAtMass g lambda := by
  rw [← hfg, P.unitary_dualEnergyAtMass U hUS hlambda]

/-- A unitary commuting with the full generator commutes with
`lambda I - G`. -/
theorem unitary_minus (U : E ≃ₗᵢ[ℂ] E)
    (hUG : ∀ v, U (P.generator v) = P.generator (U v))
    (lambda : ℝ) (v : E) :
    U (P.minus lambda v) = P.minus lambda (U v) := by
  rw [P.minus_eq_lambda_sub_generator]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_sub, map_smul, hUG]

/-- The full bounded resolvent is transported by a generator-intertwining
unitary. -/
theorem unitary_minusInverse (U : E ≃ₗᵢ[ℂ] E)
    (hUG : ∀ v, U (P.generator v) = P.generator (U v)) {lambda : ℝ}
    (hlambda : 0 < lambda) (f : E) :
    (P.minusEquiv hlambda).symm (U f) = U ((P.minusEquiv hlambda).symm f) := by
  apply (P.minus_bijective hlambda).1
  rw [P.minus_apply_inverse hlambda]
  rw [← P.unitary_minus U hUG, P.minus_apply_inverse hlambda]

/-- Fixed-mass nonreversible resolvent covariance.  This is not a small-mass
or physical-response asymptotic statement. -/
theorem unitary_resolventQuadratic (U : E ≃ₗᵢ[ℂ] E)
    (hUG : ∀ v, U (P.generator v) = P.generator (U v)) {lambda : ℝ}
    (hlambda : 0 < lambda) (f : E) :
    P.resolventQuadratic hlambda (U f) = P.resolventQuadratic hlambda f := by
  rw [resolventQuadratic, resolventQuadratic,
    P.unitary_minusInverse U hUG hlambda, U.inner_map_map]

/-- Source-to-source covariance of the fixed-mass nonreversible resolvent. -/
theorem unitary_resolventQuadratic_eq (U : E ≃ₗᵢ[ℂ] E)
    (hUG : ∀ v, U (P.generator v) = P.generator (U v)) {lambda : ℝ}
    (hlambda : 0 < lambda) {f g : E} (hfg : U f = g) :
    P.resolventQuadratic hlambda f = P.resolventQuadratic hlambda g := by
  rw [← hfg, P.unitary_resolventQuadratic U hUG hlambda]

omit [CompleteSpace E] in
/-- Intertwining a one-step contraction intertwines every Neumann-series
power. -/
theorem unitary_pow (U : E ≃ₗᵢ[ℂ] E) (M : E →L[ℂ] E)
    (hUM : ∀ v, U (M v) = M (U v)) (n : ℕ) (f : E) :
    U ((M ^ n) f) = (M ^ n) (U f) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      simp only [mul_apply_eq_comp]
      rw [ih, hUM]

omit [CompleteSpace E] in
/-- Every coefficient in the reversible Neumann covariance series is
preserved by a unitary intertwining the one-step operator. -/
theorem unitary_re_inner_pow (U : E ≃ₗᵢ[ℂ] E) (M : E →L[ℂ] E)
    (hUM : ∀ v, U (M v) = M (U v)) (n : ℕ) (f : E) :
    re ⟪U f, (M ^ n) (U f)⟫_ℂ = re ⟪f, (M ^ n) f⟫_ℂ := by
  rw [← unitary_pow U M hUM n f, U.inner_map_map]

omit [CompleteSpace E] in
/-- The whole geometric Neumann covariance series transports term by term.
No convergence hypothesis is needed to reindex these identical terms. -/
theorem unitary_tsum_geometric_covariance (U : E ≃ₗᵢ[ℂ] E) (M : E →L[ℂ] E)
    (hUM : ∀ v, U (M v) = M (U v)) (r : ℝ) (f : E) :
    (∑' n : ℕ, r ^ n * re ⟪U f, (M ^ n) (U f)⟫_ℂ) =
      ∑' n : ℕ, r ^ n * re ⟪f, (M ^ n) f⟫_ℂ := by
  apply tsum_congr
  intro n
  rw [unitary_re_inner_pow U M hUM n f]

end

end SquareIce.Analysis.DissipativeSkewPair
