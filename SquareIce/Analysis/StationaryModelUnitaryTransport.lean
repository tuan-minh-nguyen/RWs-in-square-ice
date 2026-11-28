import SquareIce.Analysis.UnitaryResolventTransport
import SquareIce.Analysis.ReversibleHeightIdentity

/-!
# Square-ice clients for unitary resolvent transport

These are exact `StationaryModel` specializations of the operator-transport
lemmas.  The unitary and its intertwining/action properties remain explicit:
in particular, no transpose-invariant measure and no desired energy equality
is postulated here.  Commutation with the canonical lattice average is shown
to be sufficient for the reversible statements.  The full-generator statement
is kept separate and concerns only the fixed positive-mass response.
-/

open scoped BigOperators InnerProduct ComplexConjugate Topology
open ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryModel.UnitaryTransport

open SquareIce SquareIce.InfiniteVolume
open SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.ReversibleHeightResolvent
open SquareIce.Analysis.ReversibleHeightIdentity

noncomputable section

variable (D : StationaryModel)

/-- Commutation with the actual nearest-neighbor lattice average implies
commutation with the actual symmetric part of the square-ice generator. -/
theorem symmetricPart_covariant_of_latticeAverage (U : D.H ≃ₗᵢ[ℂ] D.H)
    (hUM : ∀ v, U (latticeAverage D v) = latticeAverage D (U v)) (v : D.H) :
    U (D.symmetricPart v) = D.symmetricPart (U v) := by
  rw [symmetricPart_eq_two_latticeAverage_sub,
    symmetricPart_eq_two_latticeAverage_sub, map_smul, map_sub, hUM]

/-- Reversible inverse-`H` covariance on the original full-plane carrier. -/
theorem hInverse_covariant_of_latticeAverage (U : D.H ≃ₗᵢ[ℂ] D.H)
    (hUM : ∀ v, U (latticeAverage D v) = latticeAverage D (U v))
    {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    (D.dissipativeSkewPair.hEquiv hlambda).symm (U f) =
      U ((D.dissipativeSkewPair.hEquiv hlambda).symm f) :=
  D.dissipativeSkewPair.unitary_hInverse U
    (symmetricPart_covariant_of_latticeAverage D U hUM) hlambda f

/-- Reversible dual-resolvent covariance on the original full-plane carrier. -/
theorem dualResolvent_covariant_of_latticeAverage (U : D.H ≃ₗᵢ[ℂ] D.H)
    (hUM : ∀ v, U (latticeAverage D v) = latticeAverage D (U v))
    {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    D.dissipativeSkewPair.dualResolvent lambda (U f) =
      U (D.dissipativeSkewPair.dualResolvent lambda f) :=
  D.dissipativeSkewPair.unitary_dualResolvent U
    (symmetricPart_covariant_of_latticeAverage D U hUM) hlambda f

/-- Reversible negative-order energy of an arbitrary observable on the original
square-ice carrier. -/
theorem hMinusEnergy_covariant_of_latticeAverage (U : D.H ≃ₗᵢ[ℂ] D.H)
    (hUM : ∀ v, U (latticeAverage D v) = latticeAverage D (U v))
    {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    D.dissipativeSkewPair.hMinusEnergy hlambda (U f) =
      D.dissipativeSkewPair.hMinusEnergy hlambda f :=
  D.dissipativeSkewPair.unitary_hMinusEnergy U
    (symmetricPart_covariant_of_latticeAverage D U hUM) hlambda f

/-- Raw drift components, without any normalized-height sign, have equal
reversible energy once the supplied unitary maps `D.phi 0` to `D.phi 1` and
commutes with the nearest-neighbor average. -/
theorem hMinusEnergy_phi_zero_eq_phi_one_of_latticeAverage
    (U : D.H ≃ₗᵢ[ℂ] D.H)
    (hUM : ∀ v, U (latticeAverage D v) = latticeAverage D (U v))
    (hphi : U (D.phi 0) = D.phi 1) {lambda : ℝ} (hlambda : 0 < lambda) :
    D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0) =
      D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 1) :=
  D.dissipativeSkewPair.unitary_hMinusEnergy_eq U
    (symmetricPart_covariant_of_latticeAverage D U hUM) hlambda hphi

/-- The same axis interchange for the canonical all-mass reversible energy. -/
theorem dualEnergyAtMass_phi_zero_eq_phi_one_of_latticeAverage
    (U : D.H ≃ₗᵢ[ℂ] D.H)
    (hUM : ∀ v, U (latticeAverage D v) = latticeAverage D (U v))
    (hphi : U (D.phi 0) = D.phi 1) {lambda : ℝ} (hlambda : 0 < lambda) :
    D.dissipativeSkewPair.dualEnergyAtMass (D.phi 0) lambda =
      D.dissipativeSkewPair.dualEnergyAtMass (D.phi 1) lambda :=
  D.dissipativeSkewPair.unitary_dualEnergyAtMass_eq U
    (symmetricPart_covariant_of_latticeAverage D U hUM) hlambda hphi

/-- Ideal real-energy wrapper for the same axis interchange. -/
theorem reversibleEnergy_zero_eq_one_of_latticeAverage
    (U : D.H ≃ₗᵢ[ℂ] D.H)
    (hUM : ∀ v, U (latticeAverage D v) = latticeAverage D (U v))
    (hphi : U (D.phi 0) = D.phi 1) {lambda : ℝ} (hlambda : 0 < lambda) :
    reversibleEnergy D 0 lambda = reversibleEnergy D 1 lambda :=
  dualEnergyAtMass_phi_zero_eq_phi_one_of_latticeAverage D U hUM hphi hlambda

/-- Every Neumann coefficient of the original square-ice lattice average is
preserved by the supplied unitary. -/
theorem re_inner_latticeAverage_pow_covariant (U : D.H ≃ₗᵢ[ℂ] D.H)
    (hUM : ∀ v, U (latticeAverage D v) = latticeAverage D (U v))
    (n : ℕ) (f : D.H) :
    re ⟪U f, (latticeAverage D ^ n) (U f)⟫_ℂ =
      re ⟪f, (latticeAverage D ^ n) f⟫_ℂ :=
  DissipativeSkewPair.unitary_re_inner_pow U (latticeAverage D) hUM n f

/-- The complete geometric Neumann covariance series of the original model is
transported without discarding its sign or cross terms. -/
theorem tsum_geometric_latticeAverage_covariant (U : D.H ≃ₗᵢ[ℂ] D.H)
    (hUM : ∀ v, U (latticeAverage D v) = latticeAverage D (U v))
    (r : ℝ) (f : D.H) :
    (∑' n : ℕ, r ^ n * re ⟪U f, (latticeAverage D ^ n) (U f)⟫_ℂ) =
      ∑' n : ℕ, r ^ n * re ⟪f, (latticeAverage D ^ n) f⟫_ℂ :=
  DissipativeSkewPair.unitary_tsum_geometric_covariance
    U (latticeAverage D) hUM r f

/-- The genuine full-generator resolvent is covariant under a
generator-intertwining unitary. -/
theorem resolventEquiv_covariant (U : D.H ≃ₗᵢ[ℂ] D.H)
    (hUG : ∀ v, U (D.G v) = D.G (U v))
    {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    D.resolventEquiv hlambda (U f) = U (D.resolventEquiv hlambda f) := by
  apply D.dissipativeSkewPair.unitary_minusInverse U _ hlambda f
  intro v
  rw [D.dissipativeSkewPair_generator]
  exact hUG v

/-- Fixed-mass nonreversible response covariance for the actual square-ice
response.  This is deliberately not a small-mass response theorem. -/
theorem massiveResponse_covariant (U : D.H ≃ₗᵢ[ℂ] D.H)
    (hUG : ∀ v, U (D.G v) = D.G (U v))
    {lambda : ℝ} (hlambda : 0 < lambda) (f : D.H) :
    D.massiveResponse hlambda (U f) = D.massiveResponse hlambda f := by
  rw [D.massiveResponse_eq_two_re_inner, D.massiveResponse_eq_two_re_inner,
    resolventEquiv_covariant D U hUG hlambda, U.inner_map_map]

/-- The two raw drift components have equal fixed-mass nonreversible response
under the same explicit full-generator covariance premise. -/
theorem massiveResponse_phi_zero_eq_phi_one (U : D.H ≃ₗᵢ[ℂ] D.H)
    (hUG : ∀ v, U (D.G v) = D.G (U v))
    (hphi : U (D.phi 0) = D.phi 1) {lambda : ℝ} (hlambda : 0 < lambda) :
    D.massiveResponse hlambda (D.phi 0) = D.massiveResponse hlambda (D.phi 1) := by
  rw [← hphi, massiveResponse_covariant D U hUG hlambda]

end

end SquareIce.InfiniteVolume.StationaryModel.UnitaryTransport
