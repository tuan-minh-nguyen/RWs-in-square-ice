import SquareIce.InfiniteVolume.MassiveSourceFaceL2

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.MassiveMultiplier

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

#print axioms diagonalPlus_eq_faceCombination
#print axioms diagonalMinus_eq_faceCombination
#print axioms norm_diagonalPlus_le_two_inv_faceScale
#print axioms norm_diagonalMinus_le_two_inv_faceScale
#print axioms inner_phaseDirichlet_eq_face
#print axioms inner_phaseForcingOne_eq_diagonals
#print axioms inner_phaseForcingTwo_eq_diagonals
#print axioms norm_sq_face_add_mass_eq_re_inner
#print axioms sq_norm_phaseFaceMap_le_of_forcingOne
#print axioms sq_norm_phaseFaceMap_le_of_forcingTwo
#print axioms le_four_mul_of_sq_le
#print axioms massiveSourceFaceL2Constant
#print axioms massiveSourceFaceL2Constant_pos
#print axioms norm_phaseFaceMap_streamCorrectorOne_le
#print axioms norm_phaseFaceMap_streamCorrectorTwo_le
#print axioms norm_phaseComponentLp_streamCorrectorOne_energy_le
#print axioms norm_phaseComponentLp_streamCorrectorTwo_energy_le
#print axioms massiveB1A2LatticeKernel_eq_smoothPeriodicKernel2Lattice
#print axioms reflectedB1A2_eq_reflect_massiveB1A2LatticeKernel
#print axioms norm_phaseFaceMap_streamCorrectorOne_boundedCylinder
#print axioms norm_phaseFaceMap_streamCorrectorTwo_boundedCylinder

/-- The advertised constant is not normalized away or silently replaced. -/
example : massiveSourceFaceL2Constant = 4 * (SquareIce.Stream.faceScale)⁻¹ := rfl

/-- Fidelity check: full-vector estimate for an arbitrary bounded arrow/phase
cylinder observable on the actual augmented law. -/
example (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (F : BoundedCylinder) :
    ‖phaseFaceMap D (streamCorrectorTwo D 2 μ (F.toLp D 2))‖ ≤
      (4 * (SquareIce.Stream.faceScale)⁻¹) * ‖F.toLp D 2‖ := by
  exact norm_phaseFaceMap_streamCorrectorTwo_boundedCylinder D hμ F

/-- Fidelity check: any one of the four components can be used independently. -/
example (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) (k : Fin 4) :
    ‖phaseComponentLp D 2 k (streamCorrectorOne D 2 μ ψ)‖ ≤
      massiveSourceFaceL2Constant * ‖ψ‖ := by
  exact norm_phaseComponentLp_streamCorrectorOne_energy_le D hμ ψ k

/-- Fidelity check: the `L²` generic API really specializes to the actual `L²`
face map, rather than a separately constructed vector. -/
example (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) :
    ‖phaseFaceMapLp D 2 (streamCorrectorTwo D 2 μ ψ)‖ ≤
      massiveSourceFaceL2Constant * ‖ψ‖ := by
  rw [phaseFaceMapLp_two]
  exact norm_phaseFaceMap_streamCorrectorTwo_le D hμ ψ

/-- Fidelity check: the reflected phase-kernel identity is usable by rewrite. -/
example {μ : ℝ} (hμ : 0 < μ) : reflectedB1A2 μ =
    reflectCoefficient (massiveB1A2LatticeKernel μ) := by
  exact reflectedB1A2_eq_reflect_massiveB1A2LatticeKernel hμ

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
