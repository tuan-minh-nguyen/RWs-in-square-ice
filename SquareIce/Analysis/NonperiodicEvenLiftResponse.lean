import SquareIce.Analysis.NonperiodicWalkEnergy
import SquareIce.InfiniteVolume.MassiveSourceFaceL2
import SquareIce.Analysis.CumulativeNonperiodicCesaro
import SquareIce.Analysis.SpectralMassResponseWindow
import SquareIce.InfiniteVolume.LocalOperators

/-!
# Exact even-lift normalization for the nonperiodic walk energy

The augmented walk operator at mass `2*lambda` is twice the physical
reversible operator at mass `lambda`.  The resulting factor two is retained
in both the reversible energy and the actual nonreversible response bound.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter
open Classical

namespace SquareIce.Analysis.NonperiodicWalkEnergy

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect
open SquareIce.MassiveHeat
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.DissipativeSkewPair

noncomputable section

/-- Phase Dirichlet is `-2` times the physical symmetric generator on the
phase-even lift. -/
theorem phaseDirichlet_evenLift (D : StationaryModel) (V : D.H) :
    phaseDirichlet D 2 (evenLift D 2 V) =
      (-2 : ℂ) • evenLift D 2 (D.symmetricPart V) := by
  rw [D.symmetricPart_eq_explicit V]
  change (4 : ℂ) • evenLift D 2 V - phaseTranslate D (step 0) (evenLift D 2 V) -
    phaseTranslate D (-step 0) (evenLift D 2 V) -
    phaseTranslate D (step 1) (evenLift D 2 V) -
    phaseTranslate D (-step 1) (evenLift D 2 V) = _
  simp only [phaseTranslate_evenLift, StationaryModel.explicitSymmetric,
    Fin.sum_univ_two, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_sub, map_add, map_smul]
  module

/-- The augmented Green resolvent at `2*lambda` is one half of the physical
reversible resolvent on every phase-even lift. -/
theorem walkResolvent_evenLift (D : StationaryModel) {lambda : ℝ}
    (hlambda : 0 < lambda) (V : D.H) :
    walkResolvent D 2 (2 * lambda) (evenLift D 2 V) =
      (2 : ℂ)⁻¹ • evenLift D 2
        ((D.dissipativeSkewPair.hEquiv hlambda).symm V) := by
  let P := D.dissipativeSkewPair
  let x := (P.hEquiv hlambda).symm V
  have hx : (lambda : ℂ) • x - D.symmetricPart x = V := by
    exact P.H_apply_inverse hlambda V
  have hmass : 0 < 2 * lambda := by positivity
  have hleft := walkResolvent_phaseMassiveOperator_apply D 2 hmass
    ((2 : ℂ)⁻¹ • evenLift D 2 x)
  have heq : phaseMassiveOperator D 2 (2 * lambda)
      ((2 : ℂ)⁻¹ • evenLift D 2 x) = evenLift D 2 V := by
    calc
      phaseMassiveOperator D 2 (2 * lambda) ((2 : ℂ)⁻¹ • evenLift D 2 x) =
          ((2 * lambda : ℝ) : ℂ) • ((2 : ℂ)⁻¹ • evenLift D 2 x) +
            (2 : ℂ)⁻¹ • ((-2 : ℂ) • evenLift D 2 (D.symmetricPart x)) := by
        simp only [phaseMassiveOperator, add_apply, smul_apply,
          ContinuousLinearMap.id_apply, map_smul, phaseDirichlet_evenLift,
          smul_add, smul_smul]
        module
      _ = evenLift D 2 ((lambda : ℂ) • x - D.symmetricPart x) := by
        simp only [map_sub, map_smul]
        push_cast
        module
      _ = evenLift D 2 V := by rw [hx]
  rw [heq] at hleft
  exact hleft

/-- Exact physical reversible energy of an even lift, with the augmented walk
mass `2*lambda` and overall factor two explicit. -/
theorem hMinusEnergy_eq_two_mul_walkDualEnergy_evenLift (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.dissipativeSkewPair.hMinusEnergy hlambda V =
      2 * walkDualEnergy D (2 * lambda) (evenLift D 2 V) := by
  let x := (D.dissipativeSkewPair.hEquiv hlambda).symm V
  rw [walkDualEnergy, walkResolvent_evenLift D hlambda]
  have hi := (evenLift D 2).inner_map_map V x
  have hscalar : re ((2 : ℂ)⁻¹ * ⟪V, x⟫_ℂ) =
      (2 : ℝ)⁻¹ * re ⟪V, x⟫_ℂ := by
    rw [show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num]
    exact RCLike.re_ofReal_mul (K := ℂ) (2⁻¹ : ℝ) ⟪V, x⟫_ℂ
  rw [inner_smul_right, hi, hscalar]
  change re ⟪V, x⟫_ℂ = 2 * ((2 : ℝ)⁻¹ * re ⟪V, x⟫_ℂ)
  ring

/-- The literal nonreversible massive response is bounded by four times the
augmented walk energy at mass `2*lambda`. -/
theorem massiveResponse_le_four_mul_walkDualEnergy_evenLift (D : StationaryModel)
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.massiveResponse hlambda V ≤
      4 * walkDualEnergy D (2 * lambda) (evenLift D 2 V) := by
  let P := D.dissipativeSkewPair
  have hupper := P.resolventQuadratic_le_hMinusEnergy hlambda V
  rw [hMinusEnergy_eq_two_mul_walkDualEnergy_evenLift D hlambda] at hupper
  calc
    D.massiveResponse hlambda V = 2 * P.resolventQuadratic hlambda V := by
      rw [D.massiveResponse_eq_two_schurResponse,
        ← P.resolventQuadratic_eq_schurResponse]
    _ ≤ 2 * (2 * walkDualEnergy D (2 * lambda) (evenLift D 2 V)) :=
      mul_le_mul_of_nonneg_left hupper (by norm_num : (0 : ℝ) ≤ 2)
    _ = 4 * walkDualEnergy D (2 * lambda) (evenLift D 2 V) := by ring

/-- Translation covariance on a phase-even lift is exactly the base
stationary covariance. -/
theorem covariance_evenLift (D : StationaryModel) (V : D.H) (z : Lattice) :
    ⟪evenLift D 2 V, PhaseAugmented.translateLp D 2 z (evenLift D 2 V)⟫_ℂ =
      ⟪V, D.translateL z V⟫_ℂ := by
  change ⟪evenLift D 2 V, phaseTranslate D z (evenLift D 2 V)⟫_ℂ = _
  rw [phaseTranslate_evenLift]
  exact (evenLift D 2).inner_map_map V (D.translateL z V)

end

end SquareIce.Analysis.NonperiodicWalkEnergy
