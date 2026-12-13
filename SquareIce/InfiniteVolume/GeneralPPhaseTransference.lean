import SquareIce.Analysis.Multipliers.GeneralPActionTransference
import SquareIce.InfiniteVolume.PhaseTwoIndexTransference

/-!
# Finite-support `Lᵖ` transference to the canonical phase action

The exponent is any nonzero finite `p : ℝ≥0`; in particular this includes the
whole range `1 < p < ∞`.  These are finite-support statements only.  The raw
kernel and its strong-`(p,p)` bound are hypotheses, with the same constant in
the action-space conclusion.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section

/-- Literal finite-support transferred strong-`(p,p)` estimate for every
bounded cylinder observable on the actual phase-augmented stationary model. -/
theorem phase_twoIndex_finite_support_lp_transference
    (D : StationaryModel) {K : MassiveMultiplier.TwoIndex → ℂ}
    {C : ℝ≥0∞} (hC : C ≠ ∞) {p : ℝ≥0} (hp : p ≠ 0)
    (S : Finset MassiveMultiplier.TwoIndex)
    (hraw : HasStrongType (Transference.discreteConvolution K) p p
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0) (F : BoundedCylinder) :
    eLpNorm (fun x => ∑ z ∈ S, K z * F.toFun (augTranslate (-twoIndexLattice z) x))
      p (law D) ≤ C * eLpNorm F.toFun p (law D) := by
  have h := Transference.eLpNorm_finiteActionConvolution_twoIndex_le_general
    (μ := law D) (τ := fun z => measurePreserving_phaseTwoIndexAction D z)
    hC hp S hraw hK F.cylinder.measurable (F.memLp D p)
  rwa [finiteActionConvolution_twoIndex_eq] at h

/-- The same exact-constant estimate for an arbitrary globally measurable
finite-`p` observable on the genuine phase-augmented model. -/
theorem phase_twoIndex_finite_support_lp_transference_measurable
    (D : StationaryModel) {K : MassiveMultiplier.TwoIndex → ℂ}
    {C : ℝ≥0∞} (hC : C ≠ ∞) {p : ℝ≥0} (hp : p ≠ 0)
    (S : Finset MassiveMultiplier.TwoIndex)
    (hraw : HasStrongType (Transference.discreteConvolution K) p p
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0) {f : Ω → ℂ}
    (hfm : Measurable f) (hf : MemLp f p (law D)) :
    eLpNorm (fun x => ∑ z ∈ S, K z * f (augTranslate (-twoIndexLattice z) x))
      p (law D) ≤ C * eLpNorm f p (law D) := by
  have h := Transference.eLpNorm_finiteActionConvolution_twoIndex_le_general
    (μ := law D) (τ := fun z => measurePreserving_phaseTwoIndexAction D z)
    hC hp S hraw hK hfm hf
  rwa [finiteActionConvolution_twoIndex_eq] at h

/-- AE-valued `HasStrongType` form on the literal phase-action finite sum,
at every finite positive exponent and with no change of constant. -/
theorem hasStrongType_phase_twoIndex_finite_support
    (D : StationaryModel) {K : MassiveMultiplier.TwoIndex → ℂ}
    {C : ℝ≥0∞} (hC : C ≠ ∞) {p : ℝ≥0} (hp : p ≠ 0)
    (S : Finset MassiveMultiplier.TwoIndex)
    (hraw : HasStrongType (Transference.discreteConvolution K) p p
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0) :
    HasStrongType
      (fun f : Ω → ℂ => fun x =>
        ∑ z ∈ S, K z * f (augTranslate (-twoIndexLattice z) x))
      p p (law D) (law D) C := by
  have h := Transference.hasStrongType_finiteActionConvolution_twoIndex_general
    (μ := law D) (τ := fun z => measurePreserving_phaseTwoIndexAction D z)
    hC hp S hraw hK
  have heq : Transference.finiteActionConvolution K S =
      (fun f : Ω → ℂ => fun x =>
        ∑ z ∈ S, K z * f (augTranslate (-twoIndexLattice z) x)) := by
    funext f
    exact finiteActionConvolution_twoIndex_eq K S f
  rwa [← heq]

end

end SquareIce.InfiniteVolume.PhaseAugmented
