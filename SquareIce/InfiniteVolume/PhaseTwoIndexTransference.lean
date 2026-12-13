import SquareIce.Analysis.Multipliers.ActionTransference
import SquareIce.InfiniteVolume.PhaseAugmented

/-!
# Finite-support `L²` transference to the canonical phase action

This module instantiates the concrete square-window theorem for the actual
`PhaseAugmented.lb` action. The lattice reindexing is explicit; it does not
introduce another stationarity or Gibbs hypothesis.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section

/-- Reindex the raw `TwoIndex` coordinate as Nguyen's square-lattice pair. -/
def twoIndexLattice (z : MassiveMultiplier.TwoIndex) : Lattice := (z 0, z 1)

@[simp] lemma twoIndexLattice_zero : twoIndexLattice 0 = 0 := rfl
@[simp] lemma twoIndexLattice_add (z w : MassiveMultiplier.TwoIndex) :
    twoIndexLattice (z + w) = twoIndexLattice z + twoIndexLattice w := rfl
@[simp] lemma twoIndexLattice_neg (z : MassiveMultiplier.TwoIndex) :
    twoIndexLattice (-z) = -twoIndexLattice z := rfl

lemma twoIndexLattice_eq_finTwoArrowEquiv (z : MassiveMultiplier.TwoIndex) :
    twoIndexLattice z = (finTwoArrowEquiv ℤ) z := rfl

/-- The genuine augmented translation action, transported only in its index
presentation from `ℤ × ℤ` to `Fin 2 → ℤ`. -/
instance phaseTwoIndexAction : AddAction MassiveMultiplier.TwoIndex Ω where
  vadd z x := augTranslate (twoIndexLattice z) x
  zero_vadd x := by change augTranslate 0 x = x; exact augTranslate_zero x
  add_vadd z w x := by
    change augTranslate (twoIndexLattice (z + w)) x =
      augTranslate (twoIndexLattice z) (augTranslate (twoIndexLattice w) x)
    rw [twoIndexLattice_add]
    exact augTranslate_add _ _ _

lemma measurePreserving_phaseTwoIndexAction (D : StationaryModel)
    (z : MassiveMultiplier.TwoIndex) :
    @MeasurePreserving Ω Ω _ _ (z +ᵥ ·) (law D) (law D) := by
  change MeasurePreserving (augTranslate (twoIndexLattice z)) (law D) (law D)
  exact measurePreserving_augTranslate D _

lemma finiteActionConvolution_twoIndex_eq (K : MassiveMultiplier.TwoIndex → ℂ)
    (S : Finset MassiveMultiplier.TwoIndex) (f : Ω → ℂ) :
    Transference.finiteActionConvolution K S f = fun x =>
      ∑ z ∈ S, K z * f (augTranslate (-twoIndexLattice z) x) := by
  funext x
  unfold Transference.finiteActionConvolution
  apply Finset.sum_congr rfl
  intro z hz
  change K z * f (augTranslate (twoIndexLattice (-z)) x) = _
  rw [twoIndexLattice_neg]

/-- Literal finite-support transferred strong-`(2,2)` estimate for every
bounded cylinder observable on the actual phase-augmented stationary model.
The coefficient at `z` is evaluated at `-z`; thus the raw term `K (n-m)`
is not index-reversed. The raw constant is preserved exactly. -/
theorem phase_twoIndex_finite_support_l2_transference
    (D : StationaryModel) {K : MassiveMultiplier.TwoIndex → ℂ}
    {C : ℝ≥0∞} (hC : C ≠ ∞) (S : Finset MassiveMultiplier.TwoIndex)
    (hraw : HasStrongType (Transference.discreteConvolution K) 2 2
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0) (F : BoundedCylinder) :
    eLpNorm (fun x => ∑ z ∈ S, K z * F.toFun (augTranslate (-twoIndexLattice z) x))
      2 (law D) ≤ C * eLpNorm F.toFun 2 (law D) := by
  have h := Transference.eLpNorm_finiteActionConvolution_twoIndex_le
    (μ := law D) (τ := fun z => measurePreserving_phaseTwoIndexAction D z)
    hC S hraw hK F.cylinder.measurable (F.memLp D 2)
  rwa [finiteActionConvolution_twoIndex_eq] at h

/-- The same estimate for an arbitrary globally measurable `L²` observable.
This hypothesis is deliberately retained: an `AEEqFun` representative upgrade
is separate from the finite-window analysis. -/
theorem phase_twoIndex_finite_support_l2_transference_measurable
    (D : StationaryModel) {K : MassiveMultiplier.TwoIndex → ℂ}
    {C : ℝ≥0∞} (hC : C ≠ ∞) (S : Finset MassiveMultiplier.TwoIndex)
    (hraw : HasStrongType (Transference.discreteConvolution K) 2 2
      Measure.count Measure.count C)
    (hK : ∀ z ∉ S, K z = 0) {f : Ω → ℂ}
    (hfm : Measurable f) (hf : MemLp f 2 (law D)) :
    eLpNorm (fun x => ∑ z ∈ S, K z * f (augTranslate (-twoIndexLattice z) x))
      2 (law D) ≤ C * eLpNorm f 2 (law D) := by
  have h := Transference.eLpNorm_finiteActionConvolution_twoIndex_le
    (μ := law D) (τ := fun z => measurePreserving_phaseTwoIndexAction D z)
    hC S hraw hK hfm hf
  rwa [finiteActionConvolution_twoIndex_eq] at h

end

end SquareIce.InfiniteVolume.PhaseAugmented
