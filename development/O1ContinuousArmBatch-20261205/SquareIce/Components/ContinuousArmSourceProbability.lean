import SquareIce.Components.ContinuousArmSignTransfer

set_option warningAsError true
open scoped ENNReal
open MeasureTheory Set Classical
namespace SquareIce
open Components InfiniteVolume ComponentBandBridge
noncomputable section

theorem measure_actualContinuousK_le_source_union
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {π : Measure Environment} {arrows : Ω → Environment}
    (harrows : AEMeasurable arrows μ) (hπ : Measure.map arrows μ = π)
    (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1) (m : ℕ) :
    π {ω | m ≤ actualContinuousK ω x r R hshift} ≤
      μ {s | m ≤ continuousSignedK (height s) x r R hshift 1 (-1)} +
      μ {s | m ≤ continuousSignedK (height s) x r R hshift (-1) 1} := by
  have hm : MeasurableSet {ω : Environment | m ≤ actualContinuousK ω x r R hshift} :=
    measurableSet_le measurable_const (measurable_actualContinuousK x hshift)
  rw [← hπ, Measure.map_apply_of_aemeasurable harrows hm]
  calc
    μ (arrows ⁻¹' {ω | m ≤ actualContinuousK ω x r R hshift}) ≤
        μ ({s | m ≤ continuousSignedK (height s) x r R hshift 1 (-1)} ∪
          {s | m ≤ continuousSignedK (height s) x r R hshift (-1) 1}) := by
      apply measure_mono_ae
      filter_upwards [hheight] with s hs hbad
      exact actualContinuousK_threshold_source_union (arrows s) (height s)
        (continuousArm_globalSign_of_heightRep hs.1 hs.2) x hshift hbad
    _ ≤ _ := measure_union_le _ _

theorem measure_actualContinuousK_quadratic_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {π : Measure Environment} {arrows : Ω → Environment}
    (harrows : AEMeasurable arrows μ) (hπ : Measure.map arrows μ = π)
    (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1) (m : ℕ) (β : ℝ)
    (hp : μ {s | m ≤ continuousSignedK (height s) x r R hshift 1 (-1)} ≤
      ENNReal.ofReal ((r / R) ^ (β * (m : ℝ)^2)))
    (hn : μ {s | m ≤ continuousSignedK (height s) x r R hshift (-1) 1} ≤
      ENNReal.ofReal ((r / R) ^ (β * (m : ℝ)^2))) :
    π {ω | m ≤ actualContinuousK ω x r R hshift} ≤
      2 * ENNReal.ofReal ((r / R) ^ (β * (m : ℝ)^2)) := by
  calc
    _ ≤ _ + _ := measure_actualContinuousK_le_source_union
      harrows hπ height hheight x hshift m
    _ ≤ _ + _ := add_le_add hp hn
    _ = _ := (two_mul _).symm

end
end SquareIce
