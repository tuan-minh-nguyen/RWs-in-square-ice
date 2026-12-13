import SquareIce.Components.Annuli.ContinuousArmSourceProbability

set_option warningAsError true
open scoped ENNReal
open MeasureTheory Set Classical
namespace SquareIce
open Components InfiniteVolume ComponentBandBridge
noncomputable section

/-- Above the circuit-defect threshold, a source-orientation counter is
exactly the doubled continuous alternating-arm pair count. -/
theorem two_le_threshold_continuousSignedK_iff
    (h : ℤ × ℤ → ℤ) (x : ℝ × ℝ) {r R : ℝ}
    (hshift : r + 1 ≤ R - 1) (s t : ℤ) {m : ℕ} (hm : 2 ≤ m) :
    m ≤ continuousSignedK h x r R hshift s t ↔
      m ≤ 2 * continuousAgreementArmPairCount h x (r + 1) (R - 1) hshift := by
  classical
  unfold continuousSignedK
  split_ifs <;> omega

/-- On the genuine height-representative global-sign fibre, every threshold
above two of the actual counter agrees with either source orientation. -/
theorem actualContinuousK_two_le_threshold_iff_source
    (ω : Environment) (h : ℤ × ℤ → ℤ)
    (hs : (∀ z, evenSpin (normalizedHeight ω) z = evenSpin h z) ∨
      (∀ z, evenSpin (normalizedHeight ω) z = -evenSpin h z))
    (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1)
    {m : ℕ} (hm : 2 ≤ m) (s t : ℤ) :
    m ≤ actualContinuousK ω x r R hshift ↔
      m ≤ continuousSignedK h x r R hshift s t := by
  have ha : actualContinuousArmCount ω x (r + 1) (R - 1) hshift =
      2 * continuousAgreementArmPairCount h x (r + 1) (R - 1) hshift := by
    change 2 * continuousAgreementArmPairCount (normalizedHeight ω) x
      (r + 1) (R - 1) hshift = _
    rw [continuousAgreementArmPairCount_of_globalSign hs x hshift]
  rw [two_le_threshold_actualContinuousK_iff ω x hshift hm,
    two_le_threshold_continuousSignedK_iff h x hshift s t hm, ha]

/-- The two source orientations have an exact, rather than merely
superadditive, union description above the circuit-defect threshold. -/
theorem actualContinuousK_two_le_threshold_iff_source_union
    (ω : Environment) (h : ℤ × ℤ → ℤ)
    (hs : (∀ z, evenSpin (normalizedHeight ω) z = evenSpin h z) ∨
      (∀ z, evenSpin (normalizedHeight ω) z = -evenSpin h z))
    (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1)
    {m : ℕ} (hm : 2 ≤ m) :
    m ≤ actualContinuousK ω x r R hshift ↔
      m ≤ continuousSignedK h x r R hshift 1 (-1) ∨
      m ≤ continuousSignedK h x r R hshift (-1) 1 := by
  have hp := actualContinuousK_two_le_threshold_iff_source
    ω h hs x hshift hm 1 (-1)
  have hn := actualContinuousK_two_le_threshold_iff_source
    ω h hs x hshift hm (-1) 1
  constructor
  · intro ha
    exact Or.inl (hp.mp ha)
  · rintro (ha | ha)
    · exact hp.mpr ha
    · exact hn.mpr ha

/-- The arrow marginal identifies the actual high-threshold law with one
source-orientation law, with no union-bound loss. -/
theorem measure_actualContinuousK_two_le_eq_source_orientation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {π : Measure Environment} {arrows : Ω → Environment}
    (harrows : AEMeasurable arrows μ) (hπ : Measure.map arrows μ = π)
    (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ u ∂μ, HeightRep (arrows u) (height u) ∧ Even (height u 0))
    (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1)
    {m : ℕ} (hm : 2 ≤ m) (s t : ℤ) :
    π {ω | m ≤ actualContinuousK ω x r R hshift} =
      μ {u | m ≤ continuousSignedK (height u) x r R hshift s t} := by
  have hmeas : MeasurableSet {ω : Environment |
      m ≤ actualContinuousK ω x r R hshift} :=
    measurableSet_le measurable_const (measurable_actualContinuousK x hshift)
  rw [← hπ, Measure.map_apply_of_aemeasurable harrows hmeas]
  apply measure_congr
  filter_upwards [hheight] with u hu
  apply propext
  change (m ≤ actualContinuousK (arrows u) x r R hshift ↔
    m ≤ continuousSignedK (height u) x r R hshift s t)
  exact actualContinuousK_two_le_threshold_iff_source (arrows u) (height u)
    (continuousArm_globalSign_of_heightRep hu.1 hu.2) x hshift hm s t

/-- Exact source-union law above the circuit-defect threshold. -/
theorem measure_actualContinuousK_two_le_eq_source_union
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {π : Measure Environment} {arrows : Ω → Environment}
    (harrows : AEMeasurable arrows μ) (hπ : Measure.map arrows μ = π)
    (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ u ∂μ, HeightRep (arrows u) (height u) ∧ Even (height u 0))
    (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1)
    {m : ℕ} (hm : 2 ≤ m) :
    π {ω | m ≤ actualContinuousK ω x r R hshift} =
      μ ({u | m ≤ continuousSignedK (height u) x r R hshift 1 (-1)} ∪
        {u | m ≤ continuousSignedK (height u) x r R hshift (-1) 1}) := by
  have hmeas : MeasurableSet {ω : Environment |
      m ≤ actualContinuousK ω x r R hshift} :=
    measurableSet_le measurable_const (measurable_actualContinuousK x hshift)
  rw [← hπ, Measure.map_apply_of_aemeasurable harrows hmeas]
  apply measure_congr
  filter_upwards [hheight] with u hu
  apply propext
  change (m ≤ actualContinuousK (arrows u) x r R hshift ↔
    m ≤ continuousSignedK (height u) x r R hshift 1 (-1) ∨
    m ≤ continuousSignedK (height u) x r R hshift (-1) 1)
  exact actualContinuousK_two_le_threshold_iff_source_union (arrows u) (height u)
    (continuousArm_globalSign_of_heightRep hu.1 hu.2) x hshift hm

/-- Either source-orientation estimate bounds the actual quadratic tail above
threshold two, without an additional factor of two. -/
theorem measure_actualContinuousK_two_le_quadratic_tail_of_orientation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {π : Measure Environment} {arrows : Ω → Environment}
    (harrows : AEMeasurable arrows μ) (hπ : Measure.map arrows μ = π)
    (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ u ∂μ, HeightRep (arrows u) (height u) ∧ Even (height u 0))
    (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1)
    {m : ℕ} (hm : 2 ≤ m) (β : ℝ) (s t : ℤ)
    (hp : μ {u | m ≤ continuousSignedK (height u) x r R hshift s t} ≤
      ENNReal.ofReal ((r / R) ^ (β * (m : ℝ)^2))) :
    π {ω | m ≤ actualContinuousK ω x r R hshift} ≤
      ENNReal.ofReal ((r / R) ^ (β * (m : ℝ)^2)) := by
  rw [measure_actualContinuousK_two_le_eq_source_orientation
    harrows hπ height hheight x hshift hm s t]
  exact hp

end
end SquareIce
