import SquareIce.TorusLimit.DKKLMPartialCircuitComparison
import SquareIce.SixVertexBothWindingTwoPointCovariance

set_option warningAsError true

/-!
# An exact finite-model obstruction to generic conditional association

On the actual both-zero two-torus, conditioning the FKG height law on an
increasing event need not preserve positive association of two decreasing
events.  This is an obstruction to a generic conditioning argument only; the
events here are local sign events, not a DKKLM circuit and polar boundary.
-/

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open SquareIce Environment Environment.Torus MeasureTheory ProbabilityTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.FiniteModelObstruction

open SquareIce.TorusLimit SquareIce.CrossingFirstMoment.TwoTorus

/-- East-face height. -/
def eastValue (h : TorusHeight 2) : ℤ := h.1.1 (1, 0)

/-- North-face height. -/
def northValue (h : TorusHeight 2) : ℤ := h.1.1 (0, 1)

/-- The increasing event that at least one of the two heights is positive. -/
def positiveOrEvent : Set (TorusHeight 2) :=
  {h | eastValue h = 1 ∨ northValue h = 1}

/-- The decreasing event that the east height is negative. -/
def negativeEastEvent : Set (TorusHeight 2) := {h | eastValue h = -1}

/-- The decreasing event that the north height is negative. -/
def negativeNorthEvent : Set (TorusHeight 2) := {h | northValue h = -1}

lemma eastValue_pm (h : TorusHeight 2) : eastValue h = 1 ∨ eastValue h = -1 := by
  have hstep := h.1.2.2 0 (1, 0) (Or.inl rfl)
  rw [h.1.2.1, zero_sub, abs_neg] at hstep
  exact (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hstep

lemma northValue_pm (h : TorusHeight 2) : northValue h = 1 ∨ northValue h = -1 := by
  have hstep := h.1.2.2 0 (0, 1) (Or.inr (Or.inr (Or.inl rfl)))
  rw [h.1.2.1, zero_sub, abs_neg] at hstep
  exact (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hstep

/-- The first event is genuinely upwards-closed in the height order. -/
lemma mem_positiveOr_of_le {h k : TorusHeight 2} (hh : h ≤ k)
    (hp : h ∈ positiveOrEvent) : k ∈ positiveOrEvent := by
  change eastValue h = 1 ∨ northValue h = 1 at hp
  change eastValue k = 1 ∨ northValue k = 1
  have he : eastValue h ≤ eastValue k := hh (1, 0)
  have hn : northValue h ≤ northValue k := hh (0, 1)
  rcases hp with hp | hp
  · rcases eastValue_pm k with hk | hk <;> exact Or.inl (by omega)
  · rcases northValue_pm k with hk | hk <;> exact Or.inr (by omega)

/-- The second event is genuinely downwards-closed. -/
lemma mem_negativeEast_of_le {h k : TorusHeight 2} (hh : h ≤ k)
    (hn : k ∈ negativeEastEvent) : h ∈ negativeEastEvent := by
  change eastValue k = -1 at hn
  change eastValue h = -1
  have he : eastValue h ≤ eastValue k := hh (1, 0)
  rcases eastValue_pm h with hp | hp <;> omega

/-- The third event is genuinely downwards-closed. -/
lemma mem_negativeNorth_of_le {h k : TorusHeight 2} (hh : h ≤ k)
    (hn : k ∈ negativeNorthEvent) : h ∈ negativeNorthEvent := by
  change northValue k = -1 at hn
  change northValue h = -1
  have he : northValue h ≤ northValue k := hh (0, 1)
  rcases northValue_pm h with hp | hp <;> omega

/-- Pullback of the increasing event to the actual both-zero arrows. -/
def actualPositiveOr : Set (ZeroWindingEnvironment 2) :=
  zeroWindingHeight ⁻¹' positiveOrEvent

/-- Pullback of the decreasing east event to the actual both-zero arrows. -/
def actualNegativeEast : Set (ZeroWindingEnvironment 2) :=
  zeroWindingHeight ⁻¹' negativeEastEvent

/-- Pullback of the decreasing north event to the actual both-zero arrows. -/
def actualNegativeNorth : Set (ZeroWindingEnvironment 2) :=
  zeroWindingHeight ⁻¹' negativeNorthEvent

lemma measureReal_actualPositiveOr :
    (zeroWindingMeasure 2).real actualPositiveOr = 2 / 3 := by
  have h := integral_twoTorusHeightTriple
    (fun b c _d => if b = 1 ∨ c = 1 then (1 : ℝ) else 0)
  norm_num at h
  rw [← integral_indicator_one (MeasurableSet.of_discrete : MeasurableSet actualPositiveOr)]
  simpa only [actualPositiveOr, positiveOrEvent, eastValue, northValue,
    zeroWindingHeight_apply, Set.indicator, Set.mem_preimage, Set.mem_ofPred_eq,
    Pi.one_apply] using h

lemma measureReal_positiveAndNegativeEast :
    (zeroWindingMeasure 2).real (actualPositiveOr ∩ actualNegativeEast) = 1 / 6 := by
  have h := integral_twoTorusHeightTriple
    (fun b c _d => if (b = 1 ∨ c = 1) ∧ b = -1 then (1 : ℝ) else 0)
  norm_num at h
  rw [← integral_indicator_one (MeasurableSet.of_discrete :
    MeasurableSet (actualPositiveOr ∩ actualNegativeEast))]
  simpa only [actualPositiveOr, actualNegativeEast, positiveOrEvent,
    negativeEastEvent, eastValue, northValue, zeroWindingHeight_apply,
    Set.indicator, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    Pi.one_apply] using h

lemma measureReal_positiveAndNegativeNorth :
    (zeroWindingMeasure 2).real (actualPositiveOr ∩ actualNegativeNorth) = 1 / 6 := by
  have h := integral_twoTorusHeightTriple
    (fun b c _d => if (b = 1 ∨ c = 1) ∧ c = -1 then (1 : ℝ) else 0)
  norm_num at h
  rw [← integral_indicator_one (MeasurableSet.of_discrete :
    MeasurableSet (actualPositiveOr ∩ actualNegativeNorth))]
  simpa only [actualPositiveOr, actualNegativeNorth, positiveOrEvent,
    negativeNorthEvent, eastValue, northValue, zeroWindingHeight_apply,
    Set.indicator, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    Pi.one_apply] using h

lemma positiveAndNegativeEastAndNorth_eq_empty :
    actualPositiveOr ∩ (actualNegativeEast ∩ actualNegativeNorth) = ∅ := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hp, he, hn⟩
  change eastValue (zeroWindingHeight ω) = 1 ∨
    northValue (zeroWindingHeight ω) = 1 at hp
  change eastValue (zeroWindingHeight ω) = -1 at he
  change northValue (zeroWindingHeight ω) = -1 at hn
  rcases hp with hp | hp <;> omega

lemma measureReal_positiveAndNegativeEastAndNorth :
    (zeroWindingMeasure 2).real
      (actualPositiveOr ∩ (actualNegativeEast ∩ actualNegativeNorth)) = 0 := by
  rw [positiveAndNegativeEastAndNorth_eq_empty]
  simp [Measure.real]

/-- The exact numerical failure of the conditional-association inequality.
The products are `1/36` on the left and `0` on the right. -/
theorem actual_conditional_decreasing_association_fails :
    ¬ ((zeroWindingMeasure 2).real (actualPositiveOr ∩ actualNegativeEast) *
        (zeroWindingMeasure 2).real (actualPositiveOr ∩ actualNegativeNorth) ≤
      (zeroWindingMeasure 2).real actualPositiveOr *
        (zeroWindingMeasure 2).real
          (actualPositiveOr ∩ (actualNegativeEast ∩ actualNegativeNorth))) := by
  rw [measureReal_positiveAndNegativeEast, measureReal_positiveAndNegativeNorth,
    measureReal_actualPositiveOr, measureReal_positiveAndNegativeEastAndNorth]
  norm_num

end SquareIce.TorusLimit.DKKLMAuxiliary.FiniteModelObstruction

namespace SquareIce.TorusLimit.DKKLMAuxiliary.FiniteModelObstruction

open SquareIce.TorusLimit

/-- Forget the gauge and auxiliary edges of a literal auxiliary state. -/
def stateProjection : ZeroWindingState 2 → ZeroWindingEnvironment 2 := fun a => a.1.1

/-- The increasing local-sign event on the literal auxiliary carrier. -/
def statePositiveOr : Set (ZeroWindingState 2) := stateProjection ⁻¹' actualPositiveOr

/-- The decreasing east event on the literal auxiliary carrier. -/
def stateNegativeEast : Set (ZeroWindingState 2) := stateProjection ⁻¹' actualNegativeEast

/-- The decreasing north event on the literal auxiliary carrier. -/
def stateNegativeNorth : Set (ZeroWindingState 2) := stateProjection ⁻¹' actualNegativeNorth

/-- The first two projections of the square-ice auxiliary PMF have exactly the
actual uniform both-zero arrow law. -/
lemma map_zeroWindingPMF_stateProjection :
    Measure.map stateProjection (zeroWindingPMF 2 1 le_rfl).toMeasure =
      zeroWindingMeasure 2 := by
  have h := zeroWindingPMF_one_arrow_measure 2
  rw [← PMF.toMeasure_map Prod.fst (zeroWindingPMF 2 1 le_rfl) Measurable.of_discrete] at h
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  exact h

lemma toReal_zeroWindingPMF_preimage (T : Set (ZeroWindingEnvironment 2)) :
    ((zeroWindingPMF 2 1 le_rfl).toOuterMeasure
      (stateProjection ⁻¹' T)).toReal = (zeroWindingMeasure 2).real T := by
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply
    (zeroWindingPMF 2 1 le_rfl) MeasurableSet.of_discrete]
  change ((zeroWindingPMF 2 1 le_rfl).toMeasure (stateProjection ⁻¹' T)).toReal =
    ((zeroWindingMeasure 2) T).toReal
  rw [← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  rw [map_zeroWindingPMF_stateProjection]

lemma outerMeasure_ne_top_of_pmf {α : Type*} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≠ ∞ := by
  apply ne_of_lt
  calc
    p.toOuterMeasure S ≤ p.toOuterMeasure Set.univ := measure_mono (Set.subset_univ S)
    _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
    _ < ∞ := ENNReal.one_lt_top

/-- The same counterexample on the exact `zeroWindingPMF` appearing in the
(330) comparison interface.  The displayed product inequality is strict in
the reverse direction: its left side has real value `1/36`, its right side
has real value `0`. -/
theorem zeroWindingPMF_conditional_decreasing_association_fails :
    ¬ ((zeroWindingPMF 2 1 le_rfl).toOuterMeasure
          (statePositiveOr ∩ stateNegativeEast) *
        (zeroWindingPMF 2 1 le_rfl).toOuterMeasure
          (statePositiveOr ∩ stateNegativeNorth) ≤
      (zeroWindingPMF 2 1 le_rfl).toOuterMeasure statePositiveOr *
        (zeroWindingPMF 2 1 le_rfl).toOuterMeasure
          (statePositiveOr ∩ (stateNegativeEast ∩ stateNegativeNorth))) := by
  intro hassoc
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (outerMeasure_ne_top_of_pmf _ _)
      (outerMeasure_ne_top_of_pmf _ _)) hassoc
  simp only [ENNReal.toReal_mul] at hreal
  simp only [statePositiveOr, stateNegativeEast, stateNegativeNorth,
    ← Set.preimage_inter] at hreal
  simp only [toReal_zeroWindingPMF_preimage] at hreal
  exact actual_conditional_decreasing_association_fails hreal

end SquareIce.TorusLimit.DKKLMAuxiliary.FiniteModelObstruction

namespace SquareIce.TorusLimit.DKKLMAuxiliary.FiniteModelObstruction

open SquareIce.TorusLimit

/-- Every projected auxiliary event has its mass given by the corresponding
actual arrow-law real mass. -/
lemma zeroWindingPMF_preimage_eq_ofReal (T : Set (ZeroWindingEnvironment 2)) :
    (zeroWindingPMF 2 1 le_rfl).toOuterMeasure (stateProjection ⁻¹' T) =
      ENNReal.ofReal ((zeroWindingMeasure 2).real T) := by
  rw [← toReal_zeroWindingPMF_preimage]
  exact (ENNReal.ofReal_toReal (outerMeasure_ne_top_of_pmf _ _)).symm

lemma outer_statePositiveOr :
    (zeroWindingPMF 2 1 le_rfl).toOuterMeasure statePositiveOr =
      ENNReal.ofReal (2 / 3 : ℝ) := by
  change (zeroWindingPMF 2 1 le_rfl).toOuterMeasure
    (stateProjection ⁻¹' actualPositiveOr) = _
  rw [zeroWindingPMF_preimage_eq_ofReal, measureReal_actualPositiveOr]

lemma outer_statePositiveAndNegativeEast :
    (zeroWindingPMF 2 1 le_rfl).toOuterMeasure
      (statePositiveOr ∩ stateNegativeEast) = ENNReal.ofReal (1 / 6 : ℝ) := by
  change (zeroWindingPMF 2 1 le_rfl).toOuterMeasure
    (stateProjection ⁻¹' (actualPositiveOr ∩ actualNegativeEast)) = _
  rw [zeroWindingPMF_preimage_eq_ofReal, measureReal_positiveAndNegativeEast]

lemma outer_statePositiveAndNegativeNorth :
    (zeroWindingPMF 2 1 le_rfl).toOuterMeasure
      (statePositiveOr ∩ stateNegativeNorth) = ENNReal.ofReal (1 / 6 : ℝ) := by
  change (zeroWindingPMF 2 1 le_rfl).toOuterMeasure
    (stateProjection ⁻¹' (actualPositiveOr ∩ actualNegativeNorth)) = _
  rw [zeroWindingPMF_preimage_eq_ofReal, measureReal_positiveAndNegativeNorth]

lemma outer_statePositiveAndNegativeEastAndNorth :
    (zeroWindingPMF 2 1 le_rfl).toOuterMeasure
      (statePositiveOr ∩ (stateNegativeEast ∩ stateNegativeNorth)) =
        ENNReal.ofReal (0 : ℝ) := by
  change (zeroWindingPMF 2 1 le_rfl).toOuterMeasure
    (stateProjection ⁻¹' (actualPositiveOr ∩
      (actualNegativeEast ∩ actualNegativeNorth))) = _
  rw [zeroWindingPMF_preimage_eq_ofReal, measureReal_positiveAndNegativeEastAndNorth]

/-- The conditioning event has the positive mass required by (330). -/
lemma zeroWindingPMF_statePositiveOr_pos :
    0 < (zeroWindingPMF 2 1 le_rfl).toOuterMeasure statePositiveOr := by
  rw [outer_statePositiveOr]
  norm_num

/-- Both decreasing events meet the conditioning event positively. -/
lemma zeroWindingPMF_statePositiveAndNegativeNorth_pos :
    0 < (zeroWindingPMF 2 1 le_rfl).toOuterMeasure
      (statePositiveOr ∩ stateNegativeNorth) := by
  rw [outer_statePositiveAndNegativeNorth]
  norm_num

/-- The east decreasing event also meets it positively. -/
lemma zeroWindingPMF_statePositiveAndNegativeEast_pos :
    0 < (zeroWindingPMF 2 1 le_rfl).toOuterMeasure
      (statePositiveOr ∩ stateNegativeEast) := by
  rw [outer_statePositiveAndNegativeEast]
  norm_num

end SquareIce.TorusLimit.DKKLMAuxiliary.FiniteModelObstruction
