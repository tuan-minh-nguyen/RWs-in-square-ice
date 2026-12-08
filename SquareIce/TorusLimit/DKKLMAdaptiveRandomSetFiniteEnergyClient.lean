import SquareIce.TorusLimit.DKKLMAdaptiveRandomSetFiniteEnergy
import SquareIce.TorusLimit.DKKLMGeneralExteriorFiniteEnergyClient

set_option autoImplicit false
set_option warningAsError true

/-!
# A varying adaptive-set client on supported E8 states

A remote even-spin probe selects either the empty resampling region or one
unread even residue. The original period-32 square-ice state and its opposite
DKKLM gauge realize these two different branches. Thus the finite-cell argument
is exercised on an actual varying region, with the original E8 normalizer.
-/

open scoped BigOperators ENNReal NNReal Classical
open SquareIce Environment.Torus MeasureTheory Set

namespace SquareIce.TorusLimit.DKKLMAuxiliary.AdaptiveRandomSetFiniteEnergy.Client

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise
open SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior.Client
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior.General.Client
open SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre
open SquareIce.TorusLimit.DKKLMAuxiliary.AdaptiveRandomSetFiniteEnergy

noncomputable section

/-- The actual positive-spin probe in the period-32 example. -/
def probe : Vertex 32 := vertexMod 32 positiveFace

/-- A distinct even residue which may be resampled when the probe is false. -/
def target : Vertex 32 := vertexMod 32 negativeFace

theorem probe_even : EvenFace (vertexRep 32 probe) := by
  rw [show probe = vertexMod 32 positiveFace from rfl, vertexRep_positiveFace]
  exact positiveFace_even

theorem target_even : EvenFace (vertexRep 32 target) := by
  rw [show target = vertexMod 32 negativeFace from rfl, vertexRep_negativeFace]
  exact negativeFace_even

theorem probe_ne_target : probe ≠ target := by
  intro h
  have hr := congrArg (vertexRep 32) h
  change vertexRep 32 (vertexMod 32 positiveFace) =
    vertexRep 32 (vertexMod 32 negativeFace) at hr
  rw [vertexRep_positiveFace, vertexRep_negativeFace] at hr
  norm_num [positiveFace, negativeFace] at hr

/-- The adaptive region genuinely depends on a spin outside that region. -/
def testRegion (a : State 32) : Finset (Vertex 32) :=
  if (toSpinState a).1 probe = true then ∅ else {target}

theorem testRegion_of_probe_true {a : State 32}
    (ha : (toSpinState a).1 probe = true) : testRegion a = ∅ := by
  simp [testRegion, ha]

theorem testRegion_of_probe_false {a : State 32}
    (ha : (toSpinState a).1 probe = false) : testRegion a = {target} := by
  cases hs : (toSpinState a).1 probe <;> simp_all [testRegion]

/-- The stopped cell is fixed by all off-region spin and edge observations.
Only the two possible realized regions need to be distinguished. -/
theorem testRegion_cellStable : ∀ T, CellStable Set.univ testRegion T := by
  intro T a b hs _he
  by_cases hT : T = ∅
  · subst T
    have hp := hs probe probe_even (by simp)
    simp only [Set.mem_univ, true_and]
    change (testRegion a = ∅ ↔ testRegion b = ∅)
    unfold testRegion
    rw [hp]
  · by_cases hTs : T = {target}
    · subst T
      have hp := hs probe probe_even (by simp [probe_ne_target])
      simp only [Set.mem_univ, true_and]
      change (testRegion a = {target} ↔ testRegion b = {target})
      unfold testRegion
      rw [hp]
    · have hne (c : State 32) : testRegion c ≠ T := by
        unfold testRegion
        split_ifs
        · exact Ne.symm hT
        · exact Ne.symm hTs
      simp only [Set.mem_univ, true_and]
      change (testRegion a = T ↔ testRegion b = T)
      simp only [hne]

theorem testRegion_even : ∀ a ∈ Set.univ, ∀ v ∈ testRegion a,
    EvenFace (vertexRep 32 v) := by
  intro a _ha v hv
  by_cases hp : (toSpinState a).1 probe = true
  · simp [testRegion, hp] at hv
  · have hvt : v = target := by simpa [testRegion, hp] using hv
    subst v
    exact target_even

theorem testRegion_card_le_one : ∀ a ∈ Set.univ, (testRegion a).card ≤ 1 := by
  intro a _ha
  by_cases hp : (toSpinState a).1 probe = true
  · simp [testRegion, hp]
  · simp [testRegion, hp]

theorem testCondition_e8_pos : 0 < (e8PMF 32 1 le_rfl).toMeasure.real Set.univ := by
  simp

/-- The normalized ratio on the genuine varying adaptive region. -/
theorem one_div_32_le_testRegion_adaptive_ratio :
    (1 : ℝ) / 32 ≤
      (e8PMF 32 1 le_rfl).toMeasure.real
        (Set.univ ∩ adaptiveAllPlusEvent testRegion) /
      (e8PMF 32 1 le_rfl).toMeasure.real Set.univ := by
  have hmain := inv_mul_le_e8_adaptiveAllPlus_div (L := 32)
    (by decide) 1 le_rfl Set.univ testRegion testRegion_even
    testRegion_cellStable 1 testRegion_card_le_one testCondition_e8_pos
  norm_num at hmain ⊢
  exact hmain

/-- The same bound before dividing by the original E8 mass. -/
theorem inv_32_mul_le_testRegion_adaptive_mass :
    (1 : ℝ) / 32 * (e8PMF 32 1 le_rfl).toMeasure.real Set.univ ≤
      (e8PMF 32 1 le_rfl).toMeasure.real
        (Set.univ ∩ adaptiveAllPlusEvent testRegion) := by
  have hmain := inv_mul_mul_le_e8_adaptiveAllPlus (L := 32)
    (by decide) 1 le_rfl Set.univ testRegion testRegion_even
    testRegion_cellStable 1 testRegion_card_le_one
  norm_num at hmain ⊢
  exact hmain

/-- The original supported E8 state chooses the empty branch. -/
theorem original_state_testRegion :
    testRegion (includeZeroWinding finiteState) = ∅ := by
  apply testRegion_of_probe_true
  change torusSpin (includeZeroWinding finiteState).1
    (vertexMod 32 positiveFace) = true
  rw [torusSpin_finiteState_vertexMod positiveFace_even,
    finiteSpin_of_mem_outer positiveFace (by simp [positiveFace, outerCircuit])]

/-- The opposite supported DKKLM gauge chooses the singleton branch. -/
theorem opposite_state_testRegion : testRegion oppositeState = {target} := by
  apply testRegion_of_probe_false
  change torusSpin oppositeState.1 (vertexMod 32 positiveFace) = false
  exact oppositeState_positiveFace_spin

theorem target_mem_opposite_region : target ∈ testRegion oppositeState := by
  rw [opposite_state_testRegion]
  exact Finset.mem_singleton_self _

theorem original_ne_opposite_testRegion :
    testRegion (includeZeroWinding finiteState) ≠ testRegion oppositeState := by
  rw [original_state_testRegion, opposite_state_testRegion]
  exact (Finset.singleton_ne_empty target).symm

end

end SquareIce.TorusLimit.DKKLMAuxiliary.AdaptiveRandomSetFiniteEnergy.Client
