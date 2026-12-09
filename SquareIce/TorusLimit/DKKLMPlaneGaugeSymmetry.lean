import SquareIce.TorusLimit.DKKLMPlaneExteriorClopen

set_option autoImplicit false
set_option warningAsError true

/-!
# Gauge symmetry of the E8 plane laws

The change of gauge reverses the even-spin field and preserves the original
E8 measure and its plane pushforward.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw

noncomputable section

/-- Flip the retained DKKLM gauge without changing the arrows. -/
def planeGaugeFlip : PlaneSpinState → PlaneSpinState := fun s => (s.1, !s.2)

lemma planeGaugeFlip_involutive : Function.Involutive planeGaugeFlip := by
  rintro ⟨ω, g⟩
  cases g <;> rfl

lemma continuous_planeGaugeFlip : Continuous planeGaugeFlip := by
  have hg : Continuous (fun g : Bool => !g) := continuous_of_discreteTopology
  exact continuous_fst.prodMk (hg.comp continuous_snd)

lemma evenSpin_planeGaugeFlip (s : PlaneSpinState) (z : Lattice) :
    evenSpin (planeHeight (planeGaugeFlip s)) z = -evenSpin (planeHeight s) z := by
  rcases s with ⟨ω, g⟩
  cases g <;>
    unfold planeGaugeFlip SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.planeHeight
      SquareIce.TorusLimit.twoGaugeOffset <;>
    simp [evenSpin_add_two]

lemma planeSpin_planeGaugeFlip (s : PlaneSpinState) (z : Lattice) :
    planeSpin (planeGaugeFlip s) z = !planeSpin s z := by
  have hf := evenSpin_planeGaugeFlip s z
  have h₁ := evenSpin_eq_if_planeSpin s z
  have h₂ := evenSpin_eq_if_planeSpin (planeGaugeFlip s) z
  cases hs : planeSpin s z <;> cases ht : planeSpin (planeGaugeFlip s) z <;>
    simp_all

/-- Gauge flip on the original finite E8 carrier. -/
def stateGaugeFlip {L : ℕ} : State L → State L :=
  fun a => ((a.1.1, !a.1.2), a.2)

lemma stateGaugeFlip_involutive {L : ℕ} : Function.Involutive (stateGaugeFlip (L := L)) := by
  rintro ⟨⟨ω, g⟩, B⟩
  cases g <;> rfl

/-- The same flip as an equivalence for outer-measure reindexing. -/
def stateGaugeFlipEquiv {L : ℕ} : State L ≃ State L where
  toFun := stateGaugeFlip
  invFun := stateGaugeFlip
  left_inv := stateGaugeFlip_involutive
  right_inv := stateGaugeFlip_involutive

lemma stateWeight_stateGaugeFlip {L : ℕ} [NeZero L] (c : ℝ≥0) (a : State L) :
    stateWeight c (stateGaugeFlip a) = stateWeight c a := rfl

lemma e8PMF_stateGaugeFlip {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) (a : State L) :
    e8PMF L c hc (stateGaugeFlip a) = e8PMF L c hc a := by
  rw [e8PMF_apply, e8PMF_apply, stateWeight_stateGaugeFlip]

/-- The exact original E8 measure is gauge invariant at every `c ≥ 1`. -/
theorem measurePreserving_stateGaugeFlip {L : ℕ} [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (c : ℝ≥0) (hc : 1 ≤ c) :
    MeasurePreserving stateGaugeFlip (e8PMF L c hc).toMeasure
      (e8PMF L c hc).toMeasure := by
  refine ⟨Measurable.of_discrete, ?_⟩
  ext A hA
  rw [Measure.map_apply Measurable.of_discrete hA,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
    PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  calc
    (∑' a, (stateGaugeFlip ⁻¹' A).indicator (e8PMF L c hc) a) =
        ∑' a, A.indicator (e8PMF L c hc) (stateGaugeFlip a) := by
      apply tsum_congr
      intro a
      by_cases ha : stateGaugeFlip a ∈ A <;>
        simp [Set.indicator, ha, e8PMF_stateGaugeFlip]
    _ = ∑' a, A.indicator (e8PMF L c hc) a := stateGaugeFlipEquiv.tsum_eq _

/-- Plane gauge flip commutes with the periodic representative. -/
lemma planeGaugeFlip_planeOfState {L : ℕ} [NeZero L] (a : State L) :
    planeGaugeFlip (planeOfState a) = planeOfState (stateGaugeFlip a) := rfl

/-- The pushed-forward plane E8 law retains the exact gauge symmetry. -/
theorem measurePreserving_planeGaugeFlip_e8Plane {L : ℕ} [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (c : ℝ≥0) (hc : 1 ≤ c) :
    MeasurePreserving planeGaugeFlip (e8PlaneProbability L c hc : Measure PlaneSpinState)
      (e8PlaneProbability L c hc : Measure PlaneSpinState) := by
  refine ⟨continuous_planeGaugeFlip.measurable, ?_⟩
  change Measure.map planeGaugeFlip (e8PlanePMF L c hc).toMeasure =
    (e8PlanePMF L c hc).toMeasure
  calc
    Measure.map planeGaugeFlip (e8PlanePMF L c hc).toMeasure =
        Measure.map (planeGaugeFlip ∘ planeOfState) (e8PMF L c hc).toMeasure := by
      rw [e8PlanePMF, ← PMF.toMeasure_map planeOfState (e8PMF L c hc) Measurable.of_discrete,
        Measure.map_map continuous_planeGaugeFlip.measurable Measurable.of_discrete]
    _ = Measure.map (planeOfState ∘ stateGaugeFlip) (e8PMF L c hc).toMeasure := by
      congr 1
    _ = Measure.map planeOfState (Measure.map stateGaugeFlip (e8PMF L c hc).toMeasure) :=
      (Measure.map_map Measurable.of_discrete Measurable.of_discrete).symm
    _ = Measure.map planeOfState (e8PMF L c hc).toMeasure := by
      rw [(measurePreserving_stateGaugeFlip c hc).2]
    _ = (e8PlanePMF L c hc).toMeasure :=
      PMF.toMeasure_map planeOfState (e8PMF L c hc) Measurable.of_discrete

/-- The increasing positive-even E8 plane sequence at square ice. -/
noncomputable def e8Sequence (k : ℕ) : ProbabilityMeasure PlaneSpinState :=
  e8PlaneProbability (2 * (k + 1)) 1 le_rfl

end

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
