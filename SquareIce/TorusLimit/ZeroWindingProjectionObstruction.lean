import SquareIce.TorusLimit.WindingNonMeasurability
import SquareIce.TorusLimit.DKKLMReveal

/-!
# Statewise projection obstruction after both-zero-winding conditioning

For every allowed `c ≥ 1`, the canonical eight-torus collision has
positive mass on one state and zero mass on the other after filtering to
zero winding. Since
the two states have the same even spins and auxiliary open edges, the
normalized filtered point masses cannot be proportional to any weight
read from such a projection.

This is a statewise factorization obstruction. It does not assert that the
pushforward marginal has no factorized representation, and it is not an
FKG or association counterexample.
-/

open scoped ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.WindingNonMeasurability

open InfiniteVolume

/-- The canonical explicit positive-even-torus construction specializes to
the literal eight-torus used by the winding collision. -/
noncomputable instance zeroWindingEightNonempty : Nonempty (ZeroWindingEnvironment 8) := by
  exact zeroWindingEnvironment_nonempty 3

/-- On the actual eight-torus, for every allowed coupling `c ≥ 1`, the
normalized law obtained by filtering `e8PMF` to both zero windings has no
statewise representation proportional to a weight on any projection
respecting even spins and the auxiliary open-edge set. The scalar `k` is
unrestricted, so normalization cannot remove the obstruction. -/
theorem e8PMF_filter_zeroWindingEvent_not_proportional_to_projection
    (c : ℝ≥0) (hc : 1 ≤ c) {α : Type*} (project : State 8 → α)
    (hproject : ∀ ⦃a b : State 8⦄,
      SameEvenSpins (torusSpin a.1) (torusSpin b.1) → a.2 = b.2 →
        project a = project b) :
    ¬ ∃ (k : ℝ≥0∞) (w : α → ℝ≥0∞), ∀ s : State 8,
      ((e8PMF 8 c hc).filter (zeroWindingEvent 8)
        (zeroWindingEvent_meets_support 8 c hc)) s = k * w (project s) := by
  classical
  obtain ⟨a, b, hAB, hs, ha, hb, hwa, _⟩ :=
    exists_states_sameEvenSpins_edges_winding_collision
  have hBa : a.2 = evenAgreements a.1.1.1 := by
    by_contra hne
    have hzero := hwa
    unfold stateWeight at hzero
    rw [auxiliaryWeight_one (evenAgreements_union_oddAgreements _) a.2, if_neg hne] at hzero
    exact zero_ne_one hzero
  have hwc : stateWeight c a = 1 := by
    simp [stateWeight, auxiliaryWeight, hBa, Admissible,
      evenAgreements_union_oddAgreements]
  have ha_support : a ∈ (e8PMF 8 c hc).support := by
    rw [PMF.mem_support_iff, e8PMF_apply, hwc]
    exact ENNReal.div_ne_zero.mpr ⟨by simp, ENNReal.coe_ne_top⟩
  have hma : ((e8PMF 8 c hc).filter (zeroWindingEvent 8)
      (zeroWindingEvent_meets_support 8 c hc)) a ≠ 0 := by
    rw [PMF.filter_apply_ne_zero_iff]
    exact ⟨ha, ha_support⟩
  have hmb : ((e8PMF 8 c hc).filter (zeroWindingEvent 8)
      (zeroWindingEvent_meets_support 8 c hc)) b = 0 :=
    PMF.filter_apply_eq_zero_of_notMem _ hb
  rintro ⟨k, w, hfactor⟩
  apply hma
  calc
    ((e8PMF 8 c hc).filter (zeroWindingEvent 8)
      (zeroWindingEvent_meets_support 8 c hc)) a = k * w (project a) := hfactor a
    _ = k * w (project b) := by rw [hproject hs hAB]
    _ = ((e8PMF 8 c hc).filter (zeroWindingEvent 8)
      (zeroWindingEvent_meets_support 8 c hc)) b := (hfactor b).symm
    _ = 0 := hmb

/-- The statewise obstruction specializes to DKKLM's literal finite reveal
observation on the actual E8-to-spin projection. In particular, neither an
E8/reveal denominator nor any other global scalar makes the both-zero
condition collapse to such a reveal weight. -/
theorem e8PMF_filter_zeroWindingEvent_not_proportional_to_reveal
    (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal 8) :
    ¬ ∃ (k : ℝ≥0∞) (w : R.Coordinates → ℝ≥0∞), ∀ s : State 8,
      ((e8PMF 8 c hc).filter (zeroWindingEvent 8)
        (zeroWindingEvent_meets_support 8 c hc)) s =
          k * w (R.observation (toSpinState s)) := by
  apply e8PMF_filter_zeroWindingEvent_not_proportional_to_projection c hc
    (fun s : State 8 => R.observation (toSpinState s))
  intro a b hs hAB
  apply Prod.ext
  · funext x
    change torusSpin a.1 x.1 = torusSpin b.1 x.1
    exact hs x.1 (R.spin_even x.1 x.2)
  · funext q
    change decide (q.1 ∈ a.2) = decide (q.1 ∈ b.2)
    rw [hAB]

end SquareIce.TorusLimit.DKKLMAuxiliary.WindingNonMeasurability
