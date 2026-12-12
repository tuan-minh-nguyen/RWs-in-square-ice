import SquareIce.RaySpinka.Coupling.IteratedExterior
import SquareIce.RaySpinka.Exploration.NestedHistory

set_option warningAsError true

/-!
# Success on the first pair of searches

We follow the zero-boundary case of Ray–Spinka, §4.2, Step 3. The first
domain and the second height are independent. Thus we can bound the
probability of success from below using just the first domain and a
uniform height independent of it.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.IteratedCoupling
open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight NestedSearch NestedHistory MaximalDomainSelectionFibre
open MaximalEvenDomain Coupling TwoSearchCoupling

variable {D E F G : Finset Lattice} {a root : Lattice}

/-- If the selected boundary is at height zero for the higher absolute
height, the next search in the lower height selects the whole domain. -/
theorem same_domain_of_zero {hF : FiniteSimplyConnected F} {haF : a ∉ F}
    {u : Height01 F} {y : Height01 E} (r : Run root a hF haF u y)
    (hy : search root hF haF y = some G) (hz : ∀ v ∈ bd G, extendHeight E y v = 0)
    (hG : FiniteSimplyConnected G) (haG : a ∉ G) :
    search root hG haG u = some G := by
  have ord : Ordered G u y := by
    cases r with
    | noOuter he => rw [he] at hy; contradiction
    | noInner he ho _ | common he ho _ _ _ _ | restart he ho _ _ _ _ _ =>
      cases Option.some.inj (he.symm.trans hy)
      exact ho
  have hg := (largestActual_some hF haF hy).1
  let p := fun t => (6 : ℤ) ∣ t
  have ok : Admissible G root (fun v => True ∧ heightGood p u v) G := by
    refine ⟨Finset.Subset.refl G, hg.2.1, hG, fun v hv => ⟨(hg.2.2.2 v hv).1, trivial, ?_⟩⟩
    have hvF := hg.1 (bd_subset G hv)
    have le := ord v hv
    rw [hz v hv, abs_zero, extendHeight, dif_pos hvF] at le
    rw [heightGood, dif_pos hvF, le_antisymm le (abs_nonneg _)]
    exact dvd_zero _
  cases h : search root hG haG u with
  | none =>
    exact ((largestPossible_none_iff hG haG root (fun _ => True) (heightGood p u) G).mp
      h ⟨G, actual_compatible G ok⟩).elim
  | some H =>
    obtain ⟨hH, hmax⟩ := largestActual_some hG haG h
    exact congrArg some (Finset.Subset.antisymm hH.1 (hmax G ok))

/-- We require the outermost selected boundary of the second height to
be at height zero. An arbitrary zero boundary need not be the first one. -/
def firstZero (root a : Lattice) (w : Option (Finset Lattice) × Height01 E) : Prop :=
  ∃ F, w.1 = some F ∧ ∃ (hF : FiniteSimplyConnected F) (haF : a ∉ F) (G : Finset Lattice),
    search root hF haF w.2 = some G ∧ ∀ v ∈ bd G, extendHeight E w.2 v = 0

variable [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    {hE : FiniteSimplyConnected E} {ha : a ∉ E}

theorem RepeatedLaw.success_of_firstZero (q : RepeatedLaw D E hE ha root) (hED : E ⊆ D)
    {z : Height01 D × Height01 E} (hz : z ∈ q.law.support)
    (h : firstZero root a (firstDomain hE ha root z.1, z.2)) :
    success root hE ha z.1 z.2 2 := by
  obtain ⟨F, hx, hF, haF, G, hy, hzero⟩ := h
  obtain ⟨u, hu, r⟩ := q.run z hz F hx
  have hGF := (largestActual_some hF haF hy).1
  have hG := hGF.2.2.1
  have haG : a ∉ G := fun hv => haF (hGF.1 hv)
  have hGD := hGF.1.trans ((largestActual_some hE ha hx).1.1.trans hED)
  have hsel := (hu.search_eq hGD hGF.1 root hG haG).symm.trans
    (same_domain_of_zero (r hF haF) hy hzero hG haG)
  by_cases hs : success root hE ha z.1 z.2 1
  · exact (stopped root hE ha z.1 z.2 1 hs).1
  · have hfirst := (first root hE ha z.1 z.2).trans hx
    exact (pair_of_searches root hE ha z.1 z.2 0 hfirst hs hy hsel).2.mpr rfl

/-- We compare the probability of success by time two with an event
for two independent uniform heights. -/
theorem RepeatedLaw.success_lower (q : RepeatedLaw D E hE ha root) (hED : E ⊆ D) :
    probability (independent D E) {z | firstZero root a (firstDomain hE ha root z.1, z.2)} ≤
      probability q.law {z | success root hE ha z.1 z.2 2} := by
  let f := fun z : Height01 D × Height01 E => (firstDomain hE ha root z.1, z.2)
  let A := {w : Option (Finset Lattice) × Height01 E | firstZero root a w}
  have heq : probability (independent D E) (f ⁻¹' A) = probability q.law (f ⁻¹' A) := by
    rw [probability_eq_toOuterMeasure_toReal, probability_eq_toOuterMeasure_toReal,
      ← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply, ← q.domain_independence]
  refine le_trans heq.le ?_
  unfold probability
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : z ∈ q.law.support
  · by_cases h : z ∈ f ⁻¹' A
    · have hs := q.success_of_firstZero hED hz h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem (show z ∈ {w | success root hE ha w.1 w.2 2}
        from hs)]
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _
  · have hzero := (q.law.apply_eq_zero_iff z).mpr hz
    simp [Set.indicator, hzero]

end SquareIce.RaySpinka.IteratedCoupling
