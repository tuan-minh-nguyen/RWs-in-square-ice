import SquareIce.RaySpinka.Coupling.TerminalCommonInterior
import SquareIce.RaySpinka.Coupling.UnpadMarginal
import SquareIce.RaySpinka.Exploration.FirstSearchProtection

set_option warningAsError true

/-!
# The ordered search for a zero boundary

We couple the heights on nested domains by the ordered absolute-value
exploration of Ray–Spinka, §4.2, Steps 2 and 3. Here we search for a
boundary at height zero. We sample the common interior before averaging
over the terminal observations.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.OrderedInteriorCoupling

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight EvenDomainPadding ExactAbsoluteObservation ActualOrderedInitialState
open CommonDomainObservation OrderedMaximalSearch AdaptiveTerminalClient FirstSearchProtection
open MaximalDomainSelectionFibre UnpadMarginal
open SquareIce.RaySpinkaPlanarFKG

variable {D E : Finset Lattice} {M : ℕ}
variable [Fintype (Height01 D)] [Nonempty (Height01 D)]

omit [Fintype (Height01 D)] in
private theorem recover_height (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    {p q : PMF (Height01 D)} (heq : p.map (toAmbient hM) = q.map (toAmbient hM)) : p = q := by
  have hi : Function.Injective (toAmbient hM) := by
    intro f g h
    exact Subtype.ext (congrArg (fun z => z.1.1) h)
  have h := congrArg (PMF.map (Function.invFun (toAmbient hM))) heq
  simpa only [PMF.map_comp, (Function.leftInverse_invFun hi).comp_eq_id, PMF.map_id] using h

private theorem padded_coupling (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]
    [Fintype (PaddedHeight D E)] [Nonempty (PaddedHeight D E)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (k : Height01 E) (hF : FiniteSimplyConnected E) (a root : Lattice) (ha : a ∉ E) :
    ∃ q : PMF (Height01 D × Height01 D),
      q.map Prod.fst = (PMF.uniformOfFintype (PaddedHeight D E)).map Subtype.val ∧
      q.map Prod.snd = PMF.uniformOfFintype (Height01 D) ∧
      ∀ z ∈ q.support, ∀ H, MaximalEvenDomain.Admissible E root
        (fun v => True ∧ heightGood (fun r => r = 0) z.2 v) H →
        ∀ v : D, v.1 ∈ H → (z.1.1 v : ZMod 3) = (z.2.1 v : ZMod 3) := by
  classical
  let P : Lattice → Prop := fun _ => True
  let p : ℤ → Prop := fun r => r = 0
  let μ := firstSearch hM hED hD hE k E hED hF a root ha P p
  let sel := possible (D := (D : Set Lattice)) (M := M) E hF a root ha P p
  have terminal (s : OrderedObservationState (D : Set Lattice) M) :
      ∃ q : PMF (Height01 D × Height01 D), s ∈ μ.support →
        q.map (fun z => toAmbient hM z.1) = s.lowLaw ∧
        q.map (fun z => toAmbient hM z.2) = s.highLaw ∧
        ∀ G, sel s = some G → ∀ z ∈ q.support, ∀ v : D, v.1 ∈ G →
          (z.1.1 v : ZMod 3) = (z.2.1 v : ZMod 3) := by
    by_cases hs : s ∈ μ.support
    · have hb := firstSearch_outer_boundary hM hED hD hE k E hED hF a root ha P hs
      have hg : ∀ G, sel s = some G → TerminalCommonInterior.Good s G := by
        intro G hG
        obtain ⟨hGE, he, hr⟩ := firstSearch_protection hM hED hD hE k E hED hF a root ha
          P (Finset.Subset.refl E) hs hG
        refine ⟨hGE.trans hED, he, hr, ?_⟩
        intro x hx y hy
        exact firstSearch_common_zero_boundary hM hED hD hE k E hED hF a root ha P hs hG hx hy
      obtain ⟨q, hq⟩ := TerminalCommonInterior.exists_law hM hD s hb (sel s) hg
      exact ⟨q, fun _ => hq⟩
    · exact ⟨PMF.pure (Classical.arbitrary _), fun h => (hs h).elim⟩
  choose q hq using terminal
  have hm := firstSearch_marginals hM hED hD hE k E hED hF a root ha P p
  refine ⟨μ.bind q, recover_height hM ?_, recover_height hM ?_, ?_⟩
  · erw [PMF.map_comp, PMF.map_bind, PMF.map_comp]
    exact (bind_congr_support μ _ _ (fun s hs => (hq s hs).1)).trans hm.1
  · rw [PMF.map_comp, PMF.map_bind]
    exact (bind_congr_support μ _ _ (fun s hs => (hq s hs).2.1)).trans hm.2
  · intro z hz H hH v hv
    obtain ⟨s, hs, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    have hy : toAmbient hM z.2 ∈ s.highLaw.support := by
      rw [← (hq s hs).2.1]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩
    have stop := firstSearch_stopped hM hED hD hE k E hED hF a root ha P p hs
    have correct := terminal_correct (fun _ hv => hED hv) hF a root ha P p s
      (completionGood p (toAmbient hM z.2)) stop (highGood_of_completion p s hy)
    have hgood : completionGood p (toAmbient hM z.2) = heightGood p z.2 := by
      funext u
      by_cases hu : u ∈ D
      · rw [completionGood, dif_pos (show u ∈ (D : Set Lattice) from hu),
          heightGood, dif_pos hu]
        rfl
      · rw [completionGood, dif_neg (show u ∉ (D : Set Lattice) from hu),
          heightGood, dif_neg hu]
    rw [hgood] at correct
    cases he : possible E hF a root ha P p s with
    | none =>
      rw [he] at correct
      exact (correct ⟨H, hH⟩).elim
    | some G =>
      rw [he] at correct
      exact (hq s hs).2.2 G he z hz v (correct.2.2 H hH hv)

/-- We remove the auxiliary height bound and the exterior signs. On every
zero-boundary domain of the larger height inside the smaller domain and
containing the root, the two colourings agree. -/
theorem exists_coupling [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteSimplyConnected E) (a root : Lattice) (ha : a ∉ E) :
    ∃ q : PMF (Height01 E × Height01 D),
      q.map Prod.fst = PMF.uniformOfFintype (Height01 E) ∧
      q.map Prod.snd = PMF.uniformOfFintype (Height01 D) ∧
      ∀ z ∈ q.support, ∀ H, MaximalEvenDomain.Admissible E root
        (fun v => True ∧ heightGood (fun r => r = 0) z.2 v) H →
        ∀ v : E, v.1 ∈ H → (z.1.1 v : ZMod 3) = (z.2.1 ⟨v.1, hED v.2⟩ : ZMod 3) := by
  classical
  obtain ⟨M, hM⟩ := exists_height_bound (D := D)
  let h : Height01 D := Classical.arbitrary _
  let := boundedSigned_admissible M (planarOfHeight01 h) (fun v => hM h ⟨v.1,v.2⟩)
  let := Fintype.ofEquiv _ (paddingEquiv hED hD hE)
  let k : Height01 E := Classical.arbitrary _
  let : Nonempty (PaddedHeight D E) := ⟨pad hED hD hE k (fun _ => false)⟩
  obtain ⟨q, hl, hr, hagree⟩ := padded_coupling hM hED hD hE k hF a root ha
  refine ⟨q.map (fun z => (project hED hE z.1, z.2)), ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    change q.map (project hED hE ∘ Prod.fst) = _
    rw [← PMF.map_comp, hl]
    exact project_uniform hED hD hE
  · rw [PMF.map_comp]
    exact hr
  · intro z hz H hH v hv
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have hu : w.1 ∈ (q.map Prod.fst).support := (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
    rw [hl] at hu
    change ((project hED hE w.1).1 v : ZMod 3) = _
    rw [project_apply hED hE hu v]
    exact hagree w hw H hH ⟨v.1, hED v.2⟩ hv

end SquareIce.RaySpinka.OrderedInteriorCoupling
