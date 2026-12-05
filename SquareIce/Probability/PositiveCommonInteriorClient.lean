import SquareIce.Probability.PositiveMaximalHistory
import SquareIce.Probability.RaySpinkaMaximalDomainCommonInteriorClient

set_option warningAsError true

open scoped BigOperators ENNReal
open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.PositiveMaximalHistory
open SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.CommonDomainObservation
open SquareIce.RaySpinka.OrderedMaximalSearch
open SquareIce.RaySpinka.ActualOrderedInitialState
open SquareIce.RaySpinka.SearchExteriorPosterior
open SquareIce.RaySpinka.SignedExteriorSplice
open SquareIce.RaySpinka.MaximalDomainSelectionFibre
open SquareIce.RaySpinka.MaximalDomainCommonInteriorClient
open SquareIce.RaySpinka.ExactAbsoluteObservation

noncomputable section
local instance positiveCommonInteriorClientPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

private def alternatingHeight (D : Finset Lattice) : Height01 D where
  val := fun v => FiniteHeight.height01 v.1
  property := by
    constructor
    · intro v w hvw
      exact (isHeight_iff_adjacent FiniteHeight.height01).mp
        FiniteHeight.height01_isHeight v.1 w.1 hvw
    · intro v hv
      rfl

private lemma alternatingHeight_eq_zero {D : Finset Lattice} {v : Lattice}
    (hv : v ∈ D) (he : EvenVertex v) :
    (alternatingHeight D).1 ⟨v, hv⟩ = 0 := by
  simp [alternatingHeight, FiniteHeight.height01, he]

private def highObservation {D E : Finset Lattice} (_hED : E ⊆ D) :
    ObservedHeight (retainedSet D E) (highRecord E (alternatingHeight D)) :=
  ⟨alternatingHeight D, fun _ hv => (highRecord_observed (alternatingHeight D) hv).symm⟩

private def lowObservation {D E : Finset Lattice} (hED : E ⊆ D)
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E) :
    ObservedHeight (retainedSet D E) (fun v => FiniteHeight.height01 v.1) :=
  ⟨(pad hED hD hE k (fun _ => false)).1, (pad hED hD hE k (fun _ => false)).2⟩

private lemma highObservation_level {D E : Finset Lattice} (hED : E ⊆ D)
    (hE : EvenBoundary E) : LevelOnBoundary hED (highObservation hED).1 0 := by
  intro v hv
  exact alternatingHeight_eq_zero (hED v.2) (hE v hv)

private lemma lowObservation_level {D E : Finset Lattice} (hED : E ⊆ D)
    (hD : EvenBoundary D) (hE : EvenBoundary E) (k : Height01 E) :
    LevelOnBoundary hED (lowObservation hED hD hE k).1 0 := by
  intro v hv
  have hret : (⟨v.1, hED v.2⟩ : D) ∈ retainedSet D E := Or.inr ⟨v.2, hv⟩
  have ha := (lowObservation hED hD hE k).2 ⟨v.1, hED v.2⟩ hret
  exact abs_eq_zero.mp (by simpa [FiniteHeight.height01, hE v hv] using ha)

private lemma possible_eq_cap_local {E : Finset Lattice} {root a : Lattice}
    (hF : FiniteAlternating.FiniteSimplyConnected E) (ha : a ∉ E)
    (P good : Lattice → Prop) (S : Finset Lattice)
    (hE : Admissible E root (fun v => P v ∧ good v) E) :
    largestPossible hF ha root P good S = some E := by
  cases hs : largestPossible hF ha root P good S with
  | none =>
      exact ((largestPossible_none_iff hF ha root P good S).mp hs
        ⟨E, actual_compatible S hE⟩).elim
  | some G =>
      have hG := largestPossible_some hF ha hs
      have hEG : E ⊆ G := hG.2 E (actual_compatible S hE)
      have hGE : G ⊆ E := hG.1.1
      have heq : G = E := Finset.Subset.antisymm hGE hEG
      exact congrArg some heq

private lemma highObservation_largest {D E : Finset Lattice} (hED : E ⊆ D)
    (hE : EvenBoundary E) (hF : FiniteAlternating.FiniteSimplyConnected E)
    {a root : Lattice} (ha : a ∉ E) (hroot : root ∈ E) :
    largestActual hF ha root (fun _ => True)
      (heightGood (fun z => z = 0) (highObservation hED).1) = some E := by
  apply possible_eq_cap_local hF ha (fun _ => True)
    (heightGood (fun z => z = 0) (highObservation hED).1) E
  refine ⟨Finset.Subset.rfl, hroot, hF, ?_⟩
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  have he : EvenVertex u.1 := hE u hu
  refine ⟨he, trivial, ?_⟩
  simp only [heightGood, dif_pos (hED u.2)]
  change |(alternatingHeight D).1 ⟨u.1, hED u.2⟩| = 0
  rw [alternatingHeight_eq_zero (hED u.2) he, abs_zero]

private lemma lowObservation_largest {D E : Finset Lattice} (hED : E ⊆ D)
    (hD : EvenBoundary D) (hE : EvenBoundary E)
    (hF : FiniteAlternating.FiniteSimplyConnected E) (k : Height01 E)
    {a root : Lattice} (ha : a ∉ E) (hroot : root ∈ E) :
    largestActual hF ha root (fun _ => True)
      (heightGood (fun z => z = 0) (lowObservation hED hD hE k).1) = some E := by
  apply possible_eq_cap_local hF ha (fun _ => True)
    (heightGood (fun z => z = 0) (lowObservation hED hD hE k).1) E
  refine ⟨Finset.Subset.rfl, hroot, hF, ?_⟩
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  have he : EvenVertex u.1 := hE u hu
  refine ⟨he, trivial, ?_⟩
  simp only [heightGood, dif_pos (hED u.2)]
  have hret : (⟨u.1, hED u.2⟩ : D) ∈ retainedSet D E := Or.inr ⟨u.2, hu⟩
  have ha := (lowObservation hED hD hE k).2 ⟨u.1, hED u.2⟩ hret
  simpa [FiniteHeight.height01, he] using ha

private def branchCommonInterior {D E : Finset Lattice} (hED : E ⊆ D)
    (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 E)] [Nonempty (Height01 E)] (k : Height01 E) :
    PMF (Height01 D × Height01 D) :=
  commonInteriorSplice hED hED hE (highObservation hED).1
    (lowObservation hED hD hE k).1 0 0
    (highObservation_level hED hE) (lowObservation_level hED hD hE k)

/-- The alternating source exterior has positive mass, and its shared common
normalized interior has precisely the two actual selection-posterior
marginals.  The last two clauses are the literal normalized-height and colour
agreement on the same selected cap. -/
theorem alternatingFiber_commonInteriorSplice_sourceMarginals
    {D E : Finset Lattice} (hED : E ⊆ D) (hD : EvenBoundary D)
    (hE : EvenBoundary E) [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (hF : FiniteAlternating.FiniteSimplyConnected E) (k : Height01 E)
    (a root : Lattice) (ha : a ∉ E) (hroot : root ∈ E) :
    letI : Nonempty
      (ObservedHeight (retainedSet D E) (highRecord E (alternatingHeight D))) :=
      ⟨highObservation hED⟩
    letI : Nonempty
      (ObservedHeight (retainedSet D E) (fun v => FiniteHeight.height01 v.1)) :=
      ⟨lowObservation hED hD hE k⟩
    ((PMF.uniformOfFintype (Height01 D)).map (ActualOrderedInitialState.reveal E)
      (ActualOrderedInitialState.reveal E (alternatingHeight D))) ≠ 0 ∧
    (branchCommonInterior hED hD hE k).map Prod.fst =
      (uniformPosterior
        (MaximalDomainSelectionFibre.reveal hF ha root (fun _ => True)
          (fun z => z = 0) (retainedSet D E) (highRecord E (alternatingHeight D)))
        (MaximalDomainSelectionFibre.reveal hF ha root (fun _ => True)
          (fun z => z = 0) (retainedSet D E) (highRecord E (alternatingHeight D))
          (highObservation hED))).map Subtype.val ∧
    (branchCommonInterior hED hD hE k).map Prod.snd =
      (uniformPosterior
        (MaximalDomainSelectionFibre.reveal hF ha root (fun _ => True)
          (fun z => z = 0) (retainedSet D E) (fun v => FiniteHeight.height01 v.1))
        (MaximalDomainSelectionFibre.reveal hF ha root (fun _ => True)
          (fun z => z = 0) (retainedSet D E) (fun v => FiniteHeight.height01 v.1)
          (lowObservation hED hD hE k))).map Subtype.val ∧
    ∀ q ∈ (branchCommonInterior hED hD hE k).support,
      (∀ v : E, q.1.1 ⟨v.1, hED v.2⟩ - 6 * 0 = q.2.1 ⟨v.1, hED v.2⟩ - 6 * 0) ∧
      (∀ v : E, (q.1.1 ⟨v.1, hED v.2⟩ : ZMod 3) =
        (q.2.1 ⟨v.1, hED v.2⟩ : ZMod 3)) ∧
      (∀ v : D, Retained (E := E) v →
        q.1.1 v = (highObservation hED).1.1 v) ∧
      (∀ v : D, Retained (E := E) v →
        q.2.1 v = (lowObservation hED hD hE k).1.1 v) := by
  let _ : Nonempty
      (ObservedHeight (retainedSet D E) (highRecord E (alternatingHeight D))) :=
    ⟨highObservation hED⟩
  let _ : Nonempty
      (ObservedHeight (retainedSet D E) (fun v => FiniteHeight.height01 v.1)) :=
    ⟨lowObservation hED hD hE k⟩
  have hS : ∀ v ∈ retainedSet D E, Retained (E := E) v := fun _ hv => hv
  have hhl := highObservation_level hED hE
  have hll := lowObservation_level hED hD hE k
  have hhs := highObservation_largest hED hE hF ha hroot
  have hls := lowObservation_largest hED hD hE hF k ha hroot
  have hm : ((PMF.uniformOfFintype (Height01 D)).map (ActualOrderedInitialState.reveal E)
      (ActualOrderedInitialState.reveal E (alternatingHeight D))) ≠ 0 := by
    apply (((PMF.uniformOfFintype (Height01 D)).map (ActualOrderedInitialState.reveal E)).mem_support_iff _).1
    apply (PMF.mem_support_map_iff _ _ _).2
    exact ⟨alternatingHeight D, PMF.mem_support_uniformOfFintype _, rfl⟩
  have hfst : (branchCommonInterior hED hD hE k).map Prod.fst =
      (uniformPosterior
        (MaximalDomainSelectionFibre.reveal hF ha root (fun _ => True)
          (fun z => z = 0) (retainedSet D E) (highRecord E (alternatingHeight D)))
        (MaximalDomainSelectionFibre.reveal hF ha root (fun _ => True)
          (fun z => z = 0) (retainedSet D E) (highRecord E (alternatingHeight D))
          (highObservation hED))).map Subtype.val := by
    exact commonInteriorSplice_selection_fst hF ha (fun _ => True) (fun z => z = 0)
      (retainedSet D E) (highRecord E (alternatingHeight D)) (highObservation hED)
      hED hED hE 0 0 hhl hhs hS (lowObservation hED hD hE k).1 hll
  have hsnd : (branchCommonInterior hED hD hE k).map Prod.snd =
      (uniformPosterior
        (MaximalDomainSelectionFibre.reveal hF ha root (fun _ => True)
          (fun z => z = 0) (retainedSet D E) (fun v => FiniteHeight.height01 v.1))
        (MaximalDomainSelectionFibre.reveal hF ha root (fun _ => True)
          (fun z => z = 0) (retainedSet D E) (fun v => FiniteHeight.height01 v.1)
          (lowObservation hED hD hE k))).map Subtype.val := by
    exact commonInteriorSplice_selection_snd hF ha (fun _ => True) (fun z => z = 0)
      (retainedSet D E) (fun v => FiniteHeight.height01 v.1)
      (lowObservation hED hD hE k) hED hED hE 0 0 hll hls hS
      (highObservation hED).1 hhl
  refine ⟨hm, hfst, hsnd, ?_⟩
  intro q hq
  refine ⟨commonInteriorSplice_normalized hED hED hE (highObservation hED).1
      (lowObservation hED hD hE k).1 0 0 hhl hll hq,
    commonInteriorSplice_colors hED hED hE (highObservation hED).1
      (lowObservation hED hD hE k).1 0 0 hhl hll hq, ?_, ?_⟩
  · exact commonInteriorSplice_retained_fst hED hED hE (highObservation hED).1
      (lowObservation hED hD hE k).1 0 0 hhl hll hq
  · exact commonInteriorSplice_retained_snd hED hED hE (highObservation hED).1
      (lowObservation hED hD hE k).1 0 0 hhl hll hq

end
end SquareIce.RaySpinka.PositiveMaximalHistory
