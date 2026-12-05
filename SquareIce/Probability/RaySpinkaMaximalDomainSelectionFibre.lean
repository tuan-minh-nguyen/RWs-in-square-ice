import SquareIce.Probability.RaySpinkaMaximalDomainSearch
import SquareIce.Probability.RaySpinkaSearchExteriorPosterior

set_option warningAsError true
set_option maxHeartbeats 1600000

/-! The selected maximal domain is stable under changes of its own strict
interior. Hence the domain and the signed exterior together have exactly the
same fibre as the signed exterior at that domain. This is the one-sided
fallback selection, and also applies to the initial independent exploration. -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka.MaximalDomainSelectionFibre
open SquareIce SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.SignedExteriorSplice
open SquareIce.RaySpinka.SearchExteriorPosterior
open SquareIce.RaySpinka.ExactAbsoluteObservation
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {F : Finset V} {root a : V}

/-- The maximum actual admissible domain, using the full field only to
specify the admissibility of its boundary. -/
def largestActual (hF : FiniteAlternating.FiniteSimplyConnected F) (ha : a ∉ F)
    (root : V) (P good : V → Prop) : Option (Finset V) :=
  largestPossible hF ha root P good F

lemma largestActual_some (hF : FiniteAlternating.FiniteSimplyConnected F) (ha : a ∉ F)
    {P good : V → Prop} {E : Finset V}
    (hE : largestActual hF ha root P good = some E) :
    Admissible F root (fun v => P v ∧ good v) E ∧
      ∀ G, Admissible F root (fun v => P v ∧ good v) G → G ⊆ E := by
  have h := (largestPossible_some hF ha hE).1
  exact largestPossible_correct hF ha hE ((bd_subset E).trans h.1)

/-- The largest domain cannot change when only its strict interior changes.
Indeed the new largest domain contains the old one, and its boundary is
therefore disjoint from the old strict interior. -/
theorem largestActual_stable (hF : FiniteAlternating.FiniteSimplyConnected F) (ha : a ∉ F)
    {P good good' : V → Prop} {E : Finset V}
    (hE : largestActual hF ha root P good = some E)
    (h : ∀ v, v ∉ E ∨ v ∈ bd E → (good v ↔ good' v)) :
    largestActual hF ha root P good' = some E := by
  obtain ⟨he,hm⟩ := largestActual_some hF ha hE
  have he' : Admissible F root (fun v => P v ∧ good' v) E := by
    refine ⟨he.1,he.2.1,he.2.2.1,?_⟩
    intro v hv
    have hg := he.2.2.2 v hv
    exact ⟨hg.1,hg.2.1,(h v (Or.inr hv)).mp hg.2.2⟩
  cases hs : largestActual hF ha root P good' with
  | none =>
    exact ((largestPossible_none_iff hF ha root P good' F).mp hs
      ⟨E,actual_compatible F he'⟩).elim
  | some G =>
    obtain ⟨hg,hmax⟩ := largestActual_some hF ha hs
    have hEG := hmax E he'
    have hg' : Admissible F root (fun v => P v ∧ good v) G := by
      refine ⟨hg.1,hg.2.1,hg.2.2.1,?_⟩
      intro v hv
      have hb := hg.2.2.2 v hv
      exact ⟨hb.1,hb.2.1,(h v (query_preserves_interior hEG hv)).mpr hb.2.2⟩
    rw [Finset.Subset.antisymm (hm G hg') hEG]

variable {D E : Finset V}

/-- Actual absolute-height predicate on the cap. -/
def heightGood (p : ℤ → Prop) (h : Height01 D) (v : V) : Prop :=
  if hv : v ∈ D then p (|h.1 ⟨v,hv⟩|) else False

lemma retained_of_not_strictInterior {v : D}
    (hv : v.1 ∉ E ∨ v.1 ∈ bd E) : Retained (E := E) v := by
  rcases hv with hv | hv
  · exact Or.inl hv
  · obtain ⟨he,w,hw,hadj⟩ := mem_bd_iff.mp hv
    exact Or.inr ⟨he,FiniteHeight.boundary_of_adjacent_outside he hw hadj⟩

/-- The literal record of a one-sided selection. On failure we retain the
whole configuration; on success we retain only the signed exterior. -/
def selectionRecord (hF : FiniteAlternating.FiniteSimplyConnected F) (ha : a ∉ F)
    (root : V) (P : V → Prop) (p : ℤ → Prop) (h : Height01 D) :
    Option (Finset V) × (D → ℤ) :=
  match largestActual hF ha root P (heightGood p h) with
  | none => (none,h.1)
  | some G => (some G,fun v => if Retained (E := G) v then h.1 v else 0)

/-- The complete selection record has exactly the ordinary signed exterior
fibre at every charged successful outcome. -/
theorem selectionRecord_eq_iff (hF : FiniteAlternating.FiniteSimplyConnected F) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop) {h g : Height01 D}
    (hE : largestActual hF ha root P (heightGood p h) = some E) :
    selectionRecord hF ha root P p g = selectionRecord hF ha root P p h ↔
      ∀ v : D, Retained (E := E) v → g.1 v = h.1 v := by
  constructor
  · intro heq
    have hfst := congrArg Prod.fst heq
    unfold selectionRecord at hfst
    rw [hE] at hfst
    cases hg : largestActual hF ha root P (heightGood p g) with
    | none => simp [hg] at hfst
    | some G =>
      have hGE : G = E := by simpa [hg] using hfst
      subst G
      unfold selectionRecord at heq
      rw [hg,hE] at heq
      intro v hv
      have hv' := congrFun (congrArg Prod.snd heq) v
      simpa [hv] using hv'
  · intro h
    have hg := largestActual_stable hF ha hE (good' := heightGood p g) (by
      intro v hv
      by_cases hd : v ∈ D
      · have hr := retained_of_not_strictInterior (v := (⟨v,hd⟩ : D)) hv
        simp only [heightGood,dif_pos hd,h _ hr]
      · simp [heightGood,hd])
    unfold selectionRecord
    rw [hg,hE]
    apply Prod.ext
    · rfl
    · funext v
      by_cases hv : Retained (E := E) v <;> simp [hv,h]

/-- The actual finite observation space for the domain and signed exterior. -/
def records (hF : FiniteAlternating.FiniteSimplyConnected F) (ha : a ∉ F)
    (root : V) (P : V → Prop) (p : ℤ → Prop) (S : Set D) (b : D → ℤ)
    [Fintype (ObservedHeight S b)] : Finset (Option (Finset V) × (D → ℤ)) :=
  Finset.univ.image (fun h : ObservedHeight S b => selectionRecord hF ha root P p h.1)

def reveal (hF : FiniteAlternating.FiniteSimplyConnected F) (ha : a ∉ F)
    (root : V) (P : V → Prop) (p : ℤ → Prop) (S : Set D) (b : D → ℤ)
    [Fintype (ObservedHeight S b)] (h : ObservedHeight S b) : records hF ha root P p S b :=
  ⟨selectionRecord hF ha root P p h.1,Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩⟩

/-- For the successful selected domain, the conditioning on its selection
adds no restriction to the ordinary signed exterior fibre. -/
def selectionFibreEquiv (hF : FiniteAlternating.FiniteSimplyConnected F) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop) (S : Set D) (b : D → ℤ)
    [Fintype (ObservedHeight S b)] (h : ObservedHeight S b)
    (hE : largestActual hF ha root P (heightGood p h.1) = some E)
    (hS : ∀ v ∈ S, Retained (E := E) v) :
    {g : ObservedHeight S b // reveal hF ha root P p S b g = reveal hF ha root P p S b h} ≃
      ExteriorFibre (E := E) h.1 where
  toFun g := ⟨g.1.1,(selectionRecord_eq_iff hF ha P p hE).mp (congrArg Subtype.val g.2)⟩
  invFun g := ⟨⟨g.1,by
    intro v hv
    rw [g.2 v (hS v hv)]
    exact h.2 v hv⟩,by
      apply Subtype.ext
      exact (selectionRecord_eq_iff hF ha P p hE).mpr g.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- On a charged successful selection, the exact signed posterior of the
original conditioned law is the normalized uniform interior transported by
splicing back the retained exterior. -/
theorem selectionPosterior_eq_splice (hF : FiniteAlternating.FiniteSimplyConnected F) (ha : a ∉ F)
    (P : V → Prop) (p : ℤ → Prop) (S : Set D) (b : D → ℤ)
    [Fintype (ObservedHeight S b)] [Nonempty (ObservedHeight S b)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)] (h : ObservedHeight S b)
    (hED : E ⊆ D) (he : EvenBoundary E) (H : ℤ) (hH : LevelOnBoundary hED h.1 H)
    (hE : largestActual hF ha root P (heightGood p h.1) = some E)
    (hS : ∀ v ∈ S, Retained (E := E) v) :
    (uniformPosterior (reveal hF ha root P p S b) (reveal hF ha root P p S b h)).map Subtype.val =
      (PMF.uniformOfFintype (Height01 E)).map (fun k => (splice hED he h.1 H hH k).1) := by
  let _ : Fintype {g : ObservedHeight S b //
      reveal hF ha root P p S b g = reveal hF ha root P p S b h} := inferInstance
  let _ : Nonempty {g : ObservedHeight S b //
      reveal hF ha root P p S b g = reveal hF ha root P p S b h} := ⟨⟨h,rfl⟩⟩
  let e := (exteriorFibreEquiv hED he h.1 H hH).trans (selectionFibreEquiv hF ha P p S b h hE hS).symm
  rw [uniformPosterior,dif_pos (inferInstance : Nonempty {g : ObservedHeight S b //
    reveal hF ha root P p S b g = reveal hF ha root P p S b h}),PMF.map_comp]
  calc
    _ = ((PMF.uniformOfFintype (Height01 E)).map e).map (fun g => g.1.1) := by
      rw [map_uniform_equiv e]
      simp only [Function.comp_def]
      congr
      exact Subsingleton.elim _ _
    _ = _ := by rw [PMF.map_comp]; rfl

end
end SquareIce.RaySpinka.MaximalDomainSelectionFibre
