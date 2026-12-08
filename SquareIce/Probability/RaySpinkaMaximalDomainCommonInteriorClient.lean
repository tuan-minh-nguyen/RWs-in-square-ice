import SquareIce.Probability.RaySpinkaMaximalDomainSelectionFibre

set_option warningAsError true
set_option maxHeartbeats 1600000

/-! A common normalized-interior resampling client for two charged successful
maximal-domain selections.  The two signed exteriors and their boundary levels
remain fixed.  One and the same `Height01 E` sample is spliced into both sides;
there is no fresh independence assumption on signs or on the selected domain. -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka.MaximalDomainCommonInteriorClient
open SquareIce SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinka.MaximalEvenDomain
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.SignedExteriorSplice
open SquareIce.RaySpinka.SearchExteriorPosterior
open SquareIce.RaySpinka.MaximalDomainSelectionFibre
open SquareIce.RaySpinka.ExactAbsoluteObservation
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Sampling a maximal-domain record and then its exact conditional posterior
reconstructs the original signed law on the preceding absolute-observation
fibre.  Failure records are included; no successful-selection probability is
asserted or needed for this mixture identity. -/
theorem selectionReveal_bind_posterior {D F : Finset (ℤ × ℤ)} {root a : ℤ × ℤ}
    (hF : FiniteAlternating.FiniteSimplyConnected F) (ha : a ∉ F)
    (P : ℤ × ℤ → Prop) (p : ℤ → Prop) (S : Set D) (b : D → ℤ)
    [Fintype (ObservedHeight S b)] [Nonempty (ObservedHeight S b)] :
    ((PMF.uniformOfFintype (ObservedHeight S b)).map
      (reveal hF ha root P p S b)).bind
        (uniformPosterior (reveal hF ha root P p S b)) =
      PMF.uniformOfFintype (ObservedHeight S b) :=
  bind_uniformPosterior (reveal hF ha root P p S b)

/-- Two fixed signed exteriors on a common selected domain, with possibly
different boundary levels divisible by six, are completed by one shared
normalized interior.  The old absolute observations are not regenerated. -/
def commonInteriorSplice {D D' E : Finset (ℤ × ℤ)}
    (hED : E ⊆ D) (hED' : E ⊆ D') (he : EvenBoundary E)
    (h : Height01 D) (h' : Height01 D') (m n : ℤ)
    (hH : LevelOnBoundary hED h (6*m))
    (hH' : LevelOnBoundary hED' h' (6*n))
    [Fintype (Height01 E)] [Nonempty (Height01 E)] :
    PMF (Height01 D × Height01 D') :=
  (PMF.uniformOfFintype (Height01 E)).map fun k =>
    ((splice hED he h (6*m) hH k).1,
      (splice hED' he h' (6*n) hH' k).1)

/-- The first marginal is the exact signed posterior after the actual
maximal-domain selection, not a law conditioned on an arbitrary domain. -/
theorem commonInteriorSplice_selection_fst
    {D D' E F : Finset (ℤ × ℤ)} {root a : ℤ × ℤ}
    (hF : FiniteAlternating.FiniteSimplyConnected F) (ha : a ∉ F)
    (P : ℤ × ℤ → Prop) (p : ℤ → Prop) (S : Set D) (b : D → ℤ)
    [Fintype (ObservedHeight S b)] [Nonempty (ObservedHeight S b)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (h : ObservedHeight S b) (hED : E ⊆ D) (hED' : E ⊆ D')
    (he : EvenBoundary E) (m n : ℤ)
    (hH : LevelOnBoundary hED h.1 (6*m))
    (hselected : largestActual hF ha root P (heightGood p h.1) = some E)
    (hS : ∀ v ∈ S, Retained (E := E) v)
    (h' : Height01 D') (hH' : LevelOnBoundary hED' h' (6*n)) :
    (commonInteriorSplice hED hED' he h.1 h' m n hH hH').map Prod.fst =
      (uniformPosterior (reveal hF ha root P p S b)
        (reveal hF ha root P p S b h)).map Subtype.val := by
  unfold commonInteriorSplice
  rw [PMF.map_comp]
  change (PMF.uniformOfFintype (Height01 E)).map
    (fun k => (splice hED he h.1 (6*m) hH k).1) = _
  exact (selectionPosterior_eq_splice hF ha P p S b h hED he (6*m)
    hH hselected hS).symm

/-- The second marginal is likewise the exact signed posterior after its own
actual maximal-domain selection on the same selected domain. -/
theorem commonInteriorSplice_selection_snd
    {D D' E F' : Finset (ℤ × ℤ)} {root' a' : ℤ × ℤ}
    (hF' : FiniteAlternating.FiniteSimplyConnected F') (ha' : a' ∉ F')
    (P' : ℤ × ℤ → Prop) (p' : ℤ → Prop) (S' : Set D') (b' : D' → ℤ)
    [Fintype (ObservedHeight S' b')] [Nonempty (ObservedHeight S' b')]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (h' : ObservedHeight S' b') (hED : E ⊆ D) (hED' : E ⊆ D')
    (he : EvenBoundary E) (m n : ℤ)
    (hH' : LevelOnBoundary hED' h'.1 (6*n))
    (hselected' : largestActual hF' ha' root' P' (heightGood p' h'.1) = some E)
    (hS' : ∀ v ∈ S', Retained (E := E) v)
    (h : Height01 D) (hH : LevelOnBoundary hED h (6*m)) :
    (commonInteriorSplice hED hED' he h h'.1 m n hH hH').map Prod.snd =
      (uniformPosterior (reveal hF' ha' root' P' p' S' b')
        (reveal hF' ha' root' P' p' S' b' h')).map Subtype.val := by
  unfold commonInteriorSplice
  rw [PMF.map_comp]
  change (PMF.uniformOfFintype (Height01 E)).map
    (fun k => (splice hED' he h'.1 (6*n) hH' k).1) = _
  exact (selectionPosterior_eq_splice hF' ha' P' p' S' b' h' hED' he (6*n)
    hH' hselected' hS').symm

/-- Resampling does not alter the first retained signed exterior. -/
theorem commonInteriorSplice_retained_fst
    {D D' E : Finset (ℤ × ℤ)}
    (hED : E ⊆ D) (hED' : E ⊆ D') (he : EvenBoundary E)
    (h : Height01 D) (h' : Height01 D') (m n : ℤ)
    (hH : LevelOnBoundary hED h (6*m))
    (hH' : LevelOnBoundary hED' h' (6*n))
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    {q : Height01 D × Height01 D'}
    (hq : q ∈ (commonInteriorSplice hED hED' he h h' m n hH hH').support)
    (v : D) (hv : Retained (E := E) v) : q.1.1 v = h.1 v := by
  rw [commonInteriorSplice, PMF.mem_support_map_iff] at hq
  obtain ⟨k, _hk, rfl⟩ := hq
  exact (splice hED he h (6*m) hH k).2 v hv

/-- Resampling does not alter the second retained signed exterior. -/
theorem commonInteriorSplice_retained_snd
    {D D' E : Finset (ℤ × ℤ)}
    (hED : E ⊆ D) (hED' : E ⊆ D') (he : EvenBoundary E)
    (h : Height01 D) (h' : Height01 D') (m n : ℤ)
    (hH : LevelOnBoundary hED h (6*m))
    (hH' : LevelOnBoundary hED' h' (6*n))
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    {q : Height01 D × Height01 D'}
    (hq : q ∈ (commonInteriorSplice hED hED' he h h' m n hH hH').support)
    (v : D') (hv : Retained (E := E) v) : q.2.1 v = h'.1 v := by
  rw [commonInteriorSplice, PMF.mem_support_map_iff] at hq
  obtain ⟨k, _hk, rfl⟩ := hq
  exact (splice hED' he h' (6*n) hH' k).2 v hv

/-- After subtracting the two actual boundary levels, the complete signed
interiors are literally equal at every vertex of the selected domain. -/
theorem commonInteriorSplice_normalized
    {D D' E : Finset (ℤ × ℤ)}
    (hED : E ⊆ D) (hED' : E ⊆ D') (he : EvenBoundary E)
    (h : Height01 D) (h' : Height01 D') (m n : ℤ)
    (hH : LevelOnBoundary hED h (6*m))
    (hH' : LevelOnBoundary hED' h' (6*n))
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    {q : Height01 D × Height01 D'}
    (hq : q ∈ (commonInteriorSplice hED hED' he h h' m n hH hH').support)
    (v : E) :
    q.1.1 ⟨v.1,hED v.2⟩ - 6*m = q.2.1 ⟨v.1,hED' v.2⟩ - 6*n := by
  rw [commonInteriorSplice, PMF.mem_support_map_iff] at hq
  obtain ⟨k, _hk, rfl⟩ := hq
  simp [splice, spliceValue, v.2]

/-- Consequently the two original signed heights determine the same colour at
every vertex of the selected domain, even when their boundary levels differ. -/
theorem commonInteriorSplice_colors
    {D D' E : Finset (ℤ × ℤ)}
    (hED : E ⊆ D) (hED' : E ⊆ D') (he : EvenBoundary E)
    (h : Height01 D) (h' : Height01 D') (m n : ℤ)
    (hH : LevelOnBoundary hED h (6*m))
    (hH' : LevelOnBoundary hED' h' (6*n))
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    {q : Height01 D × Height01 D'}
    (hq : q ∈ (commonInteriorSplice hED hED' he h h' m n hH hH').support)
    (v : E) :
    (q.1.1 ⟨v.1,hED v.2⟩ : ZMod 3) =
      (q.2.1 ⟨v.1,hED' v.2⟩ : ZMod 3) := by
  rw [commonInteriorSplice, PMF.mem_support_map_iff] at hq
  obtain ⟨k, _hk, rfl⟩ := hq
  exact splice_color_agreement hED hED' h h' k m n v

section ObservedCommonInterior

variable {D D' E : Finset (ℤ × ℤ)} {S : Set D} {T : Set D'} {b : D → ℤ} {c : D' → ℤ}
variable (hED : E ⊆ D) (hED' : E ⊆ D') (hE : EvenBoundary E)
variable [Fintype (ObservedHeight S b)] [Nonempty (ObservedHeight S b)]
variable [Fintype (ObservedHeight T c)] [Nonempty (ObservedHeight T c)]
variable [Fintype (Height01 E)] [Nonempty (Height01 E)]
variable (m : ObservedHeight S b → ℤ) (n : ObservedHeight T c → ℤ)
variable (hm : ∀ h, LevelOnBoundary hED h.1 (6 * m h))
variable (hn : ∀ h, LevelOnBoundary hED' h.1 (6 * n h))

/-- Draw the two signed exteriors at a fixed common domain and fill both
interiors with the same normalized height. -/
def observedCommonInterior : PMF (Height01 D × Height01 D') :=
  (PMF.uniformOfFintype (ObservedHeight S b)).bind fun h =>
    (PMF.uniformOfFintype (ObservedHeight T c)).bind fun h' =>
      commonInteriorSplice hED hED' hE h.1 h'.1 (m h) (n h') (hm h) (hn h')

/-- The original absolute observations outside the strict common interior
determine the two output marginals. -/
theorem observedCommonInterior_marginals
    (hS : ∀ v ∈ S, Retained (E := E) v) (hT : ∀ v ∈ T, Retained (E := E) v) :
    (observedCommonInterior hED hED' hE m n hm hn).map Prod.fst =
        (PMF.uniformOfFintype (ObservedHeight S b)).map Subtype.val ∧
      (observedCommonInterior hED hED' hE m n hm hn).map Prod.snd =
        (PMF.uniformOfFintype (ObservedHeight T c)).map Subtype.val := by
  constructor
  · simp only [observedCommonInterior, commonInteriorSplice, PMF.map_bind, PMF.map_comp,
      Function.comp_def, PMF.bind_const]
    exact uniformObserved_bind_splice hED hE S b (fun h => 6 * m h) hm hS
  · simp only [observedCommonInterior, commonInteriorSplice, PMF.map_bind, PMF.map_comp,
      Function.comp_def, PMF.bind_const]
    exact uniformObserved_bind_splice hED' hE T c (fun h => 6 * n h) hn hT

/-- The two heights have the same colour at every vertex of the common
domain. -/
theorem observedCommonInterior_colors
    {q : Height01 D × Height01 D'}
    (hq : q ∈ (observedCommonInterior hED hED' hE m n hm hn).support)
    (v : E) :
    (q.1.1 ⟨v.1, hED v.2⟩ : ZMod 3) = (q.2.1 ⟨v.1, hED' v.2⟩ : ZMod 3) := by
  unfold observedCommonInterior at hq
  obtain ⟨h, _, hq⟩ := (PMF.mem_support_bind_iff _ _ _).mp hq
  obtain ⟨h', _, hq⟩ := (PMF.mem_support_bind_iff _ _ _).mp hq
  exact commonInteriorSplice_colors hED hED' hE h.1 h'.1
    (m h) (n h') (hm h) (hn h') hq v

end ObservedCommonInterior

end
end SquareIce.RaySpinka.MaximalDomainCommonInteriorClient
