import SquareIce.Probability.RaySpinkaCommonDomainObservation
import SquareIce.Probability.RaySpinkaOrderedMaximalSearch

set_option warningAsError true
set_option maxHeartbeats 2000000

/-! Start the ordered exploration from the actual finite height laws. The
high absolute exterior is sampled first; unobserved values are not retained
in the history. The smaller law is represented by the exact padded fibre.
The artificial finite height bound does not truncate either marginal. -/

open scoped BigOperators ENNReal
open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.ActualOrderedInitialState
open SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.CommonDomainObservation
open SquareIce.RaySpinka.ExactAbsoluteObservation
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {D E : Finset Lattice}

/-- A common bound on the original full finite height carrier. -/
theorem exists_height_bound [Fintype (Height01 D)] :
    ∃ M : ℕ, ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ) := by
  let f : Height01 D × D → ℕ := fun p => (p.1.1 p.2).natAbs
  let M := (Finset.univ : Finset (Height01 D × D)).sup f
  refine ⟨M,?_⟩
  intro h v
  have hm : f (h,v) ≤ M := Finset.le_sup (Finset.mem_univ (h,v))
  change (h.1 v).natAbs ≤ M at hm
  rw [← Int.natCast_natAbs]
  exact_mod_cast hm

variable {M : ℕ} (hM : ∀ h : Height01 D, ∀ v : D, |h.1 v| ≤ (M : ℤ))
variable [Admissible (boundedSignedData (D := (D : Set Lattice)) M)]

/-- The exact original finite height, embedded in the common bounded carrier. -/
def toAmbient (h : Height01 D) : AmbientSigned (D := (D : Set Lattice)) (M := M) :=
  ⟨planarOfHeight01 h,(boundedSignedCondition_iff M (planarOfHeight01 h)).mpr
    (fun v => hM h ⟨v.1,v.2⟩)⟩

/-- When all outer boundary vertices are observed at zero, the bounded
absolute-observation fibre is exactly the actual conditioned height carrier. -/
def boundedObservedEquiv (hD : EvenBoundary D) (S : Set (D : Set Lattice))
    (a : ↥(D : Set Lattice) → ℤ)
    (hS : ∀ v ∈ internalBoundary D, (⟨v.1,v.2⟩ : ↥(D : Set Lattice)) ∈ S)
    (ha : ∀ v ∈ internalBoundary D, a ⟨v.1,v.2⟩ = 0) :
    ObservedHeight01 S a ≃ ObservedFibre (M := M) S a where
  toFun h := ⟨toAmbient hM h.1,h.2⟩
  invFun h := (observedEquiv hD S a hS ha).symm ⟨h.1.1,h.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

theorem observedSignedLaw_eq_map (hD : EvenBoundary D) (S : Set (D : Set Lattice))
    (a : ↥(D : Set Lattice) → ℤ)
    (hS : ∀ v ∈ internalBoundary D, (⟨v.1,v.2⟩ : ↥(D : Set Lattice)) ∈ S)
    (ha : ∀ v ∈ internalBoundary D, a ⟨v.1,v.2⟩ = 0)
    [Fintype (ObservedHeight01 S a)] [Nonempty (ObservedHeight01 S a)]
    [Nonempty (ObservedFibre (M := M) S a)] :
    observedSignedLaw (M := M) S a =
      (PMF.uniformOfFintype (ObservedHeight01 S a)).map (fun h => toAmbient hM h.1) := by
  let e := boundedObservedEquiv hM hD S a hS ha
  unfold observedSignedLaw
  calc
    _ = ((PMF.uniformOfFintype (ObservedHeight01 S a)).map e).map Subtype.val := by
      rw [map_uniform_equiv]
    _ = _ := by rw [PMF.map_comp]; rfl

/-- Values of the high height outside the retained set are not stored in the
initial history. This is important even when the selector ignores them. -/
def highRecord (E : Finset Lattice) (h : Height01 D) (v : ↥(D : Set Lattice)) : ℤ :=
  if v ∈ retainedSet D E then |h.1 ⟨v.1,v.2⟩| else 0

lemma highRecord_observed (h : Height01 D) {v : ↥(D : Set Lattice)}
    (hv : v ∈ retainedSet D E) : highRecord E h v = |h.1 ⟨v.1,v.2⟩| := by
  simp [highRecord,hv]

/-- The initial ordered state has the two genuine conditional fibres. -/
def initialState (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (h : Height01 D) (k : Height01 E) : OrderedObservationState (D : Set Lattice) M where
  observed := retainedSet D E
  trace := []
  low := fun v => height01 v.1
  high := highRecord E h
  ordered := by
    intro v hv
    rw [highRecord_observed h hv]
    exact initial_observations_ordered (E := E) h v hv
  low_nonempty := ⟨⟨toAmbient hM (pad hED hD hE k (fun _ => false)).1,
    (pad hED hD hE k (fun _ => false)).2⟩⟩
  high_nonempty := ⟨⟨toAmbient hM h,by
    intro v hv
    exact (highRecord_observed h hv).symm⟩⟩

/-- The low law is exactly the uniform padded smaller law, independent of
which high exterior record was observed. -/
theorem initial_lowLaw (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (h : Height01 D) (k : Height01 E) [Fintype (PaddedHeight D E)]
    [Nonempty (PaddedHeight D E)] :
    (initialState hM hED hD hE h k).lowLaw =
      (PMF.uniformOfFintype (PaddedHeight D E)).map (fun g => toAmbient hM g.1) := by
  let _ : Nonempty (ObservedFibre (M := M) (retainedSet D E)
    (fun v => height01 v.1)) := (initialState hM hED hD hE h k).low_nonempty
  let _ : Fintype (ObservedHeight01 (retainedSet D E) (fun v => height01 v.1)) :=
    inferInstanceAs (Fintype (PaddedHeight D E))
  let _ : Nonempty (ObservedHeight01 (retainedSet D E) (fun v => height01 v.1)) :=
    inferInstanceAs (Nonempty (PaddedHeight D E))
  exact observedSignedLaw_eq_map hM hD (retainedSet D E) (fun v => height01 v.1)
    (mem_retainedSet_of_boundary hED) (fun v hv => by simp [height01,hD v hv])

/-- Finite range of the actual absolute exterior record. -/
def records (E : Finset Lattice) [Fintype (Height01 D)] :
    Finset (↥(D : Set Lattice) → ℤ) := Finset.univ.image (highRecord (D := D) E)

def reveal (E : Finset Lattice) [Fintype (Height01 D)] (h : Height01 D) : records (D := D) E :=
  ⟨highRecord E h,Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩⟩

/-- The charged high record fibre is precisely the uniform absolute exterior
conditioning of the original larger height law. -/
def recordFibreEquiv (E : Finset Lattice) [Fintype (Height01 D)] (h : Height01 D) :
    ObservedHeight01 (retainedSet D E) (highRecord E h) ≃
      {g : Height01 D // reveal (D := D) E g = reveal (D := D) E h} where
  toFun g := ⟨g.1,by
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ retainedSet D E
    · exact (highRecord_observed g.1 hv).trans (g.2 v hv)
    · simp [reveal,highRecord,hv]⟩
  invFun g := ⟨g.1,by
    intro v hv
    have heq := congrFun (congrArg Subtype.val g.2) v
    exact (highRecord_observed g.1 hv).symm.trans heq⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The initial high law is the posterior after the actual finite exterior
observation, transported to the bounded carrier. -/
theorem initial_highLaw (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)]
    (h : Height01 D) (k : Height01 E) :
    (initialState hM hED hD hE h k).highLaw =
      (uniformPosterior (reveal (D := D) E) (reveal (D := D) E h)).map (toAmbient hM) := by
  let S := retainedSet D E
  let a := highRecord E h
  let _ : Nonempty (ObservedHeight01 S a) := ⟨⟨h,fun v hv =>
    (highRecord_observed h hv).symm⟩⟩
  let _ : Nonempty (ObservedFibre (M := M) S a) := by
    dsimp [S,a]
    exact (initialState hM hED hD hE h k).high_nonempty
  let _ : Nonempty {g : Height01 D // reveal (D := D) E g = reveal (D := D) E h} := ⟨⟨h,rfl⟩⟩
  change observedSignedLaw (M := M) S a = _
  rw [observedSignedLaw_eq_map hM hD S a (mem_retainedSet_of_boundary hED)
    (fun v hv => by
      dsimp [a]
      change highRecord (D := D) E h (⟨v.1,v.2⟩ : ↥(D : Set Lattice)) = 0
      rw [highRecord_observed h (mem_retainedSet_of_boundary hED v hv),
        height_boundary_zero hD h v hv,abs_zero])]
  let e := recordFibreEquiv (D := D) E h
  rw [uniformPosterior,dif_pos (inferInstance : Nonempty {g : Height01 D //
    reveal (D := D) E g = reveal (D := D) E h}),PMF.map_comp]
  calc
    _ = ((PMF.uniformOfFintype (ObservedHeight01 S a)).map e).map
      (fun g => toAmbient hM g.1) := by rw [PMF.map_comp]; rfl
    _ = _ := by
      rw [map_uniform_equiv]
      simp only [Function.comp_def]
      congr
      funext x
      apply Subsingleton.elim

/-- Mixing the initial high laws over the sampled absolute exterior restores
exactly the original uniform high marginal. -/
theorem initial_high_mixture (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)] (k : Height01 E) :
    ((PMF.uniformOfFintype (Height01 D)).map (fun h => initialState hM hED hD hE h k)).bind
      OrderedObservationState.highLaw =
      (PMF.uniformOfFintype (Height01 D)).map (toAmbient hM) := by
  rw [PMF.bind_map]
  simp only [Function.comp_def]
  simp_rw [initial_highLaw hM hED hD hE]
  rw [← PMF.map_bind]
  simp only [← Function.comp_def]
  rw [← PMF.bind_map, bind_uniformPosterior]

/-- The initial low marginal is independent of the high absolute exterior. -/
theorem initial_low_mixture (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (PaddedHeight D E)] [Nonempty (PaddedHeight D E)] (k : Height01 E) :
    ((PMF.uniformOfFintype (Height01 D)).map (fun h => initialState hM hED hD hE h k)).bind
      OrderedObservationState.lowLaw =
      (PMF.uniformOfFintype (PaddedHeight D E)).map (fun h => toAmbient hM h.1) := by
  rw [PMF.bind_map]
  simp only [Function.comp_def]
  simp_rw [initial_lowLaw hM hED hD hE]
  exact PMF.bind_const _ _

/-- Start at the real two finite-volume laws, then perform the chosen ordered
maximal-domain search for at most its finite number of queries. -/
def firstSearch (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)] (k : Height01 E)
    (F : Finset Lattice) (hFD : F ⊆ D) (hF : FiniteAlternating.FiniteSimplyConnected F)
    (a root : Lattice) (ha : a ∉ F) (P : Lattice → Prop) (p : ℤ → Prop) :
    PMF (OrderedObservationState (D : Set Lattice) M) :=
  ((PMF.uniformOfFintype (Height01 D)).map (fun h => initialState hM hED hD hE h k)).bind
    (OrderedMaximalSearch.explore (OrderedMaximalSearch.nextSite F
      (fun _ hv => hFD hv) hF a root ha P p) (F.card+1))

/-- The complete first search preserves both exact finite-volume laws. -/
theorem firstSearch_marginals (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (PaddedHeight D E)] [Nonempty (PaddedHeight D E)] (k : Height01 E)
    (F : Finset Lattice) (hFD : F ⊆ D) (hF : FiniteAlternating.FiniteSimplyConnected F)
    (a root : Lattice) (ha : a ∉ F) (P : Lattice → Prop) (p : ℤ → Prop) :
    let q := firstSearch hM hED hD hE k F hFD hF a root ha P p
    q.bind OrderedObservationState.lowLaw =
      (PMF.uniformOfFintype (PaddedHeight D E)).map (fun h => toAmbient hM h.1) ∧
    q.bind OrderedObservationState.highLaw =
      (PMF.uniformOfFintype (Height01 D)).map (toAmbient hM) := by
  dsimp only
  constructor
  · rw [firstSearch,PMF.bind_bind]
    simp_rw [OrderedMaximalSearch.explore_bind_low]
    exact initial_low_mixture hM hED hD hE k
  · rw [firstSearch,PMF.bind_bind]
    simp_rw [OrderedMaximalSearch.explore_bind_high]
    exact initial_high_mixture hM hED hD hE k

end
end SquareIce.RaySpinka.ActualOrderedInitialState
