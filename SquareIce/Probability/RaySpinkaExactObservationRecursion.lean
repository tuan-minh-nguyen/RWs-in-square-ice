import SquareIce.Probability.RaySpinkaExactOrderedObservation

set_option warningAsError true
set_option maxHeartbeats 2400000

/-! Finite ordered observation histories on the actual signed-height carrier.
Only the next observed absolute values are coupled.  On each charged branch,
the two unrevealed signed laws are their respective exact uniform fibres.
The two original marginal laws are preserved for every finite adaptive
sequence of observed vertices.  This is the vertex-by-vertex part of
Ray--Spinka, Section 4.2, Step 2, not yet the full alternating loop procedure. -/

open scoped BigOperators ENNReal
open SquareIce InfiniteVolume ProbabilityTheory MeasureTheory
namespace SquareIce.RaySpinka.ExactAbsoluteObservation
open SquareIce.RaySpinkaPlanarFKG
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

section FiniteUniform
variable {X A : Type*} [Fintype X] [Nonempty X] [Fintype A]

/-- Conditional uniform law on an observed fibre, with arbitrary completion
only for an observation of zero mass. -/
def uniformPosterior (f : X → A) (a : A) : PMF X :=
  if h : Nonempty {x // f x = a} then
    letI := h
    (PMF.uniformOfFintype {x // f x = a}).map Subtype.val
  else PMF.uniformOfFintype X

omit [Fintype A] in
lemma uniformObservation_mass (f : X → A) (a : A) :
    ((PMF.uniformOfFintype X).map f) a =
      (Fintype.card {x // f x = a} : ℝ≥0∞) / (Fintype.card X : ℝ≥0∞) := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  calc
    _ = ∑ x : {x // f x = a}, (Fintype.card X : ℝ≥0∞)⁻¹ := by
      rw [← Finset.sum_filter]
      apply Finset.sum_subtype
      simp [eq_comm]
    _ = _ := by simp [div_eq_mul_inv, nsmul_eq_mul]

omit [Fintype A] in
lemma uniformPosterior_apply (f : X → A) (a : A)
    (ha : Nonempty {x // f x = a}) (x : X) :
    uniformPosterior f a x =
      if f x = a then (Fintype.card {y // f y = a} : ℝ≥0∞)⁻¹ else 0 := by
  let _ := ha
  rw [uniformPosterior, dif_pos ha]
  by_cases hx : f x = a
  · rw [if_pos hx, PMF.map_apply, tsum_eq_single ⟨x,hx⟩]
    · simp [PMF.uniformOfFintype_apply]
    · intro y hy
      have hne : x ≠ y.1 := by
        intro h
        exact hy (Subtype.ext h.symm)
      simp [hne]
  · rw [if_neg hx, PMF.map_apply, ENNReal.tsum_eq_zero]
    intro y
    have hne : x ≠ y.1 := by
      intro h
      exact hx (by rw [h]; exact y.2)
    simp [hne]

omit [Fintype A] in
/-- Averaging the literal individual conditional laws recovers the original
uniform law, including the exact probability of each observation. -/
theorem bind_uniformPosterior (f : X → A) :
    ((PMF.uniformOfFintype X).map f).bind (uniformPosterior f) =
      PMF.uniformOfFintype X := by
  apply PMF.ext
  intro x
  rw [PMF.bind_apply, tsum_eq_single (f x)]
  · have hx : Nonempty {y // f y = f x} := ⟨⟨x,rfl⟩⟩
    let _ := hx
    rw [uniformObservation_mass, uniformPosterior_apply f _ hx,
      if_pos rfl, PMF.uniformOfFintype_apply, div_eq_mul_inv]
    calc
      _ = ((Fintype.card {y // f y = f x} : ℝ≥0∞) *
          (Fintype.card {y // f y = f x} : ℝ≥0∞)⁻¹) *
            (Fintype.card X : ℝ≥0∞)⁻¹ := by simp only [mul_assoc, mul_comm]
      _ = _ := by
        rw [ENNReal.mul_inv_cancel (by exact_mod_cast
          (Fintype.card_ne_zero : Fintype.card {y // f y = f x} ≠ 0))
          (ENNReal.natCast_ne_top _), one_mul]
  · intro a ha
    by_cases hn : Nonempty {y // f y = a}
    · rw [uniformPosterior_apply f a hn, if_neg (Ne.symm ha), mul_zero]
    · let _ : IsEmpty {y // f y = a} := not_nonempty_iff.mp hn
      rw [uniformObservation_mass]
      simp

lemma map_uniform_equiv {Y : Type*} [Fintype Y] [Nonempty Y] (e : X ≃ Y) :
    (PMF.uniformOfFintype X).map e = PMF.uniformOfFintype Y := by
  apply PMF.ext
  intro y
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
  · intro x hx
    have hne : y ≠ e x := by
      intro h
      apply hx
      rw [h, e.symm_apply_apply]
    simp [hne]

end FiniteUniform

/-- Bind depends only on the values on the charged points of its first law. -/
lemma bind_congr_support {X Y : Type*} (p : PMF X) (f g : X → PMF Y)
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  apply PMF.ext
  intro y
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · rw [(p.apply_eq_zero_iff x).mpr hx, zero_mul, zero_mul]

variable {D : Set Lattice} [Fintype D] {M : ℕ}
variable [Admissible (boundedSignedData (D := D) M)]

abbrev AmbientSigned := SignedHom (boundedSignedData (D := D) M)
abbrev ObservedFibre (S : Set D) (a : D → ℤ) :=
  ExactSignedFibre (boundedSignedData M) S a

/-- Revealing one new vertex is literally intersection with its value fibre. -/
def insertFibreEquiv (S : Set D) (a : D → ℤ) (v : D) (hv : v ∉ S)
    (k : BoundedValue M) :
    ObservedFibre (M := M) (insert v S) (Function.update a v k.1) ≃
      {h : ObservedFibre (M := M) S a // boundedAbsAt h.1 v = k} where
  toFun h := by
    refine ⟨⟨h.1, ?_⟩, ?_⟩
    · intro w hw
      have hne : w ≠ v := fun he => hv (he ▸ hw)
      have hobs := h.2 w (Or.inr hw)
      simpa [Function.update_of_ne hne] using hobs
    · apply Subtype.ext
      have hobs := h.2 v (Or.inl rfl)
      change |h.1.1.1 v| = Function.update a v k.1 v at hobs
      simpa [boundedAbsAt, planarProfileOfHeight_apply] using hobs
  invFun h := by
    refine ⟨h.1.1, ?_⟩
    intro w hw
    rcases hw with he | hw
    · subst w
      have hobs := congrArg Subtype.val h.2
      simpa [boundedAbsAt, Function.update_self, absoluteOfSignedHom,
        planarProfileOfHeight_apply] using hobs
    · have hne : w ≠ v := fun he => hv (he ▸ hw)
      simpa [Function.update_of_ne hne] using h.1.2 w hw
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Exact uniform signed law on the observed fibre, in the ambient carrier. -/
def observedSignedLaw (S : Set D) (a : D → ℤ)
    [Nonempty (ObservedFibre (M := M) S a)] : PMF (AmbientSigned (D := D) (M := M)) :=
  (PMF.uniformOfFintype (ObservedFibre (M := M) S a)).map Subtype.val

omit [Fintype D] in
/-- On a charged new value, the posterior under the old uniform law is
exactly the uniform law with the new absolute observation inserted. -/
theorem insertedSignedLaw_eq_posterior (S : Set D) (a : D → ℤ)
    [Nonempty (ObservedFibre (M := M) S a)]
    (v : D) (hv : v ∉ S) (k : BoundedValue M)
    [Nonempty (ObservedFibre (M := M) (insert v S) (Function.update a v k.1))] :
    observedSignedLaw (M := M) (insert v S) (Function.update a v k.1) =
      (uniformPosterior (fun h : ObservedFibre (M := M) S a => boundedAbsAt h.1 v) k).map
        Subtype.val := by
  let e := insertFibreEquiv (M := M) S a v hv k
  have hne : Nonempty {h : ObservedFibre (M := M) S a // boundedAbsAt h.1 v = k} :=
    Nonempty.map e inferInstance
  let _ := hne
  rw [uniformPosterior, dif_pos hne]
  unfold observedSignedLaw
  calc
    _ = ((PMF.uniformOfFintype (ObservedFibre (M := M) (insert v S)
        (Function.update a v k.1))).map e).map (fun h => h.1.1) := by
      rw [PMF.map_comp]
      rfl
    _ = _ := by
      rw [map_uniform_equiv, PMF.map_comp]
      simp only [Function.comp_def]
      congr
      funext x
      apply Subsingleton.elim

/-- A genuine history retains the revealed vertices, their order, the two
absolute profiles there, and witnesses of both nonempty conditional laws. -/
structure OrderedObservationState (D : Set Lattice) [Fintype D] (M : ℕ)
    [Admissible (boundedSignedData (D := D) M)] where
  observed : Set D
  trace : List D
  low : D → ℤ
  high : D → ℤ
  ordered : ∀ v ∈ observed, low v ≤ high v
  low_nonempty : Nonempty (ObservedFibre (M := M) observed low)
  high_nonempty : Nonempty (ObservedFibre (M := M) observed high)

abbrev State := OrderedObservationState D M

def OrderedObservationState.lowLaw (s : State (D := D) (M := M)) : PMF (AmbientSigned (D := D) (M := M)) :=
  letI := s.low_nonempty
  observedSignedLaw s.observed s.low

def OrderedObservationState.highLaw (s : State (D := D) (M := M)) : PMF (AmbientSigned (D := D) (M := M)) :=
  letI := s.high_nonempty
  observedSignedLaw s.observed s.high

def OrderedObservationState.nextLaw (s : State (D := D) (M := M)) (v : D) :
    PMF (BoundedValue M × BoundedValue M) := by
  letI := s.low_nonempty
  letI := s.high_nonempty
  exact Classical.choose (exists_nextValue_orderedPMF M s.observed s.low s.high s.ordered v)

lemma OrderedObservationState.nextLaw_spec (s : State (D := D) (M := M)) (v : D) :
    letI := s.low_nonempty
    letI := s.high_nonempty
    (s.nextLaw v).map Prod.fst = nextValueLaw M s.observed s.low v ∧
    (s.nextLaw v).map Prod.snd = nextValueLaw M s.observed s.high v ∧
    ∀ z ∈ (s.nextLaw v).support, z.1.1 ≤ z.2.1 := by
  let _ := s.low_nonempty
  let _ := s.high_nonempty
  exact Classical.choose_spec (exists_nextValue_orderedPMF M s.observed s.low s.high s.ordered v)

/-- Both exact posterior fibres are nonempty for every charged observation. -/
def OrderedObservationState.insertOfSupport (s : State (D := D) (M := M)) (v : D) (hv : v ∉ s.observed)
    (z : BoundedValue M × BoundedValue M) (hz : z ∈ (s.nextLaw v).support) :
    State (D := D) (M := M) := by
  letI := s.low_nonempty
  letI := s.high_nonempty
  have h := s.nextLaw_spec v
  have hl : z.1 ∈ (nextValueLaw M s.observed s.low v).support := by
    rw [← h.1]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
  have hh : z.2 ∈ (nextValueLaw M s.observed s.high v).support := by
    rw [← h.2.1]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
  refine { observed := insert v s.observed
           trace := v :: s.trace
           low := Function.update s.low v z.1.1
           high := Function.update s.high v z.2.1
           ordered := ?_
           low_nonempty := ?_
           high_nonempty := ?_ }
  · intro w hw
    rcases hw with he | hw
    · subst w; simpa using h.2.2 z hz
    · have hne : w ≠ v := fun he => hv (he ▸ hw)
      simpa [Function.update_of_ne hne] using s.ordered w hw
  · obtain ⟨x,_,hx⟩ := (PMF.mem_support_map_iff _ _ _).mp hl
    exact ⟨(insertFibreEquiv s.observed s.low v hv z.1).symm ⟨x,hx⟩⟩
  · obtain ⟨x,_,hx⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
    exact ⟨(insertFibreEquiv s.observed s.high v hv z.2).symm ⟨x,hx⟩⟩

def OrderedObservationState.advance (s : State (D := D) (M := M)) (v : D) (hv : v ∉ s.observed) :
    PMF (State (D := D) (M := M)) :=
  (s.nextLaw v).map fun z => if hz : z ∈ (s.nextLaw v).support then
    s.insertOfSupport v hv z hz else s

/-- Exact preservation of the low signed marginal through an adaptive
one-vertex observation. -/
theorem OrderedObservationState.advance_bind_lowLaw (s : State (D := D) (M := M)) (v : D)
    (hv : v ∉ s.observed) : (s.advance v hv).bind OrderedObservationState.lowLaw = s.lowLaw := by
  let _ := s.low_nonempty
  let _ := s.high_nonempty
  let f := fun h : ObservedFibre (M := M) s.observed s.low => boundedAbsAt h.1 v
  rw [OrderedObservationState.advance, PMF.bind_map]
  calc
    _ = (s.nextLaw v).bind (fun z => (uniformPosterior f z.1).map Subtype.val) := by
      apply bind_congr_support
      intro z hz
      simp only [Function.comp_def, dif_pos hz]
      let _ : Nonempty (ObservedFibre (M := M) (insert v s.observed)
        (Function.update s.low v z.1.1)) := (s.insertOfSupport v hv z hz).low_nonempty
      exact insertedSignedLaw_eq_posterior s.observed s.low v hv z.1
    _ = ((s.nextLaw v).map Prod.fst).bind
        (fun k => (uniformPosterior f k).map Subtype.val) := by rw [PMF.bind_map]; rfl
    _ = s.lowLaw := by
      rw [(s.nextLaw_spec v).1]
      change ((PMF.uniformOfFintype (ObservedFibre (M := M) s.observed s.low)).map f).bind
        (fun k => (uniformPosterior f k).map Subtype.val) = s.lowLaw
      rw [← PMF.map_bind, bind_uniformPosterior]
      rfl

/-- Exact preservation of the high signed marginal. -/
theorem OrderedObservationState.advance_bind_highLaw (s : State (D := D) (M := M)) (v : D)
    (hv : v ∉ s.observed) : (s.advance v hv).bind OrderedObservationState.highLaw = s.highLaw := by
  let _ := s.low_nonempty
  let _ := s.high_nonempty
  let f := fun h : ObservedFibre (M := M) s.observed s.high => boundedAbsAt h.1 v
  rw [OrderedObservationState.advance, PMF.bind_map]
  calc
    _ = (s.nextLaw v).bind (fun z => (uniformPosterior f z.2).map Subtype.val) := by
      apply bind_congr_support
      intro z hz
      simp only [Function.comp_def, dif_pos hz]
      let _ : Nonempty (ObservedFibre (M := M) (insert v s.observed)
        (Function.update s.high v z.2.1)) := (s.insertOfSupport v hv z hz).high_nonempty
      exact insertedSignedLaw_eq_posterior s.observed s.high v hv z.2
    _ = ((s.nextLaw v).map Prod.snd).bind
        (fun k => (uniformPosterior f k).map Subtype.val) := by rw [PMF.bind_map]; rfl
    _ = s.highLaw := by
      rw [(s.nextLaw_spec v).2.1]
      change ((PMF.uniformOfFintype (ObservedFibre (M := M) s.observed s.high)).map f).bind
        (fun k => (uniformPosterior f k).map Subtype.val) = s.highLaw
      rw [← PMF.map_bind, bind_uniformPosterior]
      rfl

/-- A site is selected from the retained history, not from an unrevealed
height. A stopped state is frozen. -/
def OrderedObservationState.step (chooseSite : State (D := D) (M := M) → Option D)
    (s : State (D := D) (M := M)) : PMF (State (D := D) (M := M)) :=
  match chooseSite s with
  | none => PMF.pure s
  | some v => if hv : v ∉ s.observed then s.advance v hv else PMF.pure s

lemma OrderedObservationState.step_bind_lowLaw (chooseSite : State (D := D) (M := M) → Option D)
    (s : State (D := D) (M := M)) : (s.step chooseSite).bind OrderedObservationState.lowLaw = s.lowLaw := by
  unfold OrderedObservationState.step
  split
  · exact PMF.pure_bind _ _
  · split
    · exact OrderedObservationState.advance_bind_lowLaw _ _ _
    · exact PMF.pure_bind _ _

lemma OrderedObservationState.step_bind_highLaw (chooseSite : State (D := D) (M := M) → Option D)
    (s : State (D := D) (M := M)) : (s.step chooseSite).bind OrderedObservationState.highLaw = s.highLaw := by
  unfold OrderedObservationState.step
  split
  · exact PMF.pure_bind _ _
  · split
    · exact OrderedObservationState.advance_bind_highLaw _ _ _
    · exact PMF.pure_bind _ _

/-- The actual finite recursive law on retained ordered observation histories. -/
def OrderedObservationState.run (chooseSite : State (D := D) (M := M) → Option D)
    (s : State (D := D) (M := M)) : ℕ → PMF (State (D := D) (M := M))
  | 0 => PMF.pure s
  | n+1 => (s.run chooseSite n).bind (OrderedObservationState.step chooseSite)

/-- No depth-dependent change of either marginal law. -/
theorem OrderedObservationState.run_bind_lowLaw (chooseSite : State (D := D) (M := M) → Option D)
    (s : State (D := D) (M := M)) (n : ℕ) :
    (s.run chooseSite n).bind OrderedObservationState.lowLaw = s.lowLaw := by
  induction n with
  | zero => exact PMF.pure_bind _ _
  | succ n ih =>
      rw [OrderedObservationState.run, PMF.bind_bind]
      simp_rw [OrderedObservationState.step_bind_lowLaw]
      exact ih

theorem OrderedObservationState.run_bind_highLaw (chooseSite : State (D := D) (M := M) → Option D)
    (s : State (D := D) (M := M)) (n : ℕ) :
    (s.run chooseSite n).bind OrderedObservationState.highLaw = s.highLaw := by
  induction n with
  | zero => exact PMF.pure_bind _ _
  | succ n ih =>
      rw [OrderedObservationState.run, PMF.bind_bind]
      simp_rw [OrderedObservationState.step_bind_highLaw]
      exact ih

end
end SquareIce.RaySpinka.ExactAbsoluteObservation
