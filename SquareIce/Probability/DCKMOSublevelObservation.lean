import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Observing a sublevel crossing

We record the heights on the starting set, the vertices reachable at the
chosen level, and their neighbours. These values determine whether the
reachable set meets the opposite side of a rectangle. With unit height
increments, the largest height recorded is one above the chosen level.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

variable {X : Type*}

/-- Reachability from the starting set through vertices of height at most
the given level. -/
inductive SublevelReach (G : SimpleGraph X) (A : Set X) (h : X → ℤ) (k : ℤ) : X → Prop
  | start {x : X} : x ∈ A → h x ≤ k → SublevelReach G A h k x
  | step {x y : X} : SublevelReach G A h k x → G.Adj x y → h y ≤ k → SublevelReach G A h k y

theorem SublevelReach.height_le {G : SimpleGraph X} {A : Set X} {h : X → ℤ} {k : ℤ}
    {x : X} (hx : SublevelReach G A h k x) : h x ≤ k := by
  cases hx with
  | start _ hle => exact hle
  | step _ _ hle => exact hle

theorem SublevelReach.exists_walk {G : SimpleGraph X} {A : Set X} {h : X → ℤ} {k : ℤ}
    {x : X} (hx : SublevelReach G A h k x) :
    ∃ a ∈ A, ∃ w : G.Walk a x, ∀ y ∈ w.support, h y ≤ k := by
  induction hx with
  | @start x hx hle =>
    exact ⟨x, hx, .nil, by simpa⟩
  | @step x y hx hxy hle ih =>
    obtain ⟨a, ha, w, hw⟩ := ih
    refine ⟨a, ha, w.append (.cons hxy .nil), fun v hv => ?_⟩
    rw [Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv
    · exact hw v hv
    · simp [Walk.support_cons, Walk.support_nil] at hv
      rcases hv with rfl | rfl
      · exact hx.height_le
      · exact hle

theorem SublevelReach.of_walk {G : SimpleGraph X} {A : Set X} {h : X → ℤ} {k : ℤ}
    {a x : X} (w : G.Walk a x) (hw : ∀ y ∈ w.support, h y ≤ k)
    (ha : SublevelReach G A h k a) : SublevelReach G A h k x := by
  induction w with
  | nil => exact ha
  | @cons a b c hab w ih =>
    have hmem (y : X) (hy : y ∈ w.support) : y ∈ (Walk.cons hab w).support :=
      List.mem_cons_of_mem _ hy
    exact ih (fun y hy => hw y (hmem y hy))
      (SublevelReach.step ha hab (hw b (hmem b w.start_mem_support)))

/-- The starting set, the vertices reached through the sublevel set,
and their neighbours. -/
def sublevelObservation (G : SimpleGraph X) (A : Set X) (h : X → ℤ) (k : ℤ) : Set X :=
  A ∪ {x | SublevelReach G A h k x} ∪ {y | ∃ x, SublevelReach G A h k x ∧ G.Adj x y}

/-- Unit increments bound all observed heights by one above the level,
provided the heights on the starting set are already below the level. -/
theorem sublevelObservation_height_le {G : SimpleGraph X} {A : Set X} {h : X → ℤ}
    {k : ℤ} (hA : ∀ x ∈ A, h x ≤ k)
    (hstep : ∀ {x y}, G.Adj x y → h y ≤ h x + 1)
    {y : X} (hy : y ∈ sublevelObservation G A h k) : h y ≤ k + 1 := by
  change (y ∈ A ∨ SublevelReach G A h k y) ∨
    (∃ x, SublevelReach G A h k x ∧ G.Adj x y) at hy
  rcases hy with hstart | ⟨x, hx, hxy⟩
  · rcases hstart with hy | hy
    · exact (hA y hy).trans (by omega)
    · exact (SublevelReach.height_le hy).trans (by omega)
  · exact (hstep hxy).trans (add_le_add_left hx.height_le 1)

/-- Agreement at every observed vertex determines the entire reached set. -/
theorem sublevelReach_iff_of_agree_on_observation {G : SimpleGraph X}
    {A : Set X} {h g : X → ℤ} {k : ℤ}
    (hag : ∀ x ∈ sublevelObservation G A h k, g x = h x) (x : X) :
    SublevelReach G A h k x ↔ SublevelReach G A g k x := by
  constructor
  · intro hx
    induction hx with
    | @start x hx hle =>
      exact .start hx ((hag x (Or.inl (Or.inl hx))).trans_le hle)
    | @step x y hx hxy hle ih =>
      exact .step ih hxy ((hag y (Or.inr ⟨x, hx, hxy⟩)).trans_le hle)
  · intro hx
    induction hx with
    | @start x hx hle =>
      exact .start hx ((hag x (Or.inl (Or.inl hx))).symm.trans_le hle)
    | @step x y _ hxy hle ih =>
      exact .step ih hxy ((hag y (Or.inr ⟨x, ih, hxy⟩)).symm.trans_le hle)

theorem sublevelObservation_eq_of_agree {G : SimpleGraph X}
    {A : Set X} {h g : X → ℤ} {k : ℤ}
    (hag : ∀ x ∈ sublevelObservation G A h k, g x = h x) :
    sublevelObservation G A g k = sublevelObservation G A h k := by
  ext y
  simp only [sublevelObservation, mem_union, mem_ofPred_eq]
  simp only [← sublevelReach_iff_of_agree_on_observation hag]

/-- The exact observed values, with no value recorded at other vertices. -/
noncomputable def sublevelObservationValues (G : SimpleGraph X) (A : Set X)
    (h : X → ℤ) (k : ℤ) (x : X) : Option ℤ := by
  classical
  exact if x ∈ sublevelObservation G A h k then some (h x) else none

theorem sublevelObservationValues_eq_iff {G : SimpleGraph X}
    {A : Set X} {h g : X → ℤ} {k : ℤ} :
    sublevelObservationValues G A g k = sublevelObservationValues G A h k ↔
      ∀ x ∈ sublevelObservation G A h k, g x = h x := by
  classical
  constructor
  · intro he x hx
    have hval := congrFun he x
    by_cases hxg : x ∈ sublevelObservation G A g k
    · simpa only [sublevelObservationValues, if_pos hxg, if_pos hx, Option.some.injEq] using hval
    · simp only [sublevelObservationValues, if_neg hxg, if_pos hx, reduceCtorEq] at hval
  · intro hag
    have he := sublevelObservation_eq_of_agree hag
    funext x
    by_cases hx : x ∈ sublevelObservation G A h k
    · simp only [sublevelObservationValues, he, if_pos hx, hag x hx]
    · simp only [sublevelObservationValues, he, if_neg hx]

end SquareIce.RaySpinka.DCKMOBoundaryPushing
