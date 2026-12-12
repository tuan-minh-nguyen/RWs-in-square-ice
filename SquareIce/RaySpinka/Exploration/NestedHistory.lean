import SquareIce.RaySpinka.Exploration.NestedAgreement

set_option warningAsError true

/-!
# Retained domains in the alternating exploration

In Ray–Spinka, §4.2, Steps 1–3, we first search in the larger height
inside the smaller domain. In each subsequent round we search in the
smaller height and then in the larger height. We stop on failure or
when these last two searches select the same domain.
-/

open SquareIce InfiniteVolume
namespace SquareIce.RaySpinka.NestedHistory

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight NestedSearch MaximalDomainSelectionFibre

noncomputable section
variable {D E F : Finset Lattice} {a : Lattice}

inductive Stage (a : Lattice) where
  | failed
  | pending (F : Finset Lattice) (hF : FiniteSimplyConnected F) (ha : a ∉ F)
  | common (I : Finset Lattice)

def Stage.domain : Stage a → Option (Finset Lattice)
  | .failed => none
  | .pending F _ _ => some F
  | .common I => some I

def Stage.met : Stage a → Prop
  | .common _ => True
  | _ => False

def select (root : Lattice) (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (x : Height01 D) (next : ∀ G, FiniteSimplyConnected G → a ∉ G → Stage a) : Stage a :=
  match hx : search root hF ha x with
  | none => .failed
  | some G =>
    next G (largestActual_some hF ha hx).1.2.2.1
      (fun hv => ha ((largestActual_some hF ha hx).1.1 hv))

theorem select_of_some {root : Lattice} {hF : FiniteSimplyConnected F} {ha : a ∉ F}
    {x : Height01 D} {G : Finset Lattice} (hG : FiniteSimplyConnected G) (haG : a ∉ G)
    (hx : search root hF ha x = some G) (next : ∀ I, FiniteSimplyConnected I → a ∉ I → Stage a) :
    select root hF ha x next = next G hG haG := by
  rw [select]
  split
  next h => rw [hx] at h; contradiction
  next _ h => cases Option.some.inj (hx.symm.trans h); rfl

def advance (root : Lattice) (x : Height01 D) (y : Height01 E) : Stage a → Stage a
  | .failed => .failed
  | .common I => .common I
  | .pending _ hF ha =>
    select root hF ha y fun G hG haG =>
      select root hG haG x fun H hH haH =>
        if H = G then .common H else .pending H hH haH

/-- The exploration started at a specified stage, including the current stage. -/
def walk (root : Lattice) (x : Height01 D) (y : Height01 E) (s : Stage a) : ℕ → Stage a
  | 0 => s
  | i + 1 => walk root x y (advance root x y s) i

theorem walk_succ (root : Lattice) (x : Height01 D) (y : Height01 E) (s : Stage a) (i : ℕ) :
    walk root x y s (i + 1) = advance root x y (walk root x y s i) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => exact ih (advance root x y s)

theorem select_of_none {root : Lattice} {hF : FiniteSimplyConnected F} {ha : a ∉ F}
    {x : Height01 D} (hx : search root hF ha x = none)
    (next : ∀ I, FiniteSimplyConnected I → a ∉ I → Stage a) :
    select root hF ha x next = .failed := by
  rw [select]
  split
  · rfl
  next _ h => rw [hx] at h; contradiction

variable (root : Lattice) (hE : FiniteSimplyConnected E) (ha : a ∉ E)
    (x : Height01 D) (y : Height01 E)

def stage : ℕ → Stage a
  | 0 => .pending E hE ha
  | 1 => select root hE ha x Stage.pending
  | i + 2 => advance root x y (stage (i + 1))

theorem stage_after_first :
    (fun i => stage root hE ha x y (i + 1)) =
      walk root x y (select root hE ha x Stage.pending) := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => rw [stage, walk_succ, ih]

/-- At time zero we retain the smaller domain. At time one we retain
the first selection in the larger height. We then record one pair of
searches at each time. -/
def retained (i : ℕ) : Option (Finset Lattice) := (stage root hE ha x y i).domain

/-- Once we find a common domain we retain it at every later time. -/
def success (i : ℕ) : Prop := (stage root hE ha x y i).met

theorem initial : retained root hE ha x y 0 = some E := rfl

theorem first : retained root hE ha x y 1 = search root hE ha x := by
  unfold retained
  rw [stage, select]
  split
  next h => exact h.symm
  next _ h => exact h.symm

/-- On a live domain we retain the second selection. We have success
in this round precisely when the two selected domains coincide. -/
theorem pair_of_searches (i : ℕ) {G H : Finset Lattice}
    {hF : FiniteSimplyConnected F} {haF : a ∉ F}
    {hG : FiniteSimplyConnected G} {haG : a ∉ G}
    (hI : retained root hE ha x y (i + 1) = some F)
    (hs : ¬ success root hE ha x y (i + 1))
    (hy : search root hF haF y = some G) (hx : search root hG haG x = some H) :
    retained root hE ha x y (i + 2) = some H ∧ (success root hE ha x y (i + 2) ↔ H = G) := by
  have h : stage root hE ha x y (i + 1) = .pending F hF haF := by
    unfold retained at hI
    unfold success at hs
    generalize stage root hE ha x y (i + 1) = s at hI hs ⊢
    cases s with
    | failed => cases hI
    | common => exact (hs trivial).elim
    | pending => cases Option.some.inj hI; rfl
  have hH := (largestActual_some hG haG hx).1
  unfold retained success
  rw [stage, h, advance, select_of_some hG haG hy,
    select_of_some hH.2.2.1 (fun hv => haG (hH.1 hv)) hx]
  split
  next heq => exact ⟨rfl, iff_of_true trivial heq⟩
  next hne => exact ⟨rfl, iff_of_false id hne⟩

private theorem advance_nested (s : Stage a) (I : Finset Lattice)
    (hI : (advance root x y s).domain = some I) :
    ∃ F, s.domain = some F ∧ I ⊆ F := by
  cases s with
  | failed => cases hI
  | common G => exact ⟨I, hI, Finset.Subset.refl I⟩
  | pending F hF haF =>
    rw [advance, select] at hI
    split at hI
    · cases hI
    next G hy =>
      have hG := (largestActual_some hF haF hy).1
      rw [select] at hI
      split at hI
      · cases hI
      next H hx =>
        have hH := (largestActual_some hG.2.2.1 (fun hv => haF (hG.1 hv)) hx).1
        split at hI <;> cases Option.some.inj hI <;> exact ⟨F, rfl, hH.1.trans hG.1⟩

theorem nested (i : ℕ) (I : Finset Lattice) (hI : retained root hE ha x y (i + 1) = some I) :
    ∃ F, retained root hE ha x y i = some F ∧ I ⊆ F := by
  cases i with
  | zero =>
    rw [first] at hI
    exact ⟨E, rfl, (largestActual_some hE ha hI).1.1⟩
  | succ i =>
    exact advance_nested root x y (stage root hE ha x y (i + 1)) I hI

theorem failed (i : ℕ) (h : retained root hE ha x y i = none) :
    retained root hE ha x y (i + 1) = none := by
  cases hr : retained root hE ha x y (i + 1) with
  | none => rfl
  | some I =>
    obtain ⟨F, hF, _⟩ := nested root hE ha x y i I hr
    rw [h] at hF
    contradiction

theorem stopped (i : ℕ) (hs : success root hE ha x y i) :
    success root hE ha x y (i + 1) ∧
      retained root hE ha x y (i + 1) = retained root hE ha x y i := by
  cases i with
  | zero => exact False.elim hs
  | succ i =>
    have heq : stage root hE ha x y (i + 2) = stage root hE ha x y (i + 1) := by
      rw [stage]
      unfold success at hs
      generalize stage root hE ha x y (i + 1) = s at hs ⊢
      cases s <;> first | rfl | exact False.elim hs
    unfold retained success
    rw [heq]
    exact ⟨hs, rfl⟩

private def found (I : Finset Lattice) : Prop :=
  ∃ G, search root hE ha x = some G ∧
    ∃ (hG : FiniteSimplyConnected G) (haG : a ∉ G), Meets root a hG haG x y I

private def valid : Stage a → Prop
  | .failed => True
  | .common I => found root hE ha x y I
  | .pending _ hF haF => ∀ I, Meets root a hF haF x y I → found root hE ha x y I

private theorem advance_valid (s : Stage a) (h : valid root hE ha x y s) :
    valid root hE ha x y (advance root x y s) := by
  cases s with
  | failed | common => exact h
  | pending F hF haF =>
    rw [advance, select]
    split
    · trivial
    next G hy =>
      have hG := (largestActual_some hF haF hy).1
      rw [select]
      split
      · trivial
      next H hx =>
        split
        next heq =>
          subst H
          exact h G (.common hy hx)
        next hne =>
          have hH := (largestActual_some hG.2.2.1 (fun hv => haF (hG.1 hv)) hx).1
          have hlt : H ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hH.1, hne⟩
          exact fun I m => h I (.restart hy hx hlt m)

private theorem stage_valid (i : ℕ) : valid root hE ha x y (stage root hE ha x y (i + 1)) := by
  induction i with
  | zero =>
    rw [stage, select]
    split
    · trivial
    next G hx =>
      have hG := (largestActual_some hE ha hx).1
      exact fun _ m => ⟨G, hx, hG.2.2.1, fun hv => ha (hG.1 hv), m⟩
  | succ i ih => exact advance_valid root hE ha x y _ ih

/-- Upon success the original two signed fields meet in the retained
domain after the first selection in the larger field. -/
theorem meets_of_success (i : ℕ) (I : Finset Lattice) (hs : success root hE ha x y i)
    (hI : retained root hE ha x y i = some I) :
    ∃ G, search root hE ha x = some G ∧
      ∃ (hG : FiniteSimplyConnected G) (haG : a ∉ G), Meets root a hG haG x y I := by
  cases i with
  | zero => exact False.elim hs
  | succ i =>
    have h := stage_valid root hE ha x y i
    unfold success at hs
    unfold retained at hI
    generalize stage root hE ha x y (i + 1) = s at h hs hI
    cases s with
    | failed | pending => exact False.elim hs
    | common G =>
      cases Option.some.inj hI
      exact h

end
end SquareIce.RaySpinka.NestedHistory
