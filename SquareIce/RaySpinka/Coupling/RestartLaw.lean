import SquareIce.RaySpinka.Exploration.NestedHistory

set_option warningAsError true

/-!
# Laws of the exploration after a restart

In Ray–Spinka, §4.2, we condition on the two signed exteriors. On distinct
domains the translated heights have uniform marginals on the new domains.
We keep this fact through averaging over the observations. In particular,
we do not require independence of the two new heights.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.NestedHistory

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight EvenDomainPadding NestedSearch MaximalDomainSelectionFibre
open ExactAbsoluteObservation

noncomputable section

variable {a root : Lattice} {D E F G H U : Finset Lattice}

/-- A path from the beginning of a pair of searches. -/
def path (root : Lattice) (hF : FiniteSimplyConnected F) (ha : a ∉ F)
    (z : Height01 D × Height01 E) : ℕ → Stage a :=
  walk root z.1 z.2 (.pending F hF ha)

/-- The path after discarding its first stage. -/
def tail (w : ℕ → Stage a) (i : ℕ) := w (i + 1)

/-- We keep an upper bound U on both current domains. After the next pair
of searches we can take the old smaller domain F as this upper bound. -/
inductive RestartLaw (root a : Lattice) : Finset Lattice → PMF (ℕ → Stage a) → Prop where
  | failed {U : Finset Lattice} : RestartLaw root a U (PMF.pure (fun _ => .failed))
  | common {U I : Finset Lattice} : RestartLaw root a U (PMF.pure (fun _ => .common I))
  | mix {U : Finset Lattice} {X : Type} (p : PMF X) (q : X → PMF (ℕ → Stage a))
      (h : ∀ x ∈ p.support, RestartLaw root a U (q x)) :
      RestartLaw root a U (p.bind q)
  | pair {U F E : Finset Lattice} [Fintype (Height01 F)] [Nonempty (Height01 F)]
      [Fintype (Height01 E)] [Nonempty (Height01 E)]
      {hF : FiniteSimplyConnected F} {ha : a ∉ F}
      (hFE : F ⊆ E) (hEU : E ⊆ U) (heF : EvenBoundary F) (heE : EvenBoundary E)
      (hE : FiniteSimplyConnected E) (p : PMF (Height01 F × Height01 E))
      (hl : p.map Prod.fst = PMF.uniformOfFintype (Height01 F))
      (hr : p.map Prod.snd = PMF.uniformOfFintype (Height01 E))
      (run : ∀ z ∈ p.support, Run root a hF ha z.1 z.2)
      (next : RestartLaw root a F (p.map (tail ∘ path root hF ha))) :
      RestartLaw root a U (p.map (path root hF ha))

theorem map_eq {X Y : Type} {f g : X → Y} (p : PMF X)
    (h : ∀ x ∈ p.support, f x = g x) : p.map f = p.map g := by
  exact bind_congr_support p _ _ fun x hx => congrArg PMF.pure (h x hx)

theorem RestartLaw.average {X Y : Type} {f : Y → ℕ → Stage a}
    (p : PMF X) (q : X → PMF Y) (h : ∀ x ∈ p.support, RestartLaw root a U ((q x).map f)) :
    RestartLaw root a U ((p.bind q).map f) := by
  rw [PMF.map_bind]
  exact .mix _ _ h

theorem RestartLaw.constant {X : Type} {f : X → ℕ → Stage a} {p : PMF X}
    {w : ℕ → Stage a} (h : ∀ x ∈ p.support, f x = w)
    (hw : RestartLaw root a U (PMF.pure w)) : RestartLaw root a U (p.map f) := by
  rw [map_eq (g := Function.const X w) p h, PMF.map_const]
  exact hw

theorem walk_failed (root : Lattice) (x : Height01 D) (y : Height01 E) :
    walk root x y (.failed : Stage a) = fun _ => .failed := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem walk_common (root : Lattice) (x : Height01 D) (y : Height01 E) (I : Finset Lattice) :
    walk root x y (.common I : Stage a) = fun _ => .common I := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => exact ih

variable {hF : FiniteSimplyConnected F} {ha : a ∉ F}
    {x : Height01 D} {y : Height01 E}

theorem path_noOuter (hy : search root hF ha y = none) :
    tail (path root hF ha (x,y)) = fun _ => .failed := by
  change walk root x y (advance root x y (.pending F hF ha)) = _
  rw [advance, select_of_none hy, walk_failed]

theorem path_noInner {hG : FiniteSimplyConnected G} {haG : a ∉ G}
    (hy : search root hF ha y = some G) (hx : search root hG haG x = none) :
    tail (path root hF ha (x,y)) = fun _ => .failed := by
  change walk root x y (advance root x y (.pending F hF ha)) = _
  rw [advance, select_of_some hG haG hy, select_of_none hx, walk_failed]

theorem path_common {hG : FiniteSimplyConnected G} {haG : a ∉ G}
    (hy : search root hF ha y = some G) (hx : search root hG haG x = some G) :
    tail (path root hF ha (x,y)) = fun _ => .common G := by
  change walk root x y (advance root x y (.pending F hF ha)) = _
  rw [advance, select_of_some hG haG hy, select_of_some hG haG hx, if_pos rfl, walk_common]

theorem path_restart {hG : FiniteSimplyConnected G} {haG : a ∉ G}
    (hy : search root hF ha y = some G) (hx : search root hG haG x = some H)
    (hlt : H ⊂ G) (hH : FiniteSimplyConnected H) (haH : a ∉ H) :
    tail (path root hF ha (x,y)) = path root hH haH (x,y) := by
  change walk root x y (advance root x y (.pending F hF ha)) = _
  rw [advance, select_of_some hG haG hy, select_of_some hH haH hx,
    if_neg (Finset.ssubset_iff_subset_ne.mp hlt).2]
  rfl

/-- Subtracting the two multiples of six preserves the entire future path. -/
theorem path_shift {u : Height01 G} {w : Height01 H}
    (hFD : F ⊆ D) (hFE : F ⊆ E) (hFG : F ⊆ G) (hFH : F ⊆ H)
    (hl : Shift x u) (hr : Shift y w) :
    path root hF ha (x,y) = path root hF ha (u,w) := by
  funext i
  induction i generalizing F with
  | zero => rfl
  | succ i ih =>
    change tail (path root hF ha (x,y)) i = tail (path root hF ha (u,w)) i
    have he := hr.search_eq hFE hFH root hF ha
    cases hy : search root hF ha y with
    | none => rw [path_noOuter hy, path_noOuter (he.trans hy)]
    | some A =>
      have hadm := (largestActual_some hF ha hy).1
      have hA := hadm.2.2.1
      have haA : a ∉ A := fun hv => ha (hadm.1 hv)
      have he' := hl.search_eq (hadm.1.trans hFD) (hadm.1.trans hFG) root hA haA
      cases hx : search root hA haA x with
      | none => rw [path_noInner hy hx, path_noInner (he.trans hy) (he'.trans hx)]
      | some B =>
        by_cases h : B = A
        · subst B
          rw [path_common hy hx, path_common (he.trans hy) (he'.trans hx)]
        have hb := (largestActual_some hA haA hx).1
        have lt := Finset.ssubset_iff_subset_ne.mpr ⟨hb.1, h⟩
        have haB : a ∉ B := fun hv => haA (hb.1 hv)
        have sub := hb.1.trans hadm.1
        rw [path_restart hy hx lt hb.2.2.1 haB,
          path_restart (he.trans hy) (he'.trans hx) lt hb.2.2.1 haB]
        exact ih (sub.trans hFD) (sub.trans hFE) (sub.trans hFG) (sub.trans hFH)

theorem self_shift (u : Height01 F) : Shift u u := by
  refine ⟨0, fun v => ?_⟩
  rw [extendHeight, dif_pos v.2, mul_zero, add_zero]

end
end SquareIce.RaySpinka.NestedHistory
