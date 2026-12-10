import SquareIce.Probability.DCKMOStripBlock

/-!
# Restriction with a fixed exterior and boundary

At square ice, an exact exterior and boundary trace leaves one equally
weighted completion for each admissible height in the interior domain.
We use the restriction and pasting bijection in the strip exhaustion and
in the spatial Markov property of DCKMO Proposition 2.1
(DOI 10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open Set SquareIce.RaySpinkaGeneralHeight

namespace SquareIce.DCKMOStripBoundary

variable {D U : Set (ℤ × ℤ)}

/-- Replace the height on the inner domain, keeping the exterior. -/
noncomputable def pasteHeight (f : U → ℤ) (g : D → ℤ) (x : U) : ℤ := by
  classical
  exact if hx : x.1 ∈ D then g ⟨x.1, hx⟩ else f x

@[simp] theorem pasteHeight_apply_inside (hDU : D ⊆ U) (f : U → ℤ) (g : D → ℤ) (x : D) :
    pasteHeight f g (Set.inclusion hDU x) = g x := by
  classical
  exact dif_pos x.2

@[simp] theorem pasteHeight_apply_outside (f : U → ℤ) (g : D → ℤ) (x : U) (hx : x.1 ∉ D) :
    pasteHeight f g x = f x := by
  classical
  exact dif_neg hx

/-- We can paste exact heights along any trace containing the inner
endpoint of each edge to the exterior. -/
theorem pasteHeight_valid (hDU : D ⊆ U) (B : Set D)
    (hsep : ∀ (x : D) (y : U), y.1 ∉ D → ColoringAdjacent x.1 y.1 → x ∈ B)
    {f : U → ℤ} {g : D → ℤ} (hf : IsHeightOn U f) (hg : IsHeightOn D g)
    (hfp : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2]) (hgp : ∀ x, g x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hfix : ∀ x ∈ B, g x = f (Set.inclusion hDU x)) :
    IsHeightOn U (pasteHeight f g) ∧
      ∀ x, pasteHeight f g x ≡ x.1.1 + x.1.2 [ZMOD 2] := by
  constructor
  · intro x y hxy
    by_cases hx : x.1 ∈ D <;> by_cases hy : y.1 ∈ D
    · rw [show x = Set.inclusion hDU ⟨x.1, hx⟩ from rfl,
        show y = Set.inclusion hDU ⟨y.1, hy⟩ from rfl]
      simpa only [pasteHeight_apply_inside] using hg (v := ⟨x.1, hx⟩) (w := ⟨y.1, hy⟩) hxy
    · rw [show x = Set.inclusion hDU ⟨x.1, hx⟩ from rfl, pasteHeight_apply_inside,
        pasteHeight_apply_outside f g y hy, hfix _ (hsep ⟨x.1, hx⟩ y hy hxy)]
      exact hf hxy
    · have hyx : ColoringAdjacent y.1 x.1 := (show latticeGraph.Adj x.1 y.1 from hxy).symm
      rw [show y = Set.inclusion hDU ⟨y.1, hy⟩ from rfl, pasteHeight_apply_inside,
        pasteHeight_apply_outside f g x hx, hfix _ (hsep ⟨y.1, hy⟩ x hx hyx)]
      exact hf hxy
    · rw [pasteHeight_apply_outside f g x hx, pasteHeight_apply_outside f g y hy]
      exact hf hxy
  · intro x
    by_cases hx : x.1 ∈ D
    · rw [show x = Set.inclusion hDU ⟨x.1, hx⟩ from rfl, pasteHeight_apply_inside]
      exact hgp ⟨x.1, hx⟩
    · rw [pasteHeight_apply_outside f g x hx]
      exact hfp x

/-- The observed faces consist of the exterior and the retained trace. -/
def heightTraceExterior (hDU : D ⊆ U) (B : Set D) : Set U :=
  {x | x.1 ∉ D} ∪ Set.inclusion hDU '' B

/-- Restriction to a domain before and after pasting are inverse operations
on heights with a fixed exterior and the prescribed trace. -/
noncomputable def heightTraceFibreEquiv (hDU : D ⊆ U) (B : Set D)
    (hsep : ∀ (x : D) (y : U), y.1 ∉ D → ColoringAdjacent x.1 y.1 → x ∈ B)
    {S : Set U} {f : U → ℤ}
    (hfixed : ∀ x : D, Set.inclusion hDU x ∈ S → x ∈ B)
    (p : heightsWithTrace S f) :
    let X := heightTraceExterior hDU B
    {q : heightsWithTrace S f // X.domRestrict q.1 = X.domRestrict p.1} ≃
      heightsWithTrace B (restrictToSubset hDU p.1) := by
  intro X
  let i := Set.inclusion hDU
  let A := heightsWithTrace B (restrictToSubset hDU p.1)
  let F := {q : heightsWithTrace S f // X.domRestrict q.1 = X.domRestrict p.1}
  let read (q : F) : A :=
    ⟨restrictToSubset hDU q.1.1, isHeightOn_restrict hDU q.1.2.1, fun x => q.1.2.2.1 (i x),
      fun x hx => congrFun q.2 ⟨i x, Or.inr ⟨x, hx, rfl⟩⟩⟩
  let write (q : A) : F := by
    have h := pasteHeight_valid hDU B hsep p.2.1 q.2.1 p.2.2.1 q.2.2.1 q.2.2.2
    have htrace (x : U) (hx : x ∈ X) : pasteHeight p.1 q.1 x = p.1 x := by
      rcases hx with hx | ⟨y, hy, rfl⟩
      · exact pasteHeight_apply_outside p.1 q.1 _ hx
      · rw [pasteHeight_apply_inside]
        exact q.2.2.2 _ hy
    refine ⟨⟨pasteHeight p.1 q.1, h.1, h.2, ?_⟩, funext fun x => htrace x.1 x.2⟩
    intro x hx
    rw [← p.2.2.2 x hx]
    apply htrace
    by_cases hxD : x.1 ∈ D
    · exact Or.inr ⟨⟨x.1, hxD⟩, hfixed ⟨x.1, hxD⟩ hx, rfl⟩
    · exact Or.inl hxD
  refine ⟨read, write, ?_, ?_⟩
  · intro q
    apply Subtype.ext (Subtype.ext (funext fun x => ?_))
    change pasteHeight p.1 (read q).1 x = q.1.1 x
    by_cases hx : x.1 ∈ D
    · rw [show x = i ⟨x.1, hx⟩ from rfl, pasteHeight_apply_inside]
      rfl
    · rw [pasteHeight_apply_outside _ _ _ hx]
      exact (congrFun q.2 ⟨x, Or.inl hx⟩).symm
  · intro q
    exact Subtype.ext (funext (pasteHeight_apply_inside hDU p.1 q.1))

end SquareIce.DCKMOStripBoundary
