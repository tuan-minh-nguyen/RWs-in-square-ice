import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import SquareIce.DCKMO.Strip.Boundary

/-!
# A uniform resampling estimate on a finite strip

We count the heights with a prescribed exterior and two prescribed
boundary rows at unit weights. Prescribing a reference column retains
a uniformly positive fraction of those heights. This is the finite
resampling estimate for the strip exhaustion of Duminil-Copin, Karrila,
Manolescu and Oulamara, Section 3.1, DOI 10.4171/JEMS/1436.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SquareIce.RaySpinkaGeneralHeight

namespace SquareIce.DCKMOStripBoundary

/-- A finite interval of columns in the horizontal strip. -/
abbrev stripRectangle (l r : ℤ) (n : ℕ) : Set (ℤ × ℤ) :=
  Set.Icc l r ×ˢ Set.Icc 0 (n : ℤ)

theorem stripRectangle_subset {l a b r : ℤ} (n : ℕ) (hl : l ≤ a) (hr : b ≤ r) :
    stripRectangle a b n ⊆ stripRectangle l r n :=
  fun _ hx => ⟨⟨hl.trans hx.1.1, hx.1.2.trans hr⟩, hx.2⟩

theorem stripRectangle_subset_stripFaces (l r : ℤ) (n : ℕ) :
    stripRectangle l r n ⊆ stripFaces n :=
  fun _ hx => ⟨Set.mem_univ _, hx.2⟩

/-- The rows and exterior faces fixed during resampling around column a. -/
def fixedStripBlockFaces {l r : ℤ} (n M : ℕ) (a : ℤ) : Set (stripRectangle l r n) :=
  {x | x.1 ∈ stripBoundary n ∨ 2 * ((M : ℤ) + n) + 1 ≤ |x.1.1 - a|}

/-- Heights agreeing with the exact values prescribed on the fixed faces. -/
def heightsWithTrace {D : Set (ℤ × ℤ)} (S : Set D) (f : D → ℤ) : Set (D → ℤ) :=
  {h | IsHeightOn D h ∧ (∀ x, h x ≡ x.1.1 + x.1.2 [ZMOD 2]) ∧ ∀ x ∈ S, h x = f x}

/-- With a bounded bottom row fixed, the admissible height set is finite. -/
theorem finite_heightsWithTrace_strip {l r : ℤ} {n M : ℕ}
    {S : Set (stripRectangle l r n)} {f : stripRectangle l r n → ℤ}
    (hfix : ∀ x, x.1.2 = 0 → x ∈ S)
    (hbottom : ∀ x, x.1.2 = 0 → |f x| ≤ (M : ℤ)) :
    Finite (heightsWithTrace S f) := by
  let D := stripRectangle l r n
  let V := Set.Icc (-((M : ℤ) + n)) ((M : ℤ) + n)
  let _ : Finite D := (Set.finite_Icc l r).prod (Set.finite_Icc (0 : ℤ) n)
  let _ : Finite V := Set.finite_Icc _ _
  have hb (h : heightsWithTrace S f) (x : D) : h.1 x ∈ V := by
    apply abs_le.mp
    apply abs_height_le_of_bounded_bottom h.2.1
    intro y hy
    rw [h.2.2.2 y (hfix y hy)]
    exact hbottom y hy
  exact Finite.of_injective (fun (h : heightsWithTrace S f) (x : D) => ⟨h.1 x, hb h x⟩)
    (fun _ _ e => Subtype.ext (funext fun x => congrArg Subtype.val (congrFun e x)))

/-- The height set with the boundary rows and the block exterior fixed.
All these heights have equal weight at square ice. -/
def fixedStripBlockHeights {l r : ℤ} (n M : ℕ) (a : ℤ)
    (f : stripRectangle l r n → ℤ) : Set (stripRectangle l r n → ℤ) :=
  heightsWithTrace (fixedStripBlockFaces n M a) f

private theorem stripBlock_free_card_le {l r a : ℤ} {n M : ℕ} :
    Nat.card ((fixedStripBlockFaces (l := l) (r := r) n M a)ᶜ :
      Set (stripRectangle l r n)) ≤ (4 * (M + n) + 1) * (n + 1) := by
  let U := (fixedStripBlockFaces (l := l) (r := r) n M a)ᶜ
  have hshift (x : U) : 0 ≤ x.1.1.1 - a + 2 * ((M : ℤ) + n) ∧
      x.1.1.1 - a + 2 * ((M : ℤ) + n) ≤ 4 * ((M : ℤ) + n) := by
    have hx : ¬ 2 * ((M : ℤ) + n) + 1 ≤ |x.1.1.1 - a| :=
      fun h => x.2 (Or.inr h)
    have hb := abs_le.mp (show |x.1.1.1 - a| ≤ 2 * ((M : ℤ) + n) by omega)
    constructor <;> omega
  let e (x : U) : Fin (4 * (M + n) + 1) × Fin (n + 1) :=
    (⟨(x.1.1.1 - a + 2 * ((M : ℤ) + n)).toNat, by have := hshift x; omega⟩,
      ⟨x.1.1.2.toNat, by have := x.1.2.2.1; have := x.1.2.2.2; omega⟩)
  have hi : Function.Injective e := by
    intro x y h
    have h₁ := congrArg (fun t : Fin (4 * (M + n) + 1) × Fin (n + 1) => t.1.val) h
    have h₂ := congrArg (fun t : Fin (4 * (M + n) + 1) × Fin (n + 1) => t.2.val) h
    change (x.1.1.1 - a + 2 * ((M : ℤ) + n)).toNat =
      (y.1.1.1 - a + 2 * ((M : ℤ) + n)).toNat at h₁
    change x.1.1.2.toNat = y.1.1.2.toNat at h₂
    have hx₁ := (hshift x).1
    have hy₁ := (hshift y).1
    have hx₂ := x.1.2.2.1
    have hy₂ := y.1.2.2.1
    exact Subtype.ext (Subtype.ext (Prod.ext (by omega) (by omega)))
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective e hi

/-- The conditional uniform probability of a reference column is bounded
below by a positive constant independent of the length of the strip.
The two boundary rows remain fixed throughout. -/
theorem stripBlock_reference_column_probability_lower {l r a : ℤ} {n M : ℕ}
    {f g : stripRectangle l r n → ℤ}
    (hf : IsHeightOn (stripRectangle l r n) f)
    (hg : IsHeightOn (stripRectangle l r n) g)
    (hfpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hgpar : ∀ x, g x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hrows : ∀ x, x.1 ∈ stripBoundary n → f x = g x)
    (hbottom : ∀ x, x.1.2 = 0 → |f x| ≤ (M : ℤ))
    (ha : a ∈ Set.Icc l r) :
    let A := fixedStripBlockHeights n M a f
    let C := {h : A // ∀ x, x.1.1 = a → h.1 x = g x}
    Finite A ∧ Nonempty C ∧
      (1 : ℝ) / ((2 * (M + n) + 1 : ℕ) : ℝ) ^ ((4 * (M + n) + 1) * (n + 1)) ≤
        (Nat.card C : ℝ) / (Nat.card A : ℝ) := by
  classical
  let D := stripRectangle l r n
  let A := fixedStripBlockHeights n M a f
  let U := (fixedStripBlockFaces (l := l) (r := r) n M a)ᶜ
  let C := {h : A // ∀ x, x.1.1 = a → h.1 x = g x}
  let m := M + n
  obtain ⟨H, hH, hHpar, hHfix, hHcolumn, _⟩ :=
    exists_strip_height_with_reference_column a hf hg hfpar hgpar hrows hbottom ha
  have hC : Nonempty C := ⟨⟨⟨H, hH, hHpar, hHfix⟩, hHcolumn⟩⟩
  have hbound (h : A) (x : D) : |h.1 x| ≤ (m : ℤ) := by
    change |h.1 x| ≤ ((M + n : ℕ) : ℤ)
    rw [Nat.cast_add]
    apply abs_height_le_of_bounded_bottom h.2.1 _ x
    intro y hy
    rw [h.2.2.2 y (Or.inl (Or.inl hy))]
    exact hbottom y hy
  let encode (h : A) (x : U) : Fin (2 * m + 1) :=
    ⟨(h.1 x.1 + (m : ℤ)).toNat, by have ht := (abs_le.mp (hbound h x.1)).2; omega⟩
  have hinj : Function.Injective encode := by
    intro p q hpq
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ fixedStripBlockFaces n M a
    · exact (p.2.2.2 x hx).trans (q.2.2.2 x hx).symm
    · let y : U := ⟨x, hx⟩
      have hv := congrArg Fin.val (congrFun hpq y)
      change (p.1 x + (m : ℤ)).toNat = (q.1 x + (m : ℤ)).toNat at hv
      have hp := (abs_le.mp (hbound p x)).1
      have hq := (abs_le.mp (hbound q x)).1
      omega
  have hfinD : D.Finite := (Set.finite_Icc l r).prod (Set.finite_Icc (0 : ℤ) n)
  let _ : Finite D := hfinD
  let _ : Finite A := Finite.of_injective encode hinj
  let _ : Finite C := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Nonempty C := hC
  let _ : Nonempty A := Nonempty.map Subtype.val hC
  have hc : Nat.card A ≤ (2 * m + 1) ^ ((4 * m + 1) * (n + 1)) := by
    have h := Nat.card_le_card_of_injective encode hinj
    rw [Nat.card_fun, Nat.card_fin] at h
    exact h.trans (Nat.pow_le_pow_right (by omega) stripBlock_free_card_le)
  have hc' : (Nat.card A : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ ((4 * m + 1) * (n + 1)) := by
    exact_mod_cast hc
  have hAp : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos (α := A)
  have hCp : (1 : ℝ) ≤ Nat.card C := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.card_pos (α := C)) : 1 ≤ Nat.card C)
  refine ⟨inferInstance, hC, ?_⟩
  exact (one_div_le_one_div_of_le hAp hc').trans (div_le_div_of_nonneg_right hCp hAp.le)

theorem stripRectangle_left_subset {l a r : ℤ} (n : ℕ) (ha : a ≤ r) :
    stripRectangle l a n ⊆ stripRectangle l r n :=
  stripRectangle_subset n le_rfl ha

theorem stripRectangle_right_subset {l a r : ℤ} (n : ℕ) (ha : l ≤ a) :
    stripRectangle a r n ⊆ stripRectangle l r n :=
  stripRectangle_subset n ha le_rfl

/-- Fixing a column identifies the exact uniform height support with
the product of the two supports on its sides. All fixed faces on each
side are retained, and the two sides agree on the shared column. -/
noncomputable def stripHeightEquiv_of_fixed_column {l a r : ℤ} {n : ℕ}
    (hl : l ≤ a) (hr : a ≤ r) (S : Set (stripRectangle l r n)) (f : stripRectangle l r n → ℤ)
    (hcolumn : ∀ x : stripRectangle l r n, x.1.1 = a → x ∈ S) :
    let left := Set.inclusion (stripRectangle_left_subset n hr)
    let right := Set.inclusion (stripRectangle_right_subset n hl)
    heightsWithTrace S f ≃
      (heightsWithTrace (left ⁻¹' S) (f ∘ left) × heightsWithTrace (right ⁻¹' S) (f ∘ right)) := by
  classical
  let D := stripRectangle l r n
  let L := stripRectangle l a n
  let R := stripRectangle a r n
  let left : L → D := Set.inclusion (stripRectangle_left_subset n hr)
  let right : R → D := Set.inclusion (stripRectangle_right_subset n hl)
  let A := heightsWithTrace S f
  let P := heightsWithTrace (left ⁻¹' S) (f ∘ left) × heightsWithTrace (right ⁻¹' S) (f ∘ right)
  let toLeft (x : D) (hx : x.1.1 ≤ a) : L := ⟨x.1, ⟨x.2.1.1, hx⟩, x.2.2⟩
  let toRight (x : D) (hx : a ≤ x.1.1) : R := ⟨x.1, ⟨hx, x.2.1.2⟩, x.2.2⟩
  let glue (g : P) (x : D) : ℤ :=
    if hx : x.1.1 ≤ a then g.1.1 (toLeft x hx) else g.2.1 (toRight x (by omega))
  have glueLeft (g : P) (x : L) : glue g (left x) = g.1.1 x := dif_pos x.2.1.2
  have glueRight (g : P) (x : R) : glue g (right x) = g.2.1 x := by
    have hx : a ≤ x.1.1 := x.2.1.1
    by_cases hle : x.1.1 ≤ a
    · have heq : (right x).1.1 = a := le_antisymm hle hx
      have hfix := hcolumn (right x) heq
      rw [show glue g (right x) = g.1.1 (toLeft (right x) hle) from dif_pos hle]
      exact (g.1.2.2.2 _ hfix).trans (g.2.2.2.2 x hfix).symm
    · exact dif_neg hle
  have hglue (g : P) : glue g ∈ A := by
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv
      by_cases hL : u.1.1 ≤ a ∧ v.1.1 ≤ a
      · have hu := glueLeft g (toLeft u hL.1)
        have hv := glueLeft g (toLeft v hL.2)
        change glue g u = _ at hu
        change glue g v = _ at hv
        rw [hu, hv]
        exact g.1.2.1 (v := toLeft u hL.1) (w := toLeft v hL.2) huv
      · have hstep : |u.1.1 - v.1.1| ≤ 1 := by
          simp only [ColoringAdjacent, east, north, Prod.ext_iff] at huv
          rw [abs_le]
          rcases huv with h | h | h | h <;> omega
        have hd := abs_le.mp hstep
        have huR : a ≤ u.1.1 := by omega
        have hvR : a ≤ v.1.1 := by omega
        have hu := glueRight g (toRight u huR)
        have hv := glueRight g (toRight v hvR)
        change glue g u = _ at hu
        change glue g v = _ at hv
        rw [hu, hv]
        exact g.2.2.1 (v := toRight u huR) (w := toRight v hvR) huv
    · intro x
      by_cases hlx : x.1.1 ≤ a
      · have he := glueLeft g (toLeft x hlx)
        change glue g x = _ at he
        rw [he]
        exact g.1.2.2.1 _
      · have he := glueRight g (toRight x (by omega))
        change glue g x = _ at he
        rw [he]
        exact g.2.2.2.1 _
    · intro x hx
      by_cases hlx : x.1.1 ≤ a
      · have he := glueLeft g (toLeft x hlx)
        change glue g x = _ at he
        rw [he]
        exact g.1.2.2.2 (toLeft x hlx) hx
      · have he := glueRight g (toRight x (by omega))
        change glue g x = _ at he
        rw [he]
        exact g.2.2.2.2 _ hx
  let restrict (h : A) : P :=
    (⟨h.1 ∘ left, fun {_ _} hxy => h.2.1 hxy, fun x => h.2.2.1 (left x),
        fun x hx => h.2.2.2 (left x) hx⟩,
      ⟨h.1 ∘ right, fun {_ _} hxy => h.2.1 hxy, fun x => h.2.2.1 (right x),
        fun x hx => h.2.2.2 (right x) hx⟩)
  refine ⟨restrict, fun g => ⟨glue g, hglue g⟩, ?_, ?_⟩
  · intro h
    apply Subtype.ext
    funext x
    by_cases hx : x.1.1 ≤ a
    · exact dif_pos hx
    · exact dif_neg hx
  · intro g
    exact Prod.ext (Subtype.ext (funext (glueLeft g))) (Subtype.ext (funext (glueRight g)))

end SquareIce.DCKMOStripBoundary
