import Mathlib.Algebra.BigOperators.Ring.Finset
import SquareIce.DCKMO.Strip.Exchange

/-!
# Uniform comparison of finite strip laws

We compare two exact uniform laws by counting pairs. Disjoint resampling
blocks give a geometric bound for the event that no column in either
sample agrees simultaneously with the reference height.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SquareIce.RaySpinkaGeneralHeight
open scoped BigOperators

namespace SquareIce.DCKMOStripBoundary

/-- The mass of an event under the uniform law on a nonempty finite set. -/
noncomputable def finiteUniformMass {α : Type*} [Finite α] [Nonempty α]
    (A : α → Prop) : ℝ :=
  (Nat.card {x : α // A x} : ℝ) / (Nat.card α : ℝ)

/-- The reciprocal of the bound on the number of admissible block fillings. -/
noncomputable def stripReferenceMass (n M : ℕ) : ℝ :=
  1 / ((2 * (M + n) + 1 : ℕ) : ℝ) ^ ((4 * (M + n) + 1) * (n + 1))

theorem stripReferenceMass_pos (n M : ℕ) : 0 < stripReferenceMass n M := by
  unfold stripReferenceMass
  positivity

theorem stripReferenceMass_le_one (n M : ℕ) : stripReferenceMass n M ≤ 1 := by
  unfold stripReferenceMass
  apply (div_le_one (by positivity)).mpr
  exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ 2 * (M + n) + 1 by omega))

private theorem card_split {α : Type*} [Finite α] (A B : α → Prop) :
    Nat.card {x // A x ∧ B x} + Nat.card {x // A x ∧ ¬ B x} = Nat.card {x // A x} := by
  classical
  let X := {x // A x}
  let Q (x : X) := B x.1
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite {x // Q x}
  let _ := Fintype.ofFinite {x // ¬ Q x}
  have h := Fintype.card_subtype_compl Q
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
  change Nat.card {x : X // ¬ B x.1} = Nat.card X - Nat.card {x : X // B x.1} at h
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter A B),
    ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter A (fun x => ¬ B x)), h]
  exact Nat.add_sub_of_le (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

private theorem cast_card_fibres {α β : Type*} [Finite α] [Fintype β] (f : α → β) (P : α → Prop) :
    (Nat.card {x // P x} : ℝ) = ∑ b, (Nat.card {x // f x = b ∧ P x} : ℝ) := by
  classical
  let γ (b : β) := {x // f x = b ∧ P x}
  let _ (b : β) : Fintype (γ b) := Fintype.ofFinite _
  let e (b : β) : {x : {x // P x} // f x.1 = b} ≃ γ b :=
    (Equiv.subtypeSubtypeEquivSubtypeInter P (fun x => f x = b)).trans
      (Equiv.subtypeEquivRight fun _ => and_comm)
  rw [← Nat.card_congr ((Equiv.sigmaCongrRight e).symm.trans (Equiv.sigmaFiberEquiv _)),
    Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [Nat.card_eq_fintype_card]

private theorem cast_card_le_of_trace {α β : Type*} [Finite α] (trace : α → β)
    (A C : α → Prop) (c : ℝ) (hA : ∀ x y, trace x = trace y → (A x ↔ A y))
    (hfibre : ∀ x : α,
      (Nat.card {y // trace y = trace x ∧ C y} : ℝ) ≤
        c * (Nat.card {y // trace y = trace x} : ℝ)) :
    (Nat.card {x // A x ∧ C x} : ℝ) ≤ c * (Nat.card {x // A x} : ℝ) := by
  classical
  let τ := Set.rangeFactorization trace
  let _ := Fintype.ofFinite (Set.range trace)
  rw [cast_card_fibres τ (fun x => A x ∧ C x), cast_card_fibres τ A, Finset.mul_sum]
  apply Finset.sum_le_sum
  rintro ⟨b, x, rfl⟩ _
  have hτ (y : α) : τ y = τ x ↔ trace y = trace x :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  change (Nat.card {y // τ y = τ x ∧ A y ∧ C y} : ℝ) ≤
    c * (Nat.card {y // τ y = τ x ∧ A y} : ℝ)
  by_cases hx : A x
  · have e₁ : {y // τ y = τ x ∧ A y ∧ C y} ≃ {y // trace y = trace x ∧ C y} :=
      Equiv.subtypeEquivRight fun y => by
        rw [hτ]; exact and_congr_right (fun h => and_iff_right ((hA y x h).mpr hx))
    have e₂ : {y // τ y = τ x ∧ A y} ≃ {y // trace y = trace x} :=
      Equiv.subtypeEquivRight fun y => by
        rw [hτ]; exact and_iff_left_of_imp (fun h => (hA y x h).mpr hx)
    rw [Nat.card_congr e₁, Nat.card_congr e₂]
    exact hfibre x
  · have h₁ : IsEmpty {y // τ y = τ x ∧ A y ∧ C y} :=
      ⟨fun y => hx ((hA y.1 x ((hτ y.1).mp y.2.1)).mp y.2.2.1)⟩
    have h₂ : IsEmpty {y // τ y = τ x ∧ A y} :=
      ⟨fun y => hx ((hA y.1 x ((hτ y.1).mp y.2.1)).mp y.2.2)⟩
    simp

private theorem card_miss_le_pow {α : Type*} [Finite α] {I : Finset ℤ} {C : ℤ → α → Prop}
    {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ i ∈ I, ∀ J ⊆ I, i ∉ J →
      (Nat.card {x // (∀ j ∈ J, C j x) ∧ C i x} : ℝ) ≤
        c * (Nat.card {x // ∀ j ∈ J, C j x} : ℝ)) :
    (Nat.card {x // ∀ i ∈ I, C i x} : ℝ) ≤ c ^ I.card * Nat.card α := by
  classical
  suffices h : ∀ J ⊆ I, (Nat.card {x // ∀ i ∈ J, C i x} : ℝ) ≤ c ^ J.card * Nat.card α from
    h I Finset.Subset.rfl
  intro J
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
    intro hJ
    have hiI := hJ (Finset.mem_insert_self _ _)
    have hJI := (Finset.subset_insert _ _).trans hJ
    have e := Equiv.subtypeEquivRight fun x => show
        (∀ k ∈ insert i J, C k x) ↔ (∀ j ∈ J, C j x) ∧ C i x by
      simp only [Finset.forall_mem_insert, and_comm]
    rw [Nat.card_congr e, Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (hstep i hiI J hJI hi).trans (mul_le_mul_of_nonneg_left (ih hJI) hc)

private theorem card_union_le {α : Type*} [Finite α] (A B : α → Prop) :
    Nat.card {x // A x ∨ B x} ≤ Nat.card {x // A x} + Nat.card {x // B x} := by
  rw [← card_split (fun x => A x ∨ B x) A]
  apply add_le_add
  · exact Nat.card_le_card_of_injective
      (fun x : {x // (A x ∨ B x) ∧ A x} => (⟨x.1, x.2.2⟩ : {x // A x}))
      (fun _ _ h => Subtype.ext (congrArg (fun t : {x // A x} => t.1) h))
  · exact Nat.card_le_card_of_injective
      (fun x : {x // (A x ∨ B x) ∧ ¬ A x} => (⟨x.1, x.2.1.resolve_left x.2.2⟩ : {x // B x}))
      (fun _ _ h => Subtype.ext (congrArg (fun t : {x // B x} => t.1) h))

private theorem uniformMass_prod_left {α β : Type*} [Finite α] [Nonempty α]
    [Finite β] [Nonempty β] (A : α → Prop) :
    finiteUniformMass (fun p : α × β => A p.1) = finiteUniformMass A := by
  have e : {p : α × β // A p.1} ≃ {x // A x} × β :=
    ⟨fun p => (⟨p.1.1, p.2⟩, p.1.2), fun p => ⟨(p.1.1, p.2), p.1.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  unfold finiteUniformMass
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (by exact_mod_cast (Nat.card_pos (α := β)).ne')]
  
private theorem uniformMass_prod_right {α β : Type*} [Finite α] [Nonempty α]
    [Finite β] [Nonempty β] (A : β → Prop) :
    finiteUniformMass (fun p : α × β => A p.2) = finiteUniformMass A := by
  have e : {p : α × β // A p.2} ≃ {p : β × α // A p.1} :=
    (Equiv.prodComm α β).subtypeEquiv (fun _ => Iff.rfl)
  calc
    _ = finiteUniformMass (fun p : β × α => A p.1) := by
      simp only [finiteUniformMass, Nat.card_congr e, Nat.card_congr (Equiv.prodComm α β)]
    _ = _ := uniformMass_prod_left A

private theorem abs_sub_uniformMass_le_of_equiv {α : Type*} [Finite α] [Nonempty α]
    (A B G : α → Prop) (e : {x // G x} ≃ {x // G x})
    (h : ∀ x, A x.1 ↔ B (e x).1) :
    |finiteUniformMass A - finiteUniformMass B| ≤ finiteUniformMass (fun x => ¬ G x) := by
  classical
  have hgood : Nat.card {x // A x ∧ G x} = Nat.card {x // B x ∧ G x} := by
    exact Nat.card_congr ((Equiv.subtypeEquivRight fun _ => and_comm).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter G A).symm.trans ((e.subtypeEquiv h).trans
        ((Equiv.subtypeSubtypeEquivSubtypeInter G B).trans
          (Equiv.subtypeEquivRight fun _ => and_comm)))))
  have hA := congrArg (fun k : ℕ => (k : ℝ)) (card_split A G)
  have hB := congrArg (fun k : ℕ => (k : ℝ)) (card_split B G)
  push_cast at hA hB
  rw [hgood] at hA
  have hAb := Nat.card_le_card_of_injective
    (fun x : {x // A x ∧ ¬ G x} => (⟨x.1, x.2.2⟩ : {x // ¬ G x}))
    (fun _ _ h => Subtype.ext (congrArg (fun t : {x // ¬ G x} => t.1) h))
  have hBb := Nat.card_le_card_of_injective
    (fun x : {x // B x ∧ ¬ G x} => (⟨x.1, x.2.2⟩ : {x // ¬ G x}))
    (fun _ _ h => Subtype.ext (congrArg (fun t : {x // ¬ G x} => t.1) h))
  unfold finiteUniformMass
  rw [← sub_div, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Nat.card α)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor <;> push_cast at * <;> linarith [show (0 : ℝ) ≤
    Nat.card {x // A x ∧ ¬ G x} by positivity, show (0 : ℝ) ≤ Nat.card {x // B x ∧ ¬ G x} by positivity,
    show (Nat.card {x // A x ∧ ¬ G x} : ℝ) ≤ Nat.card {x // ¬ G x} by exact_mod_cast hAb,
    show (Nat.card {x // B x ∧ ¬ G x} : ℝ) ≤ Nat.card {x // ¬ G x} by exact_mod_cast hBb]

private theorem abs_sub_uniformMass_le_of_exchange {α β X : Type*} [Finite α] [Nonempty α]
    [Finite β] [Nonempty β] (u : α → X) (v : β → X) (E : X → Prop) (G : α × β → Prop)
    (e : {x // G x} → {x // G x}) (he : Function.Involutive e)
    (h : ∀ x, v (e x).1.2 = u x.1.1) :
    |finiteUniformMass (fun x => E (u x)) - finiteUniformMass (fun y => E (v y))| ≤
      finiteUniformMass (fun p => ¬ G p) := by
  let φ : {x // G x} ≃ {x // G x} := ⟨e, e, he, he⟩
  have hcomp (p : {p // G p}) : E (u p.1.1) ↔ E (v (φ p).1.2) := (h p).symm ▸ Iff.rfl
  rw [← uniformMass_prod_left (β := β) (fun x => E (u x)),
    ← uniformMass_prod_right (α := α) (fun y => E (v y))]
  exact abs_sub_uniformMass_le_of_equiv _ _ G φ hcomp


private def traceFibreEquiv {D : Set (ℤ × ℤ)} {S T : Set D} {f : D → ℤ}
    (hST : S ⊆ T) (p : heightsWithTrace S f) :
    {q : heightsWithTrace S f // T.domRestrict q.1 = T.domRestrict p.1} ≃ heightsWithTrace T p.1 where
  toFun q := ⟨q.1.1, q.1.2.1, q.1.2.2.1, fun x hx => congrFun q.2 ⟨x, hx⟩⟩
  invFun q := ⟨⟨q.1, q.2.1, q.2.2.1,
    fun x hx => (q.2.2.2 x (hST hx)).trans (p.2.2.2 x hx)⟩, funext fun x => q.2.2.2 x.1 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem strip_fibre_referenceMass_le {l r a : ℤ} {n M : ℕ}
    {S : Set (stripRectangle l r n)} {f : stripRectangle l r n → ℤ} {ref : stripFaces n → ℤ}
    (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    (hrows : ∀ x, x.1 ∈ stripBoundary n →
      x ∈ S ∧ f x = ref (Set.inclusion (stripRectangle_subset_stripFaces l r n) x))
    (ha : a ∈ Set.Icc l r) (hS : S ⊆ fixedStripBlockFaces n M a) (p : heightsWithTrace S f) :
    let trace (q : heightsWithTrace S f) := (fixedStripBlockFaces n M a).domRestrict q.1
    stripReferenceMass n M * (Nat.card {q // trace q = trace p} : ℝ) ≤
      Nat.card {q // trace q = trace p ∧ matchesStripColumn q.1 ref a} := by
  intro trace
  let g := ref ∘ Set.inclusion (stripRectangle_subset_stripFaces l r n)
  have hp (x : stripRectangle l r n) (hx : x.1 ∈ stripBoundary n) : p.1 x = g x :=
    (p.2.2.2 x (hrows x hx).1).trans (hrows x hx).2
  have hpbound (x : stripRectangle l r n) (hx : x.1.2 = 0) : |p.1 x| ≤ (M : ℤ) := by
    rw [hp x (Or.inl hx)]
    exact hbound (Set.inclusion (stripRectangle_subset_stripFaces l r n) x) hx
  obtain ⟨hfin, hne, hmass⟩ := stripBlock_reference_column_probability_lower
    p.2.1 (hg := (show IsHeightOn _ g from fun {_ _} h => href h)) p.2.2.1 (fun x => hpar _) hp hpbound ha
  let e := traceFibreEquiv hS p
  let e' : {q // trace q = trace p ∧ matchesStripColumn q.1 ref a} ≃
      {h : fixedStripBlockHeights n M a p.1 // matchesStripColumn h.1 ref a} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun q => trace q = trace p)
      (fun q => matchesStripColumn q.1 ref a)).symm.trans (e.subtypeEquiv fun _ => Iff.rfl)
  rw [Nat.card_congr e, Nat.card_congr e']
  have : Nonempty (fixedStripBlockHeights n M a p.1) := Nonempty.map Subtype.val hne
  exact (le_div_iff₀ (by exact_mod_cast (Nat.card_pos (α := fixedStripBlockHeights n M a p.1)))).mp
    hmass

private theorem pair_fibre_miss_le {α β κ ξ : Type*} [Finite α] [Finite β]
    {t₁ : α → κ} {t₂ : β → ξ} {A : α → Prop} {B : β → Prop} {δ : ℝ}
    (hδ : 0 ≤ δ) (x : α × β)
    (h₁ : δ * (Nat.card {z // t₁ z = t₁ x.1} : ℝ) ≤ Nat.card {z // t₁ z = t₁ x.1 ∧ A z})
    (h₂ : δ * (Nat.card {z // t₂ z = t₂ x.2} : ℝ) ≤ Nat.card {z // t₂ z = t₂ x.2 ∧ B z}) :
    let trace (p : α × β) := (t₁ p.1, t₂ p.2)
    (Nat.card {z // trace z = trace x ∧ ¬ (A z.1 ∧ B z.2)} : ℝ) ≤
      (1 - δ ^ 2) * (Nat.card {z // trace z = trace x} : ℝ) := by
  intro trace
  let C (z : α × β) := trace z = trace x
  let D (z : α × β) := A z.1 ∧ B z.2
  have e : {z // C z} ≃ {z // t₁ z = t₁ x.1} × {z // t₂ z = t₂ x.2} :=
    (Equiv.subtypeEquivRight fun _ => by simp only [C, trace, Prod.mk.injEq]).trans
      Equiv.subtypeProdEquivProd
  have f : {z // C z ∧ D z} ≃ {z // t₁ z = t₁ x.1 ∧ A z} × {z // t₂ z = t₂ x.2 ∧ B z} :=
    (Equiv.subtypeEquivRight fun _ => by simp only [C, D, trace, Prod.mk.injEq]; tauto).trans
      Equiv.subtypeProdEquivProd
  have hprod : δ ^ 2 * (Nat.card {z // C z} : ℝ) ≤ Nat.card {z // C z ∧ D z} := by
    rw [Nat.card_congr e, Nat.card_congr f, Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul]
    rw [show ∀ a b : ℝ, δ ^ 2 * (a * b) = (δ * a) * (δ * b) by intros; ring]
    exact mul_le_mul h₁ h₂ (mul_nonneg hδ (by positivity)) (by positivity)
  have hsum := congrArg (fun k : ℕ => (k : ℝ)) (card_split C D)
  push_cast at hsum
  change (Nat.card {z // C z ∧ ¬ D z} : ℝ) ≤ (1 - δ ^ 2) * (Nat.card {z // C z} : ℝ)
  rw [sub_mul, one_mul]
  linarith

private theorem strip_pair_miss_count {l₁ r₁ l₂ r₂ : ℤ} {n M : ℕ}
    {S : Set (stripRectangle l₁ r₁ n)} {f : stripRectangle l₁ r₁ n → ℤ}
    {T : Set (stripRectangle l₂ r₂ n)} {g : stripRectangle l₂ r₂ n → ℤ}
    [Finite (heightsWithTrace S f)] [Finite (heightsWithTrace T g)]
    {ref : stripFaces n → ℤ}
    (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    (hrows₁ : ∀ x, x.1 ∈ stripBoundary n → x ∈ S ∧
      f x = ref (Set.inclusion (stripRectangle_subset_stripFaces l₁ r₁ n) x))
    (hrows₂ : ∀ x, x.1 ∈ stripBoundary n → x ∈ T ∧
      g x = ref (Set.inclusion (stripRectangle_subset_stripFaces l₂ r₂ n) x))
    (I : Finset ℤ)
    (hI : ∀ i ∈ I, i ∈ Set.Icc l₁ r₁ ∧ i ∈ Set.Icc l₂ r₂)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 2 * ((M : ℤ) + n) + 1 ≤ |j - i|)
    (hS : ∀ i ∈ I, S ⊆ fixedStripBlockFaces n M i)
    (hT : ∀ i ∈ I, T ⊆ fixedStripBlockFaces n M i) :
    let P := heightsWithTrace S f × heightsWithTrace T g
    (Nat.card {p : P // ∀ i ∈ I, ¬ (matchesStripColumn p.1.1 ref i ∧
      matchesStripColumn p.2.1 ref i)} : ℝ) ≤ (1 - stripReferenceMass n M ^ 2) ^ I.card * Nat.card P := by
  intro P
  let δ := stripReferenceMass n M
  have hδ := (stripReferenceMass_pos n M).le
  have hc : 0 ≤ 1 - δ ^ 2 :=
    sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hδ (stripReferenceMass_le_one n M) 2)
  let C (j : ℤ) (p : P) := matchesStripColumn p.1.1 ref j ∧ matchesStripColumn p.2.1 ref j
  apply card_miss_le_pow (C := fun j p => ¬ C j p) hc
  intro i hi J hJI hiJ
  let S' := fixedStripBlockFaces (l := l₁) (r := r₁) n M i
  let T' := fixedStripBlockFaces (l := l₂) (r := r₂) n M i
  let t₁ (x : heightsWithTrace S f) := S'.domRestrict x.1
  let t₂ (x : heightsWithTrace T g) := T'.domRestrict x.1
  let trace (p : P) := (t₁ p.1, t₂ p.2)
  have hC (p q : P) (he : trace p = trace q) (j : ℤ) (hj : j ∈ J) : C j p ↔ C j q := by
    have hd := hsep i hi j (hJI hj) (fun h => hiJ (h ▸ hj))
    have h₁ (x : stripRectangle l₁ r₁ n) (hx : x.1.1 = j) : p.1.1 x = q.1.1 x :=
      congrFun (congrArg Prod.fst he) ⟨x, Or.inr (hx ▸ hd)⟩
    have h₂ (x : stripRectangle l₂ r₂ n) (hx : x.1.1 = j) : p.2.1 x = q.2.1 x :=
      congrFun (congrArg Prod.snd he) ⟨x, Or.inr (hx ▸ hd)⟩
    exact and_congr (forall_congr' fun x => imp_congr_right fun hx => by rw [h₁ x hx])
      (forall_congr' fun x => imp_congr_right fun hx => by rw [h₂ x hx])
  apply cast_card_le_of_trace trace (fun p => ∀ j ∈ J, ¬ C j p) (fun p => ¬ C i p) (1 - δ ^ 2)
  · intro p q he
    exact forall_congr' fun j => imp_congr_right fun hj => not_congr (hC p q he j hj)
  · intro p
    have h₁ := strip_fibre_referenceMass_le (M := M) (a := i) (S := S) (f := f)
      href hpar hbound hrows₁ (hI i hi).1 (hS i hi) p.1
    have h₂ := strip_fibre_referenceMass_le (M := M) (a := i) (S := T) (f := g)
      href hpar hbound hrows₂ (hI i hi).2 (hT i hi) p.2
    exact pair_fibre_miss_le (t₁ := t₁) (t₂ := t₂)
      (A := fun x : heightsWithTrace S f => matchesStripColumn x.1 ref i)
      (B := fun x : heightsWithTrace T g => matchesStripColumn x.1 ref i)
      (δ := δ) hδ p h₁ h₂


/-- Quantitative boundary independence for two finite strip laws. The
sets of sampled columns lie to either side of the observed rectangle.
Other fixed faces lie outside the band and outside the resampling blocks. -/
theorem abs_sub_finiteUniformMass_strip_le {l₁ r₁ l₂ r₂ s t u v : ℤ} {n M : ℕ}
    {S : Set (stripRectangle l₁ r₁ n)} {f : stripRectangle l₁ r₁ n → ℤ}
    {T : Set (stripRectangle l₂ r₂ n)} {g : stripRectangle l₂ r₂ n → ℤ}
    [Finite (heightsWithTrace S f)] [Nonempty (heightsWithTrace S f)]
    [Finite (heightsWithTrace T g)] [Nonempty (heightsWithTrace T g)]
    {ref : stripFaces n → ℤ}
    (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    (hrows₁ : ∀ x, x.1 ∈ stripBoundary n → x ∈ S ∧
      f x = ref (Set.inclusion (stripRectangle_subset_stripFaces l₁ r₁ n) x))
    (hrows₂ : ∀ x, x.1 ∈ stripBoundary n → x ∈ T ∧
      g x = ref (Set.inclusion (stripRectangle_subset_stripFaces l₂ r₂ n) x))
    (hfix₁ : ∀ x ∈ S, x.1.1 ∈ Set.Icc s t → x.1 ∈ stripBoundary n)
    (hfix₂ : ∀ x ∈ T, x.1.1 ∈ Set.Icc s t → x.1 ∈ stripBoundary n)
    (hs₁ : l₁ ≤ s) (ht₁ : t ≤ r₁) (hs₂ : l₂ ≤ s) (ht₂ : t ≤ r₂)
    (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t)
    (L R : Finset ℤ)
    (hL : ∀ a ∈ L, s ≤ a ∧ a ≤ u) (hR : ∀ b ∈ R, v ≤ b ∧ b ≤ t)
    (hsepL : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → 2 * ((M : ℤ) + n) + 1 ≤ |j - i|)
    (hsepR : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → 2 * ((M : ℤ) + n) + 1 ≤ |j - i|)
    (hS : ∀ i ∈ L ∪ R, S ⊆ fixedStripBlockFaces n M i)
    (hT : ∀ i ∈ L ∪ R, T ⊆ fixedStripBlockFaces n M i)
    (E : (stripRectangle u v n → ℤ) → Prop) :
    let i₁ := Set.inclusion (stripRectangle_subset n (hs₁.trans hsu) (hvt.trans ht₁))
    let i₂ := Set.inclusion (stripRectangle_subset n (hs₂.trans hsu) (hvt.trans ht₂))
    |finiteUniformMass (fun p : heightsWithTrace S f => E (p.1 ∘ i₁)) -
      finiteUniformMass (fun q : heightsWithTrace T g => E (q.1 ∘ i₂))| ≤
      (1 - stripReferenceMass n M ^ 2) ^ L.card + (1 - stripReferenceMass n M ^ 2) ^ R.card := by
  classical
  intro i₁ i₂
  let P := heightsWithTrace S f × heightsWithTrace T g
  let C (p : P) (a : ℤ) := matchesStripColumn p.1.1 ref a ∧ matchesStripColumn p.2.1 ref a
  let G (p : P) := (∃ a ∈ L, C p a) ∧ ∃ b ∈ R, C p b
  obtain ⟨e, he, hs⟩ := exists_strip_exchange (S := S) (T := T) (f := f) (g := g) ref
    hL hR hs₁ ht₁ hs₂ ht₂ hfix₁ hfix₂ hrows₁ hrows₂ hsu hvt
  apply (abs_sub_uniformMass_le_of_exchange
    (fun p : heightsWithTrace S f => p.1 ∘ i₁)
    (fun q : heightsWithTrace T g => q.1 ∘ i₂) E G e he (fun p => (hs p).2)).trans
  have hL' : ∀ i ∈ L, i ∈ Set.Icc l₁ r₁ ∧ i ∈ Set.Icc l₂ r₂ := by
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := hL i hi
    exact ⟨⟨hs₁.trans hi₁, hi₂.trans (huv.trans (hvt.trans ht₁))⟩,
      hs₂.trans hi₁, hi₂.trans (huv.trans (hvt.trans ht₂))⟩
  have hR' : ∀ i ∈ R, i ∈ Set.Icc l₁ r₁ ∧ i ∈ Set.Icc l₂ r₂ := by
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := hR i hi
    exact ⟨⟨hs₁.trans (hsu.trans (huv.trans hi₁)), hi₂.trans ht₁⟩,
      hs₂.trans (hsu.trans (huv.trans hi₁)), hi₂.trans ht₂⟩
  have hCL := strip_pair_miss_count (S := S) (T := T) (f := f) (g := g) href hpar hbound hrows₁ hrows₂ L hL' hsepL
    (fun i hi => hS i (Finset.mem_union_left _ hi)) (fun i hi => hT i (Finset.mem_union_left _ hi))
  have hCR := strip_pair_miss_count (S := S) (T := T) (f := f) (g := g) href hpar hbound hrows₁ hrows₂ R hR' hsepR
    (fun i hi => hS i (Finset.mem_union_right _ hi)) (fun i hi => hT i (Finset.mem_union_right _ hi))
  have hbad : (Nat.card {x // ¬ G x} : ℝ) ≤
      (Nat.card {p : P // ∀ i ∈ L, ¬ C p i} : ℝ) + Nat.card {p : P // ∀ i ∈ R, ¬ C p i} := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x => show ¬ G x ↔
        (∀ i ∈ L, ¬ C x i) ∨ (∀ i ∈ R, ¬ C x i) by
      simp only [G, not_and_or, not_exists, imp_iff_not_or])]
    exact_mod_cast card_union_le (fun p : P => ∀ i ∈ L, ¬ C p i) (fun p : P => ∀ i ∈ R, ¬ C p i)
  apply (div_le_iff₀ (by exact_mod_cast (Nat.card_pos (α := P)))).mpr
  rw [add_mul]
  exact hbad.trans (add_le_add hCL hCR)


/-- The distance needed between two resampling columns. -/
def stripBlockSpacing (n M : ℕ) : ℤ := 2 * ((M : ℤ) + n) + 1

theorem stripBlockSpacing_pos (n M : ℕ) : 0 < stripBlockSpacing n M := by
  unfold stripBlockSpacing
  omega

private def spacedColumns (a d : ℤ) (hd : d ≠ 0) (k : ℕ) : Finset ℤ :=
  (Finset.range k).map
    ⟨fun i : ℕ => a + d * (i : ℤ), fun i j h => by
      have hh : d * (i : ℤ) = d * (j : ℤ) := add_left_cancel h
      exact Int.ofNat_inj.mp (mul_left_cancel₀ hd hh)⟩

private theorem spacedColumns_card (a d : ℤ) (hd : d ≠ 0) (k : ℕ) :
    (spacedColumns a d hd k).card = k := by
  simp only [spacedColumns, Finset.card_map, Finset.card_range]

private theorem mem_spacedColumns {a d x : ℤ} {hd : d ≠ 0} {k : ℕ} :
    x ∈ spacedColumns a d hd k ↔ ∃ j < k, a + d * (j : ℤ) = x := by
  simp only [spacedColumns, Finset.mem_map, Finset.mem_range]
  rfl

private theorem spacedColumns_dist {a d : ℤ} {hd : d ≠ 0} {k : ℕ} {i j : ℤ}
    (hi : i ∈ spacedColumns a d hd k) (hj : j ∈ spacedColumns a d hd k) (hne : i ≠ j) :
    |d| ≤ |j - i| := by
  obtain ⟨p, _, rfl⟩ := mem_spacedColumns.mp hi
  obtain ⟨q, _, rfl⟩ := mem_spacedColumns.mp hj
  have h : (q : ℤ) - p ≠ 0 := by
    intro hpq
    apply hne
    rw [sub_eq_zero.mp hpq]
  rw [show a + d * (q : ℤ) - (a + d * (p : ℤ)) = d * ((q : ℤ) - p) by ring, abs_mul]
  have h₁ : 1 ≤ |(q : ℤ) - p| := by have := abs_pos.mpr h; omega
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ (abs_nonneg d)

private theorem spacings_in_buffer {u v d : ℤ} (hd : 0 < d) (h : u ≤ v) (k : ℕ) :
    let s := u - d * (k : ℤ)
    let t := v + d * (k : ℤ)
    let L := spacedColumns u (-d) (neg_ne_zero.mpr hd.ne') k
    let R := spacedColumns v d hd.ne' k
    (∀ a ∈ L, s + d ≤ a ∧ a ≤ u) ∧ (∀ b ∈ R, v ≤ b ∧ b ≤ t - d) ∧
    ∀ x ∈ L ∪ R, s + d ≤ x ∧ x ≤ t - d := by
  classical
  intro s t L R
  have hL : ∀ a ∈ L, s + d ≤ a ∧ a ≤ u := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_spacedColumns.mp ha
    have h₁ : d * ((j : ℤ) + 1) ≤ d * (k : ℤ) := mul_le_mul_of_nonneg_left (by omega) hd.le
    have h₂ : 0 ≤ d * (j : ℤ) := mul_nonneg hd.le (by positivity)
    rw [mul_add, mul_one] at h₁
    rw [neg_mul]
    dsimp only [s]
    omega
  have hR : ∀ b ∈ R, v ≤ b ∧ b ≤ t - d := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := mem_spacedColumns.mp hb
    have h₁ : d * ((j : ℤ) + 1) ≤ d * (k : ℤ) := mul_le_mul_of_nonneg_left (by omega) hd.le
    have h₂ : 0 ≤ d * (j : ℤ) := mul_nonneg hd.le (by positivity)
    rw [mul_add, mul_one] at h₁
    dsimp only [t]
    omega
  refine ⟨hL, hR, ?_⟩
  intro x hx
  have hk : k ≠ 0 := by
    rintro rfl
    simp only [L, R, spacedColumns, Finset.range_zero, Finset.map_empty, Finset.empty_union,
      Finset.notMem_empty] at hx
  have hk' : d ≤ d * (k : ℤ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ (k : ℤ) by omega) hd.le
  rcases Finset.mem_union.mp hx with hmem | hmem
  · obtain ⟨h₁, h₂⟩ := hL x hmem
    exact ⟨h₁, by dsimp only [t]; omega⟩
  · obtain ⟨h₁, h₂⟩ := hR x hmem
    exact ⟨by dsimp only [s]; omega, h₂⟩

/-- Compare two strip laws whose fixed traces agree with the reference
on the rows and whose other fixed faces are outside a common interval
around the observation rectangle. Each side allows k resampling columns. -/
theorem abs_sub_finiteUniformMass_strip_of_clearance {l₁ r₁ l₂ r₂ u v : ℤ} {n M : ℕ}
    {S : Set (stripRectangle l₁ r₁ n)} {f : stripRectangle l₁ r₁ n → ℤ}
    {T : Set (stripRectangle l₂ r₂ n)} {g : stripRectangle l₂ r₂ n → ℤ}
    [Finite (heightsWithTrace S f)] [Nonempty (heightsWithTrace S f)]
    [Finite (heightsWithTrace T g)] [Nonempty (heightsWithTrace T g)]
    {ref : stripFaces n → ℤ}
    (href : IsHeightOn (stripFaces n) ref)
    (hpar : ∀ x, ref x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hbound : ∀ x, x.1.2 = 0 → |ref x| ≤ (M : ℤ))
    (hrows₁ : ∀ x, x.1 ∈ stripBoundary n → x ∈ S ∧
      f x = ref (Set.inclusion (stripRectangle_subset_stripFaces l₁ r₁ n) x))
    (hrows₂ : ∀ x, x.1 ∈ stripBoundary n → x ∈ T ∧
      g x = ref (Set.inclusion (stripRectangle_subset_stripFaces l₂ r₂ n) x))
    (huv : u ≤ v) (k : ℕ)
    (E : (stripRectangle u v n → ℤ) → Prop) :
    let d := stripBlockSpacing n M
    let s := u - d * (k : ℤ)
    let t := v + d * (k : ℤ)
    ∀ (hs₁ : l₁ ≤ s) (ht₁ : t ≤ r₁) (hs₂ : l₂ ≤ s) (ht₂ : t ≤ r₂)
      (hsu : s ≤ u) (hvt : v ≤ t),
      (∀ x ∈ S, x.1.1 ∈ Set.Icc s t → x.1 ∈ stripBoundary n) →
      (∀ x ∈ T, x.1.1 ∈ Set.Icc s t → x.1 ∈ stripBoundary n) →
      let i₁ := Set.inclusion (stripRectangle_subset n (hs₁.trans hsu) (hvt.trans ht₁))
      let i₂ := Set.inclusion (stripRectangle_subset n (hs₂.trans hsu) (hvt.trans ht₂))
      |finiteUniformMass (fun p : heightsWithTrace S f => E (p.1 ∘ i₁)) -
        finiteUniformMass (fun q : heightsWithTrace T g => E (q.1 ∘ i₂))| ≤
        2 * (1 - stripReferenceMass n M ^ 2) ^ k := by
  classical
  intro d s t hs₁ ht₁ hs₂ ht₂ hsu hvt hfix₁ hfix₂
  have hd : 0 < d := stripBlockSpacing_pos n M
  let L := spacedColumns u (-d) (neg_ne_zero.mpr hd.ne') k
  let R := spacedColumns v d hd.ne' k
  obtain ⟨hL, hR, hpos⟩ := spacings_in_buffer hd huv k
  have hL' (a : ℤ) (ha : a ∈ L) : s ≤ a ∧ a ≤ u := by
    obtain ⟨h₁, h₂⟩ := hL a ha
    exact ⟨by omega, h₂⟩
  have hR' (b : ℤ) (hb : b ∈ R) : v ≤ b ∧ b ≤ t := by
    obtain ⟨h₁, h₂⟩ := hR b hb
    exact ⟨h₁, by omega⟩
  have hFar {l r : ℤ} {U : Set (stripRectangle l r n)}
      (hfix : ∀ x ∈ U, x.1.1 ∈ Set.Icc s t → x.1 ∈ stripBoundary n)
      (i : ℤ) (hi : i ∈ L ∪ R) : U ⊆ fixedStripBlockFaces n M i := by
    intro x hx
    by_cases hp : x.1.1 ∈ Set.Icc s t
    · exact Or.inl (hfix x hx hp)
    · obtain ⟨h₁, h₂⟩ := hpos i hi
      right
      change d ≤ |x.1.1 - i|
      rw [le_abs]
      simp only [Set.mem_Icc, not_and_or, not_le] at hp
      omega
  have hb := abs_sub_finiteUniformMass_strip_le href hpar hbound hrows₁ hrows₂ hfix₁ hfix₂
    hs₁ ht₁ hs₂ ht₂ hsu huv hvt L R hL' hR'
    (fun i hi j hj hij => by
      change d ≤ |j - i|
      simpa only [abs_neg, abs_of_pos hd] using spacedColumns_dist hi hj hij)
    (fun i hi j hj hij => by
      change d ≤ |j - i|
      simpa only [abs_of_pos hd] using spacedColumns_dist hi hj hij)
    (hFar hfix₁) (hFar hfix₂) E
  simpa only [L, R, spacedColumns_card, two_mul] using hb


/-- A common error bound for the conditional uniform probabilities on all
realized traces gives the same error bound for the full uniform law. -/
theorem abs_sub_finiteUniformMass_le_of_fibres {α β : Type*} [Finite α] [Nonempty α]
    (trace : α → β) (A : α → Prop) {p b : ℝ}
    (h : ∀ x : α, |(Nat.card {y // trace y = trace x ∧ A y} : ℝ) /
      (Nat.card {y // trace y = trace x} : ℝ) - p| ≤ b) :
    |finiteUniformMass A - p| ≤ b := by
  classical
  let t := Set.rangeFactorization trace
  let _ := Fintype.ofFinite (Set.range trace)
  let C (x : Set.range trace) := (Nat.card {y // t y = x} : ℝ)
  let D (x : Set.range trace) := (Nat.card {y // t y = x ∧ A y} : ℝ)
  have hsumC : (Nat.card α : ℝ) = ∑ x, C x := by
    have e : {x : α // True} ≃ α := Equiv.subtypeUnivEquiv fun _ => trivial
    simpa only [Nat.card_congr e, and_true, C] using cast_card_fibres t (fun _ => True)
  have hsumD : (Nat.card {y // A y} : ℝ) = ∑ x, D x := cast_card_fibres t A
  have hlim (x : Set.range trace) : (p - b) * C x ≤ D x ∧ D x ≤ (p + b) * C x := by
    obtain ⟨_, y, rfl⟩ := x
    have hpos : 0 < C (t y) := by
      let _ : Nonempty {z // t z = t y} := ⟨⟨y, rfl⟩⟩
      change (0 : ℝ) < Nat.card {z // t z = t y}
      exact_mod_cast Nat.card_pos (α := {z // t z = t y})
    have heq (z : α) : t z = t y ↔ trace z = trace y :=
      ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    have e₁ : {z // t z = t y} ≃ {z // trace z = trace y} := Equiv.subtypeEquivRight heq
    have e₂ : {z // t z = t y ∧ A z} ≃ {z // trace z = trace y ∧ A z} :=
      Equiv.subtypeEquivRight fun z => and_congr_left' (heq z)
    have hb := h y
    rw [← Nat.card_congr e₁, ← Nat.card_congr e₂] at hb
    change |D (t y) / C (t y) - p| ≤ b at hb
    obtain ⟨hl, hu⟩ := abs_le.mp hb
    change (p - b) * C (t y) ≤ D (t y) ∧ D (t y) ≤ (p + b) * C (t y)
    exact ⟨(le_div_iff₀ hpos).mp (by linarith), (div_le_iff₀ hpos).mp (by linarith)⟩
  have hpos : (0 : ℝ) < Nat.card α := by exact_mod_cast Nat.card_pos (α := α)
  have hl : (p - b) * Nat.card α ≤ (Nat.card {y // A y} : ℝ) := by
    rw [hsumC, hsumD, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => (hlim x).1
  have hu : (Nat.card {y // A y} : ℝ) ≤ (p + b) * Nat.card α := by
    rw [hsumC, hsumD, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => (hlim x).2
  have h₁ := (le_div_iff₀ hpos).mpr hl
  have h₂ := (div_le_iff₀ hpos).mpr hu
  apply abs_le.mpr
  unfold finiteUniformMass
  constructor <;> linarith


end SquareIce.DCKMOStripBoundary

