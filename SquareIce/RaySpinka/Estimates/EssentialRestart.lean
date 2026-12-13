import SquareIce.RaySpinka.Estimates.AnnulusReflection

set_option autoImplicit false
set_option warningAsError true

/-!
# Restarting the essential exploration at a selected domain

For the domain Markov argument of Ray–Spinka, §4.1, we fix a selected
domain and its boundary height. We exchange the height inside the domain
with an independent uniform height, after translating by the boundary
height. We then sum over the possible choices of domain and height.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight FiniteColoringModel MaximalEvenDomain MaximalDomainSelectionFibre
open Coupling EvenDomainPadding SignedExteriorSplice
open scoped Classical

variable {D F : Finset Lattice} {K : ℤ}

private theorem uniform_card {X : Type} [Fintype X] [Nonempty X] (A : Set X) :
    probability (PMF.uniformOfFintype X) A = (Fintype.card A : ℝ) / Fintype.card X := by
  rw [probability_eq_toOuterMeasure_toReal, PMF.toOuterMeasure_uniformOfFintype_apply,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- We exchange two finite samples by an injection and compare the
cardinalities of the two product events. -/
theorem probability_swap_le {X Y : Type} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] {A B : Set X} {C : Set Y} (f : A × Y → B × C)
    (hf : Function.Injective f) :
    probability (PMF.uniformOfFintype X) A ≤ probability (PMF.uniformOfFintype Y) C *
      probability (PMF.uniformOfFintype X) B := by
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_prod, mul_comm (Fintype.card B)] at h
  rw [uniform_card, uniform_card, uniform_card, div_mul_div_comm]
  field_simp
  exact_mod_cast h

/-- For a fixed domain $F$ with boundary height $K$, exchange the
interior of a height in $A$ with an arbitrary zero-boundary height on $F$.
We recover the old exterior from the new height, and the old interior
from the resampled height on the smaller domain. -/
private theorem fixed_restart [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (Height01 F)] [Nonempty (Height01 F)]
    (hFD : F ⊆ D) (he : EvenBoundary F) (A B : Set (Height01 D)) (C : Set (Height01 F))
    (hlevel : ∀ x ∈ A, LevelOnBoundary hFD x K)
    (hstable : ∀ x ∈ A, ∀ y, Agrees x y F → y ∈ B)
    (hbad : ∀ x ∈ A, ∀ y : Height01 F,
      (∀ v ∈ F, extendHeight D x v = K + extendHeight F y v) → y ∈ C) :
    probability (PMF.uniformOfFintype (Height01 D)) A ≤
      probability (PMF.uniformOfFintype (Height01 F)) C *
      probability (PMF.uniformOfFintype (Height01 D)) B := by
  let outside (x : A) (y : Height01 F) :=
    splice hFD he x.1 K (hlevel x.1 x.2) y
  let inside (x : A) :=
    SignedExteriorSplice.normalize hFD he x.1 K (hlevel x.1 x.2) ⟨x.1, fun _ _ => rfl⟩
  have hout (x : A) (y : Height01 F) : (outside x y).1 ∈ B := by
    apply hstable x.1 x.2
    intro v hv
    by_cases h : v ∈ D
    · rw [extendHeight, dif_pos h, extendHeight, dif_pos h]
      exact (outside x y).2 _ (retained_of_not_strictInterior hv)
    · rw [extendHeight, dif_neg h, extendHeight, dif_neg h]
  have hin (x : A) : inside x ∈ C := by
    apply hbad x.1 x.2
    intro v hv
    rw [extendHeight, dif_pos (hFD hv), extendHeight, dif_pos hv]
    exact (add_sub_cancel _ _).symm
  let f : A × Height01 F → B × C := fun z =>
    (⟨(outside z.1 z.2).1, hout _ _⟩, ⟨inside z.1, hin _⟩)
  apply probability_swap_le f
  rintro ⟨x, y⟩ ⟨z, w⟩ h
  have h₁ : spliceValue x.1 y K = spliceValue z.1 w K :=
    congrArg (fun t : B × C => t.1.1.1) h
  have h₂ : (inside x).1 = (inside z).1 := congrArg (fun t : B × C => t.2.1.1) h
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    funext v
    by_cases hv : v.1 ∈ F
    · exact sub_left_injective (congrFun h₂ ⟨v.1, hv⟩)
    · simpa only [spliceValue, dif_neg hv] using congrFun h₁ v
  · apply Subtype.ext
    funext v
    simpa only [spliceValue, dif_pos v.2, add_left_inj] using congrFun h₁ ⟨v.1, hFD v.2⟩

private theorem sum_unique {X T : Type} [Fintype X] (p : PMF X) (I : Finset T)
    (R : X → T → Prop) (hmem : ∀ x i, R x i → i ∈ I)
    (hu : ∀ x i j, R x i → R x j → i = j) :
    probability p {x | ∃ i, R x i} = ∑ i ∈ I, probability p {x | R x i} := by
  unfold probability
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases hx : ∃ i, R x i
  · rw [if_pos hx]
    obtain ⟨i, hi⟩ := hx
    rw [Finset.sum_eq_single_of_mem i (hmem x i hi)]
    · rw [if_pos hi]
    · exact fun j _ hne => if_neg (fun h => hne (hu x _ _ h hi))
  · rw [if_neg hx]
    exact (Finset.sum_eq_zero fun i _ => if_neg (fun hi => hx ⟨i, hi⟩)).symm

private theorem sum_bound {X T : Type} [Fintype X] [Inhabited T] (p : PMF X)
    (R P : X → T → Prop) (hu : ∀ x i j, R x i → R x j → i = j) {b : ℝ}
    (h : ∀ i, probability p {x | R x i ∧ P x i} ≤ b * probability p {x | R x i}) :
    probability p {x | ∃ i, R x i ∧ P x i} ≤ b * probability p {x | ∃ i, R x i} := by
  let f (x : X) := if hs : ∃ i, R x i then hs.choose else default
  let I := Finset.univ.image f
  have hm (x : X) (i : T) (hi : R x i) : i ∈ I := by
    have hs : ∃ i, R x i := ⟨i, hi⟩
    refine Finset.mem_image.mpr ⟨x, Finset.mem_univ _, ?_⟩
    rw [show f x = hs.choose from dif_pos hs]
    exact hu x _ _ hs.choose_spec hi
  rw [sum_unique p I (fun x i => R x i ∧ P x i) (fun x i h => hm x i h.1)
    (fun x i j hi hj => hu x i j hi.1 hj.1), sum_unique p I R hm hu, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h i

/-- We can restart at any uniquely determined domain and boundary level
whose selection is unchanged by changes to the strict interior.
The event $A$ depends on this choice. We compare the continuation event
$P$ with $Q$ for the height translated to boundary level zero. -/
theorem probability_restart_le_of_selection [Fintype (Height01 D)] [Nonempty (Height01 D)]
    (S : Height01 D → Finset Lattice → ℤ → Prop)
    (hlevel : ∀ {x F K}, S x F K → Admissible D 0 (fun v => extendHeight D x v = K) F)
    (huniq : ∀ {x F K G L}, S x F K → S x G L → F = G ∧ K = L)
    (hstable : ∀ {x y F K}, S x F K → Agrees x y F → S y F K)
    (A : Finset Lattice → ℤ → Prop) (P : Height01 D → Finset Lattice → ℤ → Prop)
    (Q : ∀ F : Finset Lattice, Height01 F → Prop) {b : ℝ} (hb : 0 ≤ b)
    (hQ : ∀ (F : Finset Lattice) [Fintype (Height01 F)] [Nonempty (Height01 F)] (K : ℤ),
      F ⊆ D → FiniteSimplyConnected F → EvenBoundary F → A F K →
      probability (PMF.uniformOfFintype (Height01 F)) {y | Q F y} ≤ b)
    (hP : ∀ (x : Height01 D) F K, S x F K → A F K → P x F K → ∀ y : Height01 F,
      (∀ v ∈ F, extendHeight D x v = K + extendHeight F y v) → Q F y) :
    probability (PMF.uniformOfFintype (Height01 D)) {x | ∃ F K, S x F K ∧ A F K ∧ P x F K} ≤
      b * probability (PMF.uniformOfFintype (Height01 D)) {x | ∃ F K, S x F K ∧ A F K} := by
  let p := PMF.uniformOfFintype (Height01 D)
  let R (x : Height01 D) (i : Finset Lattice × ℤ) := S x i.1 i.2 ∧ A i.1 i.2
  have hu (x) (i j) (hi : R x i) (hj : R x j) : i = j :=
    Prod.ext (huniq hi.1 hj.1).1 (huniq hi.1 hj.1).2
  suffices probability p {x | ∃ i, R x i ∧ P x i.1 i.2} ≤
      b * probability p {x | ∃ i, R x i} by
    simpa only [p, R, Prod.exists, and_assoc] using this
  apply sum_bound p R (fun x i => P x i.1 i.2) hu
  rintro ⟨F, K⟩
  by_cases hs : ∃ x, R x (F, K)
  · obtain ⟨x, hx, ha⟩ := hs
    have hg := hlevel hx
    have he : EvenBoundary F := fun v hv =>
      (hg.2.2.2 v.1 (Finset.mem_image.mpr ⟨v, hv, rfl⟩)).1
    obtain ⟨a, haF⟩ := hg.2.2.1.complement.1
    let _ := height01Fintype F a haF
    let _ := NestedSearch.height_nonempty F
    refine le_trans (fixed_restart (K := K) hg.1 he _ _ {y | Q F y} ?_ ?_ ?_)
      (mul_le_mul_of_nonneg_right (hQ F K hg.1 hg.2.2.1 he ha) (probability_nonneg _ _))
    · rintro z ⟨⟨hz, _⟩, _⟩ v hv
      have hv' : extendHeight D z v.1 = K :=
        ((hlevel hz).2.2.2 _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)).2
      rwa [extendHeight, dif_pos (hg.1 v.2)] at hv'
    · exact fun _ hz _ h => ⟨hstable hz.1.1 h, ha⟩
    · exact fun z hz => hP z F K hz.1.1 ha hz.2
  · have hempty : {x | R x (F, K) ∧ P x F K} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hs ⟨x, hx.1⟩
    refine le_trans ?_ (mul_nonneg hb (probability_nonneg _ _))
    change probability p {x | R x (F, K) ∧ P x F K} ≤ 0
    simp [hempty, probability]

/-- A uniform bound on each possible next domain bounds the probability
of the same continuation after the first essential step. -/
theorem probability_restart_le [Fintype (Height01 D)] [Nonempty (Height01 D)]
    (A : Finset Lattice → ℤ → Prop) (P : Height01 D → Finset Lattice → ℤ → Prop)
    (Q : ∀ F : Finset Lattice, Height01 F → Prop) {b : ℝ} (hb : 0 ≤ b)
    (hQ : ∀ (F : Finset Lattice) [Fintype (Height01 F)] [Nonempty (Height01 F)] (K : ℤ),
      F ⊆ D → FiniteSimplyConnected F → EvenBoundary F → A F K →
      probability (PMF.uniformOfFintype (Height01 F)) {y | Q F y} ≤ b)
    (hP : ∀ (x : Height01 D) F K, Next x D 0 F K → A F K → P x F K → ∀ y : Height01 F,
      (∀ v ∈ F, extendHeight D x v = K + extendHeight F y v) → Q F y) :
    probability (PMF.uniformOfFintype (Height01 D))
      {x | ∃ F K, Next x D 0 F K ∧ A F K ∧ P x F K} ≤
      b * probability (PMF.uniformOfFintype (Height01 D))
        {x | ∃ F K, Next x D 0 F K ∧ A F K} :=
  probability_restart_le_of_selection (fun x => Next x D 0)
    (fun s => s.level) (fun s t => s.unique t) (fun s h => s.stable h) A P Q hb hQ hP

end SquareIce.RaySpinka.SelectedZero
