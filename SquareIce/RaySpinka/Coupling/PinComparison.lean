import SquareIce.RaySpinka.Coupling.PinnedHeight
import SquareIce.RaySpinka.Coupling.CommonDomainObservation
import SquareIce.RaySpinka.Coupling.SecondLargeDomainResampling

set_option autoImplicit false
set_option warningAsError true

/-!
# Comparison of prescribed heights zero and two

We follow Ray–Spinka, Proposition 3.4 and Lemma 4.9. We compare the
absolute heights when we raise or release some zero values. We also
compare the absolute values of $2-h$ after observing them on an
additional set of sites.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero
open FiniteHeight EvenDomainPadding Coupling MaximalEvenDomain
open ExactAbsoluteObservation CommonDomainObservation
open SecondLargeDomain (expect_bind_fintype probability_map_preimage)
open SquareIce.RaySpinkaPlanarFKG
open scoped Classical
noncomputable section

namespace HeightPins

variable {P S T S' T' : Finset Lattice}

private lemma only_value (z a : ℤ) :
    z ∈ IntegerInterval (a : EInt) (a : EInt) ↔ z = a := by
  rw [mem_IntegerInterval, WithBotTop.coe_le_coe, WithBotTop.coe_le_coe]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩

private def data (P S T : Finset Lattice) : PlanarBoundaryData (P : Set Lattice) where
  Bpos := {v | v.1 ∈ T}
  Bsym := {v | v.1 ∈ S ∧ v.1 ∉ T}
  lower := fun v => ((if v.1 ∈ T then (2 : ℤ) else 0) : ℤ)
  upper := fun v => ((if v.1 ∈ T then (2 : ℤ) else 0) : ℤ)
  ordered := fun _ => le_rfl
  disjoint := Set.disjoint_left.mpr fun _ h k => k.2 h
  positive := by
    intro v hv z hz
    change v.1 ∈ T at hv
    rw [only_value, if_pos hv] at hz
    exact hz.symm ▸ (by decide : (1 : ℤ) ≤ 2)
  symmetric := by
    intro v hv
    rw [if_neg hv.2]
    ext z
    rw [Set.mem_neg, only_value, only_value, neg_eq_zero]

private lemma disj [Nonempty (Pinned P S T)] : Disjoint S T := by
  obtain ⟨x⟩ := ‹Nonempty (Pinned P S T)›
  exact Finset.disjoint_left.mpr fun v hv hw => (by decide : (0 : ℤ) ≠ 2)
    ((x.2.1 v hv).symm.trans (x.2.2 v hw))

private lemma pinned_values (hd : Disjoint S T) (h : ↥(P : Set Lattice) → ℤ) :
    (∀ v ∈ (data P S T).boundary, h v ∈ (data P S T).κ v) ↔
      (∀ v : ↥(P : Set Lattice), v.1 ∈ S → h v = 0) ∧
      (∀ v : ↥(P : Set Lattice), v.1 ∈ T → h v = 2) := by
  simp only [data, PlanarBoundaryData.boundary, PlanarBoundaryData.κ, Set.mem_union,
    Set.mem_ofPred_eq, only_value]
  constructor
  · intro g
    constructor
    · intro v hv
      have ht := Finset.disjoint_left.mp hd hv
      rw [g v (Or.inr ⟨hv, ht⟩), if_neg ht]
    · intro v hv
      rw [g v (Or.inl hv), if_pos hv]
  · rintro ⟨hs, ht⟩ v (hv | ⟨hv, hn⟩)
    · rw [if_pos hv, ht v hv]
    · rw [if_neg hn, hs v hv]

private def equiv (hP : EvenBoundary P) (hb : bd P ⊆ S) (hs : S ⊆ P) (ht : T ⊆ P)
    [Nonempty (Pinned P S T)] : Pinned P S T ≃ SignedHom (data P S T) where
  toFun x := by
    refine ⟨planarOfHeight01 x.1, (pinned_values (disj (P := P)) _).mpr ⟨?_, ?_⟩⟩
    · intro v hv
      have h := x.2.1 v.1 hv
      rw [extendHeight, dif_pos (show v.1 ∈ P from v.2)] at h
      exact h
    · intro v hv
      have h := x.2.2 v.1 hv
      rw [extendHeight, dif_pos (show v.1 ∈ P from v.2)] at h
      exact h
  invFun y := by
    have hy := (pinned_values (disj (P := P) (S := S) (T := T)) y.1.1).mp y.2
    refine ⟨⟨fun v => y.1.1 ⟨v.1, v.2⟩, fun _ _ e => y.1.2.1 e, ?_⟩, ?_, ?_⟩
    · intro v hv
      rw [height01, if_pos (hP v hv)]
      exact hy.1 _ (hb (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
    · intro v hv
      unfold extendHeight
      rw [dif_pos (hs hv)]
      exact hy.1 _ hv
    · intro v hv
      unfold extendHeight
      rw [dif_pos (ht hv)]
      exact hy.2 _ hv
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- To compare the two ordered laws it suffices that the pointwise minimum
keeps the first boundary data and the maximum keeps the second. We allow
the second law to have fewer prescribed values. -/
private theorem compare {V : Set Lattice} [Fintype V] (C C' : PlanarBoundaryData V)
    [Admissible C] [Admissible C'] (hip : C.Bpos ⊆ C'.Bpos)
    (hcc : ∀ {x y}, AbsoluteCondition C x → AbsoluteCondition C' y →
      AbsoluteCondition C (x ⊓ y) ∧ AbsoluteCondition C' (x ⊔ y))
    (F : PlanarProfile V → ℝ) (hF : Monotone F) :
    expect (PMF.uniformOfFintype (SignedHom C)) (fun h => F (absoluteOfSignedHom C h).1) ≤
      expect (PMF.uniformOfFintype (SignedHom C')) (fun h => F (absoluteOfSignedHom C' h).1) := by
  have hw (x y : PlanarProfile V) : absoluteRawWeight C x * absoluteRawWeight C' y ≤
      absoluteRawWeight C (x ⊓ y) * absoluteRawWeight C' (x ⊔ y) := by
    by_cases hx : AbsoluteCondition C x
    · by_cases hy : AbsoluteCondition C' y
      · have hh := hcc hx hy
        have hk := card_freeComponent_add_le_cross_inf_sup x y _ _ hip
          (fun _ hv => absoluteCondition_Bpos_pos hy hv)
        simp only [absoluteRawWeight, if_pos hx, if_pos hy, if_pos hh.1, if_pos hh.2,
          ← Nat.card_eq_fintype_card]
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) hk
      · simp [absoluteRawWeight, hy]
        positivity
    · simp [absoluteRawWeight, hx]
      positivity
  have hz (D : PlanarBoundaryData V) [Admissible D] :
      0 < ∑ x : AbsoluteHom D, absoluteRawWeight D x.1 := by
    simpa only [absoluteRawWeight_eq_profileWeight] using profileWeight_sum_pos D
  have h := normalized_sum_le_of_cross_holley (AbsoluteCondition C) (AbsoluteCondition C')
    (fun ha hb => absolute_condition_inf_sup (BoundaryOrder.refl C) ha hb)
    (fun ha hb => absolute_condition_inf_sup (BoundaryOrder.refl C') ha hb)
    hcc (absoluteRawWeight C) (absoluteRawWeight C') (absoluteRawWeight_nonneg C)
    (absoluteRawWeight_nonneg C') hw F hF (hz C) (hz C')
  rw [uniform_expect, uniform_expect, sum_signedHom_absolute, sum_signedHom_absolute,
    card_signedHom_cast, card_signedHom_cast]
  simpa only [absoluteRawWeight_eq_profileWeight] using h

private theorem closure [Nonempty (Pinned P S T)] [Nonempty (Pinned P S' T')]
    (hs' : S' ⊆ S) (ht' : T ⊆ T') (hts : T' ⊆ S ∪ T)
    {x y : PlanarProfile (P : Set Lattice)} (hx : AbsoluteCondition (data P S T) x)
    (hy : AbsoluteCondition (data P S' T') y) :
    AbsoluteCondition (data P S T) (x ⊓ y) ∧ AbsoluteCondition (data P S' T') (x ⊔ y) := by
  have hd := disj (P := P) (S := S) (T := T)
  have hd' := disj (P := P) (S := S') (T := T')
  obtain ⟨xs, xt⟩ := (pinned_values hd x.1).mp hx
  obtain ⟨ys, yt⟩ := (pinned_values hd' y.1).mp hy
  refine ⟨(pinned_values hd _).mpr ⟨?_, ?_⟩, (pinned_values hd' _).mpr ⟨?_, ?_⟩⟩
  · intro v hv
    rw [planarProfile_inf_apply, xs v hv, min_eq_left (y.2.2 v)]
  · intro v hv
    rw [planarProfile_inf_apply, xt v hv, yt v (ht' hv), min_self]
  · intro v hv
    rw [planarProfile_sup_apply, xs v (hs' hv), ys v hv, max_self]
  · intro v hv
    rw [planarProfile_sup_apply, yt v hv]
    rcases Finset.mem_union.mp (hts hv) with h | h
    · rw [xs v h]; decide
    · rw [xt v h, max_self]

private theorem indicator {X : Type} [Fintype X] (p : PMF X) (U : Set X) :
    probability p U = expect p (U.indicator (fun _ => 1)) := by
  unfold probability expect
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ U <;> simp [hx]

private theorem transport {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (e : X ≃ Y) (A : Set X) (F : Y → ℝ)
    (h : ∀ x, F (e x) = if x ∈ A then 1 else 0) :
    probability (PMF.uniformOfFintype X) A = expect (PMF.uniformOfFintype Y) F := by
  rw [indicator, ← expect_comp_of_map _ _ _ (map_uniform_equiv e)]
  congr 1
  funext x
  rw [h, Set.indicator_apply]

private theorem admissible_of_equiv {V : Set Lattice} {C : PlanarBoundaryData V}
    {X : Type} [Fintype X] [Nonempty X] (e : X ≃ SignedHom C) : Admissible C :=
  ⟨Finite.of_injective e.symm e.symm.injective, ⟨e (Classical.arbitrary X)⟩⟩

private def success {X : Type} {V : Set Lattice} (f : X → PlanarProfile V)
    (A : Set X) (z : PlanarProfile V) : ℝ :=
  if ∃ x ∈ A, f x ≤ z then 1 else 0

private theorem success_mono {X : Type} {V : Set Lattice} (f : X → PlanarProfile V)
    (A : Set X) : Monotone (success f A) := by
  intro x y hxy
  by_cases h : ∃ a ∈ A, f a ≤ x
  · obtain ⟨a, ha, hx⟩ := h
    rw [success, if_pos ⟨a, ha, hx⟩, success, if_pos ⟨a, ha, hx.trans hxy⟩]
  · rw [success, if_neg h, success]
    split <;> norm_num

private theorem success_eval {X : Type} {V : Set Lattice} (f : X → PlanarProfile V)
    (A : Set X) (hA : ∀ x y, f x ≤ f y → x ∈ A → y ∈ A) (x : X) :
    success f A (f x) = if x ∈ A then 1 else 0 := by
  have h : (∃ y ∈ A, f y ≤ f x) ↔ x ∈ A :=
    ⟨fun ⟨y, hy, h⟩ => hA y x h hy, fun hx => ⟨x, hx, le_rfl⟩⟩
  simp only [success, h]

private def boundaryEquiv {D : Finset Lattice} [Nonempty (Height01 D)] (hD : EvenBoundary D) :
    Height01 D ≃ SignedHom (data D (bd D) ∅) := by
  let bdEquiv : Height01 D ≃ Pinned D (bd D) ∅ := {
    toFun := fun x => ⟨x, by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      rw [extendHeight, dif_pos w.2]
      exact height_boundary_zero hD x w hw, by simp⟩
    invFun := Subtype.val
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let _ : Nonempty (Pinned D (bd D) ∅) := Nonempty.map bdEquiv inferInstance
  exact bdEquiv.trans (equiv hD (Finset.Subset.refl _) (bd_subset D) (Finset.empty_subset _))

private theorem fkg {V : Set Lattice} [Fintype V] (C : PlanarBoundaryData V)
    [Admissible C] (F G : PlanarProfile V → ℝ) (hF : Monotone F) (hG : Monotone G) :
    let p := PMF.uniformOfFintype (SignedHom C)
    expect p (fun y => F (absoluteOfSignedHom C y).1) *
      expect p (fun y => G (absoluteOfSignedHom C y).1) ≤
      expect p (fun y => (F * G) (absoluteOfSignedHom C y).1) := by
  dsimp only
  rw [uniform_expect, uniform_expect, uniform_expect, sum_signedHom_absolute,
    sum_signedHom_absolute, sum_signedHom_absolute, card_signedHom_cast]
  exact absoluteHom_fkg C (fun x => F x.1) (fun x => G x.1)
    (fun _ _ h => hF h) (fun _ _ h => hG h)

end HeightPins
open HeightPins

/-- Ray–Spinka, Proposition 3.4, for events increasing in the absolute
heights under the uniform law with zero boundary values. -/
theorem probability_abs_inter {D : Finset Lattice} [Fintype (Height01 D)]
    [Nonempty (Height01 D)] (he : EvenBoundary D) (A B : Set (Height01 D))
    (hA : ∀ x y, (∀ v ∈ D, |extendHeight D x v| ≤ |extendHeight D y v|) → x ∈ A → y ∈ A)
    (hB : ∀ x y, (∀ v ∈ D, |extendHeight D x v| ≤ |extendHeight D y v|) → x ∈ B → y ∈ B) :
    let p := PMF.uniformOfFintype (Height01 D)
    probability p A * probability p B ≤ probability p (A ∩ B) := by
  let f (x : Height01 D) := planarProfileOfHeight (planarOfHeight01 x)
  have mono (x y) (h : f x ≤ f y) (v) (hv : v ∈ D) :
      |extendHeight D x v| ≤ |extendHeight D y v| := by
    rw [extendHeight, dif_pos hv, extendHeight, dif_pos hv]
    exact h ⟨v, hv⟩
  let e := boundaryEquiv he
  let := admissible_of_equiv e
  have h₁ := success_eval f A (fun x y h => hA x y (mono x y h))
  have h₂ := success_eval f B (fun x y h => hB x y (mono x y h))
  have c := fkg (data D (bd D) ∅) (success f A) (success f B) (success_mono _ _) (success_mono _ _)
  let g (y : SignedHom (data D (bd D) ∅)) := (absoluteOfSignedHom _ y).1
  dsimp only
  rw [transport e A (fun y => success f A (g y)) h₁,
    transport e B (fun y => success f B (g y)) h₂]
  refine c.trans (le_of_eq (transport e (A ∩ B) (fun y => (success f A * success f B) (g y)) ?_).symm)
  intro x
  change success f A (f x) * success f B (f x) = _
  rw [h₁, h₂]
  by_cases hx : x ∈ A <;> simp [hx]

/-- We may release some zero values and raise others from zero to two.
For an event increasing in the absolute heights, we compare the two
uniform probabilities on the same finite domain. -/
theorem probability_pin_mono {P S T S' T' : Finset Lattice} [Fintype (Height01 P)]
    [Nonempty (Pinned P S T)] [Nonempty (Pinned P S' T')]
    (hP : EvenBoundary P) (hb : bd P ⊆ S') (hs : S ⊆ P) (ht : T' ⊆ P)
    (hs' : S' ⊆ S) (ht' : T ⊆ T') (hts : T' ⊆ S ∪ T)
    (A : Set (Height01 P))
    (hA : ∀ x y : Height01 P, (∀ v ∈ P, |extendHeight P x v| ≤ |extendHeight P y v|) →
      x ∈ A → y ∈ A) :
    pinProb P S T A ≤ pinProb P S' T' A := by
  let f (x : Height01 P) := planarProfileOfHeight (planarOfHeight01 x)
  have inc (x y) (h : f x ≤ f y) : x ∈ A → y ∈ A := by
    apply hA
    intro v hv
    rw [extendHeight, dif_pos hv, extendHeight, dif_pos hv]
    exact h ⟨v, hv⟩
  let e := equiv hP (hb.trans hs') hs (ht'.trans ht)
  let e' := equiv hP hb (hs'.trans hs) ht
  let := admissible_of_equiv e
  let := admissible_of_equiv e'
  have c := compare (data P S T) (data P S' T') (fun _ hv => ht' hv)
    (closure hs' ht' hts) (success f A) (success_mono _ _)
  unfold pinProb
  refine le_trans (le_of_eq ?_) (c.trans (le_of_eq ?_))
  · exact transport e _ _ (fun x => success_eval f A inc x.1)
  · exact (transport e' _ _ (fun x => success_eval f A inc x.1)).symm

namespace HeightPins

private def reflect {P S T : Finset Lattice} (hd : Disjoint S T)
    (x : SignedHom (data P S T)) : SignedHom (data P T S) := by
  have hx := (pinned_values hd x.1.1).mp x.2
  refine ⟨⟨fun v => 2 - x.1.1 v, ?_, ?_⟩, (pinned_values hd.symm _).mpr ⟨?_, ?_⟩⟩
  · intro u v e
    dsimp only
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact x.1.2.1 e
  · intro v hv
    exact (show Even (2 : ℤ) by decide).sub (x.1.2.2 v hv)
  · intro v hv
    dsimp only
    rw [hx.2 v hv, sub_self]
  · intro v hv
    dsimp only
    rw [hx.1 v hv, sub_zero]

private def reflection {P S T : Finset Lattice} (hd : Disjoint S T) :
    SignedHom (data P S T) ≃ SignedHom (data P T S) where
  toFun := reflect hd
  invFun := reflect hd.symm
  left_inv _ := Subtype.ext (Subtype.ext (funext fun _ => sub_sub_cancel _ _))
  right_inv _ := Subtype.ext (Subtype.ext (funext fun _ => sub_sub_cancel _ _))

variable {X W : Type} [Fintype X] [Nonempty X]

private theorem posterior_le (f : X → W) (A U : Set X) {b : ℝ}
    (h : ∀ x, probability (uniformPosterior f (f x)) A ≤ b)
    (hu : ∀ x y, f x = f y → x ∈ U → y ∈ U) :
    probability (PMF.uniformOfFintype X) (A ∩ U) ≤ b * probability (PMF.uniformOfFintype X) U := by
  let p := PMF.uniformOfFintype X
  have hp : p.bind (fun x => uniformPosterior f (f x)) = p := by
    rw [← Function.comp_def, ← PMF.bind_map]
    exact bind_uniformPosterior f
  have avg : probability p (A ∩ U) = ∑ x, (p x).toReal *
      probability (uniformPosterior f (f x)) (A ∩ U) := by
    simp_rw [indicator]
    rw [← expect_bind_fintype p (fun x => uniformPosterior f (f x)), hp]
  rw [avg]
  conv_rhs => rhs; unfold probability
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, mul_comm b]
    exact mul_le_mul_of_nonneg_left
      ((probability_mono Set.inter_subset_left).trans (h x)) ENNReal.toReal_nonneg
  · have hz : probability (uniformPosterior f (f x)) (A ∩ U) = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : y ∈ A ∩ U
      · have hne : f y ≠ f x := fun he => hx (hu y x he hy.2)
        rw [Set.indicator_of_mem hy, uniformPosterior_apply f (f x) ⟨⟨x, rfl⟩⟩,
          if_neg hne, ENNReal.toReal_zero]
      · exact Set.indicator_of_notMem hy _
    rw [hz, Set.indicator_of_notMem hx, mul_zero, mul_zero]

variable {V : Set Lattice} [Fintype V] {C : PlanarBoundaryData V} [Admissible C]

private def record (e : X ≃ SignedHom C) (R : Set V) (x : X) (v : V) : ℤ :=
  if v ∈ R then (absoluteOfSignedHom C (e x)).1.1 v else 0

private def record_equiv (e : X ≃ SignedHom C) (R : Set V) (a : V → ℤ)
    (ha : ∀ v ∉ R, a v = 0) :
    {x // record e R x = a} ≃ ExactSignedFibre C R a :=
  Equiv.subtypeEquiv e (by
    intro x
    constructor
    · intro h v hv
      exact (if_pos hv).symm.trans (congrFun h v)
    · intro h
      funext v
      by_cases hv : v ∈ R
      · exact (if_pos hv).trans (h v hv)
      · exact (if_neg hv).trans (ha v hv).symm)

private theorem compare_compl {I J : Type} [Fintype I] [Fintype J]
    {p : PMF I} {q : PMF J} {A : Set I} {B : Set J}
    (h : probability q Bᶜ ≤ probability p Aᶜ) : probability p A ≤ probability q B :=
  (eq_sub_of_add_eq (probability_add_compl p A)).le.trans ((sub_le_sub_left h 1).trans
    (eq_sub_of_add_eq (probability_add_compl q B)).symm.le)

private theorem posterior_map (f : X → W) (x : X)
    [i : Fintype {y // f y = f x}] [n : Nonempty {y // f y = f x}] :
    uniformPosterior f (f x) = (PMF.uniformOfFintype {y // f y = f x}).map Subtype.val := by
  rw [uniformPosterior, dif_pos n]
  congr 2
  exact Subsingleton.elim _ _

private theorem posterior_bound (e : X ≃ SignedHom C) (R : Set V)
    [Nonempty {x // record e R x = 0}]
    (A : Set X) (hA : ∀ x y : X,
      (absoluteOfSignedHom C (e y)).1 ≤ (absoluteOfSignedHom C (e x)).1 → x ∈ A → y ∈ A)
    (x : X) :
    probability (uniformPosterior (record e R) (record e R x)) A ≤
      probability (PMF.uniformOfFintype {y // record e R y = 0}) (Subtype.val ⁻¹' A) := by
  let r := record e R
  let f (y : X) := (absoluteOfSignedHom C (e y)).1
  let F := success f Aᶜ
  have hF : 0 ≤ F := by
    intro z
    unfold F success
    split <;> norm_num
  have inc (y z) (h : f y ≤ f z) : y ∈ Aᶜ → z ∈ Aᶜ :=
    fun hy hz => hy (hA z y h hz)
  have eq (a : V → ℤ) (ha : ∀ v ∉ R, a v = 0)
      [Nonempty {y // record e R y = a}] [Nonempty (ExactSignedFibre C R a)] :
      probability (PMF.uniformOfFintype {y // record e R y = a}) (Subtype.val ⁻¹' Aᶜ) =
        (∑ y : ExactSignedFibre C R a, F (absoluteOfSignedHom C y.1).1) /
          (Fintype.card (ExactSignedFibre C R a) : ℝ) := by
    rw [← uniform_expect]
    exact transport (record_equiv e R a ha) _ _ (fun y => success_eval f Aᶜ inc y.1)
  have hzero : ∀ v ∉ R, (0 : V → ℤ) v = 0 := fun _ _ => rfl
  have hx : ∀ v ∉ R, r x v = 0 := fun _ hv => if_neg hv
  let hn : Nonempty {y // record e R y = r x} := ⟨⟨x, rfl⟩⟩
  let : Nonempty (ExactSignedFibre C R 0) :=
    ⟨record_equiv e R 0 hzero (Classical.arbitrary _)⟩
  let : Nonempty (ExactSignedFibre C R (r x)) := ⟨record_equiv e R (r x) hx ⟨x, rfl⟩⟩
  have ho (v) (hv : v ∈ R) : (0 : V → ℤ) v ≤ r x v := by
    unfold r record
    rw [if_pos hv]
    exact (f x).2.2 v
  have c := exactSignedFibre_cbc C R 0 (r x) ho F (success_mono _ _) hF
  rw [← eq 0 hzero, ← eq (r x) hx] at c
  rw [posterior_map, probability_map_preimage]
  apply compare_compl
  rw [Set.preimage_compl, Set.preimage_compl] at c
  exact c

variable {P S T : Finset Lattice} [Nonempty (Pinned P S ∅)]

private def shifted (hP : EvenBoundary P) (hb : bd P ⊆ S) (hs : S ⊆ P) :
    Pinned P S ∅ ≃ SignedHom (data P ∅ S) :=
  (equiv hP hb hs (Finset.empty_subset _)).trans (reflection (Finset.disjoint_empty_right _))

private def zero_record (hP : EvenBoundary P) (hb : bd P ⊆ S) (hs : S ⊆ P) (ht : T ⊆ P) :
    Pinned P S T ≃ {x // record (shifted hP hb hs) {v | v.1 ∈ T} x = 0} where
  toFun x := by
    refine ⟨⟨x.1, x.2.1, by simp⟩, ?_⟩
    funext v
    by_cases h : v.1 ∈ T
    · rw [record, if_pos (show v ∈ {w : ↥(P : Set Lattice) | w.1 ∈ T} from h)]
      change |2 - x.1.1 ⟨v.1, v.2⟩| = 0
      have hx := x.2.2 _ h
      rw [extendHeight, dif_pos (ht h)] at hx
      rw [hx, sub_self, abs_zero]
    · exact if_neg h
  invFun x := by
    refine ⟨x.1.1, x.1.2.1, ?_⟩
    intro v hv
    have h := congrFun x.2 ⟨v, ht hv⟩
    rw [record, if_pos (show (⟨v, ht hv⟩ : ↥(P : Set Lattice)) ∈ {w | w.1 ∈ T} from hv)] at h
    change |2 - x.1.1.1 ⟨v, ht hv⟩| = 0 at h
    rw [extendHeight, dif_pos (ht hv)]
    exact (sub_eq_zero.mp (abs_eq_zero.mp h)).symm
  left_inv _ := rfl
  right_inv _ := rfl

end HeightPins

/-- We write $g=2-h$ and condition on $|g|$ on $T$. For a decreasing
event in $|g|$, we bound its conditional probability by the probability
when $g=0$ on $T$. The original values on $S$ remain fixed throughout. -/
theorem probability_shifted_pin {P S T : Finset Lattice} [Fintype (Height01 P)]
    [Nonempty (Pinned P S ∅)] [Nonempty (Pinned P S T)]
    (hP : EvenBoundary P) (hb : bd P ⊆ S) (hs : S ⊆ P) (ht : T ⊆ P)
    (A U : Set (Height01 P))
    (hA : ∀ x y : Height01 P, (∀ v ∈ P, |2 - extendHeight P y v| ≤
      |2 - extendHeight P x v|) → x ∈ A → y ∈ A)
    (hU : ∀ x y : Pinned P S ∅, (∀ v ∈ T, |2 - extendHeight P x.1 v| =
      |2 - extendHeight P y.1 v|) → x.1 ∈ U → y.1 ∈ U) :
    pinProb P S ∅ (A ∩ U) ≤ pinProb P S T A * pinProb P S ∅ U := by
  let e := shifted hP hb hs
  let := admissible_of_equiv e
  let R := {v : ↥(P : Set Lattice) | v.1 ∈ T}
  let b := zero_record hP hb hs ht
  let : Nonempty {x // record e R x = 0} := ⟨b (Classical.arbitrary _)⟩
  let A' : Set (Pinned P S ∅) := Subtype.val ⁻¹' A
  let U' : Set (Pinned P S ∅) := Subtype.val ⁻¹' U
  change probability _ (A' ∩ U') ≤ pinProb P S T A * probability _ U'
  refine posterior_le (record e R) A' U' ?_ ?_
  · intro x
    refine le_trans (posterior_bound e R A' ?_ x) (le_of_eq ?_)
    · intro y z hyz
      apply hA y.1 z.1
      intro v hv
      rw [extendHeight, dif_pos hv, extendHeight, dif_pos hv]
      exact hyz ⟨v, hv⟩
    · rw [← map_uniform_equiv b, probability_map_preimage]
      rfl
  · intro x y hxy
    apply hU x y
    intro v hv
    have h := congrFun hxy ⟨v, ht hv⟩
    have hv' : (⟨v, ht hv⟩ : ↥(P : Set Lattice)) ∈ R := hv
    rw [record, record, if_pos hv', if_pos hv'] at h
    rw [extendHeight, dif_pos (ht hv), extendHeight, dif_pos (ht hv)]
    exact h

/-- Given the exterior absolute heights at even sites, we compare the
failure of an increasing event with the corresponding failure for a
uniform height with zero boundary data on the smaller domain. -/
theorem probability_failure_le_of_exterior {D E : Finset Lattice}
    [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (hED : E ⊆ D) (hD : EvenBoundary D) (hE : EvenBoundary E)
    (A : Set (Height01 D)) (B : Set (Height01 E)) (T : Set (Height01 D))
    (hext : ∀ x y : Height01 D, (∀ v ∈ D, EvenVertex v → v ∉ E →
      |extendHeight D x v| = |extendHeight D y v|) → x ∈ T → y ∈ T)
    (hsub : ∀ (x : Height01 D) (y : Height01 E),
      (∀ v ∈ E, |extendHeight E y v| ≤ |extendHeight D x v|) → x ∈ A → y ∈ B)
    (hmono : ∀ x y : Height01 D, (∀ v ∈ D, |extendHeight D y v| ≤ |extendHeight D x v|) →
      x ∈ A → y ∈ A) :
    probability (PMF.uniformOfFintype (Height01 D)) (A ∩ T) ≤
      probability (PMF.uniformOfFintype (Height01 E)) B *
      probability (PMF.uniformOfFintype (Height01 D)) T := by
  let e := boundaryEquiv hD
  let := admissible_of_equiv e
  let S := D.filter fun v => EvenVertex v ∧ (v ∉ E ∨ v ∈ bd E)
  let R := {v : ↥(D : Set Lattice) | v.1 ∈ S}
  have hs : S ⊆ D := Finset.filter_subset _ _
  let flat : Height01 D := ⟨fun v => height01 v.1,
    fun v w => (isHeight_iff_adjacent height01).mp height01_isHeight v.1 w.1, fun _ _ => rfl⟩
  let _ : Nonempty (Pinned D S ∅) := ⟨flat, by
    intro v hv
    rw [extendHeight, dif_pos (hs hv)]
    exact if_pos (Finset.mem_filter.mp hv).2.1, by simp⟩
  let b : Pinned D S ∅ ≃ {x // record e R x = 0} :=
    Equiv.subtypeEquiv (Equiv.refl _) (by
      intro x
      constructor
      · rintro ⟨h, _⟩
        funext v
        by_cases hv : v ∈ R
        · rw [record, if_pos hv]
          have hx := h v.1 hv
          rw [extendHeight, dif_pos (show v.1 ∈ D from v.2)] at hx
          exact abs_eq_zero.mpr hx
        · exact if_neg hv
      · intro h
        refine ⟨?_, by simp⟩
        intro v hv
        have hx := congrFun h ⟨v, hs hv⟩
        rw [record, if_pos (show (⟨v, hs hv⟩ : ↥(D : Set Lattice)) ∈ R from hv)] at hx
        rw [extendHeight, dif_pos (hs hv)]
        exact abs_eq_zero.mp hx)
  let : Nonempty {x // record e R x = 0} := Nonempty.map b inferInstance
  obtain ⟨f, hf, hfx⟩ := exists_pinned_restriction_zero (S := S) (T := ∅) hED hE (by
    intro x v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact x.2.1 _ (Finset.mem_filter.mpr ⟨hED w.2, hE w hw,
      Or.inr (Finset.mem_image.mpr ⟨w, hw, rfl⟩)⟩)) (by
    intro v hv h
    rw [Finset.union_empty] at h
    exact (Finset.mem_filter.mp h).2.2.resolve_left (not_not.mpr hv))
  refine posterior_le (record e R) A T ?_ ?_
  · intro x
    refine le_trans (posterior_bound e R A ?_ x) ?_
    · intro y z hyz
      apply hmono y z
      intro v hv
      rw [extendHeight, dif_pos hv, extendHeight, dif_pos hv]
      exact hyz ⟨v, hv⟩
    · rw [← map_uniform_equiv b, ← hf, probability_map_preimage, probability_map_preimage]
      exact probability_mono (fun y hy => hsub y.1 (f y) (fun v hv => (congrArg abs (hfx y v hv)).symm.le) hy)
  · intro x y h
    apply hext x y
    intro v hv hev ho
    have hx := congrFun h ⟨v, hv⟩
    have hm : (⟨v, hv⟩ : ↥(D : Set Lattice)) ∈ R :=
      Finset.mem_filter.mpr ⟨hv, hev, Or.inl ho⟩
    rw [record, record, if_pos hm, if_pos hm] at hx
    rw [extendHeight, dif_pos hv, extendHeight, dif_pos hv]
    exact hx

end
end SquareIce.RaySpinka.SelectedZero
