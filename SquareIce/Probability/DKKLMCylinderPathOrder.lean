import SquareIce.Probability.DKKLMRectanglePathOrder
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

set_option autoImplicit false
set_option warningAsError true

/-! # Cyclic order for paths across a cylinder

We lift the circular projections to the real line. Order between paths
and between their integer translates follows from rectangle order.
This is the order argument used for the annular crossings in DKKLM,
arXiv:2603.06268v1, (339) and (343).
-/

open Set
open scoped unitInterval

namespace SquareIce

/-- Lifting a disjoint family of cylinder crossings with ordered initial
endpoints in one period gives terminal endpoints in the same order and
again within one period. -/
theorem exists_ordered_end_lifts_of_disjoint_cylinder_paths
    {ι : Type*} [Preorder ι] {c : ℝ} (hc : 0 < c)
    {s : ι → ℝ} {e : ι → AddCircle c}
    (γ : ∀ i, Path (0, (↑(s i) : AddCircle c)) (1, e i))
    (hbetween : ∀ i t, (γ i t).1 ∈ Icc (0 : ℝ) 1)
    (hdisj : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))))
    (horder : StrictMono s) (hwidth : ∀ i j, s i < s j + c) :
    ∃ t : ι → ℝ, (∀ i, (↑(t i) : AddCircle c) = e i) ∧
      StrictMono t ∧ ∀ i j, t i < t j + c := by
  let cov : IsCoveringMap ((↑) : ℝ → AddCircle c) := AddCircle.isCoveringMap_coe c
  let A (i : ι) : C(I, AddCircle c) := ⟨fun t => (γ i t).2, continuous_snd.comp (γ i).continuous⟩
  let F (i : ι) : C(I, ℝ) :=
    cov.liftPath (A i) (s i) (by change (γ i 0).2 = _; rw [(γ i).source])
  have hF₀ (i : ι) : F i 0 = s i := cov.liftPath_zero ..
  have hF (i : ι) (t : I) : (↑(F i t) : AddCircle c) = (γ i t).2 :=
    congrFun (cov.liftPath_lifts ..) t
  let lift (i : ι) (d : ℝ) : Path ((0 : ℝ), s i + d) (1, F i 1 + d) :=
    ⟨⟨fun t => ((γ i t).1, F i t + d),
      (continuous_fst.comp (γ i).continuous).prodMk ((F i).continuous.add continuous_const)⟩,
      by
        change (((γ i 0).1, F i 0 + d) : ℝ × ℝ) = (0, s i + d)
        rw [(γ i).source, hF₀],
      by
        change (((γ i 1).1, F i 1 + d) : ℝ × ℝ) = (1, F i 1 + d)
        rw [(γ i).target]⟩
  let project (z : ℝ × ℝ) : ℝ × AddCircle c := (z.1, z.2)
  have hproj (i : ι) (t : I) {d : ℝ} (hd : (↑d : AddCircle c) = 0) :
      project (lift i d t) = γ i t := by
    refine Prod.ext (by rfl) ?_
    change (↑(F i t + d) : AddCircle c) = (γ i t).2
    rw [AddCircle.coe_add, hd, add_zero, hF]
  have hstep (i j : ι) (hij : i ≠ j) {d : ℝ} (hd : (↑d : AddCircle c) = 0)
      (hs : s i < s j + d) : F i 1 < F j 1 + d := by
    have hsep : Disjoint (range (lift i 0)) (range (lift j d)) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      have he : γ j v = γ i u := by
        simpa only [hproj j v hd, hproj i u (AddCircle.coe_zero c)] using congrArg project hv
      exact Set.disjoint_left.mp (hdisj hij) ⟨u, rfl⟩ ⟨v, he⟩
    have h := endpoint_order_of_disjoint_horizontal_paths (lift i 0) (lift j d)
      rfl rfl rfl rfl (hbetween i) (hbetween j) hsep (by simpa using hs)
    simpa using h
  refine ⟨fun i => F i 1, fun i => (hF i 1).trans (congrArg Prod.snd (γ i).target),
    ?_, ?_⟩
  · intro i j hij
    simpa using hstep i j hij.ne (AddCircle.coe_zero c) (by simpa using horder hij)
  · intro i j
    by_cases h : i = j
    · subst j
      exact lt_add_of_pos_right _ hc
    · exact hstep i j h (AddCircle.coe_period c) (hwidth i j)

/-- A family is cyclically ordered when it has strictly increasing real
representatives contained in a single turn. -/
def CyclicallyOrdered {ι : Type*} [Preorder ι] {c : ℝ} (p : ι → AddCircle c) : Prop :=
  ∃ a : ι → ℝ, (∀ i, (↑(a i) : AddCircle c) = p i) ∧ StrictMono a ∧
    ∀ i j, a i < a j + c

theorem cyclicallyOrdered_iff_of_disjoint_cylinder_paths
    {ι : Type*} [Preorder ι] {c : ℝ} (hc : 0 < c) {s e : ι → AddCircle c}
    (γ : ∀ i, Path ((0 : ℝ), s i) (1, e i))
    (hbetween : ∀ i t, (γ i t).1 ∈ Icc (0 : ℝ) 1)
    (hdisj : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j)))) :
    CyclicallyOrdered s ↔ CyclicallyOrdered e := by
  have forward {a b : ι → AddCircle c}
      (P : ∀ i, Path ((0 : ℝ), a i) (1, b i))
      (hP : ∀ i t, (P i t).1 ∈ Icc (0 : ℝ) 1)
      (hsep : Pairwise (fun i j => Disjoint (range (P i)) (range (P j)))) :
      CyclicallyOrdered a → CyclicallyOrdered b := by
    rintro ⟨u, hu, hmono, hwidth⟩
    let Q (i : ι) : Path ((0 : ℝ), ↑(u i)) (1, b i) :=
      (P i).cast (Prod.ext rfl (hu i)) rfl
    exact exists_ordered_end_lifts_of_disjoint_cylinder_paths hc Q hP hsep hmono hwidth
  refine ⟨forward γ hbetween hdisj, ?_⟩
  let f (z : ℝ × AddCircle c) : ℝ × AddCircle c := (1 - z.1, z.2)
  have hf : Continuous f :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hi : Function.Injective f := by
    intro u v he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact Prod.ext (by change 1 - u.1 = 1 - v.1 at h₁; linarith) h₂
  let δ (i : ι) : Path ((0 : ℝ), e i) (1, s i) :=
    ((γ i).symm.map hf).cast (by simp [f]) (by simp [f])
  apply forward δ
  · intro i t
    change 1 - (γ i (unitInterval.symm t)).1 ∈ Icc (0 : ℝ) 1
    obtain ⟨h₁, h₂⟩ := hbetween i (unitInterval.symm t)
    exact ⟨sub_nonneg.mpr h₂, sub_le_self _ h₁⟩
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨u, hu⟩ ⟨v, hv⟩
    have he : f (γ j (unitInterval.symm v)) = f (γ i (unitInterval.symm u)) := hv.trans hu.symm
    exact Set.disjoint_left.mp (hdisj hij) ⟨unitInterval.symm u, rfl⟩
      ⟨unitInterval.symm v, hi he⟩

theorem CyclicallyOrdered.comp_strictMono {ι κ : Type*} [Preorder ι] [Preorder κ]
    {c : ℝ} {p : ι → AddCircle c} (h : CyclicallyOrdered p) {f : κ → ι}
    (hf : StrictMono f) : CyclicallyOrdered (fun i => p (f i)) := by
  obtain ⟨a, ha, ha', haw⟩ := h
  exact ⟨fun i => a (f i), fun i => ha (f i), ha'.comp hf, fun i j => haw (f i) (f j)⟩

theorem CyclicallyOrdered.rotate {n : ℕ} {c : ℝ} (hc : 0 < c)
    {p : Fin n → AddCircle c} (h : CyclicallyOrdered p) (a : Fin n) :
    CyclicallyOrdered (fun i => p (i + a)) := by
  obtain ⟨v, hv, hmono, hw⟩ := h
  have hnowrap (i : Fin n) (hi : ¬ n ≤ i.val + a.val) : (i + a).val = i.val + a.val :=
    Nat.mod_eq_of_lt (lt_of_not_ge hi)
  have hwrap (i : Fin n) (hi : n ≤ i.val + a.val) : (i + a).val = i.val + a.val - n := by
    change (i.val + a.val) % n = _
    rw [Nat.mod_eq_sub_mod hi, Nat.mod_eq_of_lt (by omega)]
  let z (i : Fin n) := v (i + a) + if n ≤ i.val + a.val then c else 0
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i
    simp only [z, AddCircle.coe_add, hv]
    split_ifs <;> simp only [AddCircle.coe_period, AddCircle.coe_zero, add_zero]
  · intro i j hij
    change i.val < j.val at hij
    dsimp only [z]
    by_cases hi : n ≤ i.val + a.val <;> by_cases hj : n ≤ j.val + a.val
    · have hlt : i + a < j + a := by
        change (i + a).val < (j + a).val
        rw [hwrap i hi, hwrap j hj]
        omega
      simp only [if_pos hi, if_pos hj, add_lt_add_iff_right]
      exact hmono hlt
    · omega
    · simpa only [if_neg hi, if_pos hj, add_zero] using hw (i + a) (j + a)
    · have hlt : i + a < j + a := by
        change (i + a).val < (j + a).val
        rw [hnowrap i hi, hnowrap j hj]
        omega
      simp only [if_neg hi, if_neg hj, add_zero]
      exact hmono hlt
  · intro i j
    dsimp only [z]
    by_cases hi : n ≤ i.val + a.val <;> by_cases hj : n ≤ j.val + a.val
    · simp only [if_pos hi, if_pos hj]
      linarith [hw (i + a) (j + a)]
    · have hlt : i + a < j + a := by
        change (i + a).val < (j + a).val
        rw [hwrap i hi, hnowrap j hj]
        omega
      simpa only [if_pos hi, if_neg hj, add_zero, add_lt_add_iff_right] using hmono hlt
    · simp only [if_neg hi, if_pos hj, add_zero]
      linarith [hw (i + a) (j + a)]
    · simpa only [if_neg hi, if_neg hj, add_zero] using hw (i + a) (j + a)

/-- Choosing the least representative in the reference turn as the first
index converts cyclic order to strict order in that turn. -/
theorem CyclicallyOrdered.exists_strictMono_rotate {n : ℕ} {c : ℝ} (hc : 0 < c)
    (hn : 0 < n) {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Ico 0 c)
    (h : CyclicallyOrdered (fun i => (↑(p i) : AddCircle c))) :
    ∃ a : Fin n, StrictMono (fun i => p (i + a)) := by
  classical
  let _ : Fact (0 < c) := ⟨hc⟩
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ p ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨v, hv, hmono, hw⟩ := h.rotate hc a
  have h₀ : i₀ + a = a := by
    apply Fin.ext
    change (0 + a.val) % n = a.val
    simp only [zero_add, Nat.mod_eq_of_lt a.isLt]
  have hrepr (i : Fin n) : v i - v i₀ + p a = p (i + a) := by
    have hmin : v i₀ ≤ v i := hmono.monotone (show i₀ ≤ i from Nat.zero_le _)
    have hvia : p a ≤ p (i + a) := ha _ (Finset.mem_univ _)
    refine (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show v i - v i₀ + p a ∈ Ico (p a) (p a + c) from
        ⟨by linarith, by linarith [hw i i₀]⟩)
      (show p (i + a) ∈ Ico (p a) (p a + c) from
        ⟨hvia, by linarith [(hp (i + a)).2, (hp a).1]⟩)).mp ?_
    simp only [AddCircle.coe_add, AddCircle.coe_sub, hv, h₀, sub_add_cancel]
  refine ⟨a, fun i j hij => ?_⟩
  dsimp only
  rw [← hrepr i, ← hrepr j]
  linarith [hmono hij]

end SquareIce
