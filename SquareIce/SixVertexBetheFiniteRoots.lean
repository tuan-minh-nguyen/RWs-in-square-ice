import SquareIce.SixVertexBetheWeight
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option warningAsError true

/-!
# Finite Bethe roots at square ice

We prove existence and uniqueness of the real finite Bethe roots for every
positive width and every up-arrow sector up to half filling. The solution
is symmetric and strictly ordered. We minimize the Yang--Yang action and
prove its coercivity, including the half-filled case.

The equations are the specialization of Duminil-Copin, Kozlowski, Krachun,
Manolescu and Tikhonovskaia, arXiv:2012.11675v2, (10), (19), Appendix A.1.
For square ice, the normalized interaction phase is the negative of the
normalized driving phase. The variational argument is described in
Section 3.1, Remark 13. We do not assume the existence of the roots.

This module does not identify a transfer-matrix eigenvector or establish
condensation of the finite roots.
-/

open MeasureTheory Set Filter Finset
open scoped Topology BigOperators

namespace SquareIce.SixVertexBethe

noncomputable section

theorem continuous_iceBethePhase : Continuous iceBethePhase :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_iceBethePhase x).continuousAt

theorem iceBethePhase_neg (x : ℝ) : iceBethePhase (-x) = -iceBethePhase x := by
  simp [iceBethePhase, Real.tanh_neg, neg_div, Real.arctan_neg]

theorem iceBethePhase_zero : iceBethePhase 0 = 0 := by simp [iceBethePhase]

theorem strictMono_iceBethePhase : StrictMono iceBethePhase :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_iceBethePhase x).deriv]
    exact iceBetheWeight_pos x

private def iceBetheActionTerm (x : ℝ) : ℝ := ∫ t in 0..x, iceBethePhase t

private theorem hasDerivAt_iceBetheActionTerm (x : ℝ) :
    HasDerivAt iceBetheActionTerm (iceBethePhase x) x := by
  exact intervalIntegral.integral_hasDerivAt_right
    (continuous_iceBethePhase.intervalIntegrable _ _)
    continuous_iceBethePhase.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous_iceBethePhase.continuousAt

private theorem continuous_iceBetheActionTerm : Continuous iceBetheActionTerm :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_iceBetheActionTerm x).continuousAt

private theorem iceBetheActionTerm_zero : iceBetheActionTerm 0 = 0 := by
  simp [iceBetheActionTerm]

private theorem iceBetheActionTerm_neg (x : ℝ) :
    iceBetheActionTerm (-x) = iceBetheActionTerm x := by
  have h := intervalIntegral.integral_comp_neg (f := iceBethePhase) (a := (0 : ℝ)) (b := x)
  simp only [iceBethePhase_neg, intervalIntegral.integral_neg, neg_zero] at h
  unfold iceBetheActionTerm
  calc
    _ = -(∫ t in -x..0, iceBethePhase t) := intervalIntegral.integral_symm _ _
    _ = _ := by rw [← h, neg_neg]

private theorem actionTerm_tangent (r x : ℝ) :
    iceBethePhase r * (x - r) ≤ iceBetheActionTerm x - iceBetheActionTerm r := by
  have hc : ConvexOn ℝ univ iceBetheActionTerm :=
    Monotone.convexOn_univ_of_deriv
      (fun x => (hasDerivAt_iceBetheActionTerm x).differentiableAt)
      (by
        intro x y hxy
        rw [(hasDerivAt_iceBetheActionTerm x).deriv,
          (hasDerivAt_iceBetheActionTerm y).deriv]
        exact strictMono_iceBethePhase.monotone hxy)
  rcases lt_trichotomy r x with h | h | h
  · have hs := hc.le_slope_of_hasDerivAt (mem_univ r) (mem_univ x) h
      (hasDerivAt_iceBetheActionTerm r)
    rw [slope_def_field] at hs
    exact (le_div_iff₀ (sub_pos.mpr h)).mp hs
  · subst x; simp
  · have hs := hc.slope_le_of_hasDerivAt (mem_univ x) (mem_univ r) h
      (hasDerivAt_iceBetheActionTerm r)
    rw [slope_def_field] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    nlinarith

private theorem actionTerm_linear_lower {a : ℝ} (ha : a < 1 / 6) :
    ∃ b : ℝ, ∀ x : ℝ, a * |x| - b ≤ iceBetheActionTerm x := by
  obtain ⟨r, hr⟩ := (tendsto_iceBethePhase_atTop.eventually (eventually_gt_nhds ha)).exists
  refine ⟨iceBethePhase r * r - iceBetheActionTerm r, fun x => ?_⟩
  have ht := actionTerm_tangent r |x|
  have hmul := mul_le_mul_of_nonneg_right hr.le (abs_nonneg x)
  have habs : iceBetheActionTerm |x| = iceBetheActionTerm x := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, iceBetheActionTerm_neg]
  rw [habs] at ht
  nlinarith

private def betheSign {n : ℕ} (i j : Fin n) : ℝ :=
  (if j < i then 1 else 0) - (if i < j then 1 else 0)

private def betheNumber {n : ℕ} (i : Fin n) : ℝ := (∑ j, betheSign i j) / 2

private theorem betheSign_swap {n : ℕ} (i j : Fin n) :
    betheSign j i = -betheSign i j := by unfold betheSign; ring

private theorem betheSign_mul_le {n : ℕ} (i j : Fin n) (t : ℝ) :
    betheSign i j * t ≤ |t| := by
  unfold betheSign
  rcases lt_trichotomy i j with h | h | h
  · simp only [not_lt.mpr h.le, if_false, h, if_true, zero_sub, neg_mul, one_mul]
    exact neg_le_abs t
  · subst j; simp
  · simp only [h, if_true, not_lt.mpr h.le, if_false, sub_zero, one_mul]
    exact le_abs_self t

private theorem betheNumber_eq {n : ℕ} (i : Fin n) :
    betheNumber i = (i : ℝ) - ((n : ℝ) - 1) / 2 := by
  have hleft : univ.filter (fun j : Fin n => j < i) = Finset.Iio i := by ext j; simp
  have hright : univ.filter (fun j : Fin n => i < j) = Finset.Ioi i := by ext j; simp
  have hi : i.val ≤ n - 1 := by omega
  have hn : 1 ≤ n := by omega
  simp only [betheNumber, betheSign, sum_sub_distrib, sum_boole, hleft, hright,
    Fin.card_Iio, Fin.card_Ioi]
  rw [Nat.cast_sub hi, Nat.cast_sub hn]
  ring

private theorem bethe_linear_eq {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, betheNumber i * x i) =
      (1 / 4 : ℝ) * ∑ i, ∑ j, betheSign i j * (x i - x j) := by
  have hswap : (∑ i, ∑ j, betheSign i j * x j) =
      -(∑ i, ∑ j, betheSign i j * x i) := by
    rw [sum_comm]
    calc
      _ = ∑ i, ∑ j, -(betheSign i j * x i) := by
        apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro j _
        rw [betheSign_swap i j, neg_mul]
      _ = _ := by simp only [sum_neg_distrib]
  simp_rw [mul_sub, sum_sub_distrib]
  rw [hswap]
  simp only [betheNumber, div_mul_eq_mul_div, sum_mul, ← sum_div]
  ring

private theorem bethe_linear_le {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, betheNumber i * x i) ≤ (1 / 4 : ℝ) * ∑ i, ∑ j, |x i - x j| := by
  rw [bethe_linear_eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => betheSign_mul_le i j _

private theorem bethe_pair_abs_le {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, ∑ j, |x i - x j|) ≤ 2 * ((n : ℝ) - 1) * ∑ i, |x i| := by
  have hrow (i : Fin n) : (∑ j, |x i - x j|) ≤
      (n : ℝ) * |x i| + (∑ j, |x j|) - 2 * |x i| := by
    calc
      _ ≤ ∑ j, (|x i| + |x j| - if i = j then 2 * |x i| else 0) := by
        apply sum_le_sum
        intro j _
        by_cases h : i = j
        · subst j; simp; ring_nf; exact le_rfl
        · simpa only [h, if_false, sub_zero, sub_zero, zero_sub, abs_neg] using
            abs_sub_le (x i) 0 (x j)
      _ = _ := by simp [sum_sub_distrib, sum_add_distrib]
  calc
    _ ≤ ∑ i, ((n : ℝ) * |x i| + (∑ j, |x j|) - 2 * |x i|) :=
      sum_le_sum fun i _ => hrow i
    _ = _ := by simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private def betheAction (N : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, iceBetheActionTerm (x i)) +
    (∑ i, ∑ j, iceBetheActionTerm (x i - x j)) / (2 * (N : ℝ)) -
    (∑ i, betheNumber i * x i) / (N : ℝ)

private theorem betheAction_continuous (N n : ℕ) :
    Continuous (betheAction N (n := n)) := by
  unfold betheAction
  exact ((continuous_finsetSum _ fun i _ =>
    continuous_iceBetheActionTerm.comp (continuous_apply i)).add
      ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_iceBetheActionTerm.comp ((continuous_apply i).sub
          (continuous_apply j))).div_const _)).sub
    ((continuous_finsetSum _ fun i _ => continuous_const.mul
      (continuous_apply i)).div_const _)

private theorem betheAction_coercive {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (hnN : 2 * n ≤ N) :
    ∃ c B : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ, c * ‖x‖ - B ≤ betheAction N x := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrel : (2 : ℝ) * n ≤ N := by exact_mod_cast hnN
  have hd : (0 : ℝ) < 2 * ((N : ℝ) + n - 1) := by linarith
  have ht : ((n : ℝ) - 1) / (2 * ((N : ℝ) + n - 1)) < (1 / 6 : ℝ) := by
    apply (div_lt_iff₀ hd).mpr
    linarith
  obtain ⟨a, hta, ha⟩ := exists_between ht
  have ha0 : 0 < a := (div_nonneg (by linarith : (0 : ℝ) ≤ n - 1) hd.le).trans_lt hta
  have hc : 0 < a - (1 / 2 - a) * ((n : ℝ) - 1) / (N : ℝ) := by
    have h := (div_lt_iff₀ hd).mp hta
    apply sub_pos.mpr
    apply (div_lt_iff₀ hNr).mpr
    nlinarith
  obtain ⟨b, hb⟩ := actionTerm_linear_lower ha
  let c := a - (1 / 2 - a) * ((n : ℝ) - 1) / (N : ℝ)
  let B := b * ((n : ℝ) + (n : ℝ) ^ 2 / (2 * (N : ℝ)))
  refine ⟨c, B, hc, fun x => ?_⟩
  let A := ∑ i, |x i|
  let P := ∑ i, ∑ j, |x i - x j|
  have hsingle : a * A - (n : ℝ) * b ≤ ∑ i, iceBetheActionTerm (x i) := by
    have h := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => hb (x i)
    simpa only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, A] using h
  have hpair : a * P - (n : ℝ) ^ 2 * b ≤ ∑ i, ∑ j, iceBetheActionTerm (x i - x j) := by
    have h := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) =>
      sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin n))) => hb (x i - x j)
    have hs : (∑ i : Fin n, ∑ j : Fin n, (a * |x i - x j| - b)) =
        a * P - (n : ℝ) ^ 2 * b := by
      simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, P]
      ring
    rwa [hs] at h
  have hcoef : (a / 2 - 1 / 4) / (N : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hNr.le
  have hnorm : ‖x‖ ≤ A := (pi_norm_le_iff_of_nonneg
    (sum_nonneg fun i _ => abs_nonneg (x i))).mpr fun i => by
      simpa only [Real.norm_eq_abs] using
        single_le_sum (fun j _ => abs_nonneg (x j)) (mem_univ i)
  calc
    c * ‖x‖ - B ≤ c * A - B := by gcongr
    _ = a * A + ((a / 2 - 1 / 4) / (N : ℝ)) *
        (2 * ((n : ℝ) - 1) * A) - B := by dsimp [c]; ring
    _ ≤ a * A + ((a / 2 - 1 / 4) / (N : ℝ)) * P - B := by
      exact sub_le_sub_right (add_le_add le_rfl
        (mul_le_mul_of_nonpos_left (bethe_pair_abs_le x) hcoef)) B
    _ = (a * A - (n : ℝ) * b) + (a * P - (n : ℝ) ^ 2 * b) /
        (2 * (N : ℝ)) - (P / 4) / (N : ℝ) := by dsimp [B]; ring
    _ ≤ betheAction N x := by
      exact sub_le_sub
        (add_le_add hsingle (div_le_div_of_nonneg_right hpair (by positivity)))
        (div_le_div_of_nonneg_right (by
          simpa only [div_eq_mul_inv, one_div, mul_comm, one_mul] using
            bethe_linear_le x) hNr.le)

private theorem betheAction_deriv_line {N n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => betheAction N (fun j => x j + t * if j = i then 1 else 0))
      (iceBethePhase (x i) + (∑ j, iceBethePhase (x i - x j)) / (N : ℝ) -
        betheNumber i / (N : ℝ)) 0 := by
  classical
  let v : Fin n → ℝ := fun j => if j = i then 1 else 0
  let γ : ℝ → Fin n → ℝ := fun t j => x j + t * v j
  have hγ (j : Fin n) : HasDerivAt (fun t => γ t j) (v j) 0 := by
    simpa only [γ, one_mul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (x j)
  have hγ0 (j : Fin n) : γ 0 j = x j := by simp [γ]
  have ht (j : Fin n) : HasDerivAt (fun t => iceBetheActionTerm (γ t j))
      (iceBethePhase (x j) * v j) 0 := by
    have h := (hasDerivAt_iceBetheActionTerm (γ 0 j)).comp 0 (hγ j)
    simpa only [hγ0, Function.comp_def] using h
  have hp (j k : Fin n) : HasDerivAt (fun t => iceBetheActionTerm (γ t j - γ t k))
      (iceBethePhase (x j - x k) * (v j - v k)) 0 := by
    have h := (hasDerivAt_iceBetheActionTerm (γ 0 j - γ 0 k)).comp 0 ((hγ j).sub (hγ k))
    simpa only [hγ0, Function.comp_def, Pi.sub_apply] using h
  have hs : (∑ j, iceBethePhase (x j) * v j) = iceBethePhase (x i) := by
    simp [v, mul_ite]
  have hl : (∑ j, betheNumber j * v j) = betheNumber i := by simp [v, mul_ite]
  have hpair : (∑ j, ∑ k, iceBethePhase (x j - x k) * (v j - v k)) =
      2 * ∑ j, iceBethePhase (x i - x j) := by
    simp only [mul_sub, sum_sub_distrib]
    have hfirst : (∑ j, ∑ k, iceBethePhase (x j - x k) * v j) =
        ∑ k, iceBethePhase (x i - x k) := by
      rw [sum_comm]
      simp [v, mul_ite]
    have hsecond : (∑ j, ∑ k, iceBethePhase (x j - x k) * v k) =
        -(∑ j, iceBethePhase (x i - x j)) := by
      simp only [v, mul_ite, mul_one, mul_zero, sum_ite_eq', Finset.mem_univ, if_true]
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro j _
      rw [← neg_sub (x i) (x j), iceBethePhase_neg]
    rw [hfirst, hsecond]
    ring
  have h := ((HasDerivAt.sum (u := univ) fun j _ => ht j).add
    ((HasDerivAt.sum (u := univ) fun j _ => HasDerivAt.sum (u := univ) fun k _ => hp j k).div_const
      (2 * (N : ℝ)))).sub
    ((HasDerivAt.sum (u := univ) fun j _ =>
      (hγ j).const_mul (betheNumber j)).div_const (N : ℝ))
  rw [hs, hl, hpair] at h
  convert! h using 1
  · funext t
    simp [betheAction, γ, v]
  · ring

/-- The finite logarithmic Bethe equations at square ice, with indices starting at zero. -/
def IceBetheRoots (N n : ℕ) (x : Fin n → ℝ) : Prop :=
  ∀ i, iceBethePhase (x i) + (∑ j, iceBethePhase (x i - x j)) / (N : ℝ) =
    ((i : ℝ) - ((n : ℝ) - 1) / 2) / (N : ℝ)

/-- Existence in every sector up to and including half filling. -/
theorem exists_iceBetheRoots {N n : ℕ} (hN : 0 < N) (hnN : 2 * n ≤ N) :
    ∃ x : Fin n → ℝ, IceBetheRoots N n x := by
  classical
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  obtain ⟨c, B, hc, hbound⟩ := betheAction_coercive hN hn hnN
  have hlim0 : Tendsto (fun x : Fin n → ℝ => c * ‖x‖)
      (cocompact (Fin n → ℝ)) atTop :=
    Tendsto.const_mul_atTop hc tendsto_norm_cocompact_atTop
  have hlim : Tendsto (betheAction N (n := n)) (cocompact (Fin n → ℝ)) atTop :=
    tendsto_atTop_mono hbound (by simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right (cocompact (Fin n → ℝ)) (-B) hlim0)
  obtain ⟨x, hx⟩ := (betheAction_continuous N n).exists_forall_le hlim
  refine ⟨x, fun i => ?_⟩
  have hm : IsLocalMin
      (fun t : ℝ => betheAction N (fun j => x j + t * if j = i then 1 else 0)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [zero_mul, add_zero] using hx (fun j => x j + t * if j = i then 1 else 0)
  have heq := hm.hasDerivAt_eq_zero (betheAction_deriv_line x i)
  rw [betheNumber_eq] at heq
  exact sub_eq_zero.mp heq

private theorem betheRoots_le {N n : ℕ} (hN : 0 < N) {x y : Fin n → ℝ}
    (hx : IceBetheRoots N n x) (hy : IceBetheRoots N n y) : ∀ i, x i ≤ y i := by
  classical
  rcases n.eq_zero_or_pos with rfl | hn
  · exact fun i => Fin.elim0 i
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, _, hi⟩ := exists_max_image (univ : Finset (Fin n))
    (fun j => x j - y j) univ_nonempty
  have hsum : (∑ j, iceBethePhase (y i - y j)) ≤
      ∑ j, iceBethePhase (x i - x j) := by
    apply sum_le_sum
    intro j _
    apply strictMono_iceBethePhase.monotone
    have hj := hi j (Finset.mem_univ j)
    linarith
  have hdiv := div_le_div_of_nonneg_right hsum (by exact_mod_cast hN.le : (0 : ℝ) ≤ N)
  have hp : iceBethePhase (x i) ≤ iceBethePhase (y i) := by
    have hxi := hx i
    have hyi := hy i
    linarith
  have hxy : x i ≤ y i := strictMono_iceBethePhase.le_iff_le.mp hp
  intro j
  have hj := hi j (Finset.mem_univ j)
  linarith

theorem iceBetheRoots_unique {N n : ℕ} (hN : 0 < N) {x y : Fin n → ℝ}
    (hx : IceBetheRoots N n x) (hy : IceBetheRoots N n y) : x = y := by
  funext i
  exact le_antisymm (betheRoots_le hN hx hy i) (betheRoots_le hN hy hx i)

theorem existsUnique_iceBetheRoots {N n : ℕ} (hN : 0 < N) (hnN : 2 * n ≤ N) :
    ∃! x : Fin n → ℝ, IceBetheRoots N n x := by
  obtain ⟨x, hx⟩ := exists_iceBetheRoots hN hnN
  exact ⟨x, hx, fun y hy => iceBetheRoots_unique hN hy hx⟩

theorem iceBetheRoots_strictMono {N n : ℕ} (hN : 0 < N) {x : Fin n → ℝ}
    (hx : IceBetheRoots N n x) : StrictMono x := by
  intro i j hij
  by_contra! hji
  have hp := strictMono_iceBethePhase.monotone hji
  have hsum : (∑ k, iceBethePhase (x j - x k)) ≤
      ∑ k, iceBethePhase (x i - x k) := by
    exact sum_le_sum fun k _ => strictMono_iceBethePhase.monotone (sub_le_sub_right hji _)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hd := div_le_div_of_nonneg_right hsum hNr.le
  have hnum : ((i : ℝ) - ((n : ℝ) - 1) / 2) / (N : ℝ) <
      ((j : ℝ) - ((n : ℝ) - 1) / 2) / (N : ℝ) := by
    apply (div_lt_div_iff_of_pos_right hNr).mpr
    exact sub_lt_sub_right (by exact_mod_cast hij) _
  have hxi := hx i
  have hxj := hx j
  linarith

private theorem betheNumber_rev {n : ℕ} (i : Fin n) :
    betheNumber i.rev = -betheNumber i := by
  have hi : i.val + 1 ≤ n := by omega
  rw [betheNumber_eq, betheNumber_eq]
  rw [Fin.val_rev, Nat.cast_sub hi, Nat.cast_add, Nat.cast_one]
  ring

private theorem betheRoots_reflect {N n : ℕ} {x : Fin n → ℝ}
    (hx : IceBetheRoots N n x) : IceBetheRoots N n (fun i => -x i.rev) := by
  intro i
  have hsum : (∑ j : Fin n, iceBethePhase (-x i.rev - -x j.rev)) =
      -(∑ j, iceBethePhase (x i.rev - x j)) := by
    calc
      _ = -(∑ j : Fin n, iceBethePhase (x i.rev - x j.rev)) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro j _
        rw [← iceBethePhase_neg]
        congr 1
        ring
      _ = _ := by
        exact congrArg Neg.neg (by
          simpa only [Fin.revPerm_apply] using
            Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n))
              (fun j => iceBethePhase (x i.rev - x j)))
  have heq := hx i.rev
  rw [← betheNumber_eq, betheNumber_rev, neg_div] at heq
  rw [iceBethePhase_neg, hsum, neg_div]
  rw [← betheNumber_eq]
  linarith

theorem iceBetheRoots_symmetric {N n : ℕ} (hN : 0 < N) {x : Fin n → ℝ}
    (hx : IceBetheRoots N n x) (i : Fin n) : x i.rev = -x i := by
  have heq := congrFun (iceBetheRoots_unique hN hx (betheRoots_reflect hx)) i
  linarith

/-- The finite square-ice Bethe equations have one symmetric strictly ordered solution. -/
theorem existsUnique_symmetric_strictMono_iceBetheRoots {N n : ℕ} (hN : 0 < N)
    (hnN : 2 * n ≤ N) :
    ∃! x : Fin n → ℝ, IceBetheRoots N n x ∧ StrictMono x ∧
      ∀ i, x i.rev = -x i := by
  obtain ⟨x, hx⟩ := exists_iceBetheRoots hN hnN
  exact ⟨x, ⟨hx, iceBetheRoots_strictMono hN hx, iceBetheRoots_symmetric hN hx⟩,
    fun y hy => iceBetheRoots_unique hN hy.1 hx⟩

end
end SquareIce.SixVertexBethe
