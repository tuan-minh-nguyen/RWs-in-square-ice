import SquareIce.SixVertex.Bethe.FiniteRoots

set_option autoImplicit false
set_option warningAsError true

/-!
# Counting function and empirical measure of finite Bethe roots

We compare the empirical distribution of the constructed finite roots with
the counting function clipped at the sector endpoints. We prove the error
bound `1/(2N)` at every real argument, including the exterior of the root
interval. We also prove root separation and logarithmic-factor bounds,
including absence of a zero root when the up-arrow count is even.
The equations and logarithmic expression are arXiv:2012.11675v2, (19)
and Appendix A.1, at square ice.
-/

open MeasureTheory Set Filter Finset
open scoped Topology BigOperators

namespace SquareIce.SixVertexBethe
noncomputable section

def iceBetheCounting (N : ℕ) {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  iceBethePhase t + (∑ j, iceBethePhase (t - x j)) / (N : ℝ)

def iceBetheEmpiricalCDF (N : ℕ) {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ((univ.filter (fun j => x j ≤ t)).card : ℝ) / (N : ℝ)

private def betheClip (m u : ℝ) : ℝ := max (-m / 2) (min (m / 2) u)

theorem strictMono_iceBetheCounting {N n : ℕ} (hN : 0 < N) (x : Fin n → ℝ) :
    StrictMono (iceBetheCounting N x) := by
  intro a b hab
  have hs : (∑ j, iceBethePhase (a - x j)) ≤ ∑ j, iceBethePhase (b - x j) :=
    sum_le_sum fun j _ => strictMono_iceBethePhase.monotone (sub_le_sub_right hab.le _)
  exact add_lt_add_of_lt_of_le (strictMono_iceBethePhase hab)
    (div_le_div_of_nonneg_right hs (by exact_mod_cast hN.le))

theorem iceBetheEmpiricalCDF_bounds {N n : ℕ} (hN : 0 < N) (x : Fin n → ℝ) (t : ℝ) :
    0 ≤ iceBetheEmpiricalCDF N x t ∧ iceBetheEmpiricalCDF N x t ≤ (n : ℝ) / N := by
  refine ⟨by unfold iceBetheEmpiricalCDF; positivity, ?_⟩
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hN.le)
  exact_mod_cast (by simpa using
    Finset.card_le_card (filter_subset (fun j => x j ≤ t) (univ : Finset (Fin n))) :
      (univ.filter (fun j => x j ≤ t)).card ≤ n)

theorem iceBetheCounting_empirical_bound {N n : ℕ} (hN : 0 < N) {x : Fin n → ℝ}
    (hx : IceBetheRoots N n x) (t : ℝ) :
    |iceBetheEmpiricalCDF N x t - (n : ℝ) / N / 2 -
      max (-((n : ℝ) / N) / 2) (min (((n : ℝ) / N) / 2) (iceBetheCounting N x t))| ≤
      1 / (2 * (N : ℝ)) := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) ≤ (n : ℝ) / N := by positivity
  have he : (0 : ℝ) ≤ 1 / (2 * (N : ℝ)) := by positivity
  have hxmono := iceBetheRoots_strictMono hN hx
  have hFmono := (strictMono_iceBetheCounting hN x).monotone
  let S : Finset (Fin n) := univ.filter (fun j => x j ≤ t)
  let T : Finset (Fin n) := univ.filter (fun j => t < x j)
  let m : ℝ := (n : ℝ) / N
  let e : ℝ := 1 / (2 * (N : ℝ))
  let H : ℝ := iceBetheEmpiricalCDF N x t - m / 2
  let C : ℝ := betheClip m (iceBetheCounting N x t)
  have hHlow : -m / 2 ≤ H := by
    have h := (iceBetheEmpiricalCDF_bounds hN x t).1
    dsimp [H]; linarith
  have hHhigh : H ≤ m / 2 := by
    have h := (iceBetheEmpiricalCDF_bounds hN x t).2
    change iceBetheEmpiricalCDF N x t ≤ m at h
    dsimp [H]; linarith
  have hClow : -m / 2 ≤ C := le_max_left _ _
  have hChigh : C ≤ m / 2 := by
    apply max_le (by dsimp [m] at *; linarith) (min_le_left _ _)
  have hlower : H - e ≤ C := by
    rcases S.eq_empty_or_nonempty with hs | hs
    · have hE : iceBetheEmpiricalCDF N x t = 0 := by
        change (S.card : ℝ) / N = 0
        rw [hs]; simp
      dsimp [H, e] at *
      linarith
    · let i := S.max' hs
      have hi : i ∈ S := max'_mem S hs
      have hit : x i ≤ t := (mem_filter.mp hi).2
      have hS : S = Finset.Iic i := by
        ext j
        constructor
        · intro hj
          exact Finset.mem_Iic.mpr (le_max' S j hj)
        · intro hj
          exact mem_filter.mpr ⟨Finset.mem_univ j,
            (hxmono.monotone (Finset.mem_Iic.mp hj)).trans hit⟩
      have hcard : S.card = i.val + 1 := by rw [hS, Fin.card_Iic]
      have hnum : H - e = ((i : ℝ) - ((n : ℝ) - 1) / 2) / (N : ℝ) := by
        change (S.card : ℝ) / N - m / 2 - e = _
        rw [hcard, Nat.cast_add, Nat.cast_one]
        dsimp [m, e]
        field_simp
        ring
      have hFt : H - e ≤ iceBetheCounting N x t := by
        rw [hnum, ← hx i]
        exact hFmono hit
      exact le_max_of_le_right (le_min (by dsimp [e]; linarith) hFt)
  have hupper : C ≤ H + e := by
    rcases T.eq_empty_or_nonempty with ht | ht
    · have hS : S = Finset.univ := by
        ext j
        simp only [S, mem_filter, Finset.mem_univ, true_and, iff_true]
        by_contra hj
        have hjT : j ∈ T := mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hj⟩
        rw [ht] at hjT
        exact notMem_empty j hjT
      have hE : iceBetheEmpiricalCDF N x t = m := by
        change (S.card : ℝ) / N = m
        rw [hS]
        simp [m]
      dsimp [H, e] at *
      linarith
    · let i := T.min' ht
      have hi : i ∈ T := min'_mem T ht
      have hit : t < x i := (mem_filter.mp hi).2
      have hS : S = Finset.Iio i := by
        ext j
        constructor
        · intro hj
          apply Finset.mem_Iio.mpr
          exact hxmono.lt_iff_lt.mp (lt_of_le_of_lt (mem_filter.mp hj).2 hit)
        · intro hj
          apply mem_filter.mpr
          refine ⟨Finset.mem_univ j, ?_⟩
          by_contra hnot
          have hjT : j ∈ T := mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hnot⟩
          exact (not_le_of_gt (Finset.mem_Iio.mp hj)) (min'_le T j hjT)
      have hcard : S.card = i.val := by rw [hS, Fin.card_Iio]
      have hnum : H + e = ((i : ℝ) - ((n : ℝ) - 1) / 2) / (N : ℝ) := by
        change (S.card : ℝ) / N - m / 2 + e = _
        rw [hcard]
        dsimp [m, e]
        field_simp
        ring
      have hFt : iceBetheCounting N x t ≤ H + e := by
        rw [hnum, ← hx i]
        exact hFmono hit.le
      exact max_le (by dsimp [e]; linarith) ((min_le_right _ _).trans hFt)
  change |H - C| ≤ e
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def iceBetheEmpiricalMeasure (N : ℕ) {n : ℕ} (x : Fin n → ℝ) : Measure ℝ :=
  ∑ i, ((1 : NNReal) / (N : NNReal)) • Measure.dirac (x i)

instance instIsFiniteMeasureIceBetheEmpiricalMeasure (N n : ℕ) (x : Fin n → ℝ) : IsFiniteMeasure (iceBetheEmpiricalMeasure N x) := by
  unfold iceBetheEmpiricalMeasure
  infer_instance

theorem iceBetheEmpiricalMeasure_mass (N n : ℕ) (x : Fin n → ℝ) :
    (iceBetheEmpiricalMeasure N x).real Set.univ = (n : ℝ) / N := by
  simp [iceBetheEmpiricalMeasure, measureReal_def, Measure.finsetSum_apply,
    div_eq_mul_inv]

theorem iceBetheEmpiricalMeasure_integral (N n : ℕ) (x : Fin n → ℝ) (f : ℝ → ℝ) :
    (∫ y, f y ∂iceBetheEmpiricalMeasure N x) = (∑ i, f (x i)) / (N : ℝ) := by
  unfold iceBetheEmpiricalMeasure
  rw [integral_finsetSum_measure (fun i _ =>
    (integrable_dirac (by finiteness) : Integrable f (Measure.dirac (x i))).smul_measure_nnreal)]
  simp only [integral_smul_nnreal_measure, integral_dirac]
  rw [← Finset.smul_sum]
  simp [NNReal.smul_def, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem iceBetheEmpiricalMeasure_Iic (N n : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    (iceBetheEmpiricalMeasure N x).real (Set.Iic t) = iceBetheEmpiricalCDF N x t := by
  classical
  calc
    _ = ∫ y, (Set.Iic t).indicator (fun _ => (1 : ℝ)) y ∂iceBetheEmpiricalMeasure N x := by
      rw [integral_indicator measurableSet_Iic, integral_const]
      simp
    _ = _ := by
      rw [iceBetheEmpiricalMeasure_integral]
      simp [Set.indicator_apply, iceBetheEmpiricalCDF, sum_boole]

theorem hasDerivAt_iceBetheCounting (N n : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (iceBetheCounting N x)
      (iceBetheWeight t + (∑ j, iceBetheWeight (t - x j)) / (N : ℝ)) t := by
  have h := (hasDerivAt_iceBethePhase t).add
    ((HasDerivAt.sum (u := Finset.univ) fun j _ =>
      (hasDerivAt_iceBethePhase (t - x j)).comp t ((hasDerivAt_id t).sub_const (x j))).div_const
        (N : ℝ))
  convert! h using 1
  · funext u; simp [iceBetheCounting]
  · simp

private theorem counting_deriv_le {N n : ℕ} (hN : 0 < N) (x : Fin n → ℝ) (t : ℝ) :
    deriv (iceBetheCounting N x) t ≤ 1 + (n : ℝ) / N := by
  rw [(hasDerivAt_iceBetheCounting N n x t).deriv]
  apply add_le_add (iceBetheWeight_le_one t)
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hN.le)
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => iceBetheWeight_le_one _
    _ = _ := by simp

theorem iceBetheRoots_separation {N n : ℕ} (hN : 0 < N) {x : Fin n → ℝ}
    (hx : IceBetheRoots N n x) {i j : Fin n} (hij : i ≤ j) :
    ((j : ℝ) - (i : ℝ)) / ((N : ℝ) + n) ≤ x j - x i := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hS : (0 : ℝ) < (N : ℝ) + n := by positivity
  have hdiff := image_sub_le_mul_sub_of_deriv_le
    (fun t => (hasDerivAt_iceBetheCounting N n x t).differentiableAt)
    (counting_deriv_le hN x) ((iceBetheRoots_strictMono hN hx).monotone hij)
  have hC (k : Fin n) : iceBetheCounting N x (x k) =
      ((k : ℝ) - ((n : ℝ) - 1) / 2) / (N : ℝ) := hx k
  rw [hC j, hC i] at hdiff
  apply (div_le_iff₀ hS).mpr
  calc
    _ = (N : ℝ) * (((j : ℝ) - ((n : ℝ) - 1) / 2) / N -
        ((i : ℝ) - ((n : ℝ) - 1) / 2) / N) := by field_simp; ring
    _ ≤ (N : ℝ) * ((1 + (n : ℝ) / N) * (x j - x i)) :=
      mul_le_mul_of_nonneg_left hdiff hNr.le
    _ = _ := by field_simp

theorem iceBetheRoots_abs_sub_ge {N n : ℕ} (hN : 0 < N) {x : Fin n → ℝ}
    (hx : IceBetheRoots N n x) {i j : Fin n} (hij : i ≠ j) :
    1 / ((N : ℝ) + n) ≤ |x i - x j| := by
  have hS : (0 : ℝ) < (N : ℝ) + n := by positivity
  have hstep {a b : Fin n} (hab : a < b) :
      1 / ((N : ℝ) + n) ≤ x b - x a := by
    have hcast : (a : ℝ) + 1 ≤ (b : ℝ) := by
      exact_mod_cast (show a.val + 1 ≤ b.val from hab)
    exact (div_le_div_of_nonneg_right (by linarith : (1 : ℝ) ≤ (b : ℝ) - a) hS.le).trans
      (iceBetheRoots_separation hN hx hab.le)
  rcases lt_or_gt_of_ne hij with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      ((iceBetheRoots_strictMono hN hx).monotone h.le))]
    exact hstep h
  · rw [abs_of_nonneg (sub_nonneg.mpr ((iceBetheRoots_strictMono hN hx).monotone h.le))]
    exact hstep h

theorem iceBetheRoots_abs_ge {N n : ℕ} (hN : 0 < N) {x : Fin n → ℝ}
    (hx : IceBetheRoots N n x) (i : Fin n) (hi : x i ≠ 0) :
    1 / (2 * ((N : ℝ) + n)) ≤ |x i| := by
  have hrev := iceBetheRoots_symmetric hN hx i
  have hne : i ≠ i.rev := by
    intro heq
    rw [← heq] at hrev
    exact hi (by linarith)
  have hgap := iceBetheRoots_abs_sub_ge hN hx hne
  rw [hrev, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hgap
  have hS : (0 : ℝ) < (N : ℝ) + n := by positivity
  apply (div_le_iff₀ (by positivity : 0 < 2 * ((N : ℝ) + n))).mpr
  have h := (div_le_iff₀ hS).mp hgap
  nlinarith

theorem iceBetheRoots_logWeight_le {N n : ℕ} (hN : 0 < N) {x : Fin n → ℝ}
    (hx : IceBetheRoots N n x) (i : Fin n) :
    (1 / 2) * Real.log (1 + (3 / 4) / Real.sinh (x i) ^ 2) ≤
      Real.log (2 * ((N : ℝ) + n)) := by
  let S : ℝ := (N : ℝ) + n
  have hS : 0 < S := by dsimp [S]; positivity
  have hS1 : 1 ≤ S := by
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [S]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  by_cases hi : x i = 0
  · simp only [hi, Real.sinh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, add_zero, Real.log_one, mul_zero]
    exact Real.log_nonneg (by change (1 : ℝ) ≤ 2 * S; linarith)
  have hroot := iceBetheRoots_abs_ge hN hx i hi
  have hsinh : |x i| ≤ |Real.sinh (x i)| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg (x i))
  have hprod : (1 : ℝ) ≤ 2 * S * |Real.sinh (x i)| := by
    have h := (div_le_iff₀ (by positivity : 0 < 2 * S)).mp (hroot.trans hsinh)
    linarith
  have hsq : (1 : ℝ) ≤ 4 * S ^ 2 * Real.sinh (x i) ^ 2 := by
    calc
      _ = 1 * 1 := by ring
      _ ≤ (2 * S * |Real.sinh (x i)|) * (2 * S * |Real.sinh (x i)|) :=
        mul_le_mul hprod hprod (by norm_num) (by positivity)
      _ = _ := by rw [← sq_abs (Real.sinh (x i))]; ring
  have hsqpos : 0 < Real.sinh (x i) ^ 2 := by
    by_contra h
    have hz : Real.sinh (x i) ^ 2 = 0 := le_antisymm (le_of_not_gt h) (sq_nonneg _)
    rw [hz,mul_zero] at hsq
    linarith
  have hratio : (3 / 4) / Real.sinh (x i) ^ 2 ≤ 3 * S ^ 2 := by
    apply (div_le_iff₀ hsqpos).mpr
    nlinarith [hsq]
  calc
    _ ≤ (1 / 2) * Real.log (1 + 3 * S ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (add_le_add le_rfl hratio)) (by norm_num)
    _ ≤ (1 / 2) * Real.log ((2 * S) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.log_le_log (by positivity)
      nlinarith [sq_nonneg (S - 1)]
    _ = _ := by rw [Real.log_pow]; dsimp [S]; ring

theorem iceBetheRoots_ne_zero_of_even {N n : ℕ} (hN : 0 < N) {x : Fin n → ℝ}
    (hx : IceBetheRoots N n x) (hn : Even n) (i : Fin n) : x i ≠ 0 := by
  intro hi
  have hrev := iceBetheRoots_symmetric hN hx i
  have heq : x i.rev = x i := by rw [hrev,hi]; simp
  have hind := (iceBetheRoots_strictMono hN hx).injective heq
  have hval := congrArg Fin.val hind
  rw [Fin.val_rev] at hval
  obtain ⟨k,hk⟩ := hn
  have hlt := i.isLt
  omega


end
end SquareIce.SixVertexBethe
