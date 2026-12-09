import SquareIce.SixVertexBetheFiniteRoots

set_option autoImplicit false
set_option warningAsError true

/-!
# Counting function and empirical measure of finite Bethe roots

We compare the empirical distribution of the constructed finite roots with
the counting function clipped at the sector endpoints. We prove the error
bound `1/(2N)` at every real argument, including the exterior of the root
interval. The equations are arXiv:2012.11675v2, (19), at square ice.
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

end
end SquareIce.SixVertexBethe
