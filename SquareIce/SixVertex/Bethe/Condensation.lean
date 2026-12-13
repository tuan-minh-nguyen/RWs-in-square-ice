import SquareIce.SixVertex.Bethe.Counting
import SquareIce.SixVertex.Bethe.ContinuumCounting

set_option autoImplicit false
set_option warningAsError true

/-!
# Quantitative condensation of the finite square-ice Bethe roots

For every positive width and every sector up to half filling, we construct
the finite roots and the matching continuum measure. The two distribution
functions differ by at most `3/(4N)` everywhere. We prove this uniformly
through half filling, using the counting-function equation and the
square-ice phase comparison of total mass `1/3`.

The density, normalization and finite equations are arXiv:2012.11675v2,
(15), (16), (19). We prove the distribution-function form of quantitative
condensation directly. A transfer-matrix eigenvalue identification is not
assumed or proved in this module.
-/

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SquareIce.SixVertexBethe
noncomputable section

private theorem clip_abs_sub_le (m u v : ℝ) :
    |max (-m / 2) (min (m / 2) u) - max (-m / 2) (min (m / 2) v)| ≤ |u - v| := by
  have hmin : |min (m / 2) u - min (m / 2) v| ≤ |u - v| := by
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    exact max_le (by simp) le_rfl
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  exact max_le (by simp) hmin

private theorem cdf_bound {N n : ℕ} (hN : 0 < N) {x : Fin n → ℝ}
    (hx : IceBetheRoots N n x) {s : Set ℝ} (hs : MeasurableSet s)
    (hm : iceBetheMass s = (n : ℝ) / N)
    (hclip : ∀ t, (iceBetheMeasure s).real (Iic t) - ((n : ℝ) / N) / 2 =
      max (-((n : ℝ) / N) / 2)
        (min (((n : ℝ) / N) / 2) (iceBetheContinuumCounting s t))) (t : ℝ) :
    |iceBetheEmpiricalCDF N x t - (iceBetheMeasure s).real (Iic t)| ≤
      3 / (4 * (N : ℝ)) := by
  let M : ℝ := (n : ℝ) / N
  let e : ℝ := 1 / (2 * (N : ℝ))
  let D : ℝ := ⨆ u : ℝ, |iceBetheEmpiricalCDF N x u - (iceBetheMeasure s).real (Iic u)|
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hmass : (iceBetheEmpiricalMeasure N x).real univ = (iceBetheMeasure s).real univ := by
    rw [iceBetheEmpiricalMeasure_mass, iceBetheMeasure_mass hs, hm]
  have hpointM (u : ℝ) :
      |iceBetheEmpiricalCDF N x u - (iceBetheMeasure s).real (Iic u)| ≤ M := by
    have hE := iceBetheEmpiricalCDF_bounds hN x u
    have hν₀ : 0 ≤ (iceBetheMeasure s).real (Iic u) := ENNReal.toReal_nonneg
    have hν := measureReal_mono (μ := iceBetheMeasure s) (subset_univ (Iic u))
    rw [iceBetheMeasure_mass hs, hm] at hν
    apply abs_le.mpr
    dsimp [M]
    constructor <;> linarith [hE.1,hE.2]
  have hbdd : BddAbove (Set.range (fun u : ℝ =>
      |iceBetheEmpiricalCDF N x u - (iceBetheMeasure s).real (Iic u)|)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨u,rfl⟩
    exact hpointM u
  have hD (u : ℝ) : |iceBetheEmpiricalCDF N x u - (iceBetheMeasure s).real (Iic u)| ≤ D :=
    le_ciSup hbdd u
  have hphase (u : ℝ) :
      |iceBetheCounting N x u - iceBetheContinuumCounting s u| ≤ D / 3 := by
    have hCDF (v : ℝ) : |(iceBetheEmpiricalMeasure N x).real (Iic v) -
        (iceBetheMeasure s).real (Iic v)| ≤ D := by
      rw [iceBetheEmpiricalMeasure_Iic]
      exact hD v
    have h := iceBethePhase_integral_cdf_bound (iceBetheEmpiricalMeasure N x)
      (iceBetheMeasure s) hmass hCDF u
    rw [iceBetheEmpiricalMeasure_integral] at h
    have heq : iceBetheCounting N x u - iceBetheContinuumCounting s u =
        (∑ j, iceBethePhase (u - x j)) / (N : ℝ) -
          ∫ y, iceBethePhase (u - y) ∂iceBetheMeasure s := by
      unfold iceBetheCounting iceBetheContinuumCounting
      ring
    rw [heq]
    exact h
  have hpoint (u : ℝ) :
      |iceBetheEmpiricalCDF N x u - (iceBetheMeasure s).real (Iic u)| ≤ e + D / 3 := by
    have heq : iceBetheEmpiricalCDF N x u - (iceBetheMeasure s).real (Iic u) =
        (iceBetheEmpiricalCDF N x u - M / 2 -
          max (-M / 2) (min (M / 2) (iceBetheCounting N x u))) +
        (max (-M / 2) (min (M / 2) (iceBetheCounting N x u)) -
          max (-M / 2) (min (M / 2) (iceBetheContinuumCounting s u))) := by
      rw [← hclip u]
      ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add
      (iceBetheCounting_empirical_bound hN hx u)
      ((clip_abs_sub_le M _ _).trans (hphase u)))
  have hsup : D ≤ e + D / 3 := ciSup_le hpoint
  have hbound : D ≤ 3 / (4 * (N : ℝ)) := by
    have he : 3 / (4 * (N : ℝ)) = (3 / 2) * e := by dsimp [e]; ring
    rw [he]
    linarith
  exact (hD t).trans hbound

theorem iceBetheRoots_cdf_Icc {N n : ℕ} (hN : 0 < N) {x : Fin n → ℝ}
    (hx : IceBetheRoots N n x) {q : ℝ} (hq : 0 ≤ q)
    (hm : iceBetheMass (Icc (-q) q) = (n : ℝ) / N) (t : ℝ) :
    |iceBetheEmpiricalCDF N x t - (iceBetheMeasure (Icc (-q) q)).real (Iic t)| ≤
      3 / (4 * (N : ℝ)) := by
  apply cdf_bound hN hx measurableSet_Icc hm _ t
  intro u
  rw [← hm]
  exact iceBetheContinuumCounting_Icc_cdf hq u

private theorem half_mass {N n : ℕ} (hN : 0 < N) (hn : 2 * n = N) :
    (n : ℝ) / N = 1 / 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have heq : (2 : ℝ) * n = N := by exact_mod_cast hn
  apply (div_eq_iff hNr.ne').mpr
  linarith

theorem iceBetheRoots_cdf_univ {N n : ℕ} (hN : 0 < N) {x : Fin n → ℝ}
    (hx : IceBetheRoots N n x) (hn : 2 * n = N) (t : ℝ) :
    |iceBetheEmpiricalCDF N x t - (iceBetheMeasure univ).real (Iic t)| ≤
      3 / (4 * (N : ℝ)) := by
  have hm := half_mass hN hn
  have hm' : iceBetheMass univ = (n : ℝ) / N := by rw [iceBetheMass_univ, hm]
  apply cdf_bound hN hx MeasurableSet.univ hm' _ t
  intro u
  rw [hm]
  convert iceBetheContinuumCounting_univ_cdf u using 1 <;> norm_num

theorem exists_iceBetheRoots_quantitative_condensation {N n : ℕ} (hN : 0 < N)
    (hnN : 2 * n ≤ N) :
    ∃ (x : Fin n → ℝ) (s : Set ℝ), IceBetheRoots N n x ∧
      (s = univ ∨ ∃ q : ℝ, 0 ≤ q ∧ s = Icc (-q) q) ∧
      iceBetheMass s = (n : ℝ) / N ∧
      ∀ t, |iceBetheEmpiricalCDF N x t - (iceBetheMeasure s).real (Iic t)| ≤
        3 / (4 * (N : ℝ)) := by
  obtain ⟨x,hx⟩ := exists_iceBetheRoots hN hnN
  by_cases hn : 2 * n = N
  · exact ⟨x,univ,hx,Or.inl rfl,
      by rw [iceBetheMass_univ, half_mass hN hn],
      iceBetheRoots_cdf_univ hN hx hn⟩
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hstrict : (2 : ℝ) * n < N := by exact_mod_cast lt_of_le_of_ne hnN hn
    have hm : (n : ℝ) / N < 1 / 2 := (div_lt_iff₀ hNr).mpr (by linarith)
    obtain ⟨q,hq,hmass⟩ := exists_iceBetheMass_Icc_eq (m := (n : ℝ) / N)
      (by positivity) hm
    exact ⟨x,Icc (-q) q,hx,Or.inr ⟨q,hq,rfl⟩,hmass,
      iceBetheRoots_cdf_Icc hN hx hq hmass⟩

end
end SquareIce.SixVertexBethe
