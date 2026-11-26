/-
The time-moment and reverse-Laplace assembly following the literal square-ice
QIP covariance clause.  The physical cutoff-scale two-sided estimate remains
an explicit hypothesis; no cutoff asymptotic, product-UI argument, QIP, or
unconditional MainMomentStatement is asserted here.
-/
import SquareIce.Probability.FullPlaneTauberianAssembly
import SquareIce.Probability.QuenchedJ1Statement

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume
open SquareIce.FullPlaneWalk

noncomputable section

/-- The trace of the normalized annealed second-moment matrix tends to two.
This uses only the covariance clause, not weak convergence of unbounded path
functionals. -/
theorem tendsto_normalizedFullPlaneAnnealedSecondMoment
    (D : StationaryModel) (start : Lattice) (sbar : ℝ → ℝ)
    (hcov : NormalizedIdentityCovariance D sbar start) :
    Tendsto (fun T : ℝ≥0 => (paperSpatialScale sbar T)⁻¹ ^ 2 *
      fullPlaneAnnealedSecondMoment D start (T : ℝ)) atTop (𝓝 2) := by
  have h := (hcov 0 0).add (hcov 1 1)
  convert h using 1
  · funext T
    simp only [normalizedFullPlaneAnnealedSecondMomentEntry]
    rw [← mul_add]
    have htrace := fullPlaneAnnealedSecondMomentEntry_trace D start (T : ℝ)
    rw [Fin.sum_univ_two] at htrace
    rw [← htrace]
  · norm_num

/-- Covariance and a two-sided logarithmic estimate for the *square* of the
literal `paperSpatialScale` give the exact eventual time-moment bounds. -/
theorem fullPlane_eventual_timeBounds_of_normalizedIdentityCovariance
    (D : StationaryModel) (start : Lattice) (sbar : ℝ → ℝ)
    {c C T₀ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hscale : ∀ t : ℝ, T₀ ≤ t →
      c * (t * Real.sqrt (Real.log t)) ≤
          (paperSpatialScale sbar (Real.toNNReal t)) ^ 2 ∧
        (paperSpatialScale sbar (Real.toNNReal t)) ^ 2 ≤
          C * (t * Real.sqrt (Real.log t)))
    (hcov : NormalizedIdentityCovariance D sbar start) :
    ∃ K T : ℝ, 1 < K ∧
      TimeLogBoundsFrom (fullPlaneAnnealedSecondMoment D start) K T := by
  let K : ℝ := 1 + c⁻¹ + 3 * C
  have hKc : c⁻¹ ≤ K := by
    dsimp [K]
    linarith [mul_nonneg (by norm_num : 0 ≤ (3 : ℝ)) hC.le]
  have hKC : 3 * C ≤ K := by
    dsimp [K]
    linarith [inv_nonneg.mpr hc.le]
  have hK : 1 < K := by
    have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
    dsimp [K]
    linarith
  have hKpos : 0 < K := by linarith
  have hKinv : K⁻¹ ≤ c := by
    have h := one_div_le_one_div_of_le (inv_pos.mpr hc) hKc
    simpa only [one_div, inv_inv] using h
  have hreal := (tendsto_normalizedFullPlaneAnnealedSecondMoment
    D start sbar hcov).comp Real.tendsto_toNNReal_atTop
  have hlower := hreal.eventually_const_le (by norm_num : (1 : ℝ) < 2)
  have hupper := hreal.eventually_le_const (by norm_num : (2 : ℝ) < 3)
  have hevent : ∀ᶠ t : ℝ in atTop,
      K⁻¹ * (t * Real.sqrt (Real.log t)) ≤
          fullPlaneAnnealedSecondMoment D start t ∧
        fullPlaneAnnealedSecondMoment D start t ≤
          K * (t * Real.sqrt (Real.log t)) := by
    filter_upwards [hlower, hupper, eventually_ge_atTop T₀,
      eventually_ge_atTop (2 : ℝ)] with t hlow hupp htT ht2
    have ht0 : 0 ≤ t := by linarith
    simp only [Function.comp_apply, Real.coe_toNNReal t ht0] at hlow hupp
    have ht1 : 1 < t := by linarith
    have hspos : 0 < Real.sqrt (Real.log t) :=
      Real.sqrt_pos.2 (Real.log_pos ht1)
    have hwpos : 0 < t * Real.sqrt (Real.log t) := mul_pos (by linarith) hspos
    have hw0 : 0 ≤ t * Real.sqrt (Real.log t) := hwpos.le
    obtain ⟨hscaleLow, hscaleUpp⟩ := hscale t htT
    let a : ℝ := paperSpatialScale sbar (Real.toNNReal t)
    have ha2 : 0 < a ^ 2 :=
      lt_of_lt_of_le (mul_pos hc hwpos) hscaleLow
    have hrecip : a⁻¹ ^ 2 * a ^ 2 = 1 := by
      rw [inv_pow]
      exact inv_mul_cancel₀ ha2.ne'
    have hnormalizedLow : 1 ≤ a⁻¹ ^ 2 * fullPlaneAnnealedSecondMoment D start t := hlow
    have hnormalizedUpp : a⁻¹ ^ 2 * fullPlaneAnnealedSecondMoment D start t ≤ 3 := hupp
    have hNa : a ^ 2 ≤ fullPlaneAnnealedSecondMoment D start t := by
      have h := mul_le_mul_of_nonneg_right hnormalizedLow ha2.le
      calc
        a ^ 2 = 1 * a ^ 2 := by ring
        _ ≤ (a⁻¹ ^ 2 * fullPlaneAnnealedSecondMoment D start t) * a ^ 2 := h
        _ = fullPlaneAnnealedSecondMoment D start t := by
          rw [show (a⁻¹ ^ 2 * fullPlaneAnnealedSecondMoment D start t) * a ^ 2 =
            (a⁻¹ ^ 2 * a ^ 2) * fullPlaneAnnealedSecondMoment D start t by ring,
            hrecip, one_mul]
    have hNb : fullPlaneAnnealedSecondMoment D start t ≤ 3 * a ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hnormalizedUpp ha2.le
      calc
        fullPlaneAnnealedSecondMoment D start t =
            (a⁻¹ ^ 2 * fullPlaneAnnealedSecondMoment D start t) * a ^ 2 := by
          rw [show (a⁻¹ ^ 2 * fullPlaneAnnealedSecondMoment D start t) * a ^ 2 =
            (a⁻¹ ^ 2 * a ^ 2) * fullPlaneAnnealedSecondMoment D start t by ring,
            hrecip, one_mul]
        _ ≤ 3 * a ^ 2 := h
    change a ^ 2 ≤ C * (t * Real.sqrt (Real.log t)) at hscaleUpp
    change c * (t * Real.sqrt (Real.log t)) ≤ a ^ 2 at hscaleLow
    constructor
    · calc
        K⁻¹ * (t * Real.sqrt (Real.log t)) ≤
            c * (t * Real.sqrt (Real.log t)) :=
          mul_le_mul_of_nonneg_right hKinv hw0
        _ ≤ a ^ 2 := hscaleLow
        _ ≤ fullPlaneAnnealedSecondMoment D start t := hNa
    · calc
        fullPlaneAnnealedSecondMoment D start t ≤ 3 * a ^ 2 := hNb
        _ ≤ 3 * (C * (t * Real.sqrt (Real.log t))) :=
          mul_le_mul_of_nonneg_left hscaleUpp (by norm_num)
        _ = (3 * C) * (t * Real.sqrt (Real.log t)) := by ring
        _ ≤ K * (t * Real.sqrt (Real.log t)) :=
          mul_le_mul_of_nonneg_right hKC hw0
  obtain ⟨T, hT⟩ := eventually_atTop.1 hevent
  exact ⟨K, T, hK, hT⟩

end
end SquareIce.FullPlaneWalk.QuenchedJ1


namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume
open SquareIce.FullPlaneWalk

noncomputable section

private lemma fullPlane_rough_of_timeLogBounds
    (D : StationaryModel) (start : Lattice) {C T₀ : ℝ}
    (hC : 1 < C)
    (hTime : TimeLogBoundsFrom (fullPlaneAnnealedSecondMoment D start) C T₀) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Ici (0 : ℝ),
      fullPlaneAnnealedSecondMoment D start s ≤
        A * (1 + s) * Real.sqrt (Real.log (2 + s)) := by
  let T : ℝ := max 2 T₀
  let B : ℝ := (4 * T ^ 2 + 2 * T) / Real.sqrt (Real.log 2)
  let A : ℝ := C + B
  have hC0 : 0 < C := by linarith
  have hT2 : 2 ≤ T := le_max_left _ _
  have hT0 : 0 < T := by linarith
  have hlog2 : 0 < Real.sqrt (Real.log 2) :=
    Real.sqrt_pos.2 (Real.log_pos (by norm_num))
  have hB0 : 0 ≤ B := by
    apply div_nonneg _ hlog2.le
    positivity
  refine ⟨A, add_nonneg hC0.le hB0, ?_⟩
  intro s hs
  have hs0 : 0 ≤ s := hs
  have hden0 : 0 ≤ (1 + s) * Real.sqrt (Real.log (2 + s)) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  by_cases hTs : T ≤ s
  · have hspos : 0 < s := hT0.trans_le hTs
    have hsT₀ : T₀ ≤ s := (le_max_right _ _).trans hTs
    have hupper := (hTime s hsT₀).2
    have hlogmono : Real.sqrt (Real.log s) ≤ Real.sqrt (Real.log (2 + s)) :=
      Real.sqrt_le_sqrt (Real.log_le_log hspos (by linarith))
    have hweight : s * Real.sqrt (Real.log s) ≤
        (1 + s) * Real.sqrt (Real.log (2 + s)) :=
      mul_le_mul (by linarith) hlogmono (Real.sqrt_nonneg _) (by linarith)
    calc
      fullPlaneAnnealedSecondMoment D start s ≤ C * (s * Real.sqrt (Real.log s)) := hupper
      _ ≤ C * ((1 + s) * Real.sqrt (Real.log (2 + s))) :=
        mul_le_mul_of_nonneg_left hweight hC0.le
      _ ≤ A * ((1 + s) * Real.sqrt (Real.log (2 + s))) := by
        apply mul_le_mul_of_nonneg_right _ hden0
        dsimp [A]
        exact le_add_of_nonneg_right hB0
      _ = A * (1 + s) * Real.sqrt (Real.log (2 + s)) := by ring
  · have hsT : s ≤ T := le_of_not_ge hTs
    have hclock := fullPlaneAnnealedSecondMoment_le D start s
    rw [TorusWalk.timeCut_of_nonneg hs0] at hclock
    have hpoly : 4 * s ^ 2 + 2 * s ≤ 4 * T ^ 2 + 2 * T := by
      have hm := mul_nonneg (sub_nonneg.mpr hsT)
        (show 0 ≤ 4 * (T + s) + 2 by positivity)
      nlinarith
    have hlogmono : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (2 + s)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by linarith))
    have hden : Real.sqrt (Real.log 2) ≤
        (1 + s) * Real.sqrt (Real.log (2 + s)) := by
      calc
        Real.sqrt (Real.log 2) = 1 * Real.sqrt (Real.log 2) := by ring
        _ ≤ (1 + s) * Real.sqrt (Real.log (2 + s)) :=
          mul_le_mul (by linarith) hlogmono (Real.sqrt_nonneg _) (by linarith)
    have hBid : B * Real.sqrt (Real.log 2) = 4 * T ^ 2 + 2 * T := by
      dsimp [B]
      field_simp [hlog2.ne']
    calc
      fullPlaneAnnealedSecondMoment D start s ≤ (2 * s) ^ 2 + 2 * s := hclock
      _ = 4 * s ^ 2 + 2 * s := by ring
      _ ≤ 4 * T ^ 2 + 2 * T := hpoly
      _ = B * Real.sqrt (Real.log 2) := hBid.symm
      _ ≤ B * ((1 + s) * Real.sqrt (Real.log (2 + s))) :=
        mul_le_mul_of_nonneg_left hden hB0
      _ ≤ A * ((1 + s) * Real.sqrt (Real.log (2 + s))) := by
        apply mul_le_mul_of_nonneg_right _ hden0
        dsimp [A]
        exact le_add_of_nonneg_left hC0.le
      _ = A * (1 + s) * Real.sqrt (Real.log (2 + s)) := by ring

end
end SquareIce.FullPlaneWalk.QuenchedJ1


namespace SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

private lemma sqrt_log_two_add_le {t : ℝ} (ht : 2 ≤ t) :
    Real.sqrt (Real.log (2 + t)) ≤ Real.sqrt 2 * Real.sqrt (Real.log t) := by
  have ht0 : 0 < t := by linarith
  have ht_sq : 2 + t ≤ t ^ 2 := by nlinarith
  calc
    Real.sqrt (Real.log (2 + t)) ≤ Real.sqrt (Real.log (t ^ 2)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by positivity) ht_sq)
    _ = Real.sqrt (2 * Real.log t) := by rw [Real.log_pow]; norm_num
    _ = Real.sqrt 2 * Real.sqrt (Real.log t) := Real.sqrt_mul (by norm_num) _

private lemma sqrt_log_le_sqrt_two_mul_sqrt_log_of_half {t s : ℝ}
    (ht : 4 ≤ t) (hs : t / 2 ≤ s) :
    Real.sqrt (Real.log t) ≤ Real.sqrt 2 * Real.sqrt (Real.log s) := by
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hssq : t ≤ s ^ 2 := by nlinarith
  have hlog : Real.log t ≤ 2 * Real.log s := by
    calc
      Real.log t ≤ Real.log (s ^ 2) := Real.log_le_log ht0 hssq
      _ = 2 * Real.log s := by rw [Real.log_pow]; norm_num
  calc
    Real.sqrt (Real.log t) ≤ Real.sqrt (2 * Real.log s) := Real.sqrt_le_sqrt hlog
    _ = Real.sqrt 2 * Real.sqrt (Real.log s) := Real.sqrt_mul (by norm_num) _

end
end SquareIce.FullPlaneWalk.QuenchedJ1


namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume
open SquareIce.FullPlaneWalk

noncomputable section

/-- Reverse deterministic Tauberian transfer for the actual full-plane moment.
Eventual two-sided `t*sqrt(log t)` bounds imply small-mass Laplace bounds.
The global finite initial interval is controlled by the rate-two clock; the
upper tail uses the native block estimate and the lower tail the half-interval
`[t/2,t]`. -/
theorem fullPlane_laplaceLogBounds_of_timeLogBounds
    (D : StationaryModel) (start : Lattice) {C T₀ : ℝ}
    (hC : 1 < C)
    (hTime : TimeLogBoundsFrom (fullPlaneAnnealedSecondMoment D start) C T₀) :
    ∃ K lam0 : ℝ, 1 < K ∧ 0 < lam0 ∧ lam0 ≤ (1 / 2 : ℝ) ∧
      LaplaceLogBounds (fullPlaneAnnealedSecondMoment D start) K lam0 := by
  obtain ⟨A, hA, hrough⟩ := fullPlane_rough_of_timeLogBounds D start hC hTime
  obtain ⟨hNnonneg, hNint, hDint, _hstep, hblock⟩ :=
    fullPlane_tauberian_inputs D start
  let R : ℝ := max 4 (max T₀ (2 * T₀))
  let U : ℝ := 36 * C + 8 * Real.sqrt 2 * A
  let K : ℝ := U + 4 * Real.exp 1 * Real.sqrt 2 * C + 1
  have hC0 : 0 < C := by linarith
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2ne : Real.sqrt 2 ≠ 0 := hs2pos.ne'
  have hR4 : 4 ≤ R := le_max_left _ _
  have hRpos : 0 < R := by linarith
  have hT0R : T₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h2T0R : 2 * T₀ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hUpos : 0 < U := by
    dsimp [U]
    positivity
  have hKU : U ≤ K := by
    dsimp [K]
    have : 0 ≤ 4 * Real.exp 1 * Real.sqrt 2 * C + 1 := by positivity
    linarith
  have hKlower : 4 * Real.exp 1 * Real.sqrt 2 * C ≤ K := by
    dsimp [K]
    linarith
  have hK : 1 < K := by
    have h0 : 0 < 4 * Real.exp 1 * Real.sqrt 2 * C := by positivity
    dsimp [K]
    linarith
  have hlam0pos : 0 < R⁻¹ := inv_pos.mpr hRpos
  have hlam0half : R⁻¹ ≤ (1 / 2 : ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hR4
    calc
      R⁻¹ ≤ (4 : ℝ)⁻¹ := by simpa only [one_div] using h
      _ ≤ 1 / 2 := by norm_num
  refine ⟨K, R⁻¹, hK, hlam0pos, hlam0half, ?_⟩
  intro lam hlam hlam_small
  have hm : lam * R ≤ 1 := (le_div_iff₀ hRpos).mp
    (show lam ≤ (1 : ℝ) / R by simpa only [one_div] using hlam_small)
  have htR : R ≤ 1 / lam := by
    apply (le_div_iff₀ hlam).2
    simpa only [mul_comm] using hm
  let t : ℝ := 1 / lam
  have htR' : R ≤ t := htR
  have ht4 : 4 ≤ t := hR4.trans htR'
  have ht2 : 2 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have htT0 : T₀ ≤ t := hT0R.trans htR'
  have ht2T0 : 2 * T₀ ≤ t := h2T0R.trans htR'
  have hinv_t : 1 / t = lam := by simp [t]
  have hlogt : Real.log t = Real.log lam⁻¹ := by simp [t, one_div]
  have hlamt : lam ^ 2 * t ^ 2 = 1 := by
    dsimp [t]
    field_simp [hlam.ne']
  have hDlam := hDint lam hlam
  have hbase := laplace_le_explicit_block_bound
    (fullPlaneAnnealedSecondMoment D start) ht0 (q := 1) (by norm_num)
    (fun s _hs => hNnonneg s) (hNint 0 t)
    (by simpa only [one_mul, hinv_t] using hDlam)
    (fun n s hs => hblock n t s ht0.le hs.1)
  simp only [one_pow, one_mul, mul_one, hinv_t] at hbase
  have hIrough := integral_le_rough_of_moment_le
    (fullPlaneAnnealedSecondMoment D start) ht0 hA (hNint 0 t)
    (fun s hs => ⟨hNnonneg s, hrough s hs⟩)
  have hI : (∫ s in (0 : ℝ)..t, fullPlaneAnnealedSecondMoment D start s) ≤
      (2 * Real.sqrt 2 * A) * (t ^ 2 * Real.sqrt (Real.log t)) := by
    have hpre : A * t * (1 + t) ≤ A * t * (2 * t) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA ht0.le)
      linarith
    calc
      (∫ s in (0 : ℝ)..t, fullPlaneAnnealedSecondMoment D start s) ≤
          A * t * (1 + t) * Real.sqrt (Real.log (2 + t)) := hIrough
      _ ≤ A * t * (2 * t) * (Real.sqrt 2 * Real.sqrt (Real.log t)) :=
        mul_le_mul hpre (sqrt_log_two_add_le ht2) (Real.sqrt_nonneg _)
          (mul_nonneg (mul_nonneg hA ht0.le) (by linarith : 0 ≤ 2 * t))
      _ = (2 * Real.sqrt 2 * A) * (t ^ 2 * Real.sqrt (Real.log t)) := by ring
  have hNt := (hTime t htT0).2
  have hDupper : secondMomentLaplace (fullPlaneAnnealedSecondMoment D start) lam ≤
      U * (t ^ 2 * Real.sqrt (Real.log t)) := by
    calc
      secondMomentLaplace (fullPlaneAnnealedSecondMoment D start) lam ≤
          36 * t * fullPlaneAnnealedSecondMoment D start t +
            4 * ∫ s in (0 : ℝ)..t, fullPlaneAnnealedSecondMoment D start s := hbase
      _ ≤ 36 * t * (C * (t * Real.sqrt (Real.log t))) +
            4 * ((2 * Real.sqrt 2 * A) * (t ^ 2 * Real.sqrt (Real.log t))) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hNt (by positivity))
          (mul_le_mul_of_nonneg_left hI (by norm_num))
      _ = U * (t ^ 2 * Real.sqrt (Real.log t)) := by
        dsimp [U]
        ring
  have hscaledU : lam ^ 2 * secondMomentLaplace (fullPlaneAnnealedSecondMoment D start) lam ≤
      U * Real.sqrt (Real.log lam⁻¹) := by
    have h := mul_le_mul_of_nonneg_left hDupper (sq_nonneg lam)
    calc
      lam ^ 2 * secondMomentLaplace (fullPlaneAnnealedSecondMoment D start) lam ≤
          lam ^ 2 * (U * (t ^ 2 * Real.sqrt (Real.log t))) := h
      _ = (lam ^ 2 * t ^ 2) * (U * Real.sqrt (Real.log t)) := by ring
      _ = U * Real.sqrt (Real.log lam⁻¹) := by rw [hlamt, hlogt]; ring
  have hpoint : ∀ s ∈ Icc (t / 2) t,
      C⁻¹ / (2 * Real.sqrt 2) * (t * Real.sqrt (Real.log t)) ≤
        fullPlaneAnnealedSecondMoment D start s := by
    intro s hs
    have hsT0 : T₀ ≤ s := by
      have hT0half : T₀ ≤ t / 2 := by linarith
      exact hT0half.trans hs.1
    have hprod : t * Real.sqrt (Real.log t) ≤
        (2 * Real.sqrt 2) * (s * Real.sqrt (Real.log s)) := by
      have hts : t ≤ 2 * s := by linarith [hs.1]
      have h := mul_le_mul hts (sqrt_log_le_sqrt_two_mul_sqrt_log_of_half ht4 hs.1)
        (Real.sqrt_nonneg _) (by linarith [hs.1] : 0 ≤ 2 * s)
      calc
        t * Real.sqrt (Real.log t) ≤
            (2 * s) * (Real.sqrt 2 * Real.sqrt (Real.log s)) := h
        _ = (2 * Real.sqrt 2) * (s * Real.sqrt (Real.log s)) := by ring
    have hm := mul_le_mul_of_nonneg_left hprod
      (show 0 ≤ C⁻¹ / (2 * Real.sqrt 2) by positivity)
    calc
      C⁻¹ / (2 * Real.sqrt 2) * (t * Real.sqrt (Real.log t)) ≤
          C⁻¹ / (2 * Real.sqrt 2) *
            ((2 * Real.sqrt 2) * (s * Real.sqrt (Real.log s))) := hm
      _ = C⁻¹ * (s * Real.sqrt (Real.log s)) := by
        field_simp [hC0.ne', hs2ne]
      _ ≤ fullPlaneAnnealedSecondMoment D start s := (hTime s hsT0).1
  have hmono := intervalIntegral.integral_mono_on
    (show t / 2 ≤ t by linarith) intervalIntegrable_const
    (intervalIntegrable_fullPlaneAnnealedSecondMoment D start (t / 2) t) hpoint
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hsecond : (t / 2) *
      (C⁻¹ / (2 * Real.sqrt 2) * (t * Real.sqrt (Real.log t))) ≤
        ∫ s in (t / 2)..t, fullPlaneAnnealedSecondMoment D start s := by
    convert hmono using 1
    all_goals ring
  have hNae : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) t)]
      fullPlaneAnnealedSecondMoment D start :=
    Filter.Eventually.of_forall (fun s => hNnonneg s)
  have hfull : (∫ s in (t / 2)..t, fullPlaneAnnealedSecondMoment D start s) ≤
      ∫ s in (0 : ℝ)..t, fullPlaneAnnealedSecondMoment D start s :=
    intervalIntegral.integral_mono_interval (c := 0) (a := t / 2) (b := t) (d := t)
      (by linarith) (by linarith) le_rfl hNae (hNint 0 t)
  have hIlower : C⁻¹ / (4 * Real.sqrt 2) * (t ^ 2 * Real.sqrt (Real.log t)) ≤
      ∫ s in (0 : ℝ)..t, fullPlaneAnnealedSecondMoment D start s := by
    calc
      C⁻¹ / (4 * Real.sqrt 2) * (t ^ 2 * Real.sqrt (Real.log t)) =
          (t / 2) * (C⁻¹ / (2 * Real.sqrt 2) *
            (t * Real.sqrt (Real.log t))) := by ring
      _ ≤ ∫ s in (t / 2)..t, fullPlaneAnnealedSecondMoment D start s := hsecond
      _ ≤ ∫ s in (0 : ℝ)..t, fullPlaneAnnealedSecondMoment D start s := hfull
  have hID := integral_le_exp_mul_laplace
    (fullPlaneAnnealedSecondMoment D start) ht0
    (fun s _hs => hNnonneg s) (hNint 0 t)
    (by simpa only [hinv_t] using hDlam)
  rw [hinv_t] at hID
  have hIcombined := hIlower.trans hID
  have hDlower : C⁻¹ / (4 * Real.exp 1 * Real.sqrt 2) *
      (t ^ 2 * Real.sqrt (Real.log t)) ≤
        secondMomentLaplace (fullPlaneAnnealedSecondMoment D start) lam := by
    have hnum : (C⁻¹ / (4 * Real.sqrt 2) *
        (t ^ 2 * Real.sqrt (Real.log t))) / Real.exp 1 ≤
          secondMomentLaplace (fullPlaneAnnealedSecondMoment D start) lam := by
      apply (div_le_iff₀ (Real.exp_pos 1)).2
      convert hIcombined using 1
      all_goals ring
    convert hnum using 1
    all_goals field_simp [hC0.ne', hs2ne, (Real.exp_pos 1).ne']
  have hscaledL : C⁻¹ / (4 * Real.exp 1 * Real.sqrt 2) *
      Real.sqrt (Real.log lam⁻¹) ≤
        lam ^ 2 * secondMomentLaplace (fullPlaneAnnealedSecondMoment D start) lam := by
    have h := mul_le_mul_of_nonneg_left hDlower (sq_nonneg lam)
    calc
      C⁻¹ / (4 * Real.exp 1 * Real.sqrt 2) * Real.sqrt (Real.log lam⁻¹) =
          (lam ^ 2 * t ^ 2) *
            (C⁻¹ / (4 * Real.exp 1 * Real.sqrt 2) * Real.sqrt (Real.log lam⁻¹)) := by
        rw [hlamt]
        ring
      _ = lam ^ 2 * (C⁻¹ / (4 * Real.exp 1 * Real.sqrt 2) *
            (t ^ 2 * Real.sqrt (Real.log t))) := by rw [← hlogt]; ring
      _ ≤ lam ^ 2 * secondMomentLaplace (fullPlaneAnnealedSecondMoment D start) lam := h
  have hcoef : (4 * Real.exp 1 * Real.sqrt 2 * C)⁻¹ =
      C⁻¹ / (4 * Real.exp 1 * Real.sqrt 2) := by
    field_simp [hC0.ne', hs2ne, (Real.exp_pos 1).ne']
  have hKinv : K⁻¹ ≤ C⁻¹ / (4 * Real.exp 1 * Real.sqrt 2) := by
    have h := one_div_le_one_div_of_le
      (show 0 < 4 * Real.exp 1 * Real.sqrt 2 * C by positivity) hKlower
    rw [← hcoef]
    simpa only [one_div] using h
  constructor
  · calc
      K⁻¹ * Real.sqrt (Real.log lam⁻¹) ≤
          C⁻¹ / (4 * Real.exp 1 * Real.sqrt 2) * Real.sqrt (Real.log lam⁻¹) :=
        mul_le_mul_of_nonneg_right hKinv (Real.sqrt_nonneg _)
      _ ≤ lam ^ 2 * secondMomentLaplace (fullPlaneAnnealedSecondMoment D start) lam := hscaledL
  · exact hscaledU.trans
      (mul_le_mul_of_nonneg_right hKU (Real.sqrt_nonneg _))

end
end SquareIce.FullPlaneWalk.QuenchedJ1


namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume
open SquareIce.FullPlaneWalk

/-- Full moment assembly from native time-moment bounds; Laplace control is
proved, rather than assumed, by the reverse transfer above. -/
theorem mainMomentStatement_fullPlane_of_timeLogBounds
    (D : StationaryModel) (start : Lattice) {C T₀ : ℝ}
    (hC : 1 < C)
    (hTime : TimeLogBoundsFrom (fullPlaneAnnealedSecondMoment D start) C T₀) :
    MainMomentStatement (fullPlaneAnnealedSecondMoment D start) := by
  obtain ⟨K, lam0, hK, hlam0, hlam0half, hLaplace⟩ :=
    fullPlane_laplaceLogBounds_of_timeLogBounds D start hC hTime
  exact mainMomentStatement_of_separate_constants
    (fullPlaneAnnealedSecondMoment D start) hK hC hlam0 hlam0half hLaplace hTime

/-- The normalized identity covariance and the two-sided physical-scale growth
estimate jointly imply the literal full-plane `MainMomentStatement`. -/
theorem mainMomentStatement_fullPlane_of_normalizedIdentityCovariance
    (D : StationaryModel) (start : Lattice) (sbar : ℝ → ℝ)
    {c C T₀ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hscale : ∀ t : ℝ, T₀ ≤ t →
      c * (t * Real.sqrt (Real.log t)) ≤
          (paperSpatialScale sbar (Real.toNNReal t)) ^ 2 ∧
        (paperSpatialScale sbar (Real.toNNReal t)) ^ 2 ≤
          C * (t * Real.sqrt (Real.log t)))
    (hcov : NormalizedIdentityCovariance D sbar start) :
    MainMomentStatement (fullPlaneAnnealedSecondMoment D start) := by
  obtain ⟨K, T, hK, hTime⟩ :=
    fullPlane_eventual_timeBounds_of_normalizedIdentityCovariance
      D start sbar hc hC hscale hcov
  exact mainMomentStatement_fullPlane_of_timeLogBounds D start hK hTime

/-- Literal corollary of `qip`: only its covariance clause is consumed.  The
physical scale comparison is still an explicit unproved model input, and no
unbounded-product convergence is inferred from either path-convergence clause. -/
theorem mainMomentStatement_fullPlane_of_qip
    (D : StationaryModel) (sbar : ℝ → ℝ)
    {c C T₀ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hscale : ∀ t : ℝ, T₀ ≤ t →
      c * (t * Real.sqrt (Real.log t)) ≤
          (paperSpatialScale sbar (Real.toNNReal t)) ^ 2 ∧
        (paperSpatialScale sbar (Real.toNNReal t)) ^ 2 ≤
          C * (t * Real.sqrt (Real.log t)))
    (hqip : qip D sbar) :
    MainMomentStatement (fullPlaneAnnealedSecondMoment D 0) := by
  exact mainMomentStatement_fullPlane_of_normalizedIdentityCovariance
    D 0 sbar hc hC hscale hqip.choose_spec.2.2

end SquareIce.FullPlaneWalk.QuenchedJ1
