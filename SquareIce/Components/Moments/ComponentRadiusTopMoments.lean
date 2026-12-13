import SquareIce.Components.Radius.SingleSeedRadiusTailAllFinite
import SquareIce.Components.Moments.ActualCylinderRadiusMoments

/-!
# Moments of the literal top-valued component radius

The capped dyadic radius estimate is passed to the uncapped radius by monotone
convergence on the almost-sure finite-component event supplied by the same
polynomial tail. On that event the cap is eventually irrelevant. Off it, the
literal positive power of `componentRadiusTop` is infinite, whereas `toReal`
would artificially return zero; the main statement therefore integrates the
literal `ℝ≥0∞` power before any real coercion.

Stationarity transports one odd-seed tail and its resulting moment bound to all
odd seeds. The DKKLM radius tail remains an explicit hypothesis. No component
count, conditional sign, cell statistic, response, or QIP assertion is made.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open SquareIce Environment

namespace SquareIce.ComponentBandBridge

open Components InfiniteVolume

noncomputable section

/-- The explicit finite dyadic bound for a natural radius moment. The
`64 ^ β` term absorbs the scales below the source range `L ≥ 64`. -/
noncomputable def componentRadiusMomentBound (C β : ℝ) (p : ℕ) : ℝ :=
  1 + ∑' n : ℕ, (C + (64 : ℝ) ^ β) * (2 : ℝ) ^ ((n + 1) * p) *
    ((2 : ℝ) ^ n) ^ (-β)

variable {μ : Measure Environment} [IsProbabilityMeasure μ]

/-- Source-range form of the capped natural-power estimate. -/
theorem integral_cappedComponentRadius_pow_le_momentBound_of_large_tail
    (seed : Lattice) (hseed : OddFace seed) (C β : ℝ) (hC : 0 ≤ C) (p : ℕ)
    (hp : (p : ℝ) < β)
    (htail : ∀ L ≥ 64, μ (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) (N : ℕ) :
    (∫ ω, cappedComponentRadius seed ((2 : ℝ) ^ N) ω ^ p ∂μ) ≤
      componentRadiusMomentBound C β p := by
  have hβ : 0 ≤ β := (Nat.cast_nonneg p).trans hp.le
  have hD : 0 ≤ C + (64 : ℝ) ^ β :=
    add_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have hall : ∀ L ≥ 1, μ (componentRadiusTail seed L) ≤
      ENNReal.ofReal ((C + (64 : ℝ) ^ β) * L ^ (-β)) :=
    componentRadiusTail_all_scales_of_large_tail seed C β hC hβ htail
  exact integral_cappedRadius_pow_le_tsum_of_tail
    seed hseed (C + (64 : ℝ) ^ β) β hD p hp hall N

end
end SquareIce.ComponentBandBridge

namespace SquareIce.ComponentBandBridge

open Components InfiniteVolume

noncomputable section

/-- **Uncapped top-valued radius moments.** For `0 < p < β`, the literal
positive natural power of `componentRadiusTop` has the displayed finite
`lintegral` bound. Monotone convergence is applied only after the tail gives
almost-sure component finiteness; no finite real value is assigned to an
infinite component. -/
theorem lintegral_componentRadiusTop_pow_le_of_large_tail
    (D : StationaryModel) (seed : Lattice) (hseed : OddFace seed)
    (C β : ℝ) (hC : 0 ≤ C) (p : ℕ) (hp0 : 0 < p) (hp : (p : ℝ) < β)
    (htail : ∀ L : ℝ, 64 ≤ L → D.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) :
    (∫⁻ ω, (componentRadiusTop (normalizedHeight ω) seed) ^ p ∂D.π) ≤
      ENNReal.ofReal (componentRadiusMomentBound C β p) := by
  have hβ : 0 < β := lt_of_le_of_lt (by exact_mod_cast hp0.le) hp
  let f : ℕ → Environment → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (cappedComponentRadius seed ((2 : ℝ) ^ n) ω ^ p)
  let F : Environment → ℝ≥0∞ := fun ω =>
    (componentRadiusTop (normalizedHeight ω) seed) ^ p
  have hf (n : ℕ) : AEMeasurable (f n) D.π := by
    exact (ENNReal.measurable_ofReal.comp
      ((measurable_cappedComponentRadius seed hseed ((2 : ℝ) ^ n)).pow_const p)).aemeasurable
  have hmono : ∀ᵐ ω ∂D.π, Monotone fun n => f n ω := by
    filter_upwards [] with ω
    intro m n hmn
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (cappedComponentRadius_nonneg _ _ _)
    unfold cappedComponentRadius
    apply ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
    exact min_le_min_left _ (ENNReal.ofReal_le_ofReal
      (pow_le_pow_right₀ (by norm_num) hmn))
  have hfinite : ∀ᵐ ω ∂D.π, FiniteComponentAt seed ω :=
    ae_finiteComponent_of_dkklm_radius_tail D seed C β hβ htail
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have htend : ∀ᵐ ω ∂D.π, Tendsto (fun n => f n ω) atTop (𝓝 (F ω)) := by
    filter_upwards [hfinite] with ω hω
    let R : ℝ≥0∞ := componentRadiusTop (normalizedHeight ω) seed
    have hRtop : R ≠ ⊤ := by
      dsimp [R]
      rw [componentRadiusTop_of_finite hω]
      exact ENNReal.ofReal_ne_top
    have hcap : Tendsto
        (fun n : ℕ => cappedComponentRadius seed ((2 : ℝ) ^ n) ω)
        atTop (𝓝 R.toReal) := by
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [hpow.eventually (eventually_ge_atTop R.toReal)] with n hn
      unfold cappedComponentRadius
      change (min R (ENNReal.ofReal ((2 : ℝ) ^ n))).toReal = R.toReal
      rw [min_eq_left]
      rw [← ENNReal.ofReal_toReal hRtop]
      exact ENNReal.ofReal_le_ofReal hn
    have heq : F ω = ENNReal.ofReal (R.toReal ^ p) := by
      dsimp [F]
      change R ^ p = ENNReal.ofReal (R.toReal ^ p)
      calc
        R ^ p = (ENNReal.ofReal R.toReal) ^ p :=
          congrArg (· ^ p) (ENNReal.ofReal_toReal hRtop).symm
        _ = ENNReal.ofReal (R.toReal ^ p) :=
          (ENNReal.ofReal_pow ENNReal.toReal_nonneg p).symm
    rw [heq]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hcap.pow p)
  have hlim : Tendsto (fun n => ∫⁻ ω, f n ω ∂D.π) atTop (𝓝 (∫⁻ ω, F ω ∂D.π)) :=
    lintegral_tendsto_of_tendsto_of_monotone hf hmono htend
  have heach (n : ℕ) : (∫⁻ ω, f n ω ∂D.π) ≤
      ENNReal.ofReal (componentRadiusMomentBound C β p) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_cappedComponentRadius_pow seed hseed n p)
      (ae_of_all _ (fun ω => pow_nonneg (cappedComponentRadius_nonneg _ _ _) _))]
    exact ENNReal.ofReal_le_ofReal
      (integral_cappedComponentRadius_pow_le_momentBound_of_large_tail
        seed hseed C β hC p hp htail n)
  exact le_of_tendsto hlim (Filter.Eventually.of_forall heach)

/-- Finiteness of the same literal uncapped moment, separated from the explicit
bound for clients that only need an integrability gate. -/
theorem lintegral_componentRadiusTop_pow_lt_top_of_large_tail
    (D : StationaryModel) (seed : Lattice) (hseed : OddFace seed)
    (C β : ℝ) (hC : 0 ≤ C) (p : ℕ) (hp0 : 0 < p) (hp : (p : ℝ) < β)
    (htail : ∀ L : ℝ, 64 ≤ L → D.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) :
    (∫⁻ ω, (componentRadiusTop (normalizedHeight ω) seed) ^ p ∂D.π) < ⊤ :=
  (lintegral_componentRadiusTop_pow_le_of_large_tail
    D seed hseed C β hC p hp0 hp htail).trans_lt ENNReal.ofReal_lt_top

/-- The measurable real representative obtained by `toReal` is Bochner
integrable after taking a natural power. This is a consequence of the literal
top-valued bound above, not an alternative definition that assigns a finite
radius to an infinite component. -/
theorem integrable_componentRadiusTop_toReal_pow_of_large_tail
    (D : StationaryModel) (seed : Lattice) (hseed : OddFace seed)
    (C β : ℝ) (hC : 0 ≤ C) (p : ℕ) (hp0 : 0 < p) (hp : (p : ℝ) < β)
    (htail : ∀ L : ℝ, 64 ≤ L → D.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) :
    Integrable (fun ω =>
      (componentRadiusTop (normalizedHeight ω) seed).toReal ^ p) D.π := by
  have hβ : 0 < β := lt_of_le_of_lt (by exact_mod_cast hp0.le) hp
  have hfinite : ∀ᵐ ω ∂D.π, FiniteComponentAt seed ω :=
    ae_finiteComponent_of_dkklm_radius_tail D seed C β hβ htail
  refine ⟨(((measurable_componentRadiusTop seed hseed).ennreal_toReal).pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (ae_of_all _ (fun ω => pow_nonneg ENNReal.toReal_nonneg _))]
  have heq : (∫⁻ ω, ENNReal.ofReal
      ((componentRadiusTop (normalizedHeight ω) seed).toReal ^ p) ∂D.π) =
      ∫⁻ ω, (componentRadiusTop (normalizedHeight ω) seed) ^ p ∂D.π := by
    apply lintegral_congr_ae
    filter_upwards [hfinite] with ω hω
    have hRtop : componentRadiusTop (normalizedHeight ω) seed ≠ ⊤ := by
      rw [componentRadiusTop_of_finite hω]
      exact ENNReal.ofReal_ne_top
    calc
      ENNReal.ofReal ((componentRadiusTop (normalizedHeight ω) seed).toReal ^ p) =
          (ENNReal.ofReal (componentRadiusTop (normalizedHeight ω) seed).toReal) ^ p :=
        ENNReal.ofReal_pow ENNReal.toReal_nonneg p
      _ = (componentRadiusTop (normalizedHeight ω) seed) ^ p :=
        congrArg (· ^ p) (ENNReal.ofReal_toReal hRtop)
  rw [heq]
  exact lintegral_componentRadiusTop_pow_lt_top_of_large_tail
    D seed hseed C β hC p hp0 hp htail

/-- One stationary odd-seed DKKLM tail gives the same uncapped moment bound at
every odd seed. The tail transport is the existing native stationarity proof;
no new family of tail hypotheses is introduced. -/
theorem lintegral_componentRadiusTop_pow_le_of_single_dkklmRadiusTail
    (D : StationaryModel) (seed : Lattice) (hseed : OddFace seed)
    (C β : ℝ) (hC : 0 ≤ C) (p : ℕ) (hp0 : 0 < p) (hp : (p : ℝ) < β)
    (htail : ∀ L : ℝ, 64 ≤ L → D.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) (i : OddFaceIndex) :
    (∫⁻ ω, (componentRadiusTop (normalizedHeight ω) i.1) ^ p ∂D.π) ≤
      ENNReal.ofReal (componentRadiusMomentBound C β p) := by
  exact lintegral_componentRadiusTop_pow_le_of_large_tail
    D i.1 i.2 C β hC p hp0 hp
    (dkklmRadiusTail_oddFace_of_single D seed hseed C β htail i)

end
end SquareIce.ComponentBandBridge


namespace SquareIce.ComponentBandBridge

open Components InfiniteVolume

noncomputable section

/-- The explicit finite dyadic bound for an arbitrary real radius moment. -/
noncomputable def componentRadiusRealMomentBound (C β q : ℝ) : ℝ :=
  1 + ∑' n : ℕ, (C + (64 : ℝ) ^ β) * (2 : ℝ) ^ (((n : ℝ) + 1) * q) *
    ((2 : ℝ) ^ n) ^ (-β)

private lemma summable_dyadic_real_momentCoefficients
    (C β q : ℝ) (hq : q < β) :
    Summable (fun n : ℕ => C * (2 : ℝ) ^ (((n : ℝ) + 1) * q) *
      ((2 : ℝ) ^ n) ^ (-β)) := by
  let r : ℝ := (2 : ℝ) ^ (q - β)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := by
    dsimp [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hq)
  have heq (n : ℕ) :
      C * (2 : ℝ) ^ (((n : ℝ) + 1) * q) * ((2 : ℝ) ^ n) ^ (-β) =
        (C * (2 : ℝ) ^ q) * r ^ n := by
    dsimp [r]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (q - β)) n]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Real.rpow_natCast (2 : ℝ) n]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [mul_assoc]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [mul_assoc]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2
    ring
  simp_rw [heq]
  exact (summable_geometric_of_lt_one hr0 hr1).mul_left (C * (2 : ℝ) ^ q)

variable {μ : Measure Environment} [IsProbabilityMeasure μ]

private lemma integrable_cappedComponentRadius_rpow
    (seed : Lattice) (hseed : OddFace seed) (K q : ℝ) (hK : 0 ≤ K) (hq : 0 ≤ q) :
    Integrable (fun ω => cappedComponentRadius seed K ω ^ q) μ := by
  apply Integrable.of_bound
    (((Real.continuous_rpow_const hq).measurable.comp
      (measurable_cappedComponentRadius seed hseed K)).aestronglyMeasurable)
    (K ^ q)
  filter_upwards [] with ω
  change |cappedComponentRadius seed K ω ^ q| ≤ K ^ q
  rw [abs_of_nonneg (Real.rpow_nonneg (cappedComponentRadius_nonneg _ _ _) _)]
  exact Real.rpow_le_rpow (cappedComponentRadius_nonneg _ _ _)
    (cappedComponentRadius_le seed hK ω) hq

private theorem integral_cappedComponentRadius_rpow_le_sum
    (seed : Lattice) (hseed : OddFace seed) (N : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (T : ℕ → ℝ)
    (hT : ∀ n, μ.real (componentRadiusTail seed ((2 : ℝ) ^ n)) ≤ T n) :
    (∫ ω, (cappedComponentRadius seed ((2 : ℝ) ^ N) ω) ^ q ∂μ) ≤
      1 + ∑ n ∈ Finset.range N,
        (2 : ℝ) ^ (((n : ℝ) + 1) * q) * T n := by
  have hleft : Integrable (fun ω =>
      (cappedComponentRadius seed ((2 : ℝ) ^ N) ω) ^ q) μ :=
    integrable_cappedComponentRadius_rpow seed hseed _ q (by positivity) hq
  have hcoef (n : ℕ) : Integrable (fun ω =>
      (2 : ℝ) ^ (((n : ℝ) + 1) * q) *
        (componentRadiusTail seed ((2 : ℝ) ^ n)).indicator (1 : Environment → ℝ) ω) μ :=
    (CappedRadius.integrable_tailIndicator seed hseed ((2 : ℝ) ^ n)).const_mul _
  have hright : Integrable (fun ω => 1 + ∑ n ∈ Finset.range N,
      (2 : ℝ) ^ (((n : ℝ) + 1) * q) *
        (componentRadiusTail seed ((2 : ℝ) ^ n)).indicator (1 : Environment → ℝ) ω) μ :=
    (integrable_const 1).add (integrable_finsetSum _ (fun n _hn => hcoef n))
  have hpoint (ω : Environment) :
      (cappedComponentRadius seed ((2 : ℝ) ^ N) ω) ^ q ≤
        1 + ∑ n ∈ Finset.range N, (2 : ℝ) ^ (((n : ℝ) + 1) * q) *
          (componentRadiusTail seed ((2 : ℝ) ^ n)).indicator (1 : Environment → ℝ) ω := by
    let a : ℕ → ℝ := fun n => (cappedComponentRadius seed ((2 : ℝ) ^ n) ω) ^ q
    have hbase : a 0 ≤ 1 := by
      have hc := cappedComponentRadius_le seed (K := (2 : ℝ) ^ 0) (by positivity) ω
      have hn := cappedComponentRadius_nonneg seed ((2 : ℝ) ^ 0) ω
      dsimp [a]
      exact Real.rpow_le_one hn (by simpa using hc) hq
    calc
      a N = a 0 + ∑ n ∈ Finset.range N, (a (n + 1) - a n) := by
        rw [Finset.sum_range_sub]
        ring
      _ ≤ 1 + ∑ n ∈ Finset.range N, (a (n + 1) - a n) :=
        add_le_add hbase (le_refl _)
      _ ≤ 1 + ∑ n ∈ Finset.range N, (2 : ℝ) ^ (((n : ℝ) + 1) * q) *
          (componentRadiusTail seed ((2 : ℝ) ^ n)).indicator (1 : Environment → ℝ) ω := by
        apply add_le_add (le_refl 1)
        apply Finset.sum_le_sum
        intro n _hn
        by_cases ht : ω ∈ componentRadiusTail seed ((2 : ℝ) ^ n)
        · have hnext : a (n + 1) ≤ (2 : ℝ) ^ (((n : ℝ) + 1) * q) := by
            dsimp [a]
            have hc := cappedComponentRadius_le seed (K := (2 : ℝ) ^ (n + 1)) (by positivity) ω
            calc
              cappedComponentRadius seed ((2 : ℝ) ^ (n + 1)) ω ^ q ≤
                  ((2 : ℝ) ^ (n + 1)) ^ q :=
                Real.rpow_le_rpow (cappedComponentRadius_nonneg _ _ _) hc hq
              _ = (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * q) :=
                (Real.rpow_natCast_mul (by norm_num) (n + 1) q).symm
              _ = (2 : ℝ) ^ (((n : ℝ) + 1) * q) := by push_cast; ring
          have ha : 0 ≤ a n := Real.rpow_nonneg (cappedComponentRadius_nonneg _ _ _) _
          simp only [Set.indicator_of_mem ht, Pi.one_apply, mul_one]
          linarith
        · have hr : componentRadiusTop (normalizedHeight ω) seed ≤ ENNReal.ofReal ((2 : ℝ) ^ n) :=
            le_of_not_gt ht
          have hK : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
          have hrnext : componentRadiusTop (normalizedHeight ω) seed ≤
              ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) :=
            hr.trans (ENNReal.ofReal_le_ofReal hK)
          have hcn : cappedComponentRadius seed ((2 : ℝ) ^ n) ω =
              (componentRadiusTop (normalizedHeight ω) seed).toReal := by
            unfold cappedComponentRadius
            rw [min_eq_left hr]
          have hcn1 : cappedComponentRadius seed ((2 : ℝ) ^ (n + 1)) ω =
              (componentRadiusTop (normalizedHeight ω) seed).toReal := by
            unfold cappedComponentRadius
            rw [min_eq_left hrnext]
          have han : a n = (componentRadiusTop (normalizedHeight ω) seed).toReal ^ q := by
            dsimp [a]
            rw [hcn]
          have han1 : a (n + 1) = (componentRadiusTop (normalizedHeight ω) seed).toReal ^ q := by
            dsimp [a]
            rw [hcn1]
          rw [han1, han]
          simp [Set.indicator_of_notMem ht]
  calc
    (∫ ω, (cappedComponentRadius seed ((2 : ℝ) ^ N) ω) ^ q ∂μ) ≤
        ∫ ω, (1 + ∑ n ∈ Finset.range N, (2 : ℝ) ^ (((n : ℝ) + 1) * q) *
          (componentRadiusTail seed ((2 : ℝ) ^ n)).indicator (1 : Environment → ℝ) ω) ∂μ :=
      integral_mono_ae hleft hright (ae_of_all _ hpoint)
    _ = 1 + ∑ n ∈ Finset.range N,
        (2 : ℝ) ^ (((n : ℝ) + 1) * q) * μ.real (componentRadiusTail seed ((2 : ℝ) ^ n)) := by
      rw [integral_add (integrable_const 1)
        (integrable_finsetSum _ (fun n _hn => hcoef n))]
      have huniv : μ.real Set.univ = 1 := by simp
      rw [integral_const, huniv]
      simp only [smul_eq_mul, mul_one,
        integral_finsetSum _ (fun n _hn => hcoef n), integral_const_mul]
      apply congrArg (fun z : ℝ => 1 + z)
      apply Finset.sum_congr rfl
      intro n _hn
      rw [integral_indicator_one (measurableSet_componentRadiusTail seed hseed ((2 : ℝ) ^ n))]
    _ ≤ 1 + ∑ n ∈ Finset.range N, (2 : ℝ) ^ (((n : ℝ) + 1) * q) * T n := by
      apply add_le_add (le_refl 1)
      apply Finset.sum_le_sum
      intro n _hn
      exact mul_le_mul_of_nonneg_left (hT n) (Real.rpow_nonneg (by norm_num) _)

private theorem integral_cappedComponentRadius_rpow_le_realMomentBound
    (seed : Lattice) (hseed : OddFace seed) (C β q : ℝ) (hC : 0 ≤ C)
    (hq0 : 0 ≤ q) (hq : q < β)
    (htail : ∀ L ≥ 64, μ (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) (N : ℕ) :
    (∫ ω, cappedComponentRadius seed ((2 : ℝ) ^ N) ω ^ q ∂μ) ≤
      componentRadiusRealMomentBound C β q := by
  have hβ : 0 ≤ β := hq0.trans hq.le
  have hD : 0 ≤ C + (64 : ℝ) ^ β :=
    add_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have hall : ∀ L ≥ 1, μ (componentRadiusTail seed L) ≤
      ENNReal.ofReal ((C + (64 : ℝ) ^ β) * L ^ (-β)) :=
    componentRadiusTail_all_scales_of_large_tail seed C β hC hβ htail
  have hreal (n : ℕ) : μ.real (componentRadiusTail seed ((2 : ℝ) ^ n)) ≤
      (C + (64 : ℝ) ^ β) * ((2 : ℝ) ^ n) ^ (-β) := by
    have hm := hall ((2 : ℝ) ^ n) (one_le_pow₀ (by norm_num))
    have hmr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    change μ.real (componentRadiusTail seed ((2 : ℝ) ^ n)) ≤ _ at hmr
    rwa [ENNReal.toReal_ofReal
      (mul_nonneg hD (Real.rpow_nonneg (by norm_num) _))] at hmr
  let a : ℕ → ℝ := fun n => (C + (64 : ℝ) ^ β) *
    (2 : ℝ) ^ (((n : ℝ) + 1) * q) * ((2 : ℝ) ^ n) ^ (-β)
  have hsum : Summable a := summable_dyadic_real_momentCoefficients _ β q hq
  have hnonneg (n : ℕ) : 0 ≤ a n := by
    dsimp [a]
    exact mul_nonneg (mul_nonneg hD (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (by norm_num) _)
  calc
    (∫ ω, cappedComponentRadius seed ((2 : ℝ) ^ N) ω ^ q ∂μ) ≤
        1 + ∑ n ∈ Finset.range N, (2 : ℝ) ^ (((n : ℝ) + 1) * q) *
          ((C + (64 : ℝ) ^ β) * ((2 : ℝ) ^ n) ^ (-β)) :=
      integral_cappedComponentRadius_rpow_le_sum seed hseed N q hq0 _ hreal
    _ = 1 + ∑ n ∈ Finset.range N, a n := by
      apply congrArg (fun z : ℝ => 1 + z)
      apply Finset.sum_congr rfl
      intro n _hn
      dsimp [a]
      ring
    _ ≤ 1 + ∑' n : ℕ, a n := by
      apply add_le_add (le_refl 1)
      exact hsum.sum_le_tsum (Finset.range N) (fun n _hn => hnonneg n)

/-- **Real moments of the literal top-valued radius.** For every real
`0 < q < β`, the uncapped `ENNReal.rpow` moment is bounded by the displayed
convergent dyadic series. In particular its value is finite, despite the radius
being infinite off the null infinite-component event. -/
theorem lintegral_componentRadiusTop_rpow_le_of_large_tail
    (D : StationaryModel) (seed : Lattice) (hseed : OddFace seed)
    (C β q : ℝ) (hC : 0 ≤ C) (hq0 : 0 < q) (hq : q < β)
    (htail : ∀ L : ℝ, 64 ≤ L → D.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) :
    (∫⁻ ω, (componentRadiusTop (normalizedHeight ω) seed) ^ q ∂D.π) ≤
      ENNReal.ofReal (componentRadiusRealMomentBound C β q) := by
  have hβ : 0 < β := hq0.trans hq
  let f : ℕ → Environment → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (cappedComponentRadius seed ((2 : ℝ) ^ n) ω ^ q)
  let F : Environment → ℝ≥0∞ := fun ω =>
    (componentRadiusTop (normalizedHeight ω) seed) ^ q
  have hf (n : ℕ) : AEMeasurable (f n) D.π := by
    exact (ENNReal.measurable_ofReal.comp
      ((Real.continuous_rpow_const hq0.le).measurable.comp
        (measurable_cappedComponentRadius seed hseed ((2 : ℝ) ^ n)))).aemeasurable
  have hmono : ∀ᵐ ω ∂D.π, Monotone fun n => f n ω := by
    filter_upwards [] with ω
    intro m n hmn
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow (cappedComponentRadius_nonneg _ _ _) _ hq0.le
    unfold cappedComponentRadius
    apply ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
    exact min_le_min_left _ (ENNReal.ofReal_le_ofReal
      (pow_le_pow_right₀ (by norm_num) hmn))
  have hfinite : ∀ᵐ ω ∂D.π, FiniteComponentAt seed ω :=
    ae_finiteComponent_of_dkklm_radius_tail D seed C β hβ htail
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have htend : ∀ᵐ ω ∂D.π, Tendsto (fun n => f n ω) atTop (𝓝 (F ω)) := by
    filter_upwards [hfinite] with ω hω
    let R : ℝ≥0∞ := componentRadiusTop (normalizedHeight ω) seed
    have hRtop : R ≠ ⊤ := by
      dsimp [R]
      rw [componentRadiusTop_of_finite hω]
      exact ENNReal.ofReal_ne_top
    have hcap : Tendsto
        (fun n : ℕ => cappedComponentRadius seed ((2 : ℝ) ^ n) ω)
        atTop (𝓝 R.toReal) := by
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [hpow.eventually (eventually_ge_atTop R.toReal)] with n hn
      unfold cappedComponentRadius
      change (min R (ENNReal.ofReal ((2 : ℝ) ^ n))).toReal = R.toReal
      rw [min_eq_left]
      rw [← ENNReal.ofReal_toReal hRtop]
      exact ENNReal.ofReal_le_ofReal hn
    have heq : F ω = ENNReal.ofReal (R.toReal ^ q) := by
      dsimp [F]
      change R ^ q = ENNReal.ofReal (R.toReal ^ q)
      calc
        R ^ q = (ENNReal.ofReal R.toReal) ^ q :=
          congrArg (· ^ q) (ENNReal.ofReal_toReal hRtop).symm
        _ = ENNReal.ofReal (R.toReal ^ q) :=
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0.le
    rw [heq]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_rpow_const hq0.le).tendsto R.toReal |>.comp hcap)
  have hlim : Tendsto (fun n => ∫⁻ ω, f n ω ∂D.π) atTop (𝓝 (∫⁻ ω, F ω ∂D.π)) :=
    lintegral_tendsto_of_tendsto_of_monotone hf hmono htend
  have heach (n : ℕ) : (∫⁻ ω, f n ω ∂D.π) ≤
      ENNReal.ofReal (componentRadiusRealMomentBound C β q) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_cappedComponentRadius_rpow seed hseed _ q (by positivity) hq0.le)
      (ae_of_all _ (fun ω => Real.rpow_nonneg (cappedComponentRadius_nonneg _ _ _) _))]
    exact ENNReal.ofReal_le_ofReal
      (integral_cappedComponentRadius_rpow_le_realMomentBound
        seed hseed C β q hC hq0.le hq htail n)
  exact le_of_tendsto hlim (Filter.Eventually.of_forall heach)

/-- Finite form of the real-exponent literal radius moment. -/
theorem lintegral_componentRadiusTop_rpow_lt_top_of_large_tail
    (D : StationaryModel) (seed : Lattice) (hseed : OddFace seed)
    (C β q : ℝ) (hC : 0 ≤ C) (hq0 : 0 < q) (hq : q < β)
    (htail : ∀ L : ℝ, 64 ≤ L → D.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) :
    (∫⁻ ω, (componentRadiusTop (normalizedHeight ω) seed) ^ q ∂D.π) < ⊤ :=
  (lintegral_componentRadiusTop_rpow_le_of_large_tail
    D seed hseed C β q hC hq0 hq htail).trans_lt ENNReal.ofReal_lt_top

/-- One stationary odd-seed radius tail bounds every real `q < β` moment at
every odd seed, uniformly in the seed. -/
theorem lintegral_componentRadiusTop_rpow_le_of_single_dkklmRadiusTail
    (D : StationaryModel) (seed : Lattice) (hseed : OddFace seed)
    (C β q : ℝ) (hC : 0 ≤ C) (hq0 : 0 < q) (hq : q < β)
    (htail : ∀ L : ℝ, 64 ≤ L → D.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) (i : OddFaceIndex) :
    (∫⁻ ω, (componentRadiusTop (normalizedHeight ω) i.1) ^ q ∂D.π) ≤
      ENNReal.ofReal (componentRadiusRealMomentBound C β q) := by
  exact lintegral_componentRadiusTop_rpow_le_of_large_tail
    D i.1 i.2 C β q hC hq0 hq
    (dkklmRadiusTail_oddFace_of_single D seed hseed C β htail i)

end
end SquareIce.ComponentBandBridge
