import SquareIce.TorusLimit.ArmCompactActualBand

/-!
# Radius moments on weak clusters of square-ice laws

The literal `componentRadiusTop` is `ℝ≥0∞`-valued. We cap it *before*
taking `toReal`, so an infinite component contributes the cap rather than zero.
A dyadic telescoping estimate bounds every natural-power moment of the cap by
finitely many open radius-tail probabilities. Consequently a uniform
algebraic tail on a weakly convergent sequence gives one uniform bound for all
capped moments at the limit whenever `p < β`. No finiteness of limiting
components is assumed.

The DKKLM tail itself is an explicit hypothesis here, not a theorem proved in
this module. No independence or product-law assumption is used.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open SquareIce Environment

namespace SquareIce.ComponentBandBridge

open Components InfiniteVolume

noncomputable section

/-- The literal top-valued component radius, capped in `ℝ≥0∞` before coercion
to a real number. In particular, capping an infinite component at `K ≥ 0`
gives `K`, not zero. -/
noncomputable def cappedComponentRadius (seed : Lattice) (K : ℝ)
    (ω : Environment) : ℝ :=
  (min (componentRadiusTop (normalizedHeight ω) seed) (ENNReal.ofReal K)).toReal

lemma cappedComponentRadius_nonneg (seed : Lattice) (K : ℝ) (ω : Environment) :
    0 ≤ cappedComponentRadius seed K ω := ENNReal.toReal_nonneg

lemma cappedComponentRadius_le (seed : Lattice) {K : ℝ} (hK : 0 ≤ K)
    (ω : Environment) : cappedComponentRadius seed K ω ≤ K := by
  unfold cappedComponentRadius
  calc
    (min (componentRadiusTop (normalizedHeight ω) seed) (ENNReal.ofReal K)).toReal ≤
        (ENNReal.ofReal K).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)
    _ = K := ENNReal.toReal_ofReal hK

lemma cappedComponentRadius_top (seed : Lattice) {K : ℝ} (hK : 0 ≤ K)
    (ω : Environment)
    (hω : componentRadiusTop (normalizedHeight ω) seed = ⊤) :
    cappedComponentRadius seed K ω = K := by
  simp [cappedComponentRadius, hω, ENNReal.toReal_ofReal hK]

/-- The actual top-valued radius is Borel measurable. For finite thresholds
this is the proved open finite-height tail certificate; the top threshold is
empty. -/
theorem measurable_componentRadiusTop (seed : Lattice) (hseed : OddFace seed) :
    Measurable (fun ω : Environment =>
      componentRadiusTop (normalizedHeight ω) seed) := by
  apply measurable_of_Ioi
  intro q
  by_cases hq : q = ⊤
  · subst q
    simp
  · have hset : (fun ω : Environment =>
        componentRadiusTop (normalizedHeight ω) seed) ⁻¹' Set.Ioi q =
        {ω | ENNReal.ofReal q.toReal <
          componentRadiusTop (normalizedHeight ω) seed} := by
      ext ω
      change q < componentRadiusTop (normalizedHeight ω) seed ↔ _
      rw [ENNReal.ofReal_toReal hq]
      rfl
    rw [hset]
    exact (isOpen_componentRadiusTop_gt seed hseed q.toReal).measurableSet

lemma measurable_cappedComponentRadius (seed : Lattice) (hseed : OddFace seed)
    (K : ℝ) : Measurable (cappedComponentRadius seed K) := by
  exact (measurable_componentRadiusTop seed hseed).min measurable_const |>.ennreal_toReal

/-- The coefficients of the dyadic telescoping estimate have a convergent sum
when the algebraic tail exponent strictly exceeds the moment order. -/
lemma summable_dyadic_algebraic_momentCoefficients
    (C β : ℝ) (p : ℕ) (hp : (p : ℝ) < β) :
    Summable (fun n : ℕ =>
      C * (2 : ℝ) ^ ((n + 1) * p) * ((2 : ℝ) ^ n) ^ (-β)) := by
  let q : ℝ := (2 : ℝ) ^ ((p : ℝ) - β)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := by
    dsimp [q]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hp)
  have heq (n : ℕ) :
      C * (2 : ℝ) ^ ((n + 1) * p) * ((2 : ℝ) ^ n) ^ (-β) =
        (C * (2 : ℝ) ^ p) * q ^ n := by
    dsimp [q]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) n (-β)]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_natCast]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2
    ring
  simp_rw [heq]
  exact (summable_geometric_of_lt_one hq0 hq1).mul_left (C * (2 : ℝ) ^ p)

/-- The open radius-tail event at a real level. -/
def componentRadiusTail (seed : Lattice) (L : ℝ) : Set Environment :=
  {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed}

lemma measurableSet_componentRadiusTail (seed : Lattice) (hseed : OddFace seed)
    (L : ℝ) : MeasurableSet (componentRadiusTail seed L) :=
  (isOpen_componentRadiusTop_gt seed hseed L).measurableSet

namespace CappedRadius

variable {μ : Measure Environment} [IsProbabilityMeasure μ]

lemma integrable_tailIndicator (seed : Lattice) (hseed : OddFace seed) (L : ℝ) :
    Integrable ((componentRadiusTail seed L).indicator (1 : Environment → ℝ)) μ := by
  apply Integrable.of_bound
    ((measurable_const.indicator (measurableSet_componentRadiusTail seed hseed L)).aestronglyMeasurable)
    1
  filter_upwards [] with ω
  by_cases hω : ω ∈ componentRadiusTail seed L
  · rw [Set.indicator_of_mem hω]
    exact norm_one.le
  · rw [Set.indicator_of_notMem hω]
    simp

/-- **Finite dyadic moment estimate.** The cap is taken before `toReal`, and
all sums are finite. The right side contains only the supplied real tail
probabilities, not an independence assumption or an infinite integral. -/
theorem integral_capped_pow_le_sum (seed : Lattice) (hseed : OddFace seed)
    (N p : ℕ) (T : ℕ → ℝ)
    (hT : ∀ n, μ.real (componentRadiusTail seed ((2 : ℝ) ^ n)) ≤ T n) :
    (∫ ω, (cappedComponentRadius seed ((2 : ℝ) ^ N) ω) ^ p ∂μ) ≤
      1 + ∑ n ∈ Finset.range N,
        (2 : ℝ) ^ ((n + 1) * p) * T n := by
  have hleft : Integrable (fun ω =>
      (cappedComponentRadius seed ((2 : ℝ) ^ N) ω) ^ p) μ := by
    apply Integrable.of_bound
      ((measurable_cappedComponentRadius seed hseed ((2 : ℝ) ^ N)).pow_const p |>.aestronglyMeasurable)
      ((2 : ℝ) ^ (N * p))
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (cappedComponentRadius_nonneg _ _ _) _)]
    have hcap := cappedComponentRadius_le seed (K := (2 : ℝ) ^ N) (by positivity) ω
    have hp := pow_le_pow_left₀ (cappedComponentRadius_nonneg _ _ _) hcap p
    simpa only [pow_mul] using hp
  have hcoef (n : ℕ) : Integrable (fun ω =>
      (2 : ℝ) ^ ((n + 1) * p) *
        (componentRadiusTail seed ((2 : ℝ) ^ n)).indicator (1 : Environment → ℝ) ω) μ :=
    (integrable_tailIndicator seed hseed ((2 : ℝ) ^ n)).const_mul _
  have hright : Integrable (fun ω => 1 + ∑ n ∈ Finset.range N,
      (2 : ℝ) ^ ((n + 1) * p) *
        (componentRadiusTail seed ((2 : ℝ) ^ n)).indicator (1 : Environment → ℝ) ω) μ :=
    (integrable_const 1).add (integrable_finset_sum _ (fun n _hn => hcoef n))
  have hpoint (ω : Environment) :
      (cappedComponentRadius seed ((2 : ℝ) ^ N) ω) ^ p ≤
        1 + ∑ n ∈ Finset.range N,
          (2 : ℝ) ^ ((n + 1) * p) *
            (componentRadiusTail seed ((2 : ℝ) ^ n)).indicator (1 : Environment → ℝ) ω := by
    let a : ℕ → ℝ := fun n => (cappedComponentRadius seed ((2 : ℝ) ^ n) ω) ^ p
    have hbase : a 0 ≤ 1 := by
      have hc := cappedComponentRadius_le seed (K := (2 : ℝ) ^ 0) (by positivity) ω
      have hn := cappedComponentRadius_nonneg seed ((2 : ℝ) ^ 0) ω
      dsimp [a]
      simpa using pow_le_one₀ hn (by simpa using hc)
    calc
      a N = a 0 + ∑ n ∈ Finset.range N, (a (n + 1) - a n) := by
        rw [Finset.sum_range_sub]
        ring
      _ ≤ 1 + ∑ n ∈ Finset.range N, (a (n + 1) - a n) :=
        add_le_add hbase (le_refl _)
      _ ≤ 1 + ∑ n ∈ Finset.range N,
          (2 : ℝ) ^ ((n + 1) * p) *
            (componentRadiusTail seed ((2 : ℝ) ^ n)).indicator (1 : Environment → ℝ) ω := by
        apply add_le_add (le_refl 1)
        apply Finset.sum_le_sum
        intro n _hn
        by_cases ht : ω ∈ componentRadiusTail seed ((2 : ℝ) ^ n)
        · have hnext : a (n + 1) ≤ (2 : ℝ) ^ ((n + 1) * p) := by
            dsimp [a]
            have hc := cappedComponentRadius_le seed (K := (2 : ℝ) ^ (n + 1)) (by positivity) ω
            simpa only [pow_mul] using
              pow_le_pow_left₀ (cappedComponentRadius_nonneg _ _ _) hc p
          have ha : 0 ≤ a n := pow_nonneg (cappedComponentRadius_nonneg _ _ _) _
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
          have han : a n = (componentRadiusTop (normalizedHeight ω) seed).toReal ^ p := by
            dsimp [a]
            rw [hcn]
          have han1 : a (n + 1) = (componentRadiusTop (normalizedHeight ω) seed).toReal ^ p := by
            dsimp [a]
            rw [hcn1]
          rw [han1, han]
          simp [Set.indicator_of_notMem ht]
  calc
    (∫ ω, (cappedComponentRadius seed ((2 : ℝ) ^ N) ω) ^ p ∂μ) ≤
        ∫ ω, (1 + ∑ n ∈ Finset.range N,
          (2 : ℝ) ^ ((n + 1) * p) *
            (componentRadiusTail seed ((2 : ℝ) ^ n)).indicator (1 : Environment → ℝ) ω) ∂μ :=
      integral_mono_ae hleft hright (ae_of_all _ hpoint)
    _ = 1 + ∑ n ∈ Finset.range N,
        (2 : ℝ) ^ ((n + 1) * p) * μ.real (componentRadiusTail seed ((2 : ℝ) ^ n)) := by
      rw [integral_add (integrable_const 1)
        (integrable_finset_sum _ (fun n _hn => hcoef n))]
      have huniv : μ.real Set.univ = 1 := by simp
      rw [integral_const, huniv]
      simp only [smul_eq_mul, mul_one,
        integral_finset_sum _ (fun n _hn => hcoef n), integral_const_mul]
      apply congrArg (fun z : ℝ => 1 + z)
      apply Finset.sum_congr rfl
      intro n _hn
      rw [integral_indicator_one (measurableSet_componentRadiusTail seed hseed ((2 : ℝ) ^ n))]
    _ ≤ 1 + ∑ n ∈ Finset.range N, (2 : ℝ) ^ ((n + 1) * p) * T n := by
      apply add_le_add (le_refl 1)
      apply Finset.sum_le_sum
      intro n _hn
      exact mul_le_mul_of_nonneg_left (hT n) (by positivity)

end CappedRadius

lemma componentRadiusTail_all_scales_of_large_tail
    {ν : Measure Environment} [IsProbabilityMeasure ν]
    (seed : Lattice) (C β : ℝ) (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (htail : ∀ L ≥ 64, ν (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) :
    ∀ L ≥ 1, ν (componentRadiusTail seed L) ≤
      ENNReal.ofReal ((C + (64 : ℝ) ^ β) * L ^ (-β)) := by
  intro L hL
  by_cases h64 : 64 ≤ L
  · apply (htail L h64).trans
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right
      (by have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 64) β; linarith)
      (Real.rpow_nonneg (by linarith) _)
  · have hLpos : 0 < L := by linarith
    have hL64 : L ≤ 64 := (lt_of_not_ge h64).le
    have hprob : ν (componentRadiusTail seed L) ≤ 1 := by
      calc
        ν (componentRadiusTail seed L) ≤ ν Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    apply hprob.trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hbase : 1 ≤ (64 : ℝ) / L := (one_le_div hLpos).mpr hL64
    have hr : 1 ≤ ((64 : ℝ) / L) ^ β := Real.one_le_rpow hbase hβ
    have hCpow : 0 ≤ (64 : ℝ) ^ β := Real.rpow_nonneg (by norm_num) _
    calc
      (1 : ℝ) ≤ ((64 : ℝ) / L) ^ β := hr
      _ = (64 : ℝ) ^ β * L ^ (-β) := by
        rw [Real.div_rpow (by norm_num) hLpos.le, Real.rpow_neg hLpos.le]
        simp only [div_eq_mul_inv]
      _ ≤ (C + (64 : ℝ) ^ β) * L ^ (-β) := by
        exact mul_le_mul_of_nonneg_right (by linarith)
          (Real.rpow_nonneg hLpos.le _)

/-- **Weak-limit radius-moment transfer.** A uniform algebraic bound on the
literal open radius-tail events gives one finite bound for every dyadic capped
`p`-moment at every weak cluster, provided `p < β`. Infinite components are
allowed throughout and contribute the cap. The exact bound constructed here
is `1 + ∑' n, C * 2^((n+1)*p) * (2^n)^(-β)`. -/
theorem exists_uniform_capped_moment_bound_of_tendsto
    {ι : Type*} {l : Filter ι} [NeBot l]
    {μ : ProbabilityMeasure Environment} {μs : ι → ProbabilityMeasure Environment}
    (hlim : Tendsto μs l (𝓝 μ)) (seed : Lattice) (hseed : OddFace seed)
    (C β : ℝ) (hC : 0 ≤ C) (p : ℕ) (hp : (p : ℝ) < β)
    (htail : ∀ i, ∀ L ≥ 1, (μs i : Measure Environment)
      {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤
        ENNReal.ofReal (C * L ^ (-β))) :
    ∃ B : ℝ, ∀ N : ℕ,
      (∫ ω, (cappedComponentRadius seed ((2 : ℝ) ^ N) ω) ^ p
        ∂(μ : Measure Environment)) ≤ B := by
  have htarget (L : ℝ) (hL : 1 ≤ L) : (μ : Measure Environment)
      {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤
        ENNReal.ofReal (C * L ^ (-β)) :=
    measure_componentRadiusTop_gt_le_of_tendsto_of_bound hlim seed hseed L
      (ENNReal.ofReal (C * L ^ (-β))) (fun i => htail i L hL)
  have hreal (n : ℕ) : (μ : Measure Environment).real
      (componentRadiusTail seed ((2 : ℝ) ^ n)) ≤ C * ((2 : ℝ) ^ n) ^ (-β) := by
    have hn : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hm := htarget ((2 : ℝ) ^ n) hn
    have hmr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    change (μ : Measure Environment).real
      (componentRadiusTail seed ((2 : ℝ) ^ n)) ≤ _ at hmr
    rwa [ENNReal.toReal_ofReal
      (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))] at hmr
  let a : ℕ → ℝ := fun n => C * (2 : ℝ) ^ ((n + 1) * p) * ((2 : ℝ) ^ n) ^ (-β)
  have hsum : Summable a := summable_dyadic_algebraic_momentCoefficients C β p hp
  have hnonneg (n : ℕ) : 0 ≤ a n := by
    dsimp [a]
    exact mul_nonneg (mul_nonneg hC (by positivity)) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨1 + ∑' n : ℕ, a n, fun N => ?_⟩
  calc
    (∫ ω, (cappedComponentRadius seed ((2 : ℝ) ^ N) ω) ^ p
        ∂(μ : Measure Environment)) ≤
        1 + ∑ n ∈ Finset.range N, (2 : ℝ) ^ ((n + 1) * p) *
          (C * ((2 : ℝ) ^ n) ^ (-β)) :=
      CappedRadius.integral_capped_pow_le_sum seed hseed N p
        (fun n => C * ((2 : ℝ) ^ n) ^ (-β)) hreal
    _ = 1 + ∑ n ∈ Finset.range N, a n := by
      apply congrArg (fun z : ℝ => 1 + z)
      apply Finset.sum_congr rfl
      intro n _hn
      dsimp [a]
      ring
    _ ≤ 1 + ∑' n : ℕ, a n := by
      apply add_le_add (le_refl 1)
      exact hsum.sum_le_tsum (Finset.range N) (fun n _hn => hnonneg n)

/-- Source-scale form: the input is required only for `L ≥ 64`, exactly the
regime of `lem:radius.tail`. Small levels use only that a probability is at
most one; their geometric contribution is absorbed into `64 ^ β`. -/
theorem exists_uniform_capped_moment_bound_of_tendsto_of_large_tail
    {ι : Type*} {l : Filter ι} [NeBot l]
    {μ : ProbabilityMeasure Environment} {μs : ι → ProbabilityMeasure Environment}
    (hlim : Tendsto μs l (𝓝 μ)) (seed : Lattice) (hseed : OddFace seed)
    (C β : ℝ) (hC : 0 ≤ C) (p : ℕ) (hp : (p : ℝ) < β)
    (htail : ∀ i, ∀ L ≥ 64, (μs i : Measure Environment)
      (componentRadiusTail seed L) ≤ ENNReal.ofReal (C * L ^ (-β))) :
    ∃ B : ℝ, ∀ N : ℕ,
      (∫ ω, (cappedComponentRadius seed ((2 : ℝ) ^ N) ω) ^ p
        ∂(μ : Measure Environment)) ≤ B := by
  have hβ : 0 ≤ β := (Nat.cast_nonneg p).trans hp.le
  apply exists_uniform_capped_moment_bound_of_tendsto hlim seed hseed
    (C + (64 : ℝ) ^ β) β
      (add_nonneg hC (Real.rpow_nonneg (by norm_num) _)) p hp
  intro i L hL
  exact componentRadiusTail_all_scales_of_large_tail seed C β hC hβ (htail i) L hL

end
end SquareIce.ComponentBandBridge
