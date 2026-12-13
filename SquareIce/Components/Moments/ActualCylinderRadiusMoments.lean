import SquareIce.Components.Signs.FullPlaneActualSignExhaustion
import SquareIce.TorusLimit.WiredRadiusWeakMoment

/-!
# Finite-cylinder moments from the actual component-radius tail

The zero-on-infinite component potential is bounded by the literal dual radius
on its finite-component event and is zero elsewhere.  This file truncates its
absolute value before taking moments, compares the truncations with the capped
radius from `WiredRadiusWeakMoment`, and then uses monotone convergence.  A
polynomial tail with exponent `β` therefore gives every natural moment
`0 < p < β` for each marked potential and every finite cylinder dominant.

No finiteness of infinitely many components, independence, or count-tail input
is used.  The radius tail remains a hypothesis on the supplied square-ice law.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open SquareIce Environment

namespace SquareIce.ComponentBandBridge

open Components InfiniteVolume

noncomputable section

/-- The absolute zero-on-infinite component potential, capped at `K`. -/
noncomputable def cappedAbsolutePotential (seed x : Lattice) (K : ℝ)
    (ω : Environment) : ℝ :=
  min |(componentPotentialOrZero (normalizedHeight ω) seed x : ℝ)| K

lemma cappedAbsolutePotential_nonneg (seed x : Lattice) {K : ℝ} (hK : 0 ≤ K)
    (ω : Environment) : 0 ≤ cappedAbsolutePotential seed x K ω := by
  exact le_min (abs_nonneg _) hK

lemma measurable_cappedAbsolutePotential (seed x : Lattice) (K : ℝ) :
    Measurable (cappedAbsolutePotential seed x K) := by
  exact ((Int.cast_continuous.measurable.comp
    (measurable_componentPotentialOrZero seed x)).abs.min measurable_const)

/-- Capping the zero-on-infinite potential is bounded by capping the literal
radius.  Infinite components contribute zero on the left and their cap on the
right; on a finite component this is just `min` applied to `|potential| ≤ R`. -/
lemma cappedAbsolutePotential_le_cappedRadius (seed x : Lattice) {K : ℝ}
    (hK : 0 ≤ K) (ω : Environment) :
    cappedAbsolutePotential seed x K ω ≤ cappedComponentRadius seed K ω := by
  by_cases hC : FiniteComponentAt seed ω
  · have hp : |(componentPotentialOrZero (normalizedHeight ω) seed x : ℝ)| ≤
        dualRadius (normalizedHeight ω) seed hC := by
      rw [componentPotentialOrZero_of_finite hC]
      exact abs_componentPotential_le_dualRadius _ _ _ _
    have hR : 0 ≤ dualRadius (normalizedHeight ω) seed hC :=
      (abs_nonneg _).trans hp
    unfold cappedAbsolutePotential cappedComponentRadius
    rw [componentRadiusTop_of_finite hC, ← ENNReal.ofReal_min,
      ENNReal.toReal_ofReal (le_min hR hK),
      componentPotentialOrZero_of_finite hC]
    simpa only [componentPotentialOrZero_of_finite hC] using
      min_le_min hp (le_refl K)
  · simp [cappedAbsolutePotential, cappedComponentRadius,
      componentPotentialOrZero_of_infinite hC,
      componentRadiusTop_of_infinite hC, ENNReal.toReal_ofReal hK]

lemma cappedAbsolutePotential_le (seed x : Lattice) {K : ℝ} (_hK : 0 ≤ K)
    (ω : Environment) : cappedAbsolutePotential seed x K ω ≤ K :=
  min_le_right _ _

variable {μ : Measure Environment} [IsProbabilityMeasure μ]

lemma integrable_cappedAbsolutePotential_pow (seed x : Lattice) (N p : ℕ) :
    Integrable (fun ω => cappedAbsolutePotential seed x ((2 : ℝ) ^ N) ω ^ p) μ := by
  apply Integrable.of_bound
    ((measurable_cappedAbsolutePotential seed x ((2 : ℝ) ^ N)).pow_const p
      |>.aestronglyMeasurable) ((2 : ℝ) ^ (N * p))
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg
    (pow_nonneg (cappedAbsolutePotential_nonneg _ _ (by positivity) _) _)]
  have hc := cappedAbsolutePotential_le seed x (K := (2 : ℝ) ^ N) (by positivity) ω
  simpa only [pow_mul] using
    pow_le_pow_left₀ (cappedAbsolutePotential_nonneg _ _ (by positivity) _) hc p

lemma integrable_cappedComponentRadius_pow (seed : Lattice) (hseed : OddFace seed)
    (N p : ℕ) :
    Integrable (fun ω => cappedComponentRadius seed ((2 : ℝ) ^ N) ω ^ p) μ := by
  apply Integrable.of_bound
    ((measurable_cappedComponentRadius seed hseed ((2 : ℝ) ^ N)).pow_const p
      |>.aestronglyMeasurable) ((2 : ℝ) ^ (N * p))
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg
    (pow_nonneg (cappedComponentRadius_nonneg _ _ _) _)]
  have hc := cappedComponentRadius_le seed (K := (2 : ℝ) ^ N) (by positivity) ω
  simpa only [pow_mul] using
    pow_le_pow_left₀ (cappedComponentRadius_nonneg _ _ _) hc p

/-- The exact capped integral supplied by a tail already available at every
level at least one.  This is the direct-law version of the weak-limit estimate
in `WiredRadiusWeakMoment`. -/
theorem integral_cappedRadius_pow_le_tsum_of_tail (seed : Lattice)
    (hseed : OddFace seed) (C β : ℝ) (hC : 0 ≤ C) (p : ℕ)
    (hp : (p : ℝ) < β)
    (htail : ∀ L ≥ 1, μ (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) (N : ℕ) :
    (∫ ω, cappedComponentRadius seed ((2 : ℝ) ^ N) ω ^ p ∂μ) ≤
      1 + ∑' n : ℕ, C * (2 : ℝ) ^ ((n + 1) * p) * ((2 : ℝ) ^ n) ^ (-β) := by
  have hreal (n : ℕ) : μ.real (componentRadiusTail seed ((2 : ℝ) ^ n)) ≤
      C * ((2 : ℝ) ^ n) ^ (-β) := by
    have hm := htail ((2 : ℝ) ^ n) (one_le_pow₀ (by norm_num))
    have hmr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    change μ.real (componentRadiusTail seed ((2 : ℝ) ^ n)) ≤ _ at hmr
    rwa [ENNReal.toReal_ofReal
      (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))] at hmr
  let a : ℕ → ℝ := fun n =>
    C * (2 : ℝ) ^ ((n + 1) * p) * ((2 : ℝ) ^ n) ^ (-β)
  have hsum : Summable a := summable_dyadic_algebraic_momentCoefficients C β p hp
  have hnonneg (n : ℕ) : 0 ≤ a n := by
    dsimp [a]
    exact mul_nonneg (mul_nonneg hC (by positivity))
      (Real.rpow_nonneg (by norm_num) _)
  calc
    (∫ ω, cappedComponentRadius seed ((2 : ℝ) ^ N) ω ^ p ∂μ) ≤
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

/-- Direct capped-potential estimate from the paper-scale tail regime `L ≥ 64`.
Small levels are handled only by the probability-one bound, exactly as in
`componentRadiusTail_all_scales_of_large_tail`. -/
theorem integral_cappedAbsolutePotential_pow_le_tsum_of_large_tail
    (seed x : Lattice) (hseed : OddFace seed) (C β : ℝ) (hC : 0 ≤ C) (p : ℕ)
    (hp : (p : ℝ) < β)
    (htail : ∀ L ≥ 64, μ (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) (N : ℕ) :
    (∫ ω, cappedAbsolutePotential seed x ((2 : ℝ) ^ N) ω ^ p ∂μ) ≤
      1 + ∑' n : ℕ, (C + (64 : ℝ) ^ β) * (2 : ℝ) ^ ((n + 1) * p) *
        ((2 : ℝ) ^ n) ^ (-β) := by
  have hβ : 0 ≤ β := (Nat.cast_nonneg p).trans hp.le
  have hD : 0 ≤ C + (64 : ℝ) ^ β :=
    add_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have hall : ∀ L ≥ 1, μ (componentRadiusTail seed L) ≤
      ENNReal.ofReal ((C + (64 : ℝ) ^ β) * L ^ (-β)) :=
    componentRadiusTail_all_scales_of_large_tail seed C β hC hβ htail
  calc
    (∫ ω, cappedAbsolutePotential seed x ((2 : ℝ) ^ N) ω ^ p ∂μ) ≤
        ∫ ω, cappedComponentRadius seed ((2 : ℝ) ^ N) ω ^ p ∂μ := by
      apply integral_mono_ae
        (integrable_cappedAbsolutePotential_pow seed x N p)
        (integrable_cappedComponentRadius_pow seed hseed N p)
      filter_upwards [] with ω
      exact pow_le_pow_left₀
        (cappedAbsolutePotential_nonneg _ _ (by positivity) _)
        (cappedAbsolutePotential_le_cappedRadius _ _ (by positivity) _) _
    _ ≤ _ := integral_cappedRadius_pow_le_tsum_of_tail seed hseed
      (C + (64 : ℝ) ^ β) β hD p hp hall N

/-- The uncapped absolute natural-power moment is finite under the actual
polynomial tail.  The proof is monotone convergence through the displayed
capped integral estimate, not an additional hypothesis on the limiting sum. -/
theorem lintegral_abs_componentPotentialOrZero_pow_lt_top_of_large_tail
    (seed x : Lattice) (hseed : OddFace seed) (C β : ℝ) (hC : 0 ≤ C) (p : ℕ)
    (hp : (p : ℝ) < β)
    (htail : ∀ L ≥ 64, μ (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) :
    (∫⁻ ω, ENNReal.ofReal
      (|(componentPotentialOrZero (normalizedHeight ω) seed x : ℝ)| ^ p) ∂μ) < ⊤ := by
  let A : Environment → ℝ := fun ω =>
    |(componentPotentialOrZero (normalizedHeight ω) seed x : ℝ)|
  let B : ℝ := 1 + ∑' n : ℕ, (C + (64 : ℝ) ^ β) *
    (2 : ℝ) ^ ((n + 1) * p) * ((2 : ℝ) ^ n) ^ (-β)
  let f : ℕ → Environment → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (cappedAbsolutePotential seed x ((2 : ℝ) ^ n) ω ^ p)
  let F : Environment → ℝ≥0∞ := fun ω => ENNReal.ofReal (A ω ^ p)
  have hf (n : ℕ) : AEMeasurable (f n) μ := by
    exact (ENNReal.measurable_ofReal.comp
      ((measurable_cappedAbsolutePotential seed x ((2 : ℝ) ^ n)).pow_const p)).aemeasurable
  have hmono : ∀ᵐ ω ∂μ, Monotone fun n => f n ω := by
    filter_upwards [] with ω
    intro m n hmn
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (cappedAbsolutePotential_nonneg _ _ (by positivity) _)
    apply min_le_min (le_refl _)
    exact pow_le_pow_right₀ (by norm_num) hmn
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have htend : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (F ω)) := by
    filter_upwards [] with ω
    have hcap : Tendsto (fun n => cappedAbsolutePotential seed x ((2 : ℝ) ^ n) ω)
        atTop (𝓝 (A ω)) := by
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [hpow.eventually (eventually_ge_atTop (A ω))] with n hn
      exact min_eq_left hn
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hcap.pow p)
  have hlim : Tendsto (fun n => ∫⁻ ω, f n ω ∂μ) atTop (𝓝 (∫⁻ ω, F ω ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone hf hmono htend
  have heach (n : ℕ) : (∫⁻ ω, f n ω ∂μ) ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_cappedAbsolutePotential_pow seed x n p)
      (ae_of_all _ (fun ω => pow_nonneg
        (cappedAbsolutePotential_nonneg _ _ (by positivity) _) _))]
    exact ENNReal.ofReal_le_ofReal
      (integral_cappedAbsolutePotential_pow_le_tsum_of_large_tail
        seed x hseed C β hC p hp htail n)
  have hle : (∫⁻ ω, F ω ∂μ) ≤ ENNReal.ofReal B :=
    le_of_tendsto hlim (Filter.Eventually.of_forall heach)
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- Integrability of every absolute natural power below the tail exponent. -/
theorem integrable_abs_componentPotentialOrZero_pow_of_large_tail
    (seed x : Lattice) (hseed : OddFace seed) (C β : ℝ) (hC : 0 ≤ C) (p : ℕ)
    (hp : (p : ℝ) < β)
    (htail : ∀ L ≥ 64, μ (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) :
    Integrable (fun ω =>
      |(componentPotentialOrZero (normalizedHeight ω) seed x : ℝ)| ^ p) μ := by
  refine ⟨((Int.cast_continuous.measurable.comp
    (measurable_componentPotentialOrZero seed x)).abs.pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have heq : (fun ω => ‖|(componentPotentialOrZero (normalizedHeight ω) seed x : ℝ)| ^ p‖ₑ) =
      (fun ω => ENNReal.ofReal
        (|(componentPotentialOrZero (normalizedHeight ω) seed x : ℝ)| ^ p)) := by
    funext ω
    exact Real.enorm_eq_ofReal (pow_nonneg (abs_nonneg _) _)
  rw [heq]
  exact lintegral_abs_componentPotentialOrZero_pow_lt_top_of_large_tail
    seed x hseed C β hC p hp htail

/-- **Single-potential `Lp` gate.**  The same DKKLM tail used by
`ofDKKLMRadiusTail`, with `0 < p < β`, puts the literal zero-on-infinite
component potential in `Lp`; no all-environment finiteness is imposed. -/
theorem memLp_componentPotentialOrZero_of_large_tail
    (seed x : Lattice) (hseed : OddFace seed) (C β : ℝ) (hC : 0 ≤ C) (p : ℕ)
    (hp0 : 0 < p) (hp : (p : ℝ) < β)
    (htail : ∀ L ≥ 64, μ (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) :
    MemLp (fun ω => (componentPotentialOrZero (normalizedHeight ω) seed x : ℝ)) p μ := by
  have hm : AEStronglyMeasurable
      (fun ω => (componentPotentialOrZero (normalizedHeight ω) seed x : ℝ)) μ :=
    (Int.cast_continuous.measurable.comp
      (measurable_componentPotentialOrZero seed x)).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hm (by exact_mod_cast hp0.ne') (by simp)).mp
  simpa only [ENNReal.toReal_natCast, Real.norm_eq_abs, Real.rpow_natCast] using
    integrable_abs_componentPotentialOrZero_pow_of_large_tail
      seed x hseed C β hC p hp htail

/-- Absolute-value form of the single-potential gate, stated separately to
avoid identifying the generic `ENorm` and real absolute-value instances when
it is lifted through a product measure. -/
theorem memLp_abs_componentPotentialOrZero_of_large_tail
    (seed x : Lattice) (hseed : OddFace seed) (C β : ℝ) (hC : 0 ≤ C) (p : ℕ)
    (hp0 : 0 < p) (hp : (p : ℝ) < β)
    (htail : ∀ L ≥ 64, μ (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β))) :
    MemLp (fun ω => |(componentPotentialOrZero (normalizedHeight ω) seed x : ℝ)|) p μ := by
  have hm : AEStronglyMeasurable
      (fun ω => |(componentPotentialOrZero (normalizedHeight ω) seed x : ℝ)|) μ :=
    ((Int.cast_continuous.measurable.comp
      (measurable_componentPotentialOrZero seed x)).abs).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hm (by exact_mod_cast hp0.ne') (by simp)).mp
  simpa only [ENNReal.toReal_natCast, Real.norm_eq_abs, abs_abs, Real.rpow_natCast] using
    integrable_abs_componentPotentialOrZero_pow_of_large_tail
      seed x hseed C β hC p hp htail

namespace AEActualBandData

variable {D : StationaryModel} {ι : Type*} [DecidableEq ι]
  (B : AEActualBandData D ι)

omit [DecidableEq ι] in
/-- **Finite-cylinder dominant moment.**  Each marked component uses only its
own radius tail; the finite sum is closed in `Lp`.  No component-count tail,
independence, or uniform control over an infinite seed family is required. -/
theorem memLp_cylinderDominant_of_large_tail
    (C β : ℝ) (hC : 0 ≤ C) (p : ℕ) (hp0 : 0 < p) (hp : (p : ℝ) < β)
    (htail : ∀ i : ι, ∀ L ≥ 64, D.π (componentRadiusTail (B.seed i) L) ≤
      ENNReal.ofReal (C * L ^ (-β))) (s : Finset ι) (x : Lattice) :
    MemLp (B.cylinderDominant s x) p (environmentCylinderMeasure D s) := by
  unfold cylinderDominant
  apply memLp_finsetSum Finset.univ
  intro c _hc
  have hm := memLp_abs_componentPotentialOrZero_of_large_tail
    (μ := D.π) (B.seed c.1) x (B.oddSeed c.1) C β hC p hp0 hp (htail c.1)
  have hprod : MemLp (fun z : Environment × (s → Bool) =>
      |(componentPotentialOrZero (normalizedHeight z.1) (B.seed c.1) x : ℝ)|) p
      (D.π.prod (finiteSignMeasure s)) := by
    exact hm.comp_measurePreserving
      (measurePreserving_fst (μ := D.π) (ν := finiteSignMeasure s))
  simpa only [environmentCylinderMeasure] using hprod

/-- The projective-sign restriction inherits the same finite-cylinder moment. -/
theorem memLp_restrictedDominant_of_large_tail
    (C β : ℝ) (hC : 0 ≤ C) (p : ℕ) (hp0 : 0 < p) (hp : (p : ℝ) < β)
    (htail : ∀ i : ι, ∀ L ≥ 64, D.π (componentRadiusTail (B.seed i) L) ≤
      ENNReal.ofReal (C * L ^ (-β))) (s : Finset ι) (x : Lattice) :
    MemLp (B.restrictedDominant s x) p (environmentJointMeasure D ι) :=
  B.memLp_restrictedDominant_of_memLp s x
    (B.memLp_cylinderDominant_of_large_tail C β hC p hp0 hp htail s x)

omit [DecidableEq ι] in
/-- Specialization to `p = 2`: the abstract tail assumption has exactly the
same shape as the input to `AEActualBandData.ofDKKLMRadiusTail`. -/
theorem memLp_cylinderDominant_two_of_large_tail
    (C β : ℝ) (hC : 0 ≤ C) (hβ : 2 < β)
    (htail : ∀ i : ι, ∀ L ≥ 64, D.π (componentRadiusTail (B.seed i) L) ≤
      ENNReal.ofReal (C * L ^ (-β))) (s : Finset ι) (x : Lattice) :
    MemLp (B.cylinderDominant s x) 2 (environmentCylinderMeasure D s) :=
  B.memLp_cylinderDominant_of_large_tail C β hC 2 (by norm_num)
    (by exact_mod_cast hβ) htail s x

/-- The radius-tail input discharges the explicit second-moment gate in the
real environment-energy limit, including zero contributions on infinite
components. -/
theorem tendsto_integral_cutoffEnergy_of_large_tail
    (C β : ℝ) (hC : 0 ≤ C) (hβ : 2 < β)
    (htail : ∀ i : ι, ∀ L ≥ 64, D.π (componentRadiusTail (B.seed i) L) ≤
      ENNReal.ofReal (C * L ^ (-β))) (s : Finset ι) (x : Lattice) :
    Tendsto (fun L : ℝ => ∫ ω, B.cutoffEnergy s L x ω ∂D.π) atTop
      (𝓝 (∫ ω, B.fullEnergy s x ω ∂D.π)) :=
  B.tendsto_integral_cutoffEnergy s x
    (B.memLp_cylinderDominant_two_of_large_tail C β hC hβ htail s x)

/-- Consequently the literal projective-sign cutoff variances converge to the
complete finite-cylinder variance, with no additional `MemLp` premise. -/
theorem tendsto_variance_restrictedCutoff_of_large_tail
    (C β : ℝ) (hC : 0 ≤ C) (hβ : 2 < β)
    (htail : ∀ i : ι, ∀ L ≥ 64, D.π (componentRadiusTail (B.seed i) L) ≤
      ENNReal.ofReal (C * L ^ (-β))) (s : Finset ι) (x : Lattice) :
    Tendsto (fun L : ℝ => variance (B.restrictedCutoff s L x)
      (environmentJointMeasure D ι)) atTop
      (𝓝 (variance (B.restrictedFull s x) (environmentJointMeasure D ι))) :=
  B.tendsto_variance_restrictedCutoff s x
    (B.memLp_cylinderDominant_two_of_large_tail C β hC hβ htail s x)

end AEActualBandData
end
end SquareIce.ComponentBandBridge
