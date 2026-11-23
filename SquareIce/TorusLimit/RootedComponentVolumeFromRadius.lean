import SquareIce.TorusLimit.RootedComponentVolumeRate
import SquareIce.TorusLimit.WiredSourceRadiusBridge
import SquareIce.TorusLimit.WiredRadiusArmMoment

/-!
# Rooted component volume from capped-radius second moments

The linear volume-to-radius estimate in `RootedComponentVolumeRate` is not
reversible at first-moment level: planar volume is quadratic in radius.  This
module proves the reverse reduction with the correct moment order.  A finite
component of radius `r` is contained in a centred box of side
`2⌈r-1⌉₊+1`.  Radius truncation of its cardinality is therefore bounded by
`6R^2+3`, where `R` is any top-valued cap at least `r`.

Monotone convergence removes the radius truncation.  Thus a uniform second
capped-radius moment for the literal positively wired zero-winding torus laws
gives a uniform bound for the existing `componentVolume` observable.  The cap
is taken before `toReal`, so an infinite component still contributes the cap
in the radius hypothesis; it is not silently assigned radius zero.  The volume
observable retains its existing zero-on-infinite convention explicitly.

No arm exponent, radius-tail bound, second-moment bound, infinite-volume
limit, or `thm:main`/`qip` conclusion is asserted here.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open SquareIce Environment Environment.Torus

namespace SquareIce.ComponentVolumeBridge

open Components InfiniteVolume TorusLimit ComponentBandBridge

noncomputable section

local instance volumeFromRadiusPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- A component point lies in the centred box determined by the literal dual
radius.  The centre is the original seeded coordinate, not the origin. -/
lemma mem_centeredFaceBox_of_mem_complementComponent_of_dualRadius_le
    {h : Lattice → ℤ} {seed z : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite)
    (hz : z ∈ complementComponent h seed) {n : ℕ}
    (hr : dualRadius h seed hC ≤ (n : ℝ) + 1) :
    z ∈ centeredFaceBox seed n := by
  have hseedFill : seed ∈ dualFill h seed hC :=
    complementComponent_subset_dualFill hseed hC
      (seed_mem_complementComponent h seed)
  have hzFill : z ∈ dualFill h seed hC :=
    complementComponent_subset_dualFill hseed hC hz
  have hd := dist_le_dualRadius_sub_one hC hzFill hseedFill
  rw [dist_integerToPlane] at hd
  have hmax : lInfinityDist seed z ≤ (n : ℝ) := by
    calc
      lInfinityDist seed z ≤ dualRadius h seed hC - 1 := hd
      _ ≤ (n : ℝ) := by linarith
  unfold lInfinityDist at hmax
  push_cast at hmax
  have h1 : |(seed.1 : ℝ) - (z.1 : ℝ)| ≤ (n : ℝ) :=
    (le_max_left _ _).trans hmax
  have h2 : |(seed.2 : ℝ) - (z.2 : ℝ)| ≤ (n : ℝ) :=
    (le_max_right _ _).trans hmax
  have h1' : |seed.1 - z.1| ≤ (n : ℤ) := by exact_mod_cast h1
  have h2' : |seed.2 - z.2| ≤ (n : ℤ) := by exact_mod_cast h2
  rw [mem_centeredFaceBox]
  rw [abs_le] at h1' h2'
  omega

/-- Exact planar-area comparison for the number of vertices in a finite
actual component whose radius is at most `n+1`. -/
theorem ncard_complementComponent_le_box_of_dualRadius_le
    {h : Lattice → ℤ} {seed : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) {n : ℕ}
    (hr : dualRadius h seed hC ≤ (n : ℝ) + 1) :
    (complementComponent h seed).ncard ≤ (2 * n + 1) ^ 2 := by
  classical
  calc
    (complementComponent h seed).ncard = hC.toFinset.card :=
      Set.ncard_eq_toFinset_card _ hC
    _ ≤ (centeredFaceBox seed n).card := by
      apply Finset.card_le_card
      intro z hz
      exact mem_centeredFaceBox_of_mem_complementComponent_of_dualRadius_le
        hseed hC ((hC.mem_toFinset).mp hz) hr
    _ = (2 * n + 1) ^ 2 := card_centeredFaceBox seed n

/-- The radius-optimal integral-box bound. -/
theorem ncard_complementComponent_le_box_ceil_dualRadius
    {h : Lattice → ℤ} {seed : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) :
    (complementComponent h seed).ncard ≤
      (2 * ⌈dualRadius h seed hC - 1⌉₊ + 1) ^ 2 := by
  apply ncard_complementComponent_le_box_of_dualRadius_le hseed hC
  have hceil := Nat.le_ceil (dualRadius h seed hC - 1)
  linarith

/-- Real form used in moment comparisons. -/
theorem ncard_complementComponent_le_two_mul_dualRadius_add_one_sq
    {h : Lattice → ℤ} {seed : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) :
    ((complementComponent h seed).ncard : ℝ) ≤
      (2 * dualRadius h seed hC + 1) ^ 2 := by
  have hbox := ncard_complementComponent_le_box_ceil_dualRadius hseed hC
  have hr0 : 0 ≤ dualRadius h seed hC - 1 := by
    linarith [one_le_dualRadius h seed hC]
  have hceil : (⌈dualRadius h seed hC - 1⌉₊ : ℝ) ≤ dualRadius h seed hC := by
    have := Nat.ceil_lt_add_one hr0
    linarith
  exact_mod_cast (show ((complementComponent h seed).ncard : ℝ) ≤
    (((2 * ⌈dualRadius h seed hC - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ) by
      exact_mod_cast hbox) |>.trans (by
        push_cast
        nlinarith)

/-- Cardinality retained only when the component is finite and its radius is
at most `N+1`; otherwise zero. -/
noncomputable def componentVolumeBelowRadius (h : Lattice → ℤ)
    (seed : Lattice) (N : ℕ) : ℕ := by
  classical
  exact if hC : (complementComponent h seed).Finite then
    if dualRadius h seed hC ≤ (N : ℝ) + 1 then
      (complementComponent h seed).ncard
    else 0
  else 0

@[simp] lemma componentVolumeBelowRadius_of_finite_of_le
    {h : Lattice → ℤ} {seed : Lattice}
    (hC : (complementComponent h seed).Finite) {N : ℕ}
    (hr : dualRadius h seed hC ≤ (N : ℝ) + 1) :
    componentVolumeBelowRadius h seed N = (complementComponent h seed).ncard := by
  simp [componentVolumeBelowRadius, hC, hr]

@[simp] lemma componentVolumeBelowRadius_of_not_le
    {h : Lattice → ℤ} {seed : Lattice}
    (hC : (complementComponent h seed).Finite) {N : ℕ}
    (hr : ¬ dualRadius h seed hC ≤ (N : ℝ) + 1) :
    componentVolumeBelowRadius h seed N = 0 := by
  simp [componentVolumeBelowRadius, hC, hr]

@[simp] lemma componentVolumeBelowRadius_of_infinite
    {h : Lattice → ℤ} {seed : Lattice}
    (hC : ¬ (complementComponent h seed).Finite) (N : ℕ) :
    componentVolumeBelowRadius h seed N = 0 := by
  simp [componentVolumeBelowRadius, hC]

lemma componentVolumeBelowRadius_le_componentVolume
    (h : Lattice → ℤ) (seed : Lattice) (N : ℕ) :
    componentVolumeBelowRadius h seed N ≤ componentVolume h seed := by
  classical
  by_cases hC : (complementComponent h seed).Finite
  · by_cases hr : dualRadius h seed hC ≤ (N : ℝ) + 1
    · simp [hC, hr]
    · simp [hC, hr]
  · simp [componentVolumeBelowRadius, componentVolume, hC]

lemma componentVolumeBelowRadius_monotone (h : Lattice → ℤ) (seed : Lattice) :
    Monotone (componentVolumeBelowRadius h seed) := by
  classical
  intro m n hmn
  by_cases hC : (complementComponent h seed).Finite
  · by_cases hm : dualRadius h seed hC ≤ (m : ℝ) + 1
    · have hn : dualRadius h seed hC ≤ (n : ℝ) + 1 := by
        apply hm.trans
        exact_mod_cast (show (m : ℝ) + 1 ≤ (n : ℝ) + 1 by
          exact_mod_cast Nat.add_le_add_right hmn 1)
      simp [hC, hm, hn]
    · simp [hC, hm]
  · simp [componentVolumeBelowRadius, hC]

lemma tendsto_componentVolumeBelowRadius
    (h : Lattice → ℤ) (seed : Lattice) :
    Tendsto (fun N => componentVolumeBelowRadius h seed N) atTop
      (𝓝 (componentVolume h seed)) := by
  classical
  by_cases hC : (complementComponent h seed).Finite
  · obtain ⟨n, hn⟩ := exists_nat_ge (dualRadius h seed hC - 1)
    have hev : (fun N => componentVolumeBelowRadius h seed N) =ᶠ[atTop]
        (fun _ => componentVolume h seed) := by
      filter_upwards [eventually_ge_atTop n] with N hN
      rw [componentVolumeBelowRadius_of_finite_of_le hC, componentVolume_of_finite hC]
      have hcast : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      linarith
    exact tendsto_const_nhds.congr' hev.symm
  · have hev : (fun N => componentVolumeBelowRadius h seed N) =ᶠ[atTop]
        (fun _ => componentVolume h seed) := by
      filter_upwards [] with N
      simp [componentVolumeBelowRadius, componentVolume, hC]
    exact tendsto_const_nhds.congr' hev.symm

/-- Every radius truncation is bounded by a fixed centred box. -/
theorem componentVolumeBelowRadius_le_box
    {h : Lattice → ℤ} {seed : Lattice} (hseed : OddFace seed) (N : ℕ) :
    componentVolumeBelowRadius h seed N ≤ (2 * N + 1) ^ 2 := by
  classical
  by_cases hC : (complementComponent h seed).Finite
  · by_cases hr : dualRadius h seed hC ≤ (N : ℝ) + 1
    · rw [componentVolumeBelowRadius_of_finite_of_le hC hr]
      exact ncard_complementComponent_le_box_of_dualRadius_le hseed hC hr
    · rw [componentVolumeBelowRadius_of_not_le hC hr]
      exact Nat.zero_le _
  · rw [componentVolumeBelowRadius_of_infinite hC]
    exact Nat.zero_le _

/-- Pointwise quadratic cap comparison, including the exact `1+diam` radius
convention and the zero-on-infinite volume convention. -/
theorem componentVolumeBelowRadius_le_cappedRadius_second
    (seed : Lattice) (hseed : OddFace seed) (N : ℕ) (ω : Environment) :
    ((componentVolumeBelowRadius (normalizedHeight ω) seed N : ℕ) : ℝ) ≤
      6 * (cappedComponentRadius seed ((N : ℝ) + 1) ω) ^ 2 + 3 := by
  classical
  by_cases hC : (complementComponent (normalizedHeight ω) seed).Finite
  · by_cases hr : dualRadius (normalizedHeight ω) seed hC ≤ (N : ℝ) + 1
    · rw [componentVolumeBelowRadius_of_finite_of_le hC hr,
        cappedComponentRadius_eq_dualRadius_of_le hC hr]
      have hvol := ncard_complementComponent_le_two_mul_dualRadius_add_one_sq hseed hC
      have hsquare := sq_nonneg (dualRadius (normalizedHeight ω) seed hC - 1)
      nlinarith
    · rw [componentVolumeBelowRadius_of_not_le hC hr]
      have hcap := cappedComponentRadius_nonneg seed ((N : ℝ) + 1) ω
      norm_num
      positivity
  · rw [componentVolumeBelowRadius_of_infinite hC]
    have hcap := cappedComponentRadius_nonneg seed ((N : ℝ) + 1) ω
    norm_num
    positivity

/-- **General radius-second-moment to expected-volume reduction.**  The
measurable environment map may be any actual finite-volume realization.  The
second-moment bounds are for caps at `N+1`, with the cap applied to the
 top-valued radius before `toReal`.  No integrability of the final volume is
assumed: it follows as part of the conclusion in `ℝ≥0∞` form. -/
theorem lintegral_componentVolume_le_of_uniform_capped_second
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Ω → Environment) (hH : Measurable H) (seed : Lattice)
    (hseed : OddFace seed) (M : ℝ)
    (hvol : ∀ (N : ℕ), AEMeasurable
      (fun ω => ((componentVolumeBelowRadius (normalizedHeight (H ω)) seed N : ℕ) : ℝ)) μ)
    (hM : ∀ (N : ℕ), ∫ ω, (cappedComponentRadius seed ((N : ℝ) + 1) (H ω)) ^ 2 ∂μ ≤ M) :
    (∫⁻ ω, (componentVolume (normalizedHeight (H ω)) seed : ℝ≥0∞) ∂μ) ≤
      ENNReal.ofReal (6 * M + 3) := by
  let v : ℕ → Ω → ℝ := fun N ω =>
    ((componentVolumeBelowRadius (normalizedHeight (H ω)) seed N : ℕ) : ℝ)
  let r : ℕ → Ω → ℝ := fun N ω => cappedComponentRadius seed ((N : ℝ) + 1) (H ω)
  have hrmeas (N : ℕ) : Measurable (r N) :=
    (measurable_cappedComponentRadius seed hseed ((N : ℝ) + 1)).comp hH
  have hrnonneg (N : ℕ) (ω : Ω) : 0 ≤ r N ω :=
    cappedComponentRadius_nonneg seed ((N : ℝ) + 1) (H ω)
  have hrint (N : ℕ) : Integrable (fun ω => (r N ω) ^ 2) μ := by
    apply Integrable.of_bound ((hrmeas N).pow_const 2).aestronglyMeasurable
      (((N : ℝ) + 1) ^ 2)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hrnonneg N ω) 2)]
    exact pow_le_pow_left₀ (hrnonneg N ω)
      (cappedComponentRadius_le seed (by positivity) (H ω)) 2
  have hvint (N : ℕ) : Integrable (v N) μ := by
    apply Integrable.of_bound (hvol N).aestronglyMeasurable
      ((((2 * N + 1) ^ 2 : ℕ)) : ℝ)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast componentVolumeBelowRadius_le_box (h := normalizedHeight (H ω)) hseed N
  have hvnonneg (N : ℕ) (ω : Ω) : 0 ≤ v N ω := Nat.cast_nonneg _
  have hvpoint (N : ℕ) (ω : Ω) : v N ω ≤ 6 * (r N ω) ^ 2 + 3 :=
    componentVolumeBelowRadius_le_cappedRadius_second seed hseed N (H ω)
  have hvbound_real (N : ℕ) : ∫ ω, v N ω ∂μ ≤ 6 * M + 3 := by
    have hright : Integrable (fun ω => 6 * (r N ω) ^ 2 + 3) μ :=
      ((hrint N).const_mul 6).add (integrable_const 3)
    calc
      (∫ ω, v N ω ∂μ) ≤ ∫ ω, (6 * (r N ω) ^ 2 + 3) ∂μ :=
        integral_mono (hvint N) hright (hvpoint N)
      _ = 6 * (∫ ω, (r N ω) ^ 2 ∂μ) + 3 := by
        rw [integral_add ((hrint N).const_mul 6) (integrable_const 3),
          integral_const_mul, integral_const]
        simp
      _ ≤ 6 * M + 3 := by
        have hMN := hM N
        change (∫ ω, (r N ω) ^ 2 ∂μ) ≤ M at hMN
        linarith
  have hvbound (N : ℕ) :
      (∫⁻ ω, ENNReal.ofReal (v N ω) ∂μ) ≤ ENNReal.ofReal (6 * M + 3) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hvint N)
      (ae_of_all μ (hvnonneg N))]
    exact ENNReal.ofReal_le_ofReal (hvbound_real N)
  have hlim : Tendsto (fun N => ∫⁻ ω, ENNReal.ofReal (v N ω) ∂μ) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal
        (((componentVolume (normalizedHeight (H ω)) seed : ℕ) : ℝ)) ∂μ)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro N
      exact (hvol N).ennreal_ofReal
    · filter_upwards [] with ω m n hmn
      apply ENNReal.ofReal_le_ofReal
      dsimp [v]
      exact_mod_cast componentVolumeBelowRadius_monotone
        (normalizedHeight (H ω)) seed hmn
    · filter_upwards [] with ω
      have hn := tendsto_componentVolumeBelowRadius (normalizedHeight (H ω)) seed
      have hr : Tendsto (fun N =>
          ((componentVolumeBelowRadius (normalizedHeight (H ω)) seed N : ℕ) : ℝ)) atTop
          (𝓝 (((componentVolume (normalizedHeight (H ω)) seed : ℕ)) : ℝ)) := by
        exact (Nat.cast_continuous.tendsto _).comp hn
      exact (ENNReal.continuous_ofReal.tendsto _).comp hr
  have hle := le_of_tendsto hlim (Eventually.of_forall hvbound)
  simpa only [ENNReal.ofReal_natCast] using hle

/-- The volume observable depends only on the literal complement component. -/
lemma componentVolume_eq_of_complementComponent_eq
    {h k : Lattice → ℤ} {seed : Lattice}
    (heq : complementComponent h seed = complementComponent k seed) :
    componentVolume h seed = componentVolume k seed := by
  unfold componentVolume
  rw [heq]

/-- The absolute-height and signed-lift volume observables coincide on the
actual positive wired zero-winding source. -/
lemma componentVolume_periodicLift_eq_absolute
    {n : ℕ} [NeZero n] {B : Set (Vertex n)}
    (ω : PositiveBoundaryZeroWindingEnvironment n B) (seed : Lattice) :
    componentVolume (normalizedHeight (periodicLift ω.1.1)) seed =
      componentVolume (positiveBoundaryAbsoluteHeight ω).1.1.1 seed := by
  apply componentVolume_eq_of_complementComponent_eq
  exact (complementComponent_torusHeightAbs (zeroWindingHeight ω.1) seed).symm

/-- Monotonicity of the existing cap-before-`toReal` radius. -/
lemma cappedComponentRadius_mono' (seed : Lattice) {K L : ℝ}
    (hKL : K ≤ L) (ω : Environment) :
    cappedComponentRadius seed K ω ≤ cappedComponentRadius seed L ω := by
  unfold cappedComponentRadius
  apply ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
  exact min_le_min (le_refl _) (ENNReal.ofReal_le_ofReal hKL)

/-- Square integrability for a capped radius pulled back along a measurable
realization map. -/
lemma integrable_cappedComponentRadius_sq_comp
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (H : Ω → Environment) (hH : Measurable H) (seed : Lattice)
    (hseed : OddFace seed) {K : ℝ} (hK : 0 ≤ K) :
    Integrable (fun ω => (cappedComponentRadius seed K (H ω)) ^ 2) μ := by
  have hm := (measurable_cappedComponentRadius seed hseed K).comp hH
  apply Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (K ^ 2)
  filter_upwards [] with ω
  have hnonneg := cappedComponentRadius_nonneg seed K (H ω)
  change |(cappedComponentRadius seed K (H ω)) ^ 2| ≤ K ^ 2
  rw [abs_of_nonneg (pow_nonneg hnonneg 2)]
  exact pow_le_pow_left₀ hnonneg (cappedComponentRadius_le seed hK (H ω)) 2

/-- Monotonicity of capped second moments on a finite measure. -/
lemma integral_cappedComponentRadius_sq_mono
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (H : Ω → Environment) (hH : Measurable H) (seed : Lattice)
    (hseed : OddFace seed) {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hKL : K ≤ L) :
    (∫ ω, (cappedComponentRadius seed K (H ω)) ^ 2 ∂μ) ≤
      ∫ ω, (cappedComponentRadius seed L (H ω)) ^ 2 ∂μ := by
  apply integral_mono
    (integrable_cappedComponentRadius_sq_comp μ H hH seed hseed hK)
    (integrable_cappedComponentRadius_sq_comp μ H hH seed hseed hL)
  intro ω
  exact pow_le_pow_left₀ (cappedComponentRadius_nonneg seed K (H ω))
    (cappedComponentRadius_mono' seed hKL (H ω)) 2

/-- **Actual wired finite-law radius-to-volume reduction.**  The conclusion is
the same absolute-height `componentVolume` integral appearing in
`RootedComponentVolumeRate`. -/
theorem positiveBoundary_lintegral_componentVolume_le_of_capped_second
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (hseed : OddFace seed) (M : ℝ)
    (hM : ∀ (N : ℕ),
      (∫ ω, (cappedComponentRadius seed ((N : ℝ) + 1)
          (periodicLift ω.1.1)) ^ 2 ∂positiveBoundaryZeroWindingMeasure n B) ≤ M) :
    (∫⁻ ω, (componentVolume (positiveBoundaryAbsoluteHeight ω).1.1.1 seed : ℝ≥0∞)
      ∂positiveBoundaryZeroWindingMeasure n B) ≤ ENNReal.ofReal (6 * M + 3) := by
  have h := lintegral_componentVolume_le_of_uniform_capped_second
    (positiveBoundaryZeroWindingMeasure n B)
    (fun ω : PositiveBoundaryZeroWindingEnvironment n B => periodicLift ω.1.1)
    (measurable_positiveBoundaryLift n B) seed hseed M
    (fun _ => Measurable.of_discrete.aemeasurable) hM
  simpa only [componentVolume_periodicLift_eq_absolute] using h

/-- Dyadic-cap form, matching `WiredRadiusArmMoment` directly. -/
theorem positiveBoundary_lintegral_componentVolume_le_of_dyadic_capped_second
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (hseed : OddFace seed) (M : ℝ)
    (hM : ∀ N : ℕ,
      (∫ ω, (cappedComponentRadius seed ((2 : ℝ) ^ N)
          (periodicLift ω.1.1)) ^ 2 ∂positiveBoundaryZeroWindingMeasure n B) ≤ M) :
    (∫⁻ ω, (componentVolume (positiveBoundaryAbsoluteHeight ω).1.1.1 seed : ℝ≥0∞)
      ∂positiveBoundaryZeroWindingMeasure n B) ≤ ENNReal.ofReal (6 * M + 3) := by
  apply positiveBoundary_lintegral_componentVolume_le_of_capped_second
    n B seed hseed M
  intro N
  have hnat : ((N : ℝ) + 1) ≤ (2 : ℝ) ^ (N + 1) := by
    have hpow : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
    exact_mod_cast hpow.le
  calc
    (∫ ω, (cappedComponentRadius seed ((N : ℝ) + 1)
        (periodicLift ω.1.1)) ^ 2 ∂positiveBoundaryZeroWindingMeasure n B) ≤
      ∫ ω, (cappedComponentRadius seed ((2 : ℝ) ^ (N + 1))
        (periodicLift ω.1.1)) ^ 2 ∂positiveBoundaryZeroWindingMeasure n B :=
      integral_cappedComponentRadius_sq_mono
        (positiveBoundaryZeroWindingMeasure n B)
        (fun ω : PositiveBoundaryZeroWindingEnvironment n B => periodicLift ω.1.1)
        (measurable_positiveBoundaryLift n B) seed hseed
        (by positivity) (by positivity) hnat
    _ ≤ M := hM (N + 1)

/-- **Rigid actual cut-arm to expected-volume reduction.**  If the explicit
cut-arm sums from `WiredRadiusArmMoment` uniformly bound the second dyadic
moments by `M`, then the expected rooted component volume is at most `6M+3`.
The arm probabilities themselves are not estimated here. -/
theorem positiveBoundary_lintegral_componentVolume_le_of_armSum
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (hseed : OddFace seed) (M : ℝ)
    (hArm : ∀ N : ℕ,
      (1 + ∑ k ∈ Finset.range N, (2 : ℝ) ^ ((k + 1) * 2) *
        if 64 ≤ (2 : ℝ) ^ k then
          (∫ ω, (if AbsoluteCutArmTail seed (((2 : ℝ) ^ k) / 8) 4 1
            (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
            ∂positiveBoundaryZeroWindingMeasure n B)
        else 1) ≤ M) :
    (∫⁻ ω, (componentVolume (positiveBoundaryAbsoluteHeight ω).1.1.1 seed : ℝ≥0∞)
      ∂positiveBoundaryZeroWindingMeasure n B) ≤ ENNReal.ofReal (6 * M + 3) := by
  apply positiveBoundary_lintegral_componentVolume_le_of_dyadic_capped_second
    n B seed hseed M
  intro N
  exact (integral_wired_cappedComponentRadius_pow_le_armSum
    n B seed hseed N 2).trans (hArm N)

end
end SquareIce.ComponentVolumeBridge
