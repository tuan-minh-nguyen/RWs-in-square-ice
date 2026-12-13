import SquareIce.Analysis.Comparison.LongBandMoment
import SquareIce.Analysis.Comparison.LongProjection
import SquareIce.Analysis.SpectralEstimates.ExplicitAveraging

/-! # Differences of the averaged planar stream -/

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators ENNReal InnerProduct Pointwise

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open SquareIce.FiniteCell.ShortInterval
open InfiniteVolume PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open O2AveragingWeights O2ExplicitAveraging O2ActualBandLowFrequency O2DyadicSummation
open NonperiodicWalkEnergy RealRadiusCutoffSpectral
open SquareIce.Components SquareIce.TorusLimit CelisoTranspose
open ComponentBandBridge.RealRadiusCutoff ComponentBandBridge.RealPlanarRadiusCutoff
open ComponentBandBridge.CompatibleO1.CoherentConsumer
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ProjectionErrors
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2HodgeProjection

noncomputable section

/-- For the explicit regularization, the first differences in the
stationary moment space have the rate `(1+n)^a/2^n`. -/
theorem norm_translate_planarAveragesLp_sub_le
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] (a n m : ℕ) {M : ℝ}
    (hM : 0 ≤ M)
    (hρ : ∀ j ∈ Finset.Ico n m, 1 ≤ averagingRadius a j)
    (hband : ∀ j ∈ Finset.Ico n m, ‖planarDyadicObservableLp D j p‖ ≤ M)
    (i : Fin 2) :
    let v := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
      weights ⌊averagingRadius a j⌋₊ z • translateLp D p z (planarDyadicObservableLp D j p)
    ‖translateLp D p (-step i) v - v‖ ≤
      3200 * M * dyadicRateSum a * dyadicRate a n := by
  intro v
  let U (j : ℕ) := ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
    weights ⌊averagingRadius a j⌋₊ z • translateLp D p z (planarDyadicObservableLp D j p)
  have hd (j : ℕ) (hj : j ∈ Finset.Ico n m) :
      ‖translateLp D p (-step i) (U j) - U j‖ ≤ (3200 * M) * dyadicRate a j := by
    let r := ⌊averagingRadius a j⌋₊
    obtain ⟨hr, hr₀, _⟩ := floor_radius_bounds (hρ j hj)
    have hR : 0 < averagingRadius a j := (zero_lt_one.trans_le (hρ j hj))
    have hr₁ : (0 : ℝ) < r := (half_pos hR).trans_le hr₀
    have he : U j =
        convolutionOperator D p (O2AveragingDifference.averagingCoefficient (covarianceBox r) (weights r))
          (planarDyadicObservableLp D j p) :=
      (convolution_explicit_average_apply D p r _).symm
    rw [he]
    apply ((explicit_average_norms D p r hr _).2 i).trans
    calc
      _ ≤ (3200 / averagingRadius a j) * M := by
        apply mul_le_mul _ (hband j hj) (norm_nonneg _) (by positivity)
        apply (div_le_div_iff₀ hr₁ hR).2
        linarith
      _ = _ := by rw [averagingRadius, div_inv_eq_mul]; ring
  change ‖translateLp D p (-step i) (∑ j ∈ Finset.Ico n m, U j) -
    ∑ j ∈ Finset.Ico n m, U j‖ ≤ _
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hd).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
  have hs : Summable (fun k : ℕ => dyadicRate a (k + n)) :=
    (summable_nat_add_iff (f := dyadicRate a) n).2 (summable_dyadicRate a)
  have hsum := hs.sum_le_tsum (Finset.range (m - n))
    (fun k _ => dyadicRate_nonneg a (k + n))
  have hrate := tsum_dyadicRate_tail_le a n
  rw [show (∑' k : ℕ, dyadicRate a (n + k)) = ∑' k : ℕ, dyadicRate a (k + n) by
    simp only [Nat.add_comm]] at hrate
  have hf : (∑ k ∈ Finset.range (m - n), dyadicRate a (n + k)) ≤
      dyadicRate a n * dyadicRateSum a := by
    simpa only [Nat.add_comm] using hsum.trans hrate
  calc
    _ ≤ (3200 * M) * (dyadicRate a n * dyadicRateSum a) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by ring

private theorem covarianceBox_eq_centeredFaceBox (r : ℕ) :
    covarianceBox r = centeredFaceBox 0 r := by
  simp [covarianceBox, centeredFaceBox]

theorem covarianceBox_image_swapPoint (r : ℕ) :
    (covarianceBox r).image swapPoint = covarianceBox r := by
  classical
  have he (z : Lattice) : swapPoint z ∈ covarianceBox r ↔ z ∈ covarianceBox r := by
    rw [covarianceBox]
    change swapPoint z ∈ (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r) ↔
      z ∈ (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r)
    simp only [Finset.mem_product, swapPoint]
    exact and_comm
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact (he w).2 hw
  · intro hz
    exact Finset.mem_image.mpr ⟨swapPoint z, (he z).2 hz, swapPoint_involutive z⟩

theorem lInfinityDist_le_of_mem_covarianceBox {r : ℕ} {z : Lattice}
    (hz : z ∈ covarianceBox r) : lInfinityDist z 0 ≤ r := by
  change z ∈ (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r) at hz
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hz
  simp only [lInfinityDist, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff, abs_le]
  exact_mod_cast hz

/-- For the actual planar bands with the symmetric averaging weights, the
norm of the regularized stream grows at most as the square root of the
number of dyadic levels. The error and first differences retain their
separate bounds. -/
theorem exists_planarAveragesLp_norm_and_difference_bounds
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : TorusLimit.O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (p a : ℕ) [Fact (1 ≤ ((2 * p : ℕ) : ℝ≥0∞))] (hp : 0 < p)
    (ha : 1 ≤ a) (hpower : 8 * (p : ℝ) ≤ (a : ℝ) * S.beta) :
    ∃ C > (0 : ℝ), ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ m ≥ n,
      let u := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
        weights ⌊averagingRadius a j⌋₊ z • translateLp D ((2 * p : ℕ) : ℝ≥0∞) z
          (planarDyadicObservableLp D j ((2 * p : ℕ) : ℝ≥0∞))
      ‖u - planarObservableLp D (Ioc ((2 : ℝ) ^ n) (2 ^ m)) ⌈(2 : ℝ) ^ m⌉₊
          (by rw [preimage_add_two_Ioc]
              exact fun _ h => (mem_Ioc.mp h).2.trans (by linarith [Nat.le_ceil ((2 : ℝ) ^ m)]))
          ((2 * p : ℕ) : ℝ≥0∞)‖ ≤ C / (n : ℝ) ∧
      ‖u‖ ≤ C * Real.sqrt (2 + ((m - n : ℕ) : ℝ)) ∧
      ∀ i : Fin 2, ‖translateLp D ((2 * p : ℕ) : ℝ≥0∞) (-step i) u - u‖ ≤
        C * dyadicRate a n := by
  have hf := ae_finiteComponentAt_of_source S
  obtain ⟨C₁, hC₁, hband, _⟩ := exists_planarBand_and_cutoff_moment_bounds D E hcross hS hf p hp
  obtain ⟨C₂, hC₂, hband₂, _⟩ :=
    exists_planarBand_and_cutoff_moment_bounds D E hcross hS hf (2 * p) (by omega)
  let _ : Fact (1 ≤ ((2 * (2 * p) : ℕ) : ℝ≥0∞)) := ⟨by
    exact_mod_cast (show 1 ≤ 2 * (2 * p) by omega)⟩
  let A := C₁ ^ ((2 * p : ℕ) : ℝ)⁻¹
  let A' := C₂ ^ ((2 * (2 * p) : ℕ) : ℝ)⁻¹ * Real.sqrt 3
  have hA : 0 < A := by dsimp only [A]; positivity
  have hA' : 0 < A' := by dsimp only [A']; positivity
  have hdyadic (j : ℕ) :
      ‖planarDyadicObservableLp D j ((2 * p : ℕ) : ℝ≥0∞)‖ ≤ A * Real.sqrt 3 := by
    simpa only [A, planarDyadicObservableLp, Nat.succ_eq_add_one, Nat.add_sub_cancel_left, Nat.cast_one,
      show (2 : ℝ) + 1 = 3 by norm_num] using
      norm_planarIntervalLp_le D hp hC₁.le hband (Nat.le_succ j)
  have hdyadic₂ (j : ℕ) :
      ‖planarDyadicObservableLp D j ((2 * (2 * p) : ℕ) : ℝ≥0∞)‖ ≤ A' := by
    simpa only [A', planarDyadicObservableLp, Nat.succ_eq_add_one, Nat.add_sub_cancel_left, Nat.cast_one,
      show (2 : ℝ) + 1 = 3 by norm_num] using
      norm_planarIntervalLp_le D (by omega : 0 < 2 * p) hC₂.le hband₂ (Nat.le_succ j)
  let r (j : ℕ) := ⌊averagingRadius a j⌋₊
  let K (j : ℕ) := covarianceBox (r j)
  let η (j : ℕ) := weights (r j)
  obtain ⟨N₀, hN₀⟩ := eventually_averagingRadius_ge_one a
  have hr (j : ℕ) (hj : N₀ ≤ j) : 1 ≤ r j :=
    (floor_radius_bounds (hN₀ j hj)).1
  have hpower' : 4 * ((2 * p : ℕ) : ℝ) ≤ (a : ℝ) * S.beta := by push_cast; linarith
  obtain ⟨E₀, hE₀, N₁, hN₁, happrox⟩ := exists_norm_planarAveragesLp_sub_le
    S (2 * p) a (by omega) ha hpower' K η N₀
    (fun j hj z _ => weights_nonneg (r j) (hr j hj) z)
    (fun j hj => sum_weights (r j) (hr j hj))
    (fun j _ z hz => by simpa only [K, r, covarianceBox_eq_centeredFaceBox, averagingRadius_eq] using hz)
    hA' (fun j _ => hdyadic₂ j)
  let B := 3200 * (A * Real.sqrt 3) * dyadicRateSum a
  have hB : 0 ≤ B := by
    have := dyadicRateSum_nonneg a
    dsimp only [B]
    positivity
  let C := E₀ + A + B
  have hC : 0 < C := by linarith
  refine ⟨C, hC, max N₀ N₁, by omega, ?_⟩
  intro n hn m hnm u
  let M := ⌈(2 : ℝ) ^ m⌉₊
  have hM : (2 : ℝ) ^ m - 2 ≤ (M : ℝ) + 1 := by dsimp only [M]; linarith [Nat.le_ceil ((2 : ℝ) ^ m)]
  let v := planarObservableLp D (Ioc ((2 : ℝ) ^ n) (2 ^ m)) M
    (by rw [preimage_add_two_Ioc]; exact fun _ h => (mem_Ioc.mp h).2.trans hM)
    ((2 * p : ℕ) : ℝ≥0∞)
  have he : ‖u - v‖ ≤ E₀ / (n : ℝ) := happrox n (by omega) m hnm M hM
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hsqrt : 1 ≤ Real.sqrt (2 + ((m - n : ℕ) : ℝ)) :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) (m - n)])
  refine ⟨he.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)), ?_, ?_⟩
  · calc
      ‖u‖ ≤ ‖u - v‖ + ‖v‖ := norm_le_norm_sub_add _ _
      _ ≤ E₀ + A * Real.sqrt (2 + ((m - n : ℕ) : ℝ)) := add_le_add
        (he.trans (div_le_self hE₀.le hn')) (norm_planarIntervalLp_le D hp hC₁.le hband hnm)
      _ ≤ C * Real.sqrt (2 + ((m - n : ℕ) : ℝ)) := by
        rw [show C = E₀ + A + B by rfl, add_mul, add_mul]
        have hele : E₀ ≤ E₀ * Real.sqrt (2 + ((m - n : ℕ) : ℝ)) :=
          le_mul_of_one_le_right hE₀.le hsqrt
        exact (add_le_add hele le_rfl).trans
          (le_add_of_nonneg_right (mul_nonneg hB (Real.sqrt_nonneg _)))
  · intro i
    refine (norm_translate_planarAveragesLp_sub_le D _ a n m (by positivity)
      (fun j hj => hN₀ j (by have h := (Finset.mem_Ico.mp hj).1; omega))
      (fun j _ => hdyadic j) i).trans ?_
    exact mul_le_mul_of_nonneg_right (show B ≤ C by linarith) (dyadicRate_nonneg a n)

/-- The averaged core in a specified moment space, using the same
finite weights at all exponents. -/
def averagedPlanarIntervalLp (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a n m : ℕ) : Lp ℂ p (law D) :=
  ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
    weights ⌊averagingRadius a j⌋₊ z • translateLp D p z (planarDyadicObservableLp D j p)

theorem coeFn_averagedPlanarIntervalLp (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (a n m : ℕ) :
    (averagedPlanarIntervalLp D p a n m : Ω → ℂ) =ᵐ[law D]
      (∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
        weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z
          (planarDyadicObservable D j) : phaseH D) := by
  let X (j : ℕ) (z : Lattice) := weights ⌊averagingRadius a j⌋₊ z •
    translateLp D p z (planarDyadicObservableLp D j p)
  let Y (j : ℕ) (z : Lattice) := weights ⌊averagingRadius a j⌋₊ z •
    translateLp D 2 z (planarDyadicObservable D j)
  have h (j : ℕ) (z : Lattice) : (X j z : Ω → ℂ) =ᵐ[law D] (Y j z : Ω → ℂ) := by
    filter_upwards [Lp.coeFn_smul (weights ⌊averagingRadius a j⌋₊ z)
      (translateLp D p z (planarDyadicObservableLp D j p)),
      Lp.coeFn_smul (weights ⌊averagingRadius a j⌋₊ z)
        (translateLp D 2 z (planarDyadicObservable D j)),
      coeFn_translate_planarDyadicObservableLp D j p z] with ω hx hy hxy
    change X j z ω = _
      at hx
    change Y j z ω = _
      at hy
    rw [hx, hy, Pi.smul_apply, Pi.smul_apply, hxy]
  let B (j : ℕ) := covarianceBox ⌊averagingRadius a j⌋₊
  have hb (j : ℕ) : ((∑ z ∈ B j, X j z) : Lp ℂ p (law D)) =ᵐ[law D]
      ((∑ z ∈ B j, Y j z) : phaseH D) := by
    filter_upwards [Lp.coeFn_finsetSum (B j) (X j), Lp.coeFn_finsetSum (B j) (Y j),
      ae_all_iff.mpr (h j)] with ω hx hy hxy
    rw [hx, hy, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun z _ => hxy z
  filter_upwards [Lp.coeFn_finsetSum (Finset.Ico n m) (fun j => ∑ z ∈ B j, X j z),
    Lp.coeFn_finsetSum (Finset.Ico n m) (fun j => ∑ z ∈ B j, Y j z), ae_all_iff.mpr hb]
    with ω hx hy hxy
  change (∑ j ∈ Finset.Ico n m, ∑ z ∈ B j, X j z) ω =
    (∑ j ∈ Finset.Ico n m, ∑ z ∈ B j, Y j z) ω
  rw [hx, hy, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hxy j

/-- With the explicit symmetric weights, the core radius in the long
comparison gives the same logarithmic coefficient in both pure directions.
The quantitative mass bound holds at that same radius. -/
theorem exists_long_planar_projectedVariance
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : TorusLimit.O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (P : OppositeCircuitBound D)
    (ht : MeasurePreserving transposeEnvironment D.π D.π)
    (a : ℕ) (ha : 1 ≤ a) (hpower : 8 ≤ (a : ℝ) * S.beta)
    (x b : ℕ) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ c C s₀ M₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ s₀ ∧ 0 < M₀ ∧
      ∀ (k k' n n' : ℕ) (s : ℝ), k ≤ k' → s₀ ≤ s →
        let r : ℝ := 3 ^ k
        let L : ℝ := 3 ^ k'
        let R : ℝ := 2 ^ n
        let R' : ℝ := 2 ^ n'
        let h := Real.log (R' / R)
        c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log R →
        R / r ≤ 10 * s ^ x → s ^ x ≤ R' / L → R' / L < 2 * s ^ x →
        M₀ * Real.log s ≤ h →
        ∃ m : ℕ, n ≤ m ∧ m ≤ n' ∧
          L / s ^ b / 2 ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ L / s ^ b ∧
          0 ≤ Real.log (R' / (2 : ℝ) ^ m) ∧
          Real.log (R' / (2 : ℝ) ^ m) ≤ ((x : ℝ) + b + 2) * Real.log s ∧
          let u := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
            weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
          let V := transverseEnergy D u / 2
          let projection := (forwardGradient D).range.topologicalClosure.starProjection
          c * h ≤ V ∧ V ≤ C * h ∧
            ‖projection (streamCurrentOne D u)‖ ^ 2 = V ∧ ‖projection (streamCurrentTwo D u)‖ ^ 2 = V ∧
            ∀ {μ : ℝ}, 0 < μ → ∀ p q : ℂ,
              let Y := streamCurrent D u p q
              ‖projection Y - forwardGradient D (walkResolvent D 2 μ ((forwardGradient D).adjoint Y))‖ ^ 2 +
                ‖Y - projection Y - curlGradient D (walkResolvent D 2 μ ((curlGradient D).adjoint Y))‖ ^ 2 ≤
                2592 * μ * ((2 : ℝ) ^ m) ^ 2 * ‖u‖ ^ 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
  let R (j : ℕ) := ⌊averagingRadius a j⌋₊
  let K (j : ℕ) := covarianceBox (R j)
  let η (j : ℕ) := weights (R j)
  obtain ⟨N, hN⟩ := eventually_averagingRadius_ge_one a
  have hr (j : ℕ) (hj : N ≤ j) : 1 ≤ R j :=
    (floor_radius_bounds (hN j hj)).1
  have hw (j : ℕ) (hj : N ≤ j) (z : Lattice) (_ : z ∈ K j) : 0 ≤ η j z :=
    weights_nonneg _ (hr j hj) z
  have hsum (j : ℕ) (hj : N ≤ j) : ∑ z ∈ K j, η j z = 1 := sum_weights _ (hr j hj)
  have hsupport (j : ℕ) (_ : N ≤ j) (z : Lattice) (hz : z ∈ K j) :
      z ∈ centeredFaceBox 0 ⌊(2 : ℝ) ^ j / ((j : ℝ) + 1) ^ a⌋₊ := by
    simpa only [K, R, covarianceBox_eq_centeredFaceBox, averagingRadius_eq] using hz
  obtain ⟨c, C, s₀, M₀, hc, hC, hs₀, hM₀, h⟩ := exists_long_planar_transverseEnergy
    S E hcross hS P a ha hpower K η N hw hsum hsupport x b hc₁
  refine ⟨c, C, s₀, M₀, hc, hC, hs₀, hM₀, ?_⟩
  intro k k' n n' s hk hs r L R' R'' hwidth hscale hrR hR'L hL' hh
  obtain ⟨m, hnm, hmn', hm₀, hm₁, ht₀, ht₁, hV₀, hV₁⟩ :=
    h k k' n n' s hk hs hscale hrR hR'L hL' hh
  refine ⟨m, hnm, hmn', hm₀, hm₁, ht₀, ht₁, hV₀, hV₁, ?_⟩
  have he := projection_planarAverages_sq_eq_half_transverseEnergy ht n m K η
    (fun j _ => covarianceBox_image_swapPoint (R j))
    (fun j _ z _ => (weights_symmetries (R j) z.1 z.2).2.2)
  refine ⟨he.1, he.2, ?_⟩
  intro μ hμ p q
  have hu : ∀ j ∈ Finset.Ico n m, ∀ z ∈ K j, lInfinityDist z 0 ≤ (2 : ℝ) ^ m := by
    intro j hj z hz
    have hρ : (R j : ℝ) ≤ (2 : ℝ) ^ j := by
      change (⌊averagingRadius a j⌋₊ : ℝ) ≤ _
      rw [averagingRadius_eq]
      refine (Nat.floor_le (by positivity)).trans (div_le_self (by positivity) ?_)
      exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
    exact (lInfinityDist_le_of_mem_covarianceBox hz).trans
      (hρ.trans (pow_le_pow_right₀ (by norm_num) (Finset.mem_Ico.mp hj).2.le))
  exact planarAverages_projection_errors_sq_le hS (ae_finiteComponentAt_of_source S)
    n m K η hu hμ p q

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
