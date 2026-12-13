import SquareIce.Analysis.Comparison.LongRegularization
import SquareIce.Analysis.Comparison.LongScalarEnergy
import SquareIce.Analysis.Comparison.LongTrialMoments

/-! # Scalar trial bounds for the actual planar radius intervals -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Set InnerProductSpace
open scoped BigOperators ENNReal NNReal InnerProduct

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Perturbation
open SquareIce.Components SquareIce.TorusLimit CelisoTranspose
open SquareIce.InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent
open PhaseAugmented.FinitePVector
open PhaseAugmented.StreamResolvent.O2ForwardProjection
open PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open PhaseAugmented.StreamResolvent.O2HodgeProjection
open PhaseAugmented.StreamResolvent.O2StationaryComparison
open ComponentBandBridge ComponentBandBridge.RealRadiusCutoff ComponentBandBridge.RealPlanarRadiusCutoff
open ComponentBandBridge.CompatibleO1.CoherentConsumer
open NonperiodicWalkEnergy O2AveragingWeights O2ActualBandLowFrequency RealRadiusCutoffSpectral
open SquareIce.Analysis.O3CelwideScalarTrial O3CelwideScalarRealInput

noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The interval with dyadic endpoints in the stationary Hilbert space. -/
def dyadicInterval (D : StationaryModel) (n m : ℕ) : phaseH D :=
  planarObservable D (Ioc ((2 : ℝ) ^ n) (2 ^ m)) ⌈(2 : ℝ) ^ m⌉₊
    (by rw [preimage_add_two_Ioc]
        exact fun _ h => (mem_Ioc.mp h).2.trans (by linarith [Nat.le_ceil ((2 : ℝ) ^ m)]))

/-- Partitioning the interval at a dyadic radius partitions the stream. -/
theorem dyadicInterval_add (D : StationaryModel) {n m l : ℕ} (hnm : n ≤ m) (hml : m ≤ l) :
    dyadicInterval D n m + dyadicInterval D m l = dyadicInterval D n l := by
  have he (j k : ℕ) (h : j ≤ k) :
      (∑ i ∈ Finset.Ico j k, planarDyadicObservable D i) = dyadicInterval D j k :=
    sum_planarDyadicObservable_eq_Ioc D h
      (show (2 : ℝ) ^ k - 2 ≤ (⌈(2 : ℝ) ^ k⌉₊ : ℝ) + 1 by linarith [Nat.le_ceil ((2 : ℝ) ^ k)])
  rw [← he n m hnm, ← he m l hml, ← he n l (hnm.trans hml)]
  exact Finset.sum_Ico_consecutive _ hnm hml

/-- The full-lattice interval observable on the finite faces is the
literal planar cutoff increment in the augmented environment. -/
theorem ae_stationaryFaceRestriction_dyadicInterval
    (D : StationaryModel) (U : Rect) (n m : ℕ) :
    let I := Ioc ((2 : ℝ) ^ n) (2 ^ m)
    let M := ⌈(2 : ℝ) ^ m⌉₊
    let G := ComponentBandBridge.RealPlanarRadiusCutoff.phaseField I M
      (by rw [show I = Ioc ((2 : ℝ) ^ n) (2 ^ m) from rfl, preimage_add_two_Ioc]
          exact fun _ h => (mem_Ioc.mp h).2.trans (by dsimp [M]; linarith [Nat.le_ceil ((2 : ℝ) ^ m)]))
    stationaryFaceRestriction D U (dyadicInterval D n m) =ᵐ[law D]
      fun ω z => G.toFun ω.2 ω.1 (z.1.val, z.2.val) := by
  intro I M G
  have h (z : Face U) : ∀ᵐ ω ∂law D,
      stationaryFaceRestriction D U (dyadicInterval D n m) ω z =
        G.toFun ω.2 ω.1 (z.1.val, z.2.val) := by
    let x : Lattice := (z.1.val, z.2.val)
    filter_upwards [coeFn_translateLp D 2 x (dyadicInterval D n m),
      AugmentedCutoffSpectral.translateLp_fieldObservable D G x] with ω ht hg
    change (translateLp D 2 x (dyadicInterval D n m)) ω =
      dyadicInterval D n m (augTranslate x ω) at ht
    change (translateLp D 2 x (dyadicInterval D n m)) ω = _ at hg
    exact congrArg Complex.re (ht.symm.trans hg)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact funext hω

/-- The two scalar trials of Proposition 6.2 on the full planar interval.
The error terms display the contribution of the cutoff width, the mass, and
the upper radius interval before substituting the long-comparison scales. -/
theorem exists_integral_planar_cutoffTrial_pureEnergies_le
    {D : StationaryModel} (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (ht : MeasurePreserving transposeEnvironment D.π D.π) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a n m l : ℕ), n ≤ m → m ≤ l →
      ∀ (U : Rect) (b : ℕ), 0 < b → ∀ {μ s : ℝ}, 0 < μ → 0 < s →
        let K (j : ℕ) := covarianceBox ⌊averagingRadius a j⌋₊
        let η (j : ℕ) := weights ⌊averagingRadius a j⌋₊
        let ψ := ∑ j ∈ Finset.Ico n m, ∑ z ∈ K j, η j z • translateLp D 2 z (planarDyadicObservable D j)
        let ψ₄ := averagedPlanarIntervalLp D 4 a n m
        let ψfull := dyadicInterval D n l
        let ψtail := dyadicInterval D m l
        let ψfull₄ := planarObservableLp D (Ioc ((2 : ℝ) ^ n) (2 ^ l)) ⌈(2 : ℝ) ^ l⌉₊
          (by rw [preimage_add_two_Ioc]
              exact fun _ h => (mem_Ioc.mp h).2.trans (by linarith [Nat.le_ceil ((2 : ℝ) ^ l)])) 4
        let V := transverseEnergy D ψ / 2
        let H := 4 * ‖ψtail‖ ^ 2
        let E := Real.sqrt (4 * ‖ψfull‖ ^ 2 / (U.m : ℝ)) + 2 * ‖dyadicInterval D n m - ψ‖
        let ε := Real.sqrt (C * ((3 * b + 3 : ℕ) : ℝ) * ((U.m : ℝ) + U.n + 1) / area U *
          (1 + ((b : ℝ)⁻¹) ^ 2 * μ⁻¹) * ‖ψ‖ ^ 2 + 5184 * μ * ((2 : ℝ) ^ m) ^ 2 * ‖ψ‖ ^ 2)
        let A := ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant (4 : ℝ≥0) +
          (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ / b
        let Q := 8 * ‖ψfull₄‖ ^ 2 * (A * ‖ψ₄‖) ^ 2
        let v := comparisonV D 2 μ ψ 1 0
        let w := comparisonW D 2 μ ψ 1 0
        let f (ω : Ω) := smoothCutoffGradient U b (fun z => spatialReal D v z ω)
        let j (ω : Ω) := smoothCutoffCurl U b (fun z => spatialReal D w z ω)
        let e := constantField U ![1, 0]
        let g := stationaryFaceRestriction D U ψfull
        (∫ ω, streamEnergy s (streamOperator U (g ω)) ((Real.sqrt s)⁻¹ • e)
          ((Real.sqrt s)⁻¹ • j ω) ∂law D) ≤
            1 + V / s ^ 2 + (H + 2 * (E + ε) * Real.sqrt (V + H) + (E + ε) ^ 2) / s ^ 2 ∧
        (∫ ω, streamEnergy s (streamOperator U (g ω)) ((Real.sqrt s)⁻¹ • (s⁻¹ • f ω))
          (Real.sqrt s • e) ∂law D) ≤
            (1 + V / s ^ 2)⁻¹ +
              ((E + ε) ^ 2 + 2 * (E + ε) *
                (E + 2 * ‖ψ‖ + 2 * ‖ψtail‖ + Real.sqrt V)) / s ^ 2 + Q / s ^ 4 := by
  obtain ⟨C, hC, hcut⟩ := exists_integral_cutoffComparison_errors_le
  refine ⟨C, hC, ?_⟩
  intro a n m l hnm hml U b hb μ s hμ hs K η ψ ψ₄ ψfull ψtail ψfull₄ V H E ε A Q v w f j e g
  let Y := streamCurrentOne D ψ
  let P := (forwardGradient D).range.topologicalClosure.starProjection Y
  let T := streamCurrentOne D ψtail
  have hψ : AeReal D ψ := by
    dsimp only [ψ]
    apply aeReal_sum
    intro j _
    apply aeReal_sum
    intro z _
    have hr : AeReal D (planarDyadicObservable D j) := aeReal_planarObservable D _ _ _
    filter_upwards [Lp.coeFn_smul (η j z) (translateLp D 2 z (planarDyadicObservable D j)),
      hr.translate z] with ω hω h₂
    rw [hω, Pi.smul_apply, Complex.smul_im, h₂, smul_zero]
  have hfull : AeReal D ψfull := aeReal_planarObservable D _ _ _
  have htail : AeReal D ψtail := aeReal_planarObservable D _ _ _
  have hV : ‖P‖ ^ 2 = V :=
    (projection_planarAverages_sq_eq_half_transverseEnergy ht n m K η
      (fun j _ => covarianceBox_image_swapPoint ⌊averagingRadius a j⌋₊)
      (fun j _ z _ => (weights_symmetries ⌊averagingRadius a j⌋₊ z.1 z.2).2.2)).1
  have hd : Disjoint (Ioc ((2 : ℝ) ^ m) (2 ^ l)) (Ioc ((2 : ℝ) ^ n) (2 ^ m)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge (mem_Ioc.mp hy).2) (mem_Ioc.mp hx).1
  have hTP : ⟪T, P⟫_ℂ = 0 :=
    (inner_firstCurrent_planarAverages_projection_eq_zero_of_disjoint S hf n m K η _ hd).2
  have hsupport (j : ℕ) (hj : j ∈ Finset.Ico n m) (z : Lattice) (hz : z ∈ K j) :
      lInfinityDist z 0 ≤ (2 : ℝ) ^ m := by
    have hr : (⌊averagingRadius a j⌋₊ : ℝ) ≤ (2 : ℝ) ^ j := by
      rw [averagingRadius_eq]
      exact (Nat.floor_le (by positivity)).trans (div_le_self (by positivity)
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])))
    exact (lInfinityDist_le_of_mem_covarianceBox hz).trans
      (hr.trans (pow_le_pow_right₀ (by norm_num) (Finset.mem_Ico.mp hj).2.le))
  have hY : streamCurrent D ψ 1 0 = Y := by simp only [streamCurrent, one_smul, zero_smul, add_zero, Y]
  have hw : w = walkResolvent D 2 μ ((curlGradient D).adjoint Y) := by
    rw [show w = comparisonW D 2 μ ψ 1 0 from rfl, comparisonW_eq_resolvent_adjoint, hY]
  have hmass := planarAverages_projection_errors_sq_le S hf n m K η hsupport hμ 1 0
  dsimp only at hmass
  change ‖_‖ ^ 2 + ‖_‖ ^ 2 ≤ 2592 * μ * ((2 : ℝ) ^ m) ^ 2 * ‖ψ‖ ^ 2 *
    (‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2) at hmass
  rw [hY] at hmass
  simp only [norm_one, one_pow, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_one] at hmass
  have hefj := hcut D U b hb hμ ψ hψ
  have hmass' : ‖P - forwardGradient D (walkResolvent D 2 μ ((forwardGradient D).adjoint Y))‖ ^ 2 +
      ‖Y - P - curlGradient D w‖ ^ 2 ≤ 2592 * μ * ((2 : ℝ) ^ m) ^ 2 * ‖ψ‖ ^ 2 := by
    rw [hw]
    exact hmass
  change (∫ ω, ‖f ω - stationaryRestriction D U (-P) ω‖ ^ 2 ∂law D) +
      (∫ ω, ‖j ω - stationaryRestriction D U (Y - P) ω‖ ^ 2 ∂law D) ≤
    C * ((3 * b + 3 : ℕ) : ℝ) * ((U.m : ℝ) + U.n + 1) / area U *
      (1 + ((b : ℝ)⁻¹) ^ 2 * μ⁻¹) * ‖ψ‖ ^ 2 + 2 *
      (‖P - forwardGradient D (walkResolvent D 2 μ ((forwardGradient D).adjoint Y))‖ ^ 2 +
        ‖Y - P - curlGradient D w‖ ^ 2) at hefj
  have he₀ :
      0 ≤ C * ((3 * b + 3 : ℕ) : ℝ) * ((U.m : ℝ) + U.n + 1) / area U *
          (1 + ((b : ℝ)⁻¹) ^ 2 * μ⁻¹) * ‖ψ‖ ^ 2 + 5184 * μ * ((2 : ℝ) ^ m) ^ 2 * ‖ψ‖ ^ 2 := by
    have := area_pos U
    positivity
  have he₂ : ε ^ 2 = _ := Real.sq_sqrt he₀
  have hefj' :
      (∫ ω, ‖f ω - stationaryRestriction D U (-P) ω‖ ^ 2 ∂law D) +
        (∫ ω, ‖j ω - stationaryRestriction D U (Y - P) ω‖ ^ 2 ∂law D) ≤ ε ^ 2 := by
    rw [he₂]
    linarith only [hefj, hmass']
  have hp₄ : (ψ : Ω → ℂ) =ᵐ[law D] (ψ₄ : Ω → ℂ) :=
    (coeFn_averagedPlanarIntervalLp D 4 a n m).symm
  have hfull₄ : (ψfull : Ω → ℂ) =ᵐ[law D] (ψfull₄ : Ω → ℂ) :=
    (coeFn_planarObservableLp D _ _ _ 4).symm
  obtain ⟨hK, hQ⟩ := memLp_integral_streamOperator_cutoffGradient_le D U hb hμ
    ψ ψfull ψ₄ ψfull₄ hp₄ hfull₄
  have hf₀ : 0 ≤ (∫ ω, ‖f ω - stationaryRestriction D U (-P) ω‖ ^ 2 ∂law D) :=
    integral_nonneg fun _ => sq_nonneg _
  have hj₀ : 0 ≤ (∫ ω, ‖j ω - stationaryRestriction D U (Y - P) ω‖ ^ 2 ∂law D) :=
    integral_nonneg fun _ => sq_nonneg _
  have hfε : (∫ ω, ‖f ω - stationaryRestriction D U (-P) ω‖ ^ 2 ∂law D) ≤ ε ^ 2 := by
    linarith only [hefj', hj₀]
  have hjε : (∫ ω, ‖j ω - stationaryRestriction D U (Y - P) ω‖ ^ 2 ∂law D) ≤ ε ^ 2 := by
    linarith only [hefj', hf₀]
  have h := integral_cutoffTrial_pureEnergies_le D U b (μ := μ) hs ψ ψfull ψtail
    hψ hfull htail (εf := ε) (εj := ε) (Q := Q) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hTP hfε hjε hK hQ
  have hdiff : ψfull - ψ - ψtail = dyadicInterval D n m - ψ := by
    rw [show ψfull = dyadicInterval D n m + ψtail from (dyadicInterval_add D hnm hml).symm]
    abel
  have hP : ‖Y - P‖ ≤ 2 * ‖ψ‖ := by
    let U₀ := (forwardGradient D).range.topologicalClosure
    have hdecomp : U₀ᗮ.starProjection Y = Y - P := by
      apply eq_sub_iff_add_eq.mpr
      exact (add_comm _ _).trans (U₀.starProjection_add_starProjection_orthogonal Y)
    rw [← hdecomp]
    exact (U₀ᗮ.norm_starProjection_apply_le Y).trans (norm_streamCurrentOne_le D ψ)
  dsimp only at h
  rw [show ‖(forwardGradient D).range.topologicalClosure.starProjection
    (streamCurrentOne D ψ)‖ ^ 2 = V from hV, hdiff] at h
  refine ⟨h.1, h.2.trans ?_⟩
  gcongr

/-- The moments entering the scalar comparison refer to the same averaged
core and to the unaveraged intervals with the stated dyadic endpoints. -/
theorem exists_planar_cutoffTrial_norm_bounds
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : TorusLimit.O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (a : ℕ) (ha : 1 ≤ a) (hap : 16 ≤ (a : ℝ) * S.beta) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧
      ∀ {n m l : ℕ}, N ≤ n → n ≤ m → m ≤ l →
        let u := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
          weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
        let g₄ := planarObservableLp D (Ioc ((2 : ℝ) ^ n) (2 ^ l)) ⌈(2 : ℝ) ^ l⌉₊
          (by rw [preimage_add_two_Ioc]
              exact fun _ h => (mem_Ioc.mp h).2.trans (by linarith [Nat.le_ceil ((2 : ℝ) ^ l)])) 4
        ‖u‖ ≤ C * Real.sqrt (2 + ((m - n : ℕ) : ℝ)) ∧
        ‖averagedPlanarIntervalLp D 4 a n m‖ ≤ C * Real.sqrt (2 + ((m - n : ℕ) : ℝ)) ∧
        ‖dyadicInterval D n l‖ ≤ C * Real.sqrt (2 + ((l - n : ℕ) : ℝ)) ∧
        ‖g₄‖ ≤ C * Real.sqrt (2 + ((l - n : ℕ) : ℝ)) ∧
        ‖dyadicInterval D m l‖ ≤ C * Real.sqrt (2 + ((l - m : ℕ) : ℝ)) ∧
        ‖dyadicInterval D n m - u‖ ≤ C / (n : ℝ) := by
  let _ : Fact (1 ≤ ((2 * 1 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ ((2 * 2 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hpow₁ : 8 * ((1 : ℕ) : ℝ) ≤ (a : ℝ) * S.beta := by norm_num; linarith only [hap]
  have hpow₂ : 8 * ((2 : ℕ) : ℝ) ≤ (a : ℝ) * S.beta := by norm_num; exact hap
  obtain ⟨C₁, hC₁, N₁, hN₁, h₁⟩ :=
    exists_planarAveragesLp_norm_and_difference_bounds S E hcross hS 1 a (by decide) ha hpow₁
  obtain ⟨C₂, hC₂, N₂, hN₂, h₂⟩ :=
    exists_planarAveragesLp_norm_and_difference_bounds S E hcross hS 2 a (by decide) ha hpow₂
  have hf := ae_finiteComponentAt_of_source S
  obtain ⟨B₁, hB₁, hband₁, _⟩ := exists_planarBand_and_cutoff_moment_bounds D E hcross hS hf 1 (by decide)
  obtain ⟨B₂, hB₂, hband₂, _⟩ := exists_planarBand_and_cutoff_moment_bounds D E hcross hS hf 2 (by decide)
  let A₁ := B₁ ^ (((2 * 1 : ℕ) : ℝ)⁻¹)
  let A₂ := B₂ ^ (((2 * 2 : ℕ) : ℝ)⁻¹)
  let C := C₁ + C₂ + A₁ + A₂
  have hA₁ : 0 ≤ A₁ := Real.rpow_nonneg hB₁.le _
  have hA₂ : 0 ≤ A₂ := Real.rpow_nonneg hB₂.le _
  refine ⟨C, by dsimp [C]; linarith only [hC₁, hC₂, hA₁, hA₂], max N₁ N₂, by omega, ?_⟩
  intro n m l hn hnm hml u g₄
  let w := averagedPlanarIntervalLp D 2 a n m
  have he : w = u := Lp.ext (coeFn_averagedPlanarIntervalLp D 2 a n m)
  have hw (i j : ℕ) (hij : i ≤ j) : ‖dyadicInterval D i j‖ ≤ A₁ * Real.sqrt (2 + ((j - i : ℕ) : ℝ)) := by
    have hnorm := norm_planarIntervalLp_le D (p := 1) (by decide) hB₁.le hband₁ hij
    let W := planarObservableLp D (Ioc ((2 : ℝ) ^ i) (2 ^ j)) ⌈(2 : ℝ) ^ j⌉₊
      (by rw [preimage_add_two_Ioc]
          exact fun _ h => (mem_Ioc.mp h).2.trans (by linarith [Nat.le_ceil ((2 : ℝ) ^ j)])) 2
    have hW : W = dyadicInterval D i j := Lp.ext (coeFn_planarObservableLp D _ _ _ 2)
    have hnorm' : ‖W‖ ≤ A₁ * Real.sqrt (2 + ((j - i : ℕ) : ℝ)) := by
      convert hnorm using 1
      all_goals rfl
    rwa [← hW]
  have hw₁ := h₁ n (by omega) m hnm
  have hw₂ := h₂ n (by omega) m hnm
  have hcore₂ : ‖w‖ ≤ C₁ * Real.sqrt (2 + ((m - n : ℕ) : ℝ)) := by
    convert hw₁.2.1 using 1
    all_goals rfl
  have hcore₄ : ‖averagedPlanarIntervalLp D 4 a n m‖ ≤ C₂ * Real.sqrt (2 + ((m - n : ℕ) : ℝ)) := by
    convert hw₂.2.1 using 1
    all_goals rfl
  have hfull₄ : ‖g₄‖ ≤ A₂ * Real.sqrt (2 + ((l - n : ℕ) : ℝ)) := by
    have hn₄ := norm_planarIntervalLp_le D (p := 2) (by decide) hB₂.le hband₂ (hnm.trans hml)
    convert hn₄ using 1
    all_goals rfl
  have hdiff :
      ‖w - planarObservableLp D (Ioc ((2 : ℝ) ^ n) (2 ^ m)) ⌈(2 : ℝ) ^ m⌉₊
        (by rw [preimage_add_two_Ioc]
            exact fun _ h => (mem_Ioc.mp h).2.trans (by linarith [Nat.le_ceil ((2 : ℝ) ^ m)])) 2‖ ≤
        C₁ / (n : ℝ) := by
    convert hw₁.1 using 1
    all_goals rfl
  have hW : (planarObservableLp D (Ioc ((2 : ℝ) ^ n) (2 ^ m)) ⌈(2 : ℝ) ^ m⌉₊
      (by rw [preimage_add_two_Ioc]
          exact fun _ h => (mem_Ioc.mp h).2.trans (by linarith [Nat.le_ceil ((2 : ℝ) ^ m)])) 2) =
        dyadicInterval D n m := Lp.ext (coeFn_planarObservableLp D _ _ _ 2)
  rw [he] at hcore₂ hdiff
  rw [hW, norm_sub_rev] at hdiff
  have hC₁' : C₁ ≤ C := by dsimp [C]; linarith only [hC₂, hA₁, hA₂]
  have hC₂' : C₂ ≤ C := by dsimp [C]; linarith only [hC₁, hA₁, hA₂]
  have hA₁' : A₁ ≤ C := by dsimp [C]; linarith only [hC₁, hC₂, hA₂]
  have hA₂' : A₂ ≤ C := by dsimp [C]; linarith only [hC₁, hC₂, hA₁]
  exact ⟨hcore₂.trans (mul_le_mul_of_nonneg_right hC₁' (Real.sqrt_nonneg _)),
    hcore₄.trans (mul_le_mul_of_nonneg_right hC₂' (Real.sqrt_nonneg _)),
    (hw n l (hnm.trans hml)).trans (mul_le_mul_of_nonneg_right hA₁' (Real.sqrt_nonneg _)),
    hfull₄.trans (mul_le_mul_of_nonneg_right hA₂' (Real.sqrt_nonneg _)),
    (hw m l hml).trans (mul_le_mul_of_nonneg_right hA₁' (Real.sqrt_nonneg _)),
    hdiff.trans (div_le_div_of_nonneg_right hC₁' (Nat.cast_nonneg _))⟩

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
