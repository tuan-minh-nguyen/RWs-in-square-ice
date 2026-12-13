import SquareIce.Analysis.SpectralEstimates.ProjectionErrors
import SquareIce.Analysis.Comparison.LongTransverseEnergy
import SquareIce.Components.Radius.RealRadiusCutoffMean

/-! # Stationary projections for the averaged planar stream -/

set_option autoImplicit false

open scoped BigOperators ENNReal InnerProductSpace InnerProduct Topology
open MeasureTheory Filter Set InnerProductSpace

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open SquareIce.Components SquareIce.TorusLimit
open InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent
open PhaseAugmented.StreamResolvent.ResolventDefect
open ComponentBandBridge RealRadiusCutoffSpectral
open PhaseAugmented.StreamResolvent.O2ForwardProjection
open PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open PhaseAugmented.StreamResolvent.O2HodgeProjection
open PhaseAugmented.StreamResolvent.O2ProjectionErrors
open ComponentBandBridge.RealRadiusCutoff
open ComponentBandBridge.CompatibleO1.CoherentConsumer
open CelisoTranspose CelisoTranspose.BandResponse

noncomputable section

private def transposeAugmented (a : Ω) : Ω :=
  (transposeEnvironment a.1, a.2)

private theorem measurePreserving_transposeAugmented {D : StationaryModel}
    (ht : MeasurePreserving transposeEnvironment D.π D.π) :
    MeasurePreserving transposeAugmented (law D) (law D) :=
  ht.prod (MeasurePreserving.id phaseLaw)

private def transposeLp {D : StationaryModel}
    (ht : MeasurePreserving transposeEnvironment D.π D.π) :
    phaseH D →ₗᵢ[ℂ] phaseH D :=
  Lp.compMeasurePreservingₗᵢ ℂ transposeAugmented (measurePreserving_transposeAugmented ht)

private theorem coeFn_transposeLp {D : StationaryModel}
    (ht : MeasurePreserving transposeEnvironment D.π D.π) (u : phaseH D) :
    transposeLp ht u =ᵐ[law D] fun a => u (transposeAugmented a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_transposeAugmented ht)

private theorem swap_translate {D : StationaryModel}
    (ht : MeasurePreserving transposeEnvironment D.π D.π) (z : Lattice) (u : phaseH D) :
    transposeLp ht (translateLp D 2 z u) =
      translateLp D 2 (swapPoint z) (transposeLp ht u) := by
  have ht₁ := measurePreserving_transposeAugmented ht
  have ht₂ := measurePreserving_augTranslate D (swapPoint z)
  apply Lp.ext
  filter_upwards [coeFn_transposeLp ht (translateLp D 2 z u),
    ae_comp ht₁ (coeFn_translateLp D 2 z u),
    coeFn_translateLp D 2 (swapPoint z) (transposeLp ht u),
    ae_comp ht₂ (coeFn_transposeLp ht u)] with a h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  congr 1
  apply Prod.ext
  · change translate z (transposeEnvironment a.1) =
      transposeEnvironment (translate (swapPoint z) a.1)
    rw [transposeEnvironment_translate, swapPoint_involutive]
  · simp [transposeAugmented, augTranslate, phaseIncrement, swapPoint, add_comm]

private theorem swap_observable {D : StationaryModel}
    (ht : MeasurePreserving transposeEnvironment D.π D.π)
    {I : Set ℝ} {M : ℕ} (hI : I ⊆ Iic ((M : ℝ) + 1)) :
    transposeLp ht (observable D I M hI) = -observable D I M hI := by
  have h := translateLp_observable D hI 0
  rw [translateLp_zero] at h
  apply Lp.ext
  filter_upwards [coeFn_transposeLp ht (observable D I M hI), h,
    ae_comp (measurePreserving_transposeAugmented ht) h,
    Lp.coeFn_neg (observable D I M hI)] with a h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄]
  change (phaseValue I M a.2 0 (transposeEnvironment a.1) : ℂ) =
    -(observable D I M hI) a
  rw [h₂]
  rw [show phaseValue I M a.2 0 (transposeEnvironment a.1) =
    -phaseValue I M a.2 0 a.1 by
      simpa only [show swapPoint (0 : Lattice) = 0 by rfl] using
        phaseValue_transpose hI a.2 (0 : Lattice) a.1]
  exact Complex.ofReal_neg _

private theorem swap_dirichlet {D : StationaryModel}
    (ht : MeasurePreserving transposeEnvironment D.π D.π) (u : phaseH D) :
    transposeLp ht (phaseDirichlet D 2 u) = phaseDirichlet D 2 (transposeLp ht u) := by
  have h₀ : swapPoint (step 0) = step 1 := rfl
  have h₁ : swapPoint (step 1) = step 0 := rfl
  have h₀' : swapPoint (-step 0) = -step 1 := rfl
  have h₁' : swapPoint (-step 1) = -step 0 := rfl
  simp only [phaseDirichlet, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap,
    map_sub, map_smul, swap_translate ht, h₀, h₁, h₀', h₁']
  abel

private theorem swap_forcing {D : StationaryModel}
    (ht : MeasurePreserving transposeEnvironment D.π D.π)
    (u : phaseH D) (hu : transposeLp ht u = -u) :
    transposeLp ht (phaseForcingOne D 2 u) = phaseForcingTwo D 2 u := by
  have h₀ : swapPoint (-step 0) = -step 1 := rfl
  have h₁ : swapPoint (-step 1) = -step 0 := rfl
  have h₂ : swapPoint (-(step 0 + step 1)) = -(step 0 + step 1) := by decide
  simp only [phaseForcingOne, phaseForcingTwo, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap,
    map_sub, map_add, swap_translate ht, h₀, h₁, h₂, hu, map_neg]
  abel

private theorem swap_norm_forwardGradient {D : StationaryModel}
    (ht : MeasurePreserving transposeEnvironment D.π D.π) (u : phaseH D) :
    ‖forwardGradient D (transposeLp ht u)‖ = ‖forwardGradient D u‖ := by
  have h₀ : swapPoint (step 0) = step 1 := rfl
  have h₁ : swapPoint (step 1) = step 0 := rfl
  have h (z : Lattice) : transposeLp ht (phaseDifference D z u) =
      phaseDifference D (swapPoint z) (transposeLp ht u) := by
    change transposeLp ht (translateLp D 2 z u - u) =
      translateLp D 2 (swapPoint z) (transposeLp ht u) - transposeLp ht u
    rw [map_sub, swap_translate ht]
  have h₀' := h (step 0)
  have h₁' := h (step 1)
  rw [h₀] at h₀'
  rw [h₁] at h₁'
  simp only [PiLp.norm_eq_of_L2, Fin.sum_univ_two, forwardGradient_zero, forwardGradient_one,
    ← h₀', ← h₁', LinearIsometry.norm_map]
  rw [add_comm]

private theorem swap_streamCorrector {D : StationaryModel}
    (ht : MeasurePreserving transposeEnvironment D.π D.π)
    (u : phaseH D) (hu : transposeLp ht u = -u) {μ : ℝ} (hμ : 0 < μ) :
    transposeLp ht (streamCorrectorOne D 2 μ u) = streamCorrectorTwo D 2 μ u := by
  let v := streamCorrectorOne D 2 μ u
  have hmass : phaseMassiveOperator D 2 μ (transposeLp ht v) =
      transposeLp ht (phaseMassiveOperator D 2 μ v) := by
    simp only [phaseMassiveOperator, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul, swap_dirichlet ht]
  have he : phaseMassiveOperator D 2 μ (transposeLp ht v) =
      phaseMassiveOperator D 2 μ (streamCorrectorTwo D 2 μ u) := by
    rw [hmass, phaseMassiveOperator_streamCorrectorTwo D 2 hμ]
    change transposeLp ht (phaseMassiveOperator D 2 μ (streamCorrectorOne D 2 μ u)) = _
    rw [phaseMassiveOperator_streamCorrectorOne D 2 hμ, swap_forcing ht u hu]
  have hc := congrArg (walkResolvent D 2 μ) he
  simpa only [walkResolvent_phaseMassiveOperator_apply D 2 hμ, v] using hc

private theorem swap_planarAverages {D : StationaryModel}
    (ht : MeasurePreserving transposeEnvironment D.π D.π)
    (n m : ℕ) (K : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hK : ∀ j ∈ Finset.Ico n m, (K j).image swapPoint = K j)
    (hη : ∀ j ∈ Finset.Ico n m, ∀ a ∈ K j, η j (swapPoint a) = η j a) :
    let u := ∑ j ∈ Finset.Ico n m, ∑ a ∈ K j, η j a • translateLp D 2 a (planarDyadicObservable D j)
    transposeLp ht u = -u := by
  dsimp only
  classical
  rw [map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hu : transposeLp ht (planarDyadicObservable D j) = -planarDyadicObservable D j :=
    swap_observable ht (planarDyadicRadius_preimage_subset j)
  simp only [map_sum, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, swap_translate ht, hu,
    map_neg, smul_neg, Finset.sum_neg_distrib, neg_inj]
  have hm (a : Lattice) (ha : a ∈ K j) : swapPoint a ∈ K j :=
    hK j hj ▸ Finset.mem_image.mpr ⟨a, ha, rfl⟩
  refine Finset.sum_bij (fun a _ => swapPoint a) hm ?_ ?_ ?_
  · intro a _ b _ hab
    exact transposePointEquiv.injective hab
  · intro b hb
    exact ⟨swapPoint b, hm b hb, swapPoint_involutive b⟩
  · intro a ha
    rw [hη j hj a ha]

/-- The two forward projections of the averaged planar stream have the same
squared norm. Each squared norm is half the transverse energy. -/
theorem projection_planarAverages_sq_eq_half_transverseEnergy {D : StationaryModel}
    (ht : MeasurePreserving transposeEnvironment D.π D.π)
    (n m : ℕ) (K : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hK : ∀ j ∈ Finset.Ico n m, (K j).image swapPoint = K j)
    (hη : ∀ j ∈ Finset.Ico n m, ∀ a ∈ K j, η j (swapPoint a) = η j a) :
    let u := ∑ j ∈ Finset.Ico n m, ∑ a ∈ K j, η j a • translateLp D 2 a (planarDyadicObservable D j)
    let P := (forwardGradient D).range.topologicalClosure.starProjection
    ‖P (streamCurrentOne D u)‖ ^ 2 =
      RealRadiusCutoffSpectral.transverseEnergy D u / 2 ∧
    ‖P (streamCurrentTwo D u)‖ ^ 2 =
      RealRadiusCutoffSpectral.transverseEnergy D u / 2 := by
  intro u P
  have hu : transposeLp ht u = -u := swap_planarAverages ht n m K η hK hη
  let μ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hμ (k : ℕ) : 0 < μ k := by dsimp [μ]; positivity
  have hμ₀ : Tendsto μ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (k : ℕ) : ‖forwardGradient D (streamCorrectorOne D 2 (μ k) u)‖ =
      ‖forwardGradient D (streamCorrectorTwo D 2 (μ k) u)‖ := by
    rw [← swap_streamCorrector ht u hu (hμ k), swap_norm_forwardGradient]
  have h₁ := (tendsto_forwardGradient_streamCorrectorOne D μ hμ hμ₀ u).norm
  have h₂ := (tendsto_forwardGradient_streamCorrectorTwo D μ hμ hμ₀ u).norm
  have hn : ‖P (streamCurrentOne D u)‖ = ‖P (streamCurrentTwo D u)‖ :=
    tendsto_nhds_unique h₁ (by simpa only [← he] using h₂)
  unfold RealRadiusCutoffSpectral.transverseEnergy
  change ‖P (streamCurrentOne D u)‖ ^ 2 =
    (‖P (streamCurrentOne D u)‖ ^ 2 + ‖P (streamCurrentTwo D u)‖ ^ 2) / 2 ∧
    ‖P (streamCurrentTwo D u)‖ ^ 2 =
    (‖P (streamCurrentOne D u)‖ ^ 2 + ‖P (streamCurrentTwo D u)‖ ^ 2) / 2
  rw [hn]
  constructor <;> ring

/-- The squared massive projection errors for the averaged planar stream
are bounded by its second moment times the mass and the squared radius. -/
theorem planarAverages_projection_errors_sq_le {D : StationaryModel}
    (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (n m : ℕ) (K : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hK : ∀ j ∈ Finset.Ico n m, ∀ a ∈ K j, Components.lInfinityDist a 0 ≤ (2 : ℝ) ^ m)
    {μ : ℝ} (hμ : 0 < μ) (a b : ℂ) :
    let u := ∑ j ∈ Finset.Ico n m, ∑ z ∈ K j, η j z • translateLp D 2 z (planarDyadicObservable D j)
    let Y := streamCurrent D u a b
    let B := (forwardGradient D).range.topologicalClosure.starProjection Y
    ‖B - forwardGradient D (walkResolvent D 2 μ ((forwardGradient D).adjoint Y))‖ ^ 2 +
      ‖Y - B - curlGradient D (walkResolvent D 2 μ ((curlGradient D).adjoint Y))‖ ^ 2 ≤
      2592 * μ * ((2 : ℝ) ^ m) ^ 2 * ‖u‖ ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  intro u Y B
  let R := 3 * 2 ^ m + 1
  have hzero (z : Lattice) (hz : (R : ℝ) ≤ Components.lInfinityDist z 0) :
      RCLike.re ⟪u, translateLp D 2 z u⟫_ℂ = 0 := by
    have hc : ⌈(2 : ℝ) ^ m⌉₊ = 2 ^ m := by exact_mod_cast (Nat.ceil_natCast (2 ^ m))
    have hdist : Components.lInfinityDist z 0 = Components.lInfinityDist 0 z := by
      rw [Components.lInfinityDist_eq_dist, Components.lInfinityDist_eq_dist, dist_comm]
    rw [hdist] at hz
    have hz' : 3 * (⌈(2 : ℝ) ^ m⌉₊ : ℝ) < Components.lInfinityDist 0 z := by
      rw [hc]
      dsimp [R] at hz
      push_cast at hz ⊢
      linarith
    rw [planarAverages_covariance_eq_zero_of_far S hf n m K η hK z hz', map_zero]
  apply (projection_errors_sq_le_linear_mass D hμ u R hzero a b).trans
  have hR : ((2 * R + 1 : ℕ) : ℝ) ≤ 9 * (2 : ℝ) ^ m := by
    dsimp [R]
    push_cast
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
  push_cast at hR ⊢
  calc
    _ ≤ 32 * μ * (9 * (2 : ℝ) ^ m) ^ 2 * ‖u‖ ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      gcongr
    _ = _ := by ring

/-- The averaged planar stream has zero translation covariance with a
disjoint radius interval. -/
theorem inner_translate_planarAverages_eq_zero_of_disjoint
    {D : StationaryModel} (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (n m : ℕ) (K : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    {I : Set ℝ} {M : ℕ} (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1))
    (hd : Disjoint I (Ioc ((2 : ℝ) ^ n) (2 ^ m)))
    (x y : Lattice) :
    let u := ∑ j ∈ Finset.Ico n m, ∑ z ∈ K j, η j z • translateLp D 2 z (planarDyadicObservable D j)
    ⟪translateLp D 2 x (planarObservable D I M hI), translateLp D 2 y u⟫_ℂ = 0 := by
  intro u
  let v := translateLp D 2 x (planarObservable D I M hI)
  change ⟪v, translateLp D 2 y u⟫_ℂ = 0
  simp only [u, RCLike.real_smul_eq_coe_smul (K := ℂ), map_sum, map_smul,
    inner_sum, inner_smul_right, ← translateLp_add]
  apply Finset.sum_eq_zero
  intro j hj
  apply Finset.sum_eq_zero
  intro a ha
  have hj₁ := (Finset.mem_Ico.mp hj).1
  have hj₂ : j + 1 ≤ m := (Finset.mem_Ico.mp hj).2
  have hJ : Disjoint I (Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1))) :=
    hd.mono_right (Ioc_subset_Ioc
      (pow_le_pow_right₀ (by norm_num) hj₁) (pow_le_pow_right₀ (by norm_num) hj₂))
  let N := max M ⌈(2 : ℝ) ^ (j + 1)⌉₊
  have hIN : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((N : ℝ) + 1) :=
    hI.trans (Iic_subset_Iic.mpr (by exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1))
  have hJN : (fun r : ℝ => r + 2) ⁻¹' Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1)) ⊆
      Iic ((N : ℝ) + 1) :=
    (planarDyadicRadius_preimage_subset j).trans
      (Iic_subset_Iic.mpr
        (add_le_add (Nat.cast_le.mpr (le_max_right M ⌈(2 : ℝ) ^ (j + 1)⌉₊)) le_rfl))
  have he := inner_translate_eq_zero_of_disjoint S hf hIN hJN
    (hJ.preimage (fun r : ℝ => r + 2)) x (a + y)
  change (η j a : ℂ) *
    ⟪translateLp D 2 x (observable D _ M hI),
      translateLp D 2 (a + y) (observable D _ _ (planarDyadicRadius_preimage_subset j))⟫_ℂ = 0
  rw [observable_eq_of_bounds D hI hIN,
    observable_eq_of_bounds D (planarDyadicRadius_preimage_subset j) hJN, he, mul_zero]

/-- A summable convolution of the averaged stream has zero covariance with
a disjoint planar band, at every pair of translates. -/
theorem inner_translate_convolution_planarAverages_eq_zero_of_disjoint
    {D : StationaryModel} (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (n m : ℕ) (K : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    {I : Set ℝ} {M : ℕ} (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1))
    (hd : Disjoint I (Ioc ((2 : ℝ) ^ n) (2 ^ m)))
    {c : Lattice → ℂ} (hc : Summable c) (x y : Lattice) :
    let u := ∑ j ∈ Finset.Ico n m, ∑ z ∈ K j, η j z • translateLp D 2 z (planarDyadicObservable D j)
    ⟪translateLp D 2 x (planarObservable D I M hI),
      translateLp D 2 y (convolutionOperator D 2 c u)⟫_ℂ = 0 := by
  intro u
  let v := translateLp D 2 x (planarObservable D I M hI)
  change ⟪v, translateLp D 2 y (convolutionOperator D 2 c u)⟫_ℂ = 0
  have hcov (z : Lattice) : ⟪v, translateLp D 2 z u⟫_ℂ = 0 :=
    inner_translate_planarAverages_eq_zero_of_disjoint S hf n m K η hI hd x z
  rw [convolutionOperator_apply D 2 hc]
  have hs : Summable (fun z : Lattice => c z • translateLp D 2 z u) :=
    (hc.norm.mul_right ‖u‖).of_norm_bounded (fun z => by rw [norm_smul, norm_translateLp])
  let T := (innerSL ℂ v).comp (translateLp D 2 y).toContinuousLinearMap
  change T (∑' z : Lattice, c z • translateLp D 2 z u) = 0
  rw [T.map_tsum hs]
  simp only [T, map_smul, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    innerSL_apply_apply, ← translateLp_add, hcov, smul_zero, tsum_zero]

/-- The upper radius interval is orthogonal to both the core current and
its zero-mass gradient projection. -/
theorem inner_firstCurrent_planarAverages_projection_eq_zero_of_disjoint
    {D : StationaryModel} (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (n m : ℕ) (K : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    {I : Set ℝ} {M : ℕ} (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1))
    (hd : Disjoint I (Ioc ((2 : ℝ) ^ n) (2 ^ m)))
    :
    let u := ∑ j ∈ Finset.Ico n m, ∑ z ∈ K j, η j z • translateLp D 2 z (planarDyadicObservable D j)
    let Y := streamCurrentOne D u
    let T := streamCurrentOne D (planarObservable D I M hI)
    let P := (forwardGradient D).range.topologicalClosure.starProjection Y
    ⟪T, Y⟫_ℂ = 0 ∧ ⟪T, P⟫_ℂ = 0 := by
  intro u Y T P
  let t := planarObservable D I M hI
  have hu (x y : Lattice) : ⟪translateLp D 2 x t, translateLp D 2 y u⟫_ℂ = 0 :=
    inner_translate_planarAverages_eq_zero_of_disjoint S hf n m K η hI hd x y
  have hu₁ (y : Lattice) :
      ⟪t + translateLp D 2 (-step 0) t, translateLp D 2 y u⟫_ℂ = 0 := by
    simp only [inner_add_left, hu (-step 0) y, add_zero]
    simpa only [translateLp_zero] using hu 0 y
  have hcurrent : ⟪T, Y⟫_ℂ = 0 := by
    simp only [Y, T, PiLp.inner_apply, Fin.sum_univ_two, streamCurrentOne_zero,
      streamCurrentOne_one, inner_zero_left, zero_add, inner_add_right]
    change ⟪t + translateLp D 2 (-step 0) t, u⟫_ℂ +
      ⟪t + translateLp D 2 (-step 0) t, translateLp D 2 (-step 0) u⟫_ℂ = 0
    have h := hu₁ 0
    rw [translateLp_zero] at h
    rw [h, hu₁ (-step 0), add_zero]
  refine ⟨hcurrent, ?_⟩
  have hm (μ : ℝ) (hμ : 0 < μ) :
      ⟪T, forwardGradient D (streamCorrectorOne D 2 μ u)⟫_ℂ = 0 := by
    rw [streamCorrectorOne_eq_reflectA1_convolution D 2 hμ]
    have hK := summable_reflectA1 hμ
    let k := reflectCoefficient (MassiveHeat.smoothPeriodicKernel2Lattice (MassiveMultiplier.periodicA1OverDen μ))
    have orth (x y : Lattice) : ⟪translateLp D 2 x t,
        translateLp D 2 y (convolutionOperator D 2 k u)⟫_ℂ = 0 :=
      inner_translate_convolution_planarAverages_eq_zero_of_disjoint S hf n m K η hI hd hK x y
    let z := convolutionOperator D 2 k u
    simp only [T, PiLp.inner_apply, Fin.sum_univ_two, streamCurrentOne_zero, streamCurrentOne_one,
      inner_zero_left, zero_add, forwardGradient_one]
    change ⟪t + translateLp D 2 (-step 0) t, translateLp D 2 (step 1) z - z⟫_ℂ = 0
    have h₁ := orth 0 (step 1)
    have h₂ := orth 0 0
    have h₃ := orth (-step 0) 0
    simp only [translateLp_zero] at h₁ h₂ h₃
    simp only [inner_sub_right, inner_add_left, z, h₁, h₂, h₃, orth (-step 0) (step 1),
      add_zero, sub_zero]
  let μ (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hμ (n : ℕ) : 0 < μ n := by dsimp only [μ]; positivity
  have hlim := tendsto_forwardGradient_streamCorrectorOne D μ hμ
    tendsto_one_div_add_atTop_nhds_zero_nat u
  have hi : Tendsto (fun j => ⟪T, forwardGradient D (streamCorrectorOne D 2 (μ j) u)⟫_ℂ)
      atTop (𝓝 ⟪T, P⟫_ℂ) := tendsto_const_nhds.inner hlim
  apply tendsto_nhds_unique hi
  simp_rw [fun j => hm (μ j) (hμ j)]
  exact tendsto_const_nhds

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
