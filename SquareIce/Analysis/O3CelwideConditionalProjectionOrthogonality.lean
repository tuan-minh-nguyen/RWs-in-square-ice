import SquareIce.Analysis.O2CutoffProjectionErrors

/-!
# Conditional orthogonality after resolvent projection

Distinct regularized dyadic shells are orthogonal not only at the level of
their raw L² covariance, but also after applying the genuine massive walk
resolvent and the zero-mass gradient projection.  The only stochastic input
is the corrected coherent component-sign law already used by the band
covariance theorem.  No new independence or orthogonality hypothesis is
introduced.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory InnerProductSpace RCLike Filter
open Classical

namespace SquareIce.Analysis.O3CelwideConditionalProjectionOrthogonality

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2HodgeProjection
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.O2CoherentBandMoments
open SquareIce.Analysis.O2RegularizedCutoff

noncomputable section

/-- Joint translation covariance vanishes for two observables.  This is a
conclusion, not an assumption of conditional independence. -/
def CrossOrthogonal (D : StationaryModel) (u v : phaseH D) : Prop :=
  ∀ z w : Lattice, ⟪translateLp D 2 z u, translateLp D 2 w v⟫_ℂ = 0

/-- A summable convolution preserves a proved cross-orthogonality relation. -/
theorem inner_walkResolvent_eq_zero_of_cross (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) {u v : phaseH D}
    (hcross : CrossOrthogonal D u v) :
    ⟪u, walkResolvent D 2 μ v⟫_ℂ = 0 := by
  have hG := summable_complexWalkKernel hμ
  have hseries := summable_convolution_apply_terms D 2 hG v
  rw [walkResolvent, convolutionOperator_apply D 2 hG]
  change (innerSL ℂ u) (∑' z, complexWalkKernel μ z •
    PhaseAugmented.translateLp D 2 z v) = 0
  rw [(innerSL ℂ u).map_tsum hseries]
  have hterm (z : Lattice) : (innerSL ℂ u) (complexWalkKernel μ z •
      PhaseAugmented.translateLp D 2 z v) = 0 := by
    simp only [innerSL_apply_apply, inner_smul_right]
    have hz : ⟪u, PhaseAugmented.translateLp D 2 z v⟫_ℂ = 0 := by
      simpa only [PhaseAugmented.translateLp_zero] using hcross 0 z
    rw [hz, mul_zero]
  simp_rw [hterm]
  exact tsum_zero

/-- Disjoint regularized dyadic shells have zero joint translation covariance. -/
theorem crossOrthogonal_regularizedCutoff_of_disjoint
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I J : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hIJ : ∀ m ∈ I, ∀ n ∈ J, m ≠ n) :
    CrossOrthogonal D (regularizedCutoff D hfinite I s η)
      (regularizedCutoff D hfinite J s η) := by
  intro z w
  simp only [regularizedCutoff, map_sum, sum_inner, inner_sum]
  apply Finset.sum_eq_zero
  intro n hn
  apply Finset.sum_eq_zero
  intro m hm
  exact inner_translate_regularizedBand_eq_zero_of_ne S hfinite s η
    (hIJ m hm n hn) z w

/-- The genuine massive walk resolvent preserves shell orthogonality at every
pair of translated observables. -/
theorem inner_translate_regularizedCutoff_walkResolvent_translate_eq_zero_of_disjoint
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I J : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hIJ : ∀ m ∈ I, ∀ n ∈ J, m ≠ n)
    {μ : ℝ} (hμ : 0 < μ) (z w : Lattice) :
    ⟪translateLp D 2 z (regularizedCutoff D hfinite I s η),
      walkResolvent D 2 μ (translateLp D 2 w
        (regularizedCutoff D hfinite J s η))⟫_ℂ = 0 := by
  apply inner_walkResolvent_eq_zero_of_cross D hμ
  intro a b
  simp only [← PhaseAugmented.translateLp_add]
  exact crossOrthogonal_regularizedCutoff_of_disjoint S hfinite I J s η hIJ
    (z + a) (w + b)

/-- Translation commutes with the genuine massive walk resolvent. -/
theorem walkResolvent_translate (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ)
    (z : Lattice) (v : phaseH D) :
    walkResolvent D 2 μ (translateLp D 2 z v) =
      translateLp D 2 z (walkResolvent D 2 μ v) := by
  exact congrArg (fun L : phaseH D →L[ℂ] phaseH D => L v)
    (convolutionOperator_comp_translate_comm D 2 z (summable_complexWalkKernel hμ))

/-- The same statement with an untranslated left observable. -/
theorem inner_regularizedCutoff_walkResolvent_translate_eq_zero_of_disjoint
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I J : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hIJ : ∀ m ∈ I, ∀ n ∈ J, m ≠ n)
    {μ : ℝ} (hμ : 0 < μ) (w : Lattice) :
    ⟪regularizedCutoff D hfinite I s η,
      walkResolvent D 2 μ (translateLp D 2 w
        (regularizedCutoff D hfinite J s η))⟫_ℂ = 0 := by
  have h := inner_translate_regularizedCutoff_walkResolvent_translate_eq_zero_of_disjoint
    S hfinite I J s η hIJ hμ 0 w
  simpa only [PhaseAugmented.translateLp_zero] using h

/-- The first genuine massive scalar corrector preserves shell orthogonality. -/
theorem inner_regularizedCutoff_streamCorrectorOne_regularizedCutoff_eq_zero_of_disjoint
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I J : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hIJ : ∀ m ∈ I, ∀ n ∈ J, m ≠ n) {μ : ℝ} (hμ : 0 < μ) :
    ⟪regularizedCutoff D hfinite I s η,
      streamCorrectorOne D 2 μ (regularizedCutoff D hfinite J s η)⟫_ℂ = 0 := by
  simp only [streamCorrectorOne, ContinuousLinearMap.comp_apply, phaseForcingOne,
    map_sub, map_add, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap,
    inner_sub_right, inner_add_right]
  simp_rw [inner_regularizedCutoff_walkResolvent_translate_eq_zero_of_disjoint
    S hfinite I J s η hIJ hμ]
  have hid := inner_regularizedCutoff_walkResolvent_translate_eq_zero_of_disjoint
    S hfinite I J s η hIJ hμ (0 : Lattice)
  simp only [PhaseAugmented.translateLp_zero] at hid
  rw [hid]
  simp

/-- The second genuine massive scalar corrector preserves shell orthogonality. -/
theorem inner_regularizedCutoff_streamCorrectorTwo_regularizedCutoff_eq_zero_of_disjoint
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I J : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hIJ : ∀ m ∈ I, ∀ n ∈ J, m ≠ n) {μ : ℝ} (hμ : 0 < μ) :
    ⟪regularizedCutoff D hfinite I s η,
      streamCorrectorTwo D 2 μ (regularizedCutoff D hfinite J s η)⟫_ℂ = 0 := by
  simp only [streamCorrectorTwo, ContinuousLinearMap.comp_apply, phaseForcingTwo,
    map_sub, map_add, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap,
    inner_sub_right, inner_add_right]
  simp_rw [inner_regularizedCutoff_walkResolvent_translate_eq_zero_of_disjoint
    S hfinite I J s η hIJ hμ]
  have hid := inner_regularizedCutoff_walkResolvent_translate_eq_zero_of_disjoint
    S hfinite I J s η hIJ hμ (0 : Lattice)
  simp only [PhaseAugmented.translateLp_zero] at hid
  rw [hid]
  simp

/-- Zero-translation form of shell orthogonality through the resolvent. -/
theorem inner_regularizedCutoff_walkResolvent_regularizedCutoff_eq_zero_of_disjoint
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I J : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hIJ : ∀ m ∈ I, ∀ n ∈ J, m ≠ n) {μ : ℝ} (hμ : 0 < μ) :
    ⟪regularizedCutoff D hfinite I s η,
      walkResolvent D 2 μ (regularizedCutoff D hfinite J s η)⟫_ℂ = 0 := by
  have h := inner_translate_regularizedCutoff_walkResolvent_translate_eq_zero_of_disjoint
    S hfinite I J s η hIJ hμ 0 0
  simpa only [PhaseAugmented.translateLp_zero] using h

/-- Only the left observable is translated. -/
theorem inner_translate_regularizedCutoff_walkResolvent_regularizedCutoff_eq_zero_of_disjoint
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I J : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hIJ : ∀ m ∈ I, ∀ n ∈ J, m ≠ n) {μ : ℝ} (hμ : 0 < μ) (z : Lattice) :
    ⟪translateLp D 2 z (regularizedCutoff D hfinite I s η),
      walkResolvent D 2 μ (regularizedCutoff D hfinite J s η)⟫_ℂ = 0 := by
  have h := inner_translate_regularizedCutoff_walkResolvent_translate_eq_zero_of_disjoint
    S hfinite I J s η hIJ hμ z 0
  simpa only [PhaseAugmented.translateLp_zero] using h

/-- The first current and its massive forward-gradient correction are
orthogonal on disjoint shells. -/
theorem inner_streamCurrentOne_forwardGradient_walkResolvent_adjoint_streamCurrentOne_eq_zero_of_disjoint
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I J : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hIJ : ∀ m ∈ I, ∀ n ∈ J, m ≠ n) {μ : ℝ} (hμ : 0 < μ) :
    ⟪streamCurrentOne D (regularizedCutoff D hfinite I s η),
      forwardGradient D (walkResolvent D 2 μ ((forwardGradient D).adjoint
        (streamCurrentOne D (regularizedCutoff D hfinite J s η))))⟫_ℂ = 0 := by
  rw [adjoint_forwardGradient_streamCurrentOne]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, streamCurrentOne_zero,
    streamCurrentOne_one, forwardGradient_zero, forwardGradient_one,
    inner_zero_left, phaseDifference, sub_apply,
    ContinuousLinearMap.id_apply, inner_sub_right, phaseTranslate,
    LinearIsometry.coe_toContinuousLinearMap, map_sub, inner_add_left, phaseForcingOne]
  simp_rw [← walkResolvent_translate D hμ]
  simp only [map_sub, map_add, add_apply, sub_apply]
  simp_rw [inner_translate_regularizedCutoff_walkResolvent_translate_eq_zero_of_disjoint
    S hfinite I J s η hIJ hμ]
  simp_rw [inner_regularizedCutoff_walkResolvent_translate_eq_zero_of_disjoint
    S hfinite I J s η hIJ hμ]
  simp only [LinearIsometry.coe_toContinuousLinearMap]
  simp_rw [← PhaseAugmented.translateLp_add]
  simp only [inner_sub_right, inner_add_right]
  simp_rw [inner_regularizedCutoff_walkResolvent_translate_eq_zero_of_disjoint
    S hfinite I J s η hIJ hμ]
  simp_rw [inner_translate_regularizedCutoff_walkResolvent_translate_eq_zero_of_disjoint
    S hfinite I J s η hIJ hμ]
  simp_rw [inner_translate_regularizedCutoff_walkResolvent_regularizedCutoff_eq_zero_of_disjoint
    S hfinite I J s η hIJ hμ]
  simp_rw [inner_regularizedCutoff_walkResolvent_regularizedCutoff_eq_zero_of_disjoint
    S hfinite I J s η hIJ hμ]
  simp

/-- The second current and its massive forward-gradient correction are
orthogonal on disjoint shells. -/
theorem inner_streamCurrentTwo_forwardGradient_walkResolvent_adjoint_streamCurrentTwo_eq_zero_of_disjoint
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I J : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hIJ : ∀ m ∈ I, ∀ n ∈ J, m ≠ n) {μ : ℝ} (hμ : 0 < μ) :
    ⟪streamCurrentTwo D (regularizedCutoff D hfinite I s η),
      forwardGradient D (walkResolvent D 2 μ ((forwardGradient D).adjoint
        (streamCurrentTwo D (regularizedCutoff D hfinite J s η))))⟫_ℂ = 0 := by
  rw [adjoint_forwardGradient_streamCurrentTwo]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, streamCurrentTwo_zero,
    streamCurrentTwo_one, forwardGradient_zero, forwardGradient_one,
    inner_zero_left, phaseDifference, sub_apply,
    ContinuousLinearMap.id_apply, inner_sub_right, phaseTranslate,
    LinearIsometry.coe_toContinuousLinearMap, phaseForcingTwo]
  simp_rw [← walkResolvent_translate D hμ]
  simp only [map_sub, map_add, add_apply, sub_apply, inner_sub_left, inner_neg_left]
  simp only [LinearIsometry.coe_toContinuousLinearMap, ContinuousLinearMap.id_apply]
  simp_rw [← PhaseAugmented.translateLp_add]
  simp only [inner_sub_right, inner_add_right]
  simp_rw [inner_translate_regularizedCutoff_walkResolvent_translate_eq_zero_of_disjoint
    S hfinite I J s η hIJ hμ]
  simp_rw [inner_regularizedCutoff_walkResolvent_translate_eq_zero_of_disjoint
    S hfinite I J s η hIJ hμ]
  simp_rw [inner_translate_regularizedCutoff_walkResolvent_regularizedCutoff_eq_zero_of_disjoint
    S hfinite I J s η hIJ hμ]
  simp_rw [inner_regularizedCutoff_walkResolvent_regularizedCutoff_eq_zero_of_disjoint
    S hfinite I J s η hIJ hμ]
  simp

/-- Zero-mass projection preserves orthogonality whenever every finite-mass
forward-gradient approximation is already orthogonal. -/
theorem inner_starProjection_eq_zero_of_forwardGradient_approximants
    (D : StationaryModel) (m : ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (hm0 : Tendsto m atTop (𝓝 0))
    (YI YJ : PiLp 2 (fun _ : Fin 2 => phaseH D))
    (hzero : ∀ n, ⟪YI, forwardGradient D
      (walkResolvent D 2 (m n) ((forwardGradient D).adjoint YJ))⟫_ℂ = 0) :
    ⟪(forwardGradient D).range.topologicalClosure.starProjection YI,
      (forwardGradient D).range.topologicalClosure.starProjection YJ⟫_ℂ = 0 := by
  let K := (forwardGradient D).range.topologicalClosure
  have hlim : Tendsto (fun n => ⟪YI, forwardGradient D
      (walkResolvent D 2 (m n) ((forwardGradient D).adjoint YJ))⟫_ℂ) atTop
      (𝓝 ⟪YI, K.starProjection YJ⟫_ℂ) := by
    exact tendsto_const_nhds.inner (tendsto_forwardGradient_projection D m hm hm0 YJ)
  have hnull : Tendsto (fun n => ⟪YI, forwardGradient D
      (walkResolvent D 2 (m n) ((forwardGradient D).adjoint YJ))⟫_ℂ) atTop
      (𝓝 (0 : ℂ)) := by
    have hc : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0) := tendsto_const_nhds
    exact hc.congr' (Eventually.of_forall fun n => (hzero n).symm)
  have hY : ⟪YI, K.starProjection YJ⟫_ℂ = 0 :=
    tendsto_nhds_unique hlim hnull
  have horth : ⟪YI - K.starProjection YI, K.starProjection YJ⟫_ℂ = 0 :=
    K.starProjection_inner_eq_zero YI (K.starProjection YJ)
      (K.starProjection_apply_mem YJ)
  calc
    ⟪K.starProjection YI, K.starProjection YJ⟫_ℂ =
        ⟪YI - (YI - K.starProjection YI), K.starProjection YJ⟫_ℂ := by
      congr 1
      abel
    _ = ⟪YI, K.starProjection YJ⟫_ℂ -
        ⟪YI - K.starProjection YI, K.starProjection YJ⟫_ℂ := by
      rw [inner_sub_left]
    _ = 0 := by rw [horth, sub_zero, hY]

/-- The zero-mass projected first currents on disjoint regularized shells are
exactly orthogonal. -/
theorem inner_starProjection_streamCurrentOne_regularizedCutoff_eq_zero_of_disjoint
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I J : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hIJ : ∀ m ∈ I, ∀ n ∈ J, m ≠ n)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0)) :
    ⟪(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentOne D (regularizedCutoff D hfinite I s η)),
      (forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentOne D (regularizedCutoff D hfinite J s η))⟫_ℂ = 0 := by
  apply inner_starProjection_eq_zero_of_forwardGradient_approximants D m hm hm0
  intro n
  exact inner_streamCurrentOne_forwardGradient_walkResolvent_adjoint_streamCurrentOne_eq_zero_of_disjoint
    S hfinite I J s η hIJ (hm n)

/-- The zero-mass projected second currents on disjoint regularized shells are
exactly orthogonal. -/
theorem inner_starProjection_streamCurrentTwo_regularizedCutoff_eq_zero_of_disjoint
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I J : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hIJ : ∀ m ∈ I, ∀ n ∈ J, m ≠ n)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0)) :
    ⟪(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentTwo D (regularizedCutoff D hfinite I s η)),
      (forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentTwo D (regularizedCutoff D hfinite J s η))⟫_ℂ = 0 := by
  apply inner_starProjection_eq_zero_of_forwardGradient_approximants D m hm hm0
  intro n
  exact inner_streamCurrentTwo_forwardGradient_walkResolvent_adjoint_streamCurrentTwo_eq_zero_of_disjoint
    S hfinite I J s η hIJ (hm n)

end
end SquareIce.Analysis.O3CelwideConditionalProjectionOrthogonality
