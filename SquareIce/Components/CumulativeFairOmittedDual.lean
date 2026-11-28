/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFairBaseResponse
import SquareIce.InfiniteVolume.ActualOmittedStream

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option autoImplicit false

/-!
# The actual base omitted-stream dual estimate on the fair carrier

This module constructs the arrow-only `L⁴` conditional mean of the bounded
augmented tiled potential, and the phase-mean bounded cutoff face.  The dual
estimate is the existing strong three-face omitted-residual bound on `D.H`,
transported to those actual representatives.  The augmented `L⁴` comparison is
proved by Jensen on both probability fibres.  No base corrector equation,
statistical smallness, or identification with an unspecified remainder is
assumed.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace InnerProduct ComplexConjugate Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.CumulativeFairOmittedDual

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open InfiniteVolume.StationaryModel InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.ComponentBandBridge.CumulativeFairBaseResponse
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

local instance fairDualFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance fairDualOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

local instance fairDualJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- Fourth-power Jensen in the elementary integral form used on both fair
probability fibres. -/
lemma integral_four_average_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ)
    (hf : Integrable f μ) (hf4 : Integrable (fun x => f x ^ 4) μ) :
    (∫ x, f x ∂μ) ^ 4 ≤ ∫ x, f x ^ 4 ∂μ := by
  have hc : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 4) :=
    (show Even 4 from ⟨2, by norm_num⟩).convexOn_pow
  exact hc.map_integral_le (continuousOn_pow 4) isClosed_univ
    (ae_of_all _ fun x => Set.mem_univ (f x)) hf hf4

/-- A measurable uniformly bounded real function has integrable fourth power. -/
lemma integrable_four_of_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) : Integrable (fun x => f x ^ 4) μ := by
  apply Integrable.of_bound (hf.pow_const 4).aestronglyMeasurable (B ^ 4)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hx : |f x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x
  calc
    f x ^ 4 = |f x| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    _ ≤ B ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hx 4

/-- The fair phase/offset adjoint is integration over its two probability
fibres on every `L²` representative. -/
lemma coeFn_fairEnvironmentMarginal (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 ((law D).prod (offsetLaw U))) :
    fairEnvironmentMarginal D U v =ᵐ[D.π] fun ω =>
      ∫ σ, ∫ θ, v ((ω, σ), θ) ∂offsetLaw U ∂phaseLaw := by
  have hv : Integrable (fun a => v a) ((law D).prod (offsetLaw U)) :=
    (Lp.memLp v).integrable (by norm_num)
  have havg : Integrable (fun ω => ∫ σ, ∫ θ, v ((ω, σ), θ)
      ∂offsetLaw U ∂phaseLaw) D.π := hv.integral_prod_left.integral_prod_left
  have hpv : Integrable (fun ω => fairEnvironmentMarginal D U v ω) D.π :=
    (Lp.memLp (fairEnvironmentMarginal D U v)).integrable (by norm_num)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hpv havg ?_
  intro s hs hμs
  let e : D.H := indicatorConstLp 2 hs hμs.ne (1 : ℂ)
  have hmeasure : ((law D).prod (offsetLaw U))
      (fairEnvironmentProjection U ⁻¹' s) ≠ ∞ := by
    rw [(measurePreserving_fairEnvironmentProjection D U).measure_preimage
      hs.nullMeasurableSet]
    exact hμs.ne
  have hJ : fairEnvironmentInclusionL D U e =
      indicatorConstLp 2
        (hs.preimage (measurePreserving_fairEnvironmentProjection D U).measurable)
        hmeasure (1 : ℂ) := by
    exact Lp.indicatorConstLp_compMeasurePreserving hs hμs.ne (1 : ℂ)
      (measurePreserving_fairEnvironmentProjection D U)
  have hset : fairEnvironmentProjection U ⁻¹' s =
      (Prod.fst ⁻¹' s) ×ˢ (Set.univ : Set (GridOffset U)) := by
    ext a
    simp [fairEnvironmentProjection]
  have hset' : (Prod.fst : Ω → Environment) ⁻¹' s =
      s ×ˢ (Set.univ : Set Phase) := by
    ext a
    simp
  calc
    (∫ ω in s, fairEnvironmentMarginal D U v ω ∂D.π) =
        ⟪e, fairEnvironmentMarginal D U v⟫_ℂ :=
      (L2.inner_indicatorConstLp_one hs hμs.ne _).symm
    _ = ⟪fairEnvironmentInclusionL D U e, v⟫_ℂ :=
      (fairEnvironmentInclusionL D U).adjoint_inner_right e v
    _ = ∫ a in fairEnvironmentProjection U ⁻¹' s,
        v a ∂(law D).prod (offsetLaw U) := by
      rw [hJ]
      exact L2.inner_indicatorConstLp_one
        (hs.preimage (measurePreserving_fairEnvironmentProjection D U).measurable)
        hmeasure v
    _ = ∫ b in Prod.fst ⁻¹' s, ∫ θ, v (b, θ) ∂offsetLaw U ∂law D := by
      rw [hset]
      simpa only [Measure.restrict_univ] using
        setIntegral_prod (s := Prod.fst ⁻¹' s) (t := Set.univ) _ hv.integrableOn
    _ = ∫ ω in s, ∫ σ, ∫ θ, v ((ω, σ), θ)
        ∂offsetLaw U ∂phaseLaw ∂D.π := by
      rw [hset']
      simpa only [Measure.restrict_univ] using
        setIntegral_prod (s := s) (t := Set.univ) _
          (hv.integral_prod_left).integrableOn

/-- Fiber integration may use any almost-everywhere representative. -/
lemma coeFn_fairEnvironmentMarginal_of_ae (D : StationaryModel) (U : Rect)
    {v : Lp ℂ 2 ((law D).prod (offsetLaw U))}
    {f : (Ω × GridOffset U) → ℂ} (hf : v =ᵐ[(law D).prod (offsetLaw U)] f) :
    fairEnvironmentMarginal D U v =ᵐ[D.π] fun ω =>
      ∫ σ, ∫ θ, f ((ω, σ), θ) ∂offsetLaw U ∂phaseLaw := by
  filter_upwards [coeFn_fairEnvironmentMarginal D U v,
    Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hf)] with ω hω hrest
  rw [hω]
  apply integral_congr_ae
  filter_upwards [hrest] with σ hσ
  exact integral_congr_ae hσ

/-- The real arrow-only conditional mean of the direct augmented tiled
potential at the origin. -/
noncomputable def fairMarginalTrialValue
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (ω : Environment) : ℝ :=
  ∫ σ, ∫ θ, augmentedTiledPotentialValue G U ν hν P ((ω, σ), θ) 0
    ∂offsetLaw U ∂phaseLaw

lemma measurable_fairMarginalTrialValue
    (G : AugmentedBoundedCovariantFaceField) (_D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Measurable (fairMarginalTrialValue G U ν hν P) := by
  let f : (Ω × GridOffset U) → ℝ := fun a =>
    augmentedTiledPotentialValue G U ν hν P a 0
  have hf : Measurable f := measurable_augmentedTiledPotentialValue G U ν hν P 0
  exact (hf.stronglyMeasurable.integral_prod_right'
    (ν := offsetLaw U)).integral_prod_right' (ν := phaseLaw) |>.measurable

lemma norm_fairMarginalTrialValue_le
    (G : AugmentedBoundedCovariantFaceField) (_D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (ω : Environment) :
    ‖fairMarginalTrialValue G U ν hν P ω‖ ≤
      augmentedLocalPotentialBound G U ν P := by
  unfold fairMarginalTrialValue
  have hinner (σ : Phase) :
      ‖∫ θ, augmentedTiledPotentialValue G U ν hν P ((ω, σ), θ) 0
        ∂offsetLaw U‖ ≤ augmentedLocalPotentialBound G U ν P := by
    have h := norm_integral_le_of_norm_le_const
      (μ := offsetLaw U) (C := augmentedLocalPotentialBound G U ν P)
      (f := fun θ => augmentedTiledPotentialValue G U ν hν P ((ω, σ), θ) 0)
      (ae_of_all _ fun θ => norm_augmentedTiledPotentialValue_le G U ν hν P ((ω, σ), θ) 0)
    simpa [measureReal_def, measure_univ] using h
  have h := norm_integral_le_of_norm_le_const
    (μ := phaseLaw) (C := augmentedLocalPotentialBound G U ν P)
    (f := fun σ => ∫ θ, augmentedTiledPotentialValue G U ν hν P ((ω, σ), θ) 0
      ∂offsetLaw U) (ae_of_all _ hinner)
  simpa [measureReal_def, measure_univ] using h

/-- A genuine base `L⁴` representative of the fair arrow-only trial. -/
noncomputable def fairMarginalTrialL4
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : Lp ℂ 4 D.π :=
  D.boundedLp 4
    (Complex.measurable_ofReal.comp (measurable_fairMarginalTrialValue G D U ν hν P))
    (augmentedLocalPotentialBound G U ν P)
    (fun ω => by
      change ‖(fairMarginalTrialValue G U ν hν P ω : ℂ)‖ ≤
        augmentedLocalPotentialBound G U ν P
      rw [Complex.norm_real]
      exact norm_fairMarginalTrialValue_le G D U ν hν P ω)

lemma coeFn_fairMarginalTrialL4
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    fairMarginalTrialL4 G D U ν hν P =ᵐ[D.π]
      fun ω => (fairMarginalTrialValue G U ν hν P ω : ℂ) := by
  exact D.coeFn_boundedLp 4 _ _ _

/-- The canonical `L²` image of the constructed base `L⁴` vector is exactly
`fairTiledTrial`, including both phase and offset marginalization. -/
theorem fourToTwo_fairMarginalTrialL4
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    fourToTwo D (fairMarginalTrialL4 G D U ν hν P) =
      fairTiledTrial G D U ν hν P := by
  apply Lp.ext
  filter_upwards [coeFn_fourToTwo D (fairMarginalTrialL4 G D U ν hν P),
    coeFn_fairMarginalTrialL4 G D U ν hν P,
    coeFn_fairEnvironmentMarginal_of_ae D U
      (coeFn_augmentedTiledPotentialL2 G U ν hν P 0
        (μ := (law D).prod (offsetLaw U)))] with ω h42 h4 htrial
  rw [h42, h4]
  change (fairMarginalTrialValue G U ν hν P ω : ℂ) =
    (fairEnvironmentMarginal D U
      (augmentedTiledPotentialL2 G U ν hν P 0
        (μ := (law D).prod (offsetLaw U)))) ω
  rw [htrial]
  change (↑(∫ σ, ∫ θ, augmentedTiledPotentialValue G U ν hν P ((ω, σ), θ) 0
    ∂offsetLaw U ∂phaseLaw) : ℂ) = _
  calc
    (↑(∫ σ, ∫ θ, augmentedTiledPotentialValue G U ν hν P ((ω, σ), θ) 0
        ∂offsetLaw U ∂phaseLaw) : ℂ) =
        ∫ σ, (↑(∫ θ, augmentedTiledPotentialValue G U ν hν P ((ω, σ), θ) 0
          ∂offsetLaw U) : ℂ) ∂phaseLaw := integral_ofReal.symm
    _ = ∫ σ, ∫ θ, (augmentedTiledPotentialValue G U ν hν P ((ω, σ), θ) 0 : ℂ)
        ∂offsetLaw U ∂phaseLaw := by
      apply integral_congr_ae
      filter_upwards with σ
      exact integral_ofReal.symm

/-- Pointwise two-fibre Jensen estimate for the actual marginal value. -/
lemma fairMarginalTrialValue_four_le
    (G : AugmentedBoundedCovariantFaceField) (_D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (ω : Environment) :
    fairMarginalTrialValue G U ν hν P ω ^ 4 ≤
      ∫ σ, ∫ θ, augmentedTiledPotentialValue G U ν hν P ((ω, σ), θ) 0 ^ 4
        ∂offsetLaw U ∂phaseLaw := by
  let f : (Phase × GridOffset U) → ℝ := fun a =>
    augmentedTiledPotentialValue G U ν hν P ((ω, a.1), a.2) 0
  let k : Phase → ℝ := fun σ => ∫ θ, f (σ, θ) ∂offsetLaw U
  have hfmeas : Measurable f := by
    exact (measurable_augmentedTiledPotentialValue G U ν hν P 0).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hfbound (a : Phase × GridOffset U) : ‖f a‖ ≤
      augmentedLocalPotentialBound G U ν P :=
    norm_augmentedTiledPotentialValue_le G U ν hν P ((ω, a.1), a.2) 0
  have hf : Integrable f (phaseLaw.prod (offsetLaw U)) :=
    Integrable.of_bound hfmeas.aestronglyMeasurable
      (augmentedLocalPotentialBound G U ν P) (ae_of_all _ hfbound)
  have hf4 : Integrable (fun a => f a ^ 4) (phaseLaw.prod (offsetLaw U)) :=
    integrable_four_of_bound f hfmeas _ hfbound
  have hkmeas : Measurable k := by
    exact hfmeas.stronglyMeasurable.integral_prod_right'
      (ν := offsetLaw U) |>.measurable
  have hkbound (σ : Phase) : ‖k σ‖ ≤ augmentedLocalPotentialBound G U ν P := by
    have h := norm_integral_le_of_norm_le_const
      (μ := offsetLaw U) (C := augmentedLocalPotentialBound G U ν P)
      (f := fun θ => f (σ, θ)) (ae_of_all _ fun θ => hfbound (σ, θ))
    simpa [measureReal_def, measure_univ] using h
  have hk : Integrable k phaseLaw :=
    Integrable.of_bound hkmeas.aestronglyMeasurable
      (augmentedLocalPotentialBound G U ν P) (ae_of_all _ hkbound)
  have hk4 : Integrable (fun σ => k σ ^ 4) phaseLaw :=
    integrable_four_of_bound k hkmeas _ hkbound
  have hsection (σ : Phase) :
      k σ ^ 4 ≤ ∫ θ, f (σ, θ) ^ 4 ∂offsetLaw U := by
    have hmeas : Measurable (fun θ => f (σ, θ)) :=
      hfmeas.comp (measurable_const.prodMk measurable_id)
    have hInt : Integrable (fun θ => f (σ, θ)) (offsetLaw U) :=
      Integrable.of_bound hmeas.aestronglyMeasurable
        (augmentedLocalPotentialBound G U ν P)
        (ae_of_all _ fun θ => hfbound (σ, θ))
    have hInt4 : Integrable (fun θ => f (σ, θ) ^ 4) (offsetLaw U) :=
      integrable_four_of_bound _ hmeas _ (fun θ => hfbound (σ, θ))
    exact integral_four_average_le (offsetLaw U) (fun θ => f (σ, θ)) hInt hInt4
  change (∫ σ, k σ ∂phaseLaw) ^ 4 ≤ _
  calc
    (∫ σ, k σ ∂phaseLaw) ^ 4 ≤ ∫ σ, k σ ^ 4 ∂phaseLaw :=
      integral_four_average_le phaseLaw k hk hk4
    _ ≤ ∫ σ, ∫ θ, f (σ, θ) ^ 4 ∂offsetLaw U ∂phaseLaw := by
      exact integral_mono hk4 hf4.integral_prod_left (fun σ => hsection σ)

/-- Integrated Jensen comparison with the literal augmented fourth moment. -/
lemma integral_fairMarginalTrialValue_four_le
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ ω, fairMarginalTrialValue G U ν hν P ω ^ 4 ∂D.π) ≤
      ∫ a, augmentedTiledPotentialValue G U ν hν P a 0 ^ 4
        ∂(law D).prod (offsetLaw U) := by
  let f : (Ω × GridOffset U) → ℝ := fun a =>
    augmentedTiledPotentialValue G U ν hν P a 0 ^ 4
  have hfull : Integrable f ((law D).prod (offsetLaw U)) :=
    integrable_augmentedTiledPotentialValue_four G U ν hν P 0
  have hnested : Integrable (fun ω => ∫ σ, ∫ θ,
      augmentedTiledPotentialValue G U ν hν P ((ω, σ), θ) 0 ^ 4
        ∂offsetLaw U ∂phaseLaw) D.π := hfull.integral_prod_left.integral_prod_left
  have hleft : Integrable (fun ω => fairMarginalTrialValue G U ν hν P ω ^ 4) D.π :=
    integrable_four_of_bound _ (measurable_fairMarginalTrialValue G D U ν hν P) _
      (norm_fairMarginalTrialValue_le G D U ν hν P)
  calc
    (∫ ω, fairMarginalTrialValue G U ν hν P ω ^ 4 ∂D.π) ≤
        ∫ ω, ∫ σ, ∫ θ,
          augmentedTiledPotentialValue G U ν hν P ((ω, σ), θ) 0 ^ 4
          ∂offsetLaw U ∂phaseLaw ∂D.π :=
      integral_mono hleft hnested (fairMarginalTrialValue_four_le G D U ν hν P)
    _ = ∫ a, augmentedTiledPotentialValue G U ν hν P a 0 ^ 4
        ∂(law D).prod (offsetLaw U) := by
      symm
      calc
        (∫ a, f a ∂(law D).prod (offsetLaw U)) =
            ∫ b, ∫ θ, f (b, θ) ∂offsetLaw U ∂law D := integral_prod f hfull
        _ = ∫ ω, ∫ σ, ∫ θ, f ((ω, σ), θ)
            ∂offsetLaw U ∂phaseLaw ∂D.π :=
          integral_prod (fun b : Ω => ∫ θ, f (b, θ) ∂offsetLaw U)
            hfull.integral_prod_left

/-- The base marginal `L⁴` norm is controlled by the actual augmented `L⁴`
representative, with no extra power-of-two factor. -/
theorem fairMarginalTrialL4_norm_sq_le_augmented
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ‖fairMarginalTrialL4 G D U ν hν P‖ ^ 2 ≤
      ‖augmentedTiledPotentialL4 G U ν hν P 0
        (μ := (law D).prod (offsetLaw U))‖ ^ 2 := by
  unfold fairMarginalTrialL4 StationaryModel.boundedLp
  rw [InfiniteVolume.StationaryCellTrial.NativeTiledTrialU4.memLp_norm_sq_eq_sqrt_integral_four]
  rw [augmentedTiledPotentialL4_norm_sq]
  simp only [Function.comp_apply]
  apply Real.sqrt_le_sqrt
  calc
    (∫ ω, ‖(fairMarginalTrialValue G U ν hν P ω : ℂ)‖ ^ 4 ∂D.π) =
        ∫ ω, fairMarginalTrialValue G U ν hν P ω ^ 4 ∂D.π := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [Complex.norm_real, Real.norm_eq_abs, ← abs_pow,
        abs_of_nonneg (by positivity)]
    _ ≤ _ := integral_fairMarginalTrialValue_four_le G D U ν hν P

/-- The base cutoff is the fair-phase mean of the actual augmented field at
its origin; no fixed phase or scalar replacement is chosen. -/
noncomputable def fairCutoffFaceValue
    (G : AugmentedBoundedCovariantFaceField) (ω : Environment) : ℝ :=
  ∫ σ, G.toFun (ω, σ) 0 ∂phaseLaw

lemma measurable_fairCutoffFaceValue (G : AugmentedBoundedCovariantFaceField) :
    Measurable (fairCutoffFaceValue G) := by
  exact (G.measurable_toFun 0).stronglyMeasurable.integral_prod_right'
    (ν := phaseLaw) |>.measurable

lemma norm_fairCutoffFaceValue_le (G : AugmentedBoundedCovariantFaceField)
    (ω : Environment) : ‖fairCutoffFaceValue G ω‖ ≤ G.bound := by
  have h := norm_integral_le_of_norm_le_const
    (μ := phaseLaw) (C := G.bound) (f := fun σ => G.toFun (ω, σ) 0)
    (ae_of_all _ fun σ => G.norm_le (ω, σ) 0)
  simpa [fairCutoffFaceValue, measureReal_def, measure_univ] using h

/-- Translation covariance of the phase-mean cutoff.  The shifted phase is
reindexed by its uniform measure; no preferred phase is retained. -/
theorem fairCutoffFaceValue_translate (G : AugmentedBoundedCovariantFaceField)
    (z : Lattice) (ω : Environment) :
    fairCutoffFaceValue G (translate z ω) = ∫ σ, G.toFun (ω, σ) z ∂phaseLaw := by
  unfold fairCutoffFaceValue
  calc
    (∫ σ, G.toFun (translate z ω, σ) 0 ∂phaseLaw) =
        ∫ σ, G.toFun (translate z ω, phaseIncrement z + σ) 0 ∂phaseLaw := by
      let e : Phase ≃ᵐ Phase :=
        { toEquiv := phaseAddEquiv (phaseIncrement z)
          measurable_toFun := Measurable.of_discrete
          measurable_invFun := Measurable.of_discrete }
      symm
      exact MeasurePreserving.integral_comp' (f := e)
        (measurePreserving_phaseAdd (phaseIncrement z))
        (fun σ => G.toFun (translate z ω, σ) 0)
    _ = ∫ σ, G.toFun (augTranslate z (ω, σ)) 0 ∂phaseLaw := rfl
    _ = ∫ σ, G.toFun (ω, σ) z ∂phaseLaw := by
      apply integral_congr_ae
      filter_upwards with σ
      simpa using G.covariant z (ω, σ) 0

/-- The phase-mean cutoff as a genuine bounded base stream face. -/
noncomputable def fairCutoffFace (G : AugmentedBoundedCovariantFaceField)
    (D : StationaryModel) : StreamBoundedFace D where
  toFun := fairCutoffFaceValue G
  measurable_toFun := measurable_fairCutoffFaceValue G
  bound := G.bound
  norm_le := norm_fairCutoffFaceValue_le G

/-- Literal three-face omitted-stream amplitude for the fair phase-mean cutoff. -/
noncomputable def fairOmittedN4 (G : AugmentedBoundedCovariantFaceField)
    (D : StationaryModel) : ℝ := D.omittedStreamFaceNorm (fairCutoffFace G D)

/-- Literal datum-forcing amplitude for the same cutoff and axis datum. -/
noncomputable def fairOmittedN2 (G : AugmentedBoundedCovariantFaceField)
    (D : StationaryModel) (xi : Axis → ℝ) : ℝ :=
  |xi 0 + xi 1| *
      (‖(D.omittedNegYFace (fairCutoffFace G D)).toLp 2‖ +
        ‖(D.omittedNegXFace (fairCutoffFace G D)).toLp 2‖) +
    |xi 0 - xi 1| * ‖(D.omittedNegDiagonalFace (fairCutoffFace G D)).toLp 2‖

/-- The actual base omitted residual: omitted corrector stream plus the
separately weighted datum forcing, applied to the constructed marginal `L⁴`
representative of the fair trial. -/
noncomputable def fairOmittedResidual
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (xi : Axis → ℝ) : D.H :=
  D.omittedResidual (fairCutoffFace G D) xi (fairMarginalTrialL4 G D U ν hν P)

lemma fairOmittedN4_nonneg (G : AugmentedBoundedCovariantFaceField)
    (D : StationaryModel) : 0 ≤ fairOmittedN4 G D :=
  D.omittedStreamFaceNorm_nonneg (fairCutoffFace G D)

/-- Operator form of the same residual, with its canonical `L²` trial made
explicit.  This is not a base-generator corrector identity. -/
theorem fairOmittedResidual_eq_full_sub_cutoff
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (xi : Axis → ℝ) :
    fairOmittedResidual G D U ν hν P xi =
      (D.fullStream (fairTiledTrial G D U ν hν P) -
          streamOperator D (fairCutoffFace G D) (fairTiledTrial G D U ν hν P)) +
        (D.fullForcing xi - streamForcing D (fairCutoffFace G D) xi) := by
  unfold fairOmittedResidual
  rw [← fourToTwo_fairMarginalTrialL4]
  exact D.omittedResidual_eq_actual_sub_cutoff (fairCutoffFace G D) xi
    (fairMarginalTrialL4 G D U ν hν P)

/-- **The displayed omitted-stream dual comparison.**  The corrector-stream
term uses the literal augmented `u₄` norm, while the forcing term is evaluated
at mass `2 * lambda`.  All three omitted faces and both axis weights remain in
`N4`/`N2`. -/
theorem four_scaledStreamDualEnergy_fairOmittedResidual_le
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (xi : Axis → ℝ)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    4 * D.scaledStreamDualEnergy hν.le
        (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda)
        (fairOmittedResidual G D U ν hν P xi) ≤
      8 * (((4 * Real.sqrt 2 * fairOmittedN4 G D *
        ‖augmentedTiledPotentialL4 G U ν hν P 0
          (μ := (law D).prod (offsetLaw U))‖) ^ 2) / ν) +
        8 * ((2 * lambda)⁻¹ * fairOmittedN2 G D xi ^ 2) := by
  let ψ := fairCutoffFace G D
  let u := fairMarginalTrialL4 G D U ν hν P
  let u4 := augmentedTiledPotentialL4 G U ν hν P 0
    (μ := (law D).prod (offsetLaw U))
  have hm : 0 < 2 * lambda := mul_pos (by norm_num) hlambda
  have hdual := D.scaledStreamDualEnergy_omittedResidual_le ψ xi hν hm u
  have hnormsq : ‖u‖ ^ 2 ≤ ‖u4‖ ^ 2 :=
    fairMarginalTrialL4_norm_sq_le_augmented G D U ν hν P
  have hnorm : ‖u‖ ≤ ‖u4‖ := by
    nlinarith [norm_nonneg u, norm_nonneg u4]
  have hN4 : 0 ≤ fairOmittedN4 G D := fairOmittedN4_nonneg G D
  have hcoef : 0 ≤ 4 * Real.sqrt 2 * fairOmittedN4 G D := by positivity
  have hleft : 0 ≤ 4 * Real.sqrt 2 * fairOmittedN4 G D * ‖u‖ :=
    mul_nonneg hcoef (norm_nonneg _)
  have hmul : 4 * Real.sqrt 2 * fairOmittedN4 G D * ‖u‖ ≤
      4 * Real.sqrt 2 * fairOmittedN4 G D * ‖u4‖ :=
    mul_le_mul_of_nonneg_left hnorm hcoef
  have hstream :
      ((4 * Real.sqrt 2 * fairOmittedN4 G D * ‖u‖) ^ 2) / ν ≤
        ((4 * Real.sqrt 2 * fairOmittedN4 G D * ‖u4‖) ^ 2) / ν := by
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hleft hmul 2) hν.le
  have hfour := mul_le_mul_of_nonneg_left hdual (show (0 : ℝ) ≤ 4 by norm_num)
  dsimp only [fairOmittedResidual, fairOmittedN4, fairOmittedN2]
  change 4 * D.scaledStreamDualEnergy hν.le hm
      (D.omittedResidual ψ xi u) ≤ _
  dsimp only [fairOmittedN4, fairOmittedN2, ψ, u, u4] at hfour hstream ⊢
  nlinarith

end

end SquareIce.ComponentBandBridge.CumulativeFairOmittedDual
