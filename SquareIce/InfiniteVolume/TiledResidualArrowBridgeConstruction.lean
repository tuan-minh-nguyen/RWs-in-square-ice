import SquareIce.InfiniteVolume.TiledResidualIntegration
import SquareIce.InfiniteVolume.Auxiliary

/-!
# The environment-marginal tiled residual arrow bridge

The independent offset is integrated out. On the whole joint Hilbert space the
map is the adjoint of composition with the first projection. Its explicit
representative is the offset fiber integral, and its trial and residual fields
are defined by applying this map to the literal tiled data. No corrector
identity is assumed.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.Auxiliary

noncomputable section

local instance arrowBridgeOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The arrow-only embedding of an environment observable into the independent
environment/offset space. -/
noncomputable def environmentInclusion (D : StationaryModel) (U : Rect) :
    D.H →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  Auxiliary.arrowOnlyL D (offsetLaw U) 2

lemma coeFn_environmentInclusion (D : StationaryModel) (U : Rect) (v : D.H) :
    environmentInclusion D U v =ᵐ[jointLaw D U] fun a => v a.1 :=
  Auxiliary.coeFn_arrowOnly D (offsetLaw U) 2 v

@[simp] lemma norm_environmentInclusion_apply (D : StationaryModel) (U : Rect)
    (v : D.H) : ‖environmentInclusion D U v‖ = ‖v‖ :=
  Auxiliary.norm_arrowOnly D (offsetLaw U) 2 v

/-- Environment-marginal conditional expectation, packaged as the Hilbert
space adjoint of the arrow-only inclusion. -/
noncomputable def offsetMarginal (D : StationaryModel) (U : Rect) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] D.H :=
  (environmentInclusion D U)†

lemma environmentInclusion_norm_le (D : StationaryModel) (U : Rect) :
    ‖environmentInclusion D U‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [norm_environmentInclusion_apply, one_mul]

lemma offsetMarginal_norm_le (D : StationaryModel) (U : Rect) :
    ‖offsetMarginal D U‖ ≤ 1 := by
  change ‖(environmentInclusion D U)†‖ ≤ 1
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact environmentInclusion_norm_le D U

lemma norm_offsetMarginal_apply (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) : ‖offsetMarginal D U v‖ ≤ ‖v‖ := by
  calc
    ‖offsetMarginal D U v‖ ≤ ‖offsetMarginal D U‖ * ‖v‖ :=
      (offsetMarginal D U).le_opNorm v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (offsetMarginal_norm_le D U)
      (norm_nonneg v)
    _ = ‖v‖ := one_mul _

/-- The marginal is a left inverse of the environment inclusion. -/
lemma offsetMarginal_environmentInclusion (D : StationaryModel) (U : Rect)
    (v : D.H) : offsetMarginal D U (environmentInclusion D U v) = v := by
  have h := (Auxiliary.arrowOnly D (offsetLaw U) 2).adjoint_comp_self
  have hv := congrArg (fun T : D.H →L[ℂ] D.H => T v) h
  simpa only [offsetMarginal, environmentInclusion, Auxiliary.arrowOnlyL,
    ContinuousLinearMap.comp_apply, one_apply_eq_self] using hv

/-- Joint translation of an arrow-only observable is the same as translation in
the environment. The offset coordinate plays no role in this identity. -/
lemma jointTranslateL_environmentInclusion (D : StationaryModel) (U : Rect)
    (z : Lattice) (v : D.H) :
    jointTranslateL D U z (environmentInclusion D U v) =
      environmentInclusion D U (D.translateL z v) := by
  apply Lp.ext
  filter_upwards [coeFn_jointTranslateL D U z (environmentInclusion D U v),
    (measurePreserving_jointTranslate D U z).quasiMeasurePreserving.ae
      (coeFn_environmentInclusion D U v),
    coeFn_environmentInclusion D U (D.translateL z v),
    (Auxiliary.measurePreserving_fst D (offsetLaw U)).quasiMeasurePreserving.ae
      (D.coeFn_translateL z v)] with a htrans hinc hright hbase
  rw [htrans, hinc, hright, hbase]
  rfl

lemma jointTranslateL_zero_apply (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) : jointTranslateL D U 0 v = v := by
  apply Lp.ext
  filter_upwards [coeFn_jointTranslateL D U 0 v] with a ha
  simpa only [jointTranslate_zero] using ha

lemma jointTranslateL_apply_neg (D : StationaryModel) (U : Rect) (z : Lattice)
    (v : Lp ℂ 2 (jointLaw D U)) :
    jointTranslateL D U z (jointTranslateL D U (-z) v) = v := by
  change ((jointTranslateL D U z).comp (jointTranslateL D U (-z))) v = v
  rw [jointTranslateL_comp, add_neg_cancel]
  exact jointTranslateL_zero_apply D U v

lemma jointTranslateL_surjective (D : StationaryModel) (U : Rect) (z : Lattice) :
    Function.Surjective (jointTranslateL D U z) := by
  intro v
  exact ⟨jointTranslateL D U (-z) v, jointTranslateL_apply_neg D U z v⟩

/-- The joint translation as a unitary equivalence. -/
noncomputable def jointTranslateUnitary (D : StationaryModel) (U : Rect)
    (z : Lattice) : Lp ℂ 2 (jointLaw D U) ≃ₗᵢ[ℂ] Lp ℂ 2 (jointLaw D U) :=
  LinearIsometryEquiv.ofSurjective (jointTranslateLp D U 2 z)
    (jointTranslateL_surjective D U z)

@[simp] lemma adjoint_jointTranslateL (D : StationaryModel) (U : Rect)
    (z : Lattice) : (jointTranslateL D U z)† = jointTranslateL D U (-z) := by
  apply ContinuousLinearMap.ext
  intro v
  have h := congrArg (fun T : Lp ℂ 2 (jointLaw D U) →L[ℂ]
      Lp ℂ 2 (jointLaw D U) => T v) (jointTranslateUnitary D U z).adjoint_eq_symm
  have hsymm : (jointTranslateUnitary D U z).symm v = jointTranslateL D U (-z) v := by
    apply (jointTranslateUnitary D U z).injective
    rw [(jointTranslateUnitary D U z).apply_symm_apply]
    symm
    exact jointTranslateL_apply_neg D U z v
  change ((jointTranslateL D U z)†) v = jointTranslateL D U (-z) v
  rw [← hsymm]
  exact h

/-- Translation covariance of the environment-marginal projection. -/
lemma offsetMarginal_commute_translate (D : StationaryModel) (U : Rect)
    (z : Lattice) (v : Lp ℂ 2 (jointLaw D U)) :
    offsetMarginal D U (jointTranslateL D U z v) =
      D.translateL z (offsetMarginal D U v) := by
  have hcomp : (jointTranslateL D U (-z)).comp (environmentInclusion D U) =
      (environmentInclusion D U).comp (D.translateL (-z)) := by
    apply ContinuousLinearMap.ext
    intro w
    exact jointTranslateL_environmentInclusion D U (-z) w
  have h := congrArg (fun T : D.H →L[ℂ] Lp ℂ 2 (jointLaw D U) => T†) hcomp
  have hv := congrArg (fun T : Lp ℂ 2 (jointLaw D U) →L[ℂ] D.H => T v) h
  simpa only [offsetMarginal, ContinuousLinearMap.adjoint_comp,
    adjoint_jointTranslateL, StationaryModel.adjoint_translateL, neg_neg,
    ContinuousLinearMap.comp_apply] using hv

end
end SquareIce.InfiniteVolume.StationaryCellTrial

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.Auxiliary

noncomputable section

local instance arrowBridgeOffsetProbability' (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- On representatives, the Hilbert adjoint is precisely integration over the
independent offset. Thus it is the environment-marginal conditional
expectation, including its normalization by the probability offset law. -/
lemma coeFn_offsetMarginal (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) :
    offsetMarginal D U v =ᵐ[D.π] fun ω => ∫ θ, v (ω, θ) ∂offsetLaw U := by
  have hv : Integrable (fun a => v a) (jointLaw D U) :=
    (Lp.memLp v).integrable (by norm_num)
  have havg : Integrable (fun ω => ∫ θ, v (ω, θ) ∂offsetLaw U) D.π :=
    hv.integral_prod_left
  have hpv : Integrable (fun ω => offsetMarginal D U v ω) D.π :=
    (Lp.memLp (offsetMarginal D U v)).integrable (by norm_num)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hpv havg ?_
  intro s hs hμs
  let e : D.H := indicatorConstLp 2 hs hμs.ne (1 : ℂ)
  have hmeasure : (jointLaw D U) (Prod.fst ⁻¹' s) ≠ ∞ := by
    rw [(Auxiliary.measurePreserving_fst D (offsetLaw U)).measure_preimage
      hs.nullMeasurableSet]
    exact hμs.ne
  have hJ : environmentInclusion D U e =
      indicatorConstLp 2 (hs.preimage measurable_fst) hmeasure (1 : ℂ) := by
    exact Lp.indicatorConstLp_compMeasurePreserving hs hμs.ne (1 : ℂ)
      (Auxiliary.measurePreserving_fst D (offsetLaw U))
  calc
    (∫ ω in s, offsetMarginal D U v ω ∂D.π) = ⟪e, offsetMarginal D U v⟫_ℂ :=
      (L2.inner_indicatorConstLp_one hs hμs.ne _).symm
    _ = ⟪environmentInclusion D U e, v⟫_ℂ :=
      (environmentInclusion D U).adjoint_inner_right e v
    _ = ∫ a in Prod.fst ⁻¹' s, v a ∂jointLaw D U := by
      rw [hJ]
      exact L2.inner_indicatorConstLp_one (hs.preimage measurable_fst) hmeasure v
    _ = ∫ a in s ×ˢ (Set.univ : Set (GridOffset U)), v a ∂jointLaw D U := by
      have hset : (Prod.fst : Environment × GridOffset U → Environment) ⁻¹' s =
          s ×ˢ (Set.univ : Set (GridOffset U)) := by
        ext a
        simp
      rw [hset]
    _ = ∫ ω in s, ∫ θ in Set.univ, v (ω, θ) ∂offsetLaw U ∂D.π :=
      setIntegral_prod _ hv.integrableOn
    _ = ∫ ω in s, ∫ θ, v (ω, θ) ∂offsetLaw U ∂D.π := by
      simp only [Measure.restrict_univ]

/-- Fiber integration may be performed on any almost-everywhere representative
of the joint observable. -/
lemma coeFn_offsetMarginal_of_ae (D : StationaryModel) (U : Rect)
    {v : Lp ℂ 2 (jointLaw D U)} {f : Environment × GridOffset U → ℂ}
    (hf : v =ᵐ[jointLaw D U] f) :
    offsetMarginal D U v =ᵐ[D.π] fun ω => ∫ θ, f (ω, θ) ∂offsetLaw U := by
  filter_upwards [coeFn_offsetMarginal D U v, Measure.ae_ae_of_ae_prod hf] with ω hω hfω
  rw [hω]
  exact integral_congr_ae hfω

/-- The canonical concrete realization of `TiledResidualArrowBridge`. All five
physical fields are instantiated by the same environment-marginal map; the
three equality fields are definitional, not additional hypotheses. -/
noncomputable def environmentMarginalBridge (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) : TiledResidualArrowBridge D G U ν hν Q where
  projection := offsetMarginal D U
  projection_norm_le := offsetMarginal_norm_le D U
  commute_translate := offsetMarginal_commute_translate D U
  trial := offsetMarginal D U (tiledPotentialL2 D G U ν hν Q 0)
  trial_eq := rfl
  residualZero := offsetMarginal D U (tiledResidualZL2 D G U ν hν Q 0 0)
  residual_zero_eq := rfl
  residualOne := offsetMarginal D U (tiledResidualZL2 D G U ν hν Q 1 0)
  residual_one_eq := rfl

/-- The actual tiled trial is the offset average of its finite-range
representative. -/
lemma coeFn_environmentMarginalBridge_trial (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    (environmentMarginalBridge D G U ν hν Q).trial =ᵐ[D.π] fun ω =>
      ∫ θ, tiledPotentialComplex G U ν hν Q (ω, θ) 0 ∂offsetLaw U := by
  exact coeFn_offsetMarginal_of_ae D U
    (coeFn_tiledPotentialL2 D G U ν hν Q 0)

/-- The first physical residual is the offset average of the literal tiled
residual, with no substitute stream current. -/
lemma coeFn_environmentMarginalBridge_residualZero (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    (environmentMarginalBridge D G U ν hν Q).residualZero =ᵐ[D.π] fun ω =>
      ∫ θ, (tiledResidualZValue G U ν hν Q 0 (ω, θ) 0 : ℂ) ∂offsetLaw U := by
  exact coeFn_offsetMarginal_of_ae D U
    (coeFn_tiledResidualZL2 D G U ν hν Q 0 0)

/-- The second physical residual has the same explicit fiber representation. -/
lemma coeFn_environmentMarginalBridge_residualOne (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    (environmentMarginalBridge D G U ν hν Q).residualOne =ᵐ[D.π] fun ω =>
      ∫ θ, (tiledResidualZValue G U ν hν Q 1 (ω, θ) 0 : ℂ) ∂offsetLaw U := by
  exact coeFn_offsetMarginal_of_ae D U
    (coeFn_tiledResidualZL2 D G U ν hν Q 1 0)

/-- For this concrete bridge, the tiled forward gradient is exactly the actual
stationary difference of the offset-averaged trial. -/
lemma environmentMarginalBridge_projection_tiledGradient (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) (i : Axis) :
    offsetMarginal D U (tiledGradientL2 D G U ν hν Q i 0) =
      D.difference (step i) (environmentMarginalBridge D G U ν hν Q).trial := by
  exact (environmentMarginalBridge D G U ν hν Q).projection_tiledGradient i

end
end SquareIce.InfiniteVolume.StationaryCellTrial
