/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFairResidual
import SquareIce.InfiniteVolume.CellMassivePoincareBudget

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option autoImplicit false

/-!
# The fair augmented-cell marginal and the actual base response residual

The fair phase and independent offset are integrated out by the adjoint of the
arrow-only inclusion.  This supplies genuine `D.H` potential and residual
vectors for the bounded augmented cell trial, without making a finite-range
whole-field replacement.  Their second norms contract onto the literal fair
moments.  The final residual comparison retains the actual base-generator
scaled-residual equation and its omitted-stream dual norm as separate inputs.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace InnerProduct ComplexConjugate Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.CumulativeFairBaseResponse

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open ComponentNormalized RawCumulativePhysicalComparison RawCumulativeMeanCellCorrection
open RawCumulativeMeanCellDihedral CumulativeSameField CumulativeFixedPhaseCeliso
open SquareIce.CelisoDuality.AESaturatedSameField
open SquareIce.TorusLimit InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal
open InfiniteVolume.StationaryModel
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

local instance fairBaseNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance fairBaseNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance fairBaseOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance fairBaseJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- Projection from the full phase/offset carrier to the physical arrows. -/
def fairEnvironmentProjection (U : Rect) : (Ω × GridOffset U) → Environment :=
  fun a => a.1.1

/-- The physical arrow projection preserves the fair augmented product law. -/
theorem measurePreserving_fairEnvironmentProjection (D : StationaryModel) (U : Rect) :
    MeasurePreserving (fairEnvironmentProjection U)
      ((law D).prod (offsetLaw U)) D.π := by
  have hfirst : MeasurePreserving (Prod.fst : Ω × GridOffset U → Ω)
      ((law D).prod (offsetLaw U)) (law D) :=
    MeasureTheory.measurePreserving_fst
  have hsecond : MeasurePreserving (Prod.fst : Ω → Environment) (law D) D.π :=
    Auxiliary.measurePreserving_fst D phaseLaw
  exact hsecond.comp hfirst

/-- Isometric arrow-only inclusion into the full fair phase/offset `L²`. -/
noncomputable def fairEnvironmentInclusion (D : StationaryModel) (U : Rect) :
    D.H →ₗᵢ[ℂ] Lp ℂ 2 ((law D).prod (offsetLaw U)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fairEnvironmentProjection U)
    (measurePreserving_fairEnvironmentProjection D U)

/-- Continuous-linear form of the arrow-only inclusion. -/
noncomputable def fairEnvironmentInclusionL (D : StationaryModel) (U : Rect) :
    D.H →L[ℂ] Lp ℂ 2 ((law D).prod (offsetLaw U)) :=
  (fairEnvironmentInclusion D U).toContinuousLinearMap

/-- The fair marginal is the adjoint conditional expectation on arrows. -/
noncomputable def fairEnvironmentMarginal (D : StationaryModel) (U : Rect) :
    Lp ℂ 2 ((law D).prod (offsetLaw U)) →L[ℂ] D.H :=
  (fairEnvironmentInclusionL D U)†

lemma coeFn_fairEnvironmentInclusionL (D : StationaryModel) (U : Rect)
    (v : D.H) :
    fairEnvironmentInclusionL D U v =ᵐ[(law D).prod (offsetLaw U)]
      fun a => v a.1.1 := by
  exact Lp.coeFn_compMeasurePreserving v
    (measurePreserving_fairEnvironmentProjection D U)

@[simp] lemma norm_fairEnvironmentInclusionL_apply (D : StationaryModel)
    (U : Rect) (v : D.H) : ‖fairEnvironmentInclusionL D U v‖ = ‖v‖ := by
  exact Lp.norm_compMeasurePreserving v
    (measurePreserving_fairEnvironmentProjection D U)

lemma fairEnvironmentInclusionL_norm_le (D : StationaryModel) (U : Rect) :
    ‖fairEnvironmentInclusionL D U‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [norm_fairEnvironmentInclusionL_apply, one_mul]

lemma fairEnvironmentMarginal_norm_le (D : StationaryModel) (U : Rect) :
    ‖fairEnvironmentMarginal D U‖ ≤ 1 := by
  change ‖ContinuousLinearMap.adjoint (fairEnvironmentInclusionL D U)‖ ≤ 1
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact fairEnvironmentInclusionL_norm_le D U

lemma norm_fairEnvironmentMarginal_apply_le (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 ((law D).prod (offsetLaw U))) :
    ‖fairEnvironmentMarginal D U v‖ ≤ ‖v‖ := by
  calc
    ‖fairEnvironmentMarginal D U v‖ ≤ ‖fairEnvironmentMarginal D U‖ * ‖v‖ :=
      (fairEnvironmentMarginal D U).le_opNorm v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right
      (fairEnvironmentMarginal_norm_le D U) (norm_nonneg v)
    _ = ‖v‖ := one_mul _

/-- The marginal is a left inverse of the arrow-only inclusion. -/
lemma fairEnvironmentMarginal_fairEnvironmentInclusionL (D : StationaryModel)
    (U : Rect) (v : D.H) :
    fairEnvironmentMarginal D U (fairEnvironmentInclusionL D U v) = v := by
  have h := (fairEnvironmentInclusion D U).adjoint_comp_self
  have hv := congrArg (fun T : D.H →L[ℂ] D.H => T v) h
  simpa only [fairEnvironmentMarginal, fairEnvironmentInclusionL,
    ContinuousLinearMap.comp_apply, one_apply_eq_self] using hv

/-- Simultaneous fair phase/offset translation on the joint `L²` space. -/
noncomputable def fairJointTranslateL (D : StationaryModel) (U : Rect) (z : Lattice) :
    Lp ℂ 2 ((law D).prod (offsetLaw U)) →L[ℂ]
      Lp ℂ 2 ((law D).prod (offsetLaw U)) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (augmentedJointTranslate U z)
    (measurePreserving_augmentedCellJointTranslate D U z)).toContinuousLinearMap

lemma coeFn_fairJointTranslateL (D : StationaryModel) (U : Rect) (z : Lattice)
    (v : Lp ℂ 2 ((law D).prod (offsetLaw U))) :
    fairJointTranslateL D U z v =ᵐ[(law D).prod (offsetLaw U)]
      fun a => v (augmentedJointTranslate U z a) := by
  exact Lp.coeFn_compMeasurePreserving v
    (measurePreserving_augmentedCellJointTranslate D U z)

/-- Arrow-only observables have the physical translation covariance. -/
lemma fairJointTranslateL_fairEnvironmentInclusionL (D : StationaryModel)
    (U : Rect) (z : Lattice) (v : D.H) :
    fairJointTranslateL D U z (fairEnvironmentInclusionL D U v) =
      fairEnvironmentInclusionL D U (D.translateL z v) := by
  apply Lp.ext
  filter_upwards [coeFn_fairJointTranslateL D U z (fairEnvironmentInclusionL D U v),
    (measurePreserving_augmentedCellJointTranslate D U z).quasiMeasurePreserving.ae
      (coeFn_fairEnvironmentInclusionL D U v),
    coeFn_fairEnvironmentInclusionL D U (D.translateL z v),
    (measurePreserving_fairEnvironmentProjection D U).quasiMeasurePreserving.ae
      (D.coeFn_translateL z v)] with a htrans hinc hright hbase
  simp only [fairEnvironmentProjection] at hbase
  rw [htrans, hinc, hright, hbase]
  rfl

/-- Inverse joint translation is represented by the negated displacement. -/
lemma fairJointTranslateL_apply_neg (D : StationaryModel) (U : Rect) (z : Lattice)
    (v : Lp ℂ 2 ((law D).prod (offsetLaw U))) :
    fairJointTranslateL D U z (fairJointTranslateL D U (-z) v) = v := by
  apply Lp.ext
  filter_upwards [coeFn_fairJointTranslateL D U z (fairJointTranslateL D U (-z) v),
    (measurePreserving_augmentedCellJointTranslate D U z).quasiMeasurePreserving.ae
      (coeFn_fairJointTranslateL D U (-z) v)] with a houter hinner
  rw [houter]
  rw [hinner]
  congr 1
  apply Prod.ext
  · change augTranslate (-z) (augTranslate z a.1) = a.1
    rw [← augTranslate_add]
    simp
  · change a.2 - offsetCast U z - offsetCast U (-z) = a.2
    apply Prod.ext <;> simp [offsetCast]

/-- The joint translation has full range. -/
lemma fairJointTranslateL_surjective (D : StationaryModel) (U : Rect) (z : Lattice) :
    Function.Surjective (fairJointTranslateL D U z) := by
  intro v
  exact ⟨fairJointTranslateL D U (-z) v, fairJointTranslateL_apply_neg D U z v⟩

/-- Joint translation as a unitary equivalence. -/
noncomputable def fairJointTranslateUnitary (D : StationaryModel) (U : Rect)
    (z : Lattice) : Lp ℂ 2 ((law D).prod (offsetLaw U)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((law D).prod (offsetLaw U)) :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ (augmentedJointTranslate U z)
      (measurePreserving_augmentedCellJointTranslate D U z))
    (fairJointTranslateL_surjective D U z)

@[simp] lemma adjoint_fairJointTranslateL (D : StationaryModel) (U : Rect)
    (z : Lattice) :
    (fairJointTranslateL D U z)† = fairJointTranslateL D U (-z) := by
  apply ContinuousLinearMap.ext
  intro v
  have h := congrArg (fun T : Lp ℂ 2 ((law D).prod (offsetLaw U)) →L[ℂ]
      Lp ℂ 2 ((law D).prod (offsetLaw U)) => T v)
    (fairJointTranslateUnitary D U z).adjoint_eq_symm
  have hsymm : (fairJointTranslateUnitary D U z).symm v =
      fairJointTranslateL D U (-z) v := by
    apply (fairJointTranslateUnitary D U z).injective
    rw [(fairJointTranslateUnitary D U z).apply_symm_apply]
    symm
    exact fairJointTranslateL_apply_neg D U z v
  change ((fairJointTranslateL D U z)†) v = fairJointTranslateL D U (-z) v
  rw [← hsymm]
  exact h

/-- Conditional expectation on arrows commutes with physical translation. -/
lemma fairEnvironmentMarginal_commute_translate (D : StationaryModel) (U : Rect)
    (z : Lattice) (v : Lp ℂ 2 ((law D).prod (offsetLaw U))) :
    fairEnvironmentMarginal D U (fairJointTranslateL D U z v) =
      D.translateL z (fairEnvironmentMarginal D U v) := by
  have hcomp : (fairJointTranslateL D U (-z)).comp (fairEnvironmentInclusionL D U) =
      (fairEnvironmentInclusionL D U).comp (D.translateL (-z)) := by
    apply ContinuousLinearMap.ext
    intro w
    exact fairJointTranslateL_fairEnvironmentInclusionL D U (-z) w
  have h := congrArg (fun T : D.H →L[ℂ] Lp ℂ 2 ((law D).prod (offsetLaw U)) => T†) hcomp
  have hv := congrArg (fun T : Lp ℂ 2 ((law D).prod (offsetLaw U)) →L[ℂ] D.H => T v) h
  simpa only [fairEnvironmentMarginal, ContinuousLinearMap.adjoint_comp,
    adjoint_fairJointTranslateL, StationaryModel.adjoint_translateL, neg_neg,
    ContinuousLinearMap.comp_apply] using hv

/-- The bounded augmented tiled potential as a genuine joint `L²` vector. -/
noncomputable def augmentedTiledPotentialL2
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    {μ : Measure (Ω × GridOffset U)} [IsFiniteMeasure μ]
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) : Lp ℂ 2 μ := by
  let f : (Ω × GridOffset U) → ℂ := fun a =>
    (augmentedTiledPotentialValue G U ν hν P a x : ℂ)
  have hf : MemLp f 2 μ := by
    apply MemLp.of_bound
      (Complex.measurable_ofReal.comp
        (measurable_augmentedTiledPotentialValue G U ν hν P x)).aestronglyMeasurable
      (augmentedLocalPotentialBound G U ν P)
    exact ae_of_all _ (fun a => by
      change ‖(augmentedTiledPotentialValue G U ν hν P a x : ℂ)‖ ≤
        augmentedLocalPotentialBound G U ν P
      rw [Complex.norm_real]
      exact norm_augmentedTiledPotentialValue_le G U ν hν P a x)
  exact hf.toLp f

lemma coeFn_augmentedTiledPotentialL2
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    {μ : Measure (Ω × GridOffset U)} [IsFiniteMeasure μ]
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    augmentedTiledPotentialL2 G U ν hν P x (μ := μ) =ᵐ[μ]
      fun a => (augmentedTiledPotentialValue G U ν hν P a x : ℂ) := by
  unfold augmentedTiledPotentialL2
  exact MemLp.coeFn_toLp _

/-- Literal second norm of the direct augmented potential. -/
theorem norm_augmentedTiledPotentialL2_sq
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    {μ : Measure (Ω × GridOffset U)} [IsFiniteMeasure μ]
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    ‖augmentedTiledPotentialL2 G U ν hν P x (μ := μ)‖ ^ 2 =
      ∫ a, augmentedTiledPotentialValue G U ν hν P a x ^ 2 ∂μ := by
  let v := augmentedTiledPotentialL2 G U ν hν P x (μ := μ)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards [coeFn_augmentedTiledPotentialL2 G U ν hν P x] with a ha
  rw [ha]
  simp only [RCLike.inner_apply, Complex.conj_ofReal]
  simp [pow_two]

/-- The physical residual on finite-range scalar phase sections as `L²`. -/
noncomputable def augmentedResidualZL2OfFiniteRange
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (D : StationaryModel) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (x : Lattice) :
    Lp ℂ 2 ((law D).prod (offsetLaw U)) :=
  (augmentedResidualZFiniteMapOfFiniteRange G hrange U ν hν P i x).toLp
    (μ := (law D).prod (offsetLaw U)) 2 (fun z : ℝ => (z : ℂ))

lemma coeFn_augmentedResidualZL2OfFiniteRange
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (D : StationaryModel) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (x : Lattice) :
    augmentedResidualZL2OfFiniteRange G hrange D U ν hν P i x =ᵐ[(law D).prod (offsetLaw U)]
      fun a => (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
        G U ν hν P i a x : ℂ) := by
  unfold augmentedResidualZL2OfFiniteRange
  filter_upwards [FiniteRangeMap.coeFn_toLp
    (augmentedResidualZFiniteMapOfFiniteRange G hrange U ν hν P i x)
    (μ := (law D).prod (offsetLaw U)) 2 (fun z : ℝ => (z : ℂ))] with a ha
  rw [ha, augmentedResidualZFiniteMapOfFiniteRange_apply]

/-- Literal second norm of the physical augmented residual. -/
theorem norm_augmentedResidualZL2OfFiniteRange_sq
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (D : StationaryModel) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (x : Lattice) :
    ‖augmentedResidualZL2OfFiniteRange G hrange D U ν hν P i x‖ ^ 2 =
      ∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
        G U ν hν P i a x) ^ 2 ∂(law D).prod (offsetLaw U) := by
  let v := augmentedResidualZL2OfFiniteRange G hrange D U ν hν P i x
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards [coeFn_augmentedResidualZL2OfFiniteRange G hrange D U ν hν P i x] with a ha
  rw [ha]
  simp only [RCLike.inner_apply, Complex.conj_ofReal]
  simp [pow_two]

end
end SquareIce.ComponentBandBridge.CumulativeFairBaseResponse


namespace SquareIce.ComponentBandBridge.CumulativeFairBaseResponse

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal
open InfiniteVolume.StationaryModel
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

local instance fairBaseOffsetProbability₂ (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance fairBaseJointProbability₂ (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- Actual arrow-only `D.H` representative of the fair tiled potential. -/
noncomputable def fairTiledTrial
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : D.H :=
  fairEnvironmentMarginal D U
    (augmentedTiledPotentialL2 G U ν hν P 0
      (μ := (law D).prod (offsetLaw U)))

/-- First arrow-only residual of the fair physical trial. -/
noncomputable def fairTiledResidualZero
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (D : StationaryModel) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) : D.H :=
  fairEnvironmentMarginal D U
    (augmentedResidualZL2OfFiniteRange G hrange D U ν hν P 0 0)

/-- Second arrow-only residual of the fair physical trial. -/
noncomputable def fairTiledResidualOne
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (D : StationaryModel) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) : D.H :=
  fairEnvironmentMarginal D U
    (augmentedResidualZL2OfFiniteRange G hrange D U ν hν P 1 0)

lemma norm_fairTiledTrial_sq_le
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ‖fairTiledTrial G D U ν hν P‖ ^ 2 ≤
      ∫ a, augmentedTiledPotentialValue G U ν hν P a 0 ^ 2
        ∂(law D).prod (offsetLaw U) := by
  have h := norm_fairEnvironmentMarginal_apply_le D U
    (augmentedTiledPotentialL2 G U ν hν P 0
      (μ := (law D).prod (offsetLaw U)))
  have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  exact hs.trans_eq (norm_augmentedTiledPotentialL2_sq G U ν hν P 0)

lemma norm_fairTiledResidualZero_sq_le
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (D : StationaryModel) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ‖fairTiledResidualZero G hrange D U ν hν P‖ ^ 2 ≤
      ∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
        G U ν hν P 0 a 0) ^ 2 ∂(law D).prod (offsetLaw U) := by
  have h := norm_fairEnvironmentMarginal_apply_le D U
    (augmentedResidualZL2OfFiniteRange G hrange D U ν hν P 0 0)
  have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  exact hs.trans_eq (norm_augmentedResidualZL2OfFiniteRange_sq G hrange D U ν hν P 0 0)

lemma norm_fairTiledResidualOne_sq_le
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (D : StationaryModel) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ‖fairTiledResidualOne G hrange D U ν hν P‖ ^ 2 ≤
      ∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
        G U ν hν P 1 a 0) ^ 2 ∂(law D).prod (offsetLaw U) := by
  have h := norm_fairEnvironmentMarginal_apply_le D U
    (augmentedResidualZL2OfFiniteRange G hrange D U ν hν P 1 0)
  have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  exact hs.trans_eq (norm_augmentedResidualZL2OfFiniteRange_sq G hrange D U ν hν P 1 0)

/-- Translation covariance of the direct augmented potential in `L²`. -/
theorem fairJointTranslateL_augmentedTiledPotentialL2
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (z x : Lattice) :
    fairJointTranslateL D U z
        (augmentedTiledPotentialL2 G U ν hν P x
          (μ := (law D).prod (offsetLaw U))) =
      augmentedTiledPotentialL2 G U ν hν P (x + z)
        (μ := (law D).prod (offsetLaw U)) := by
  apply Lp.ext
  filter_upwards [coeFn_fairJointTranslateL D U z
      (augmentedTiledPotentialL2 G U ν hν P x
        (μ := (law D).prod (offsetLaw U))),
    coeFn_augmentedTiledPotentialL2 G U ν hν P (x + z)
      (μ := (law D).prod (offsetLaw U)),
    (measurePreserving_augmentedCellJointTranslate D U z).quasiMeasurePreserving.ae
      (coeFn_augmentedTiledPotentialL2 G U ν hν P x
        (μ := (law D).prod (offsetLaw U)))] with a htrans hright hleft
  rw [htrans]
  rw [hleft, hright]
  exact congrArg (fun r : ℝ => (r : ℂ)) (by
    simpa only [add_sub_cancel_right] using
      augmentedTiledPotentialValue_translate G U ν hν P z (x + z) a)

/-- The actual arrow-only trial has physical stationary covariance. -/
theorem translateL_fairTiledTrial
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (z : Lattice) :
    D.translateL z (fairTiledTrial G D U ν hν P) =
      fairEnvironmentMarginal D U
        (augmentedTiledPotentialL2 G U ν hν P z
          (μ := (law D).prod (offsetLaw U))) := by
  have h := fairEnvironmentMarginal_commute_translate D U z
    (augmentedTiledPotentialL2 G U ν hν P 0
      (μ := (law D).prod (offsetLaw U)))
  rw [fairJointTranslateL_augmentedTiledPotentialL2 G D U ν hν P z 0] at h
  simpa only [fairTiledTrial, zero_add] using h.symm

/-- Actual base-generator inverse-`H` residual estimate for the fair trial.
The displayed scaled-residual equation is a genuine remaining carrier input;
no such identity is inferred from finite-cell minimization alone. -/
theorem two_scaled_hMinusEnergy_fairTiledTrial_le
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (D : StationaryModel) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (xi : Axis → ℝ) {lambda : ℝ} (hlambda : 0 < lambda)
    (w : D.H)
    (hdecomp : D.scaledStreamResidual (2 * lambda) ν xi
        (fairTiledTrial G D U ν hν P) =
      ((2 * lambda : ℝ) : ℂ) • (fairTiledTrial G D U ν hν P) +
        ((ν : ℂ) • D.forwardDivergence
          (fairTiledResidualZero G hrange D U ν hν P)
          (fairTiledResidualOne G hrange D U ν hν P) + w)) :
    2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hMinusEnergy hlambda
        ((D.dissipativeSkewPair.scaleSymmetric ν hν.le).minus lambda
          (fairTiledTrial G D U ν hν P) - D.driftXi xi) ≤
      4 * lambda * (∫ a, augmentedTiledPotentialValue G U ν hν P a 0 ^ 2
        ∂(law D).prod (offsetLaw U)) +
      8 * ν * NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualCurrentSq
        D G U ν hν P +
      4 * D.scaledStreamDualEnergy hν.le
        (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda) w := by
  have hmain := D.two_scaled_hMinusEnergy_actualResidual_le_of_forwardCurrent
    hν hlambda xi (fairTiledTrial G D U ν hν P) w
    (fairTiledResidualZero G hrange D U ν hν P)
    (fairTiledResidualOne G hrange D U ν hν P) hdecomp
  have hu := norm_fairTiledTrial_sq_le G D U ν hν P
  have hz0 := norm_fairTiledResidualZero_sq_le G hrange D U ν hν P
  have hz1 := norm_fairTiledResidualOne_sq_le G hrange D U ν hν P
  change 2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hMinusEnergy hlambda
      ((D.dissipativeSkewPair.scaleSymmetric ν hν.le).minus lambda
        (fairTiledTrial G D U ν hν P) - D.driftXi xi) ≤ _
  calc
    _ ≤ 2 * (2 * lambda) * ‖fairTiledTrial G D U ν hν P‖ ^ 2 +
        8 * ν * (‖fairTiledResidualZero G hrange D U ν hν P‖ ^ 2 +
          ‖fairTiledResidualOne G hrange D U ν hν P‖ ^ 2) +
        4 * D.scaledStreamDualEnergy hν.le
          (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda) w := hmain
    _ ≤ _ := by
      unfold NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualCurrentSq
      nlinarith

end
end SquareIce.ComponentBandBridge.CumulativeFairBaseResponse


namespace SquareIce.ComponentBandBridge.CumulativeFairBaseResponse

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open ComponentNormalized RawCumulativePhysicalComparison RawCumulativeMeanCellCorrection
open RawCumulativeMeanCellDihedral CumulativeSameField CumulativeFixedPhaseCeliso
open SquareIce.CelisoDuality.AESaturatedSameField
open SquareIce.TorusLimit InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal
open InfiniteVolume.StationaryModel
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoReflection SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

local instance cumulativeBaseOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance cumulativeBaseJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- The aligned datum determined by the actual cumulative fair matrix. -/
noncomputable def cumulativeFairDatum
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν)
    (p : EuclideanSpace ℝ (Fin 2)) : Datum2 :=
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  let s := meanCellInverseFlux (fairPhaseMeanCellMatrix D G hNcell ν hν)
  FiniteCell.pair p (s • p)

/-- The actual base-space trial at the cumulative fair aligned datum. -/
noncomputable def cumulativeFairTrial
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν)
    (p : EuclideanSpace ℝ (Fin 2)) : D.H :=
  fairTiledTrial (cumulativeAugmentedFaceField D hfinite Ncut) D
    (squareRect Ncell hNcell) ν hν (cumulativeFairDatum D hfinite Ncut hNcell ν hν p)

/-- First cumulative fair residual in the actual nonperiodic base space. -/
noncomputable def cumulativeFairResidualZero
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν)
    (p : EuclideanSpace ℝ (Fin 2)) : D.H :=
  fairTiledResidualZero (cumulativeAugmentedFaceField D hfinite Ncut)
    (cumulativeNormalized_finiteRange D hfinite Ncut) D
    (squareRect Ncell hNcell) ν hν (cumulativeFairDatum D hfinite Ncut hNcell ν hν p)

/-- Second cumulative fair residual in the actual nonperiodic base space. -/
noncomputable def cumulativeFairResidualOne
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν)
    (p : EuclideanSpace ℝ (Fin 2)) : D.H :=
  fairTiledResidualOne (cumulativeAugmentedFaceField D hfinite Ncut)
    (cumulativeNormalized_finiteRange D hfinite Ncut) D
    (squareRect Ncell hNcell) ν hν (cumulativeFairDatum D hfinite Ncut hNcell ν hν p)

/-- Common-scale control of the actual base-generator residual by the full
cumulative fair-cell budget.  The two extra premises are deliberately the
literal base scaled-residual decomposition and the omitted-stream dual bound;
they are not discharged by the fixed-cell argument. -/
theorem two_scaled_hMinusEnergy_cumulativeFairTrial_le_commonScale
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut Ncell : ℕ) (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν)
    {lambda r B4 C2 N4 N2 : ℝ} (hlambda : 0 < lambda) (hr : 0 < r)
    (hs : 1 ≤ meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν))
    (hd1 : meanCellDefect (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) ≤ 1)
    (hscale : lambda * r ^ 2 *
      meanCellInverseFlux (fairPhaseMeanCellMatrix D
        (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) ^ 2 = 1)
    (hmr : (((squareRect Ncell hNcell).m : ℕ) : ℝ) = r)
    (hsquare : (squareRect Ncell hNcell).n = (squareRect Ncell hNcell).m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hN4 : (256 / ν) * (r * meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) * N4) ^ 2 ≤
      B4 * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
          (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) *
        meanCellDefect (fairPhaseMeanCellMatrix D
          (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) +
        (meanCellInverseFlux (fairPhaseMeanCellMatrix D
          (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν))⁻¹))
    (hN2 : 4 * (r * meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) * N2) ^ 2 ≤
      C2 * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
          (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) *
        meanCellDefect (fairPhaseMeanCellMatrix D
          (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) +
        (meanCellInverseFlux (fairPhaseMeanCellMatrix D
          (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν))⁻¹))
    (w : D.H)
    (hdecomp : D.scaledStreamResidual (2 * lambda) ν
        (fun i => (WithLp.fst (cumulativeFairDatum D hfinite Ncut hNcell ν hν p)).ofLp i)
        (cumulativeFairTrial D hfinite Ncut hNcell ν hν p) =
      ((2 * lambda : ℝ) : ℂ) • (cumulativeFairTrial D hfinite Ncut hNcell ν hν p) +
        ((ν : ℂ) • D.forwardDivergence
          (cumulativeFairResidualZero D hfinite Ncut hNcell ν hν p)
          (cumulativeFairResidualOne D hfinite Ncut hNcell ν hν p) + w))
    (hw : 4 * D.scaledStreamDualEnergy hν.le
        (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda) w ≤
      (8 * (((4 * Real.sqrt 2 * N4 *
        ‖augmentedTiledPotentialL4
          (cumulativeAugmentedFaceField D hfinite Ncut) (squareRect Ncell hNcell)
          ν hν (cumulativeFairDatum D hfinite Ncut hNcell ν hν p) 0
          (μ := (law D).prod (offsetLaw (squareRect Ncell hNcell)))‖) ^ 2) / ν) +
        8 * ((2 * lambda)⁻¹ * N2 ^ 2))) :
    let G := cumulativeAugmentedFaceField D hfinite Ncut
    let M := fairPhaseMeanCellMatrix D G hNcell ν hν
    let s := meanCellInverseFlux M
    let d := meanCellDefect M
    2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hMinusEnergy hlambda
        ((D.dissipativeSkewPair.scaleSymmetric ν hν.le).minus lambda
          (cumulativeFairTrial D hfinite Ncut hNcell ν hν p) -
        D.driftXi (fun i =>
          (WithLp.fst (cumulativeFairDatum D hfinite Ncut hNcell ν hν p)).ofLp i)) ≤
      (4 * (2 * ν⁻¹) + 8 +
        (4 * correctorGradientConstant ν G.bound) * B4 + C2) * (s * d + s⁻¹) := by
  dsimp only
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  let U := squareRect Ncell hNcell
  let P := cumulativeFairDatum D hfinite Ncut hNcell ν hν p
  let xi : Axis → ℝ := fun i => (WithLp.fst P).ofLp i
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite := by
    intro σ x
    exact cumulativeNormalized_finiteRange D hfinite Ncut σ x
  have hmain := two_scaled_hMinusEnergy_fairTiledTrial_le G hrange D U ν hν P xi
    hlambda w hdecomp
  have hbudget := cumulativeNormalized_fullDualResidual_le_commonScale
    D hfinite hreflect htrans hrev Ncut Ncell hNcell ν hν hlambda hr hs hd1
    hscale hmr hsquare p hp hN4 hN2
  dsimp only at hbudget
  change 2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hMinusEnergy hlambda
      ((D.dissipativeSkewPair.scaleSymmetric ν hν.le).minus lambda
        (fairTiledTrial G D U ν hν P) - D.driftXi xi) ≤ _
  calc
    _ ≤ 4 * lambda * (∫ a, augmentedTiledPotentialValue G U ν hν P a 0 ^ 2
        ∂(law D).prod (offsetLaw U)) +
        8 * ν * NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualCurrentSq
          D G U ν hν P +
        4 * D.scaledStreamDualEnergy hν.le
          (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda) w := hmain
    _ ≤ 4 * lambda * (∫ a, augmentedTiledPotentialValue G U ν hν P a 0 ^ 2
        ∂(law D).prod (offsetLaw U)) +
        (8 * ν * NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualCurrentSq
          D G U ν hν P +
        (8 * (((4 * Real.sqrt 2 * N4 *
          ‖augmentedTiledPotentialL4 G U ν hν P 0
            (μ := (law D).prod (offsetLaw U))‖) ^ 2) / ν) +
          8 * ((2 * lambda)⁻¹ * N2 ^ 2))) := by
      dsimp only [P, U, G] at hw ⊢
      nlinarith
    _ ≤ _ := hbudget

end
end SquareIce.ComponentBandBridge.CumulativeFairBaseResponse
