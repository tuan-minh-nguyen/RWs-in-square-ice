/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEChangingCellResidualDirectDefect
import SquareIce.Analysis.ConstantStreamCoarseResponse

/-!
# Constant-height shear comparison for the direct changing-cell defect

Adding a genuine constant stream to the literal local cell data is exactly the
constant-height gauge.  On quadratic responses it converts the augmented
observable at a datum to the original observable at the sheared datum.  The
shear preserves the potential/flux pairing, so the direct residual-defect
normalization is unchanged.  No law symmetrization or cell scalarity is used.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEChangingCellResidual.ConstantShear

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open FiniteCell.Perturbation FiniteCell.CellIsotropy
open FiniteCell.ConstantStreamResponse

noncomputable section

/-- Add an explicit constant height to a literal face observable.  The
probability law and environment are not changed. -/
def constantAugmentedObservable (c : ℝ) (H : FaceObservable) : FaceObservable :=
  fun x ω => H x ω + c

/-- The native `Datum2` form of the constant-height shear
`(p,q) ↦ (p,q-C_c p)`. -/
def shearDatum (c : ℝ) (P : Datum2) : Datum2 :=
  pair (WithLp.fst P)
    (WithLp.snd P - vectorOf (constantData c (planeOf (WithLp.fst P))))

@[simp] lemma fst_shearDatum (c : ℝ) (P : Datum2) :
    WithLp.fst (shearDatum c P) = WithLp.fst P := rfl

@[simp] lemma snd_shearDatum (c : ℝ) (P : Datum2) :
    WithLp.snd (shearDatum c P) =
      WithLp.snd P - vectorOf (constantData c (planeOf (WithLp.fst P))) := rfl

/-- The native shear agrees with the ordinary-coordinate perturbation API. -/
lemma shearDatum_eq_pairOf (c : ℝ) (P : Datum2) :
    shearDatum c P = pairOf (shear c (datumOf P)) := by
  apply pair_ext
  · simp [shearDatum, pairOf, datumOf]
  · simp only [snd_shearDatum, pairOf, shear, datumOf, withLp_snd_pair,
      LinearMap.coe_mk, AddHom.coe_mk]
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;> simp [vectorOf, planeOf]

/-- The constant shear correction is orthogonal to the potential datum. -/
lemma inner_potential_constantData (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ p (vectorOf (constantData c (planeOf p))) = 0 := by
  simp [vectorOf, planeOf, constantData, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- Shearing does not change the datum pairing occurring in the direct
`F-R` identity. -/
@[simp] lemma inner_shearDatum (c : ℝ) (P : Datum2) :
    inner ℝ (WithLp.fst (shearDatum c P)) (WithLp.snd (shearDatum c P)) =
      inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  rw [snd_shearDatum, inner_sub_right, fst_shearDatum,
    inner_potential_constantData, sub_zero]

lemma shearDatum_ne_zero {c : ℝ} {P : Datum2} (hP : P ≠ 0) :
    shearDatum c P ≠ 0 := by
  intro hzero
  apply hP
  have hp : WithLp.fst P = 0 := by
    have h := congrArg WithLp.fst hzero
    simpa using h
  have hq : WithLp.snd P = 0 := by
    have h := congrArg WithLp.snd hzero
    change WithLp.snd P - vectorOf (constantData c (planeOf (WithLp.fst P))) = 0 at h
    have hq' : WithLp.snd P =
        vectorOf (constantData c (planeOf (WithLp.fst P))) := sub_eq_zero.mp h
    rw [hp] at hq'
    calc
      WithLp.snd P = vectorOf (constantData c
        (planeOf (0 : EuclideanSpace ℝ (Fin 2)))) := hq'
      _ = 0 := by
        apply (WithLp.ext_iff 2).mpr
        funext i
        fin_cases i <;> simp [vectorOf, planeOf, constantData]
  exact pair_ext hp hq

/-- Exact cellwise `celgaug` comparison on the actual rectangular local map.
The left cell has the literal height `g+c`; the right cell retains `g`. -/
theorem cellCoarse_add_const_quadratic (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (c : ℝ) (P : Datum2) :
    inner ℝ P (CelisoDuality.cellCoarse U (fun x => g x + c) ν hν P) =
      inner ℝ (shearDatum c P)
        (CelisoDuality.cellCoarse U g ν hν (shearDatum c P)) := by
  calc
    _ = cellForm ν (Rect.streamOperator U (fun x => g x + c))
        (Rect.dataEmbedding U) (Rect.potZero U) (Rect.pot U) (datumOf P) := by
      rw [cellForm_eq_coarseQuadratic, pairOf_datumOf]
    _ = cellForm ν (Rect.streamOperator U g + Rect.streamOperator U (fun _ => c))
        (Rect.dataEmbedding U) (Rect.potZero U) (Rect.pot U) (datumOf P) := by
      rw [Rect.streamOperator_add]
    _ = cellForm ν (Rect.streamOperator U g) (Rect.dataEmbedding U)
        (Rect.potZero U) (Rect.pot U) (shear c (datumOf P)) := by
      exact celgaug ν (Rect.streamOperator U g) (Rect.streamOperator U (fun _ => c)) c
        (Rect.dataEmbedding U) (Rect.potZero U) (Rect.pot U)
        (Rect.streamOperator_const_map_potZero U c)
        (Rect.streamOperator_const_dataEmbedding U c) (datumOf P)
    _ = _ := by
      rw [cellForm_eq_coarseQuadratic, ← shearDatum_eq_pairOf]

/-- The same exact conversion for the literal observable cell response. -/
theorem observableCoarse_constantAugmented_quadratic
    (H : FaceObservable) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (θ : GridOffset U) (x : Lattice) (ω : Environment) (c : ℝ) (P : Datum2) :
    inner ℝ P (observableCoarse (constantAugmentedObservable c H) U ν hν θ x ω P) =
      inner ℝ (shearDatum c P)
        (observableCoarse H U ν hν θ x ω (shearDatum c P)) := by
  unfold observableCoarse
  exact cellCoarse_add_const_quadratic U
    (cellFaceData U θ x (fun y => H y ω)) ν hν c P

/-- Centre-response conversion on one fixed probability law.  No reflection,
transposition, reversal, or scalar-cell evaluation is assumed. -/
theorem centreResponse_constantAugmented_quadratic
    (μ : Measure Environment) (H : FaceObservable)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (c : ℝ) (P : Datum2) :
    centreResponse μ (constantAugmentedObservable c H) hN ν hν P P =
      centreResponse μ H hN ν hν (shearDatum c P) (shearDatum c P) := by
  unfold centreResponse
  simp_rw [observableCoarse_constantAugmented_quadratic]

/-- **Direct defect after exact constant-height conversion.**  The residual
is the original saturated actual-band residual at the sheared datum.  Its
upper bound is the fair-phase response of the explicitly constant-augmented
observable at the original datum.  The `-2*<p,q>` term is unchanged. -/
theorem augmentedResidualZ_shearDatum_sq_le_constantAugmented_phaseCentreResponse
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (c : ℝ) (P : Datum2) (i : Axis) (x : Lattice) :
    ν * (∫ a, (augmentedResidualZValue B (squareRect N hN) ν hν
        (shearDatum c P) i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
      (∫ σ, centreResponse D.π
        (constantAugmentedObservable c (phaseObservable B σ)) hN ν hν P P ∂phaseLaw) -
        2 * inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  calc
    _ ≤ (∫ σ, centreResponse D.π (phaseObservable B σ) hN ν hν
        (shearDatum c P) (shearDatum c P) ∂phaseLaw) -
        2 * inner ℝ (WithLp.fst (shearDatum c P)) (WithLp.snd (shearDatum c P)) :=
      augmentedResidualZ_sq_le_phaseCentreResponse B hs hN ν hν (shearDatum c P) i x
    _ = _ := by
      simp_rw [← centreResponse_constantAugmented_quadratic]
      rw [inner_shearDatum]

/-- Conditional scalar form of the preceding comparison.  The exact
phase-averaged evaluation remains an input: this theorem does not prove
`celiso`, original-law scalarity, or smallness in `d`. -/
theorem integral_augmentedResidualZ_shearDatum_sq_le_s_mul_d_div_two_of_constantAugmented_phaseCentreResponse_eq
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (hs : B.IsSeedSaturated) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (c : ℝ) {s d : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hceliso : (∫ σ, centreResponse D.π
      (constantAugmentedObservable c (phaseObservable B σ)) hN ν hν
      (FiniteCell.pair p (s • p)) (FiniteCell.pair p (s • p)) ∂phaseLaw) =
        2 * s + s * d / 2)
    (i : Axis) (x : Lattice) :
    ν * (∫ a, (augmentedResidualZValue B (squareRect N hN) ν hν
        (shearDatum c (FiniteCell.pair p (s • p))) i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ≤ s * d / 2 := by
  have hpq : inner ℝ (WithLp.fst (FiniteCell.pair p (s • p)))
      (WithLp.snd (FiniteCell.pair p (s • p))) = s := by
    change inner ℝ p (s • p) = s
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    ring
  have h := augmentedResidualZ_shearDatum_sq_le_constantAugmented_phaseCentreResponse
    B hs hN ν hν c (FiniteCell.pair p (s • p)) i x
  rw [hceliso, hpq] at h
  calc
    _ ≤ 2 * s + s * d / 2 - 2 * s := h
    _ = s * d / 2 := by ring

end
end SquareIce.CelisoDuality.AEChangingCellResidual.ConstantShear
