/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAugmentedBoundedDirectDualBudget

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Direct primal energy on the bounded augmented carrier

This module supplies the second-moment Poincare step which the direct `L⁴`
budget deliberately did not claim. The stationary tiled potential, the
zero-boundary cell potential, the checkerboard phase and the independent grid
offset are the original ones. The physical mass is retained as `2 * lambda`.
No finite-range replacement, changing-cell identity, response bound, or
infinite-cutoff statement is introduced.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

local instance directPrimalNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance directPrimalNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

local instance directPrimalOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

local instance directPrimalJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

private lemma integrable_augmentedTiledPotentialValue_sq_atPoints
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (X : GridOffset U → Lattice) :
    Integrable (fun a : Ω × GridOffset U =>
      augmentedTiledPotentialValue G U ν hν P a (X a.2) ^ 2)
      ((law D).prod (offsetLaw U)) := by
  classical
  have heq : (fun a : Ω × GridOffset U =>
      augmentedTiledPotentialValue G U ν hν P a (X a.2) ^ 2) =
      (fun a => ∑ θ : GridOffset U, if a.2 = θ then
        augmentedTiledPotentialValue G U ν hν P a (X θ) ^ 2 else 0) := by
    funext a
    simp
  have hm : Measurable (fun a : Ω × GridOffset U =>
      augmentedTiledPotentialValue G U ν hν P a (X a.2) ^ 2) := by
    rw [heq]
    apply Finset.measurable_sum
    intro θ _hθ
    have hs : MeasurableSet {a : Ω × GridOffset U | a.2 = θ} := by
      exact (measurableSet_singleton θ).preimage measurable_snd
    exact Measurable.ite hs
      ((measurable_augmentedTiledPotentialValue G U ν hν P (X θ)).pow_const 2)
      measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable
    ((augmentedLocalPotentialBound G U ν P) ^ 2)
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := norm_augmentedTiledPotentialValue_le G U ν hν P a (X a.2)
  rw [Real.norm_eq_abs] at h
  calc
    augmentedTiledPotentialValue G U ν hν P a (X a.2) ^ 2 =
        |augmentedTiledPotentialValue G U ν hν P a (X a.2)| ^ 2 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    _ ≤ augmentedLocalPotentialBound G U ν P ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma integral_directCovariant_atPoints
    (D : StationaryModel) (U : Rect)
    (A : (Ω × GridOffset U) → Lattice → ℝ)
    (hA : ∀ z a x, A (augmentedJointTranslate U z a) (x - z) = A a x)
    (X : GridOffset U → Lattice) (r : GridOffset U)
    (hr : ∀ θ, θ - offsetCast U (X θ) = r)
    (hInt : Integrable (fun a => A a (X a.2)) ((law D).prod (offsetLaw U))) :
    (∫ a, A a (X a.2) ∂(law D).prod (offsetLaw U)) =
      ∫ a, A (a, r) 0 ∂law D := by
  rw [integral_prod_symm _ hInt]
  have hi (θ : GridOffset U) :
      (∫ a, A (a, θ) (X θ) ∂law D) = ∫ a, A (a, r) 0 ∂law D := by
    calc
      (∫ a, A (a, θ) (X θ) ∂law D) =
          ∫ a, A (augTranslate (X θ) a, r) 0 ∂law D := by
        apply integral_congr_ae
        filter_upwards with a
        rw [← hA (X θ) (a, θ) (X θ)]
        simp only [sub_self, augmentedJointTranslate]
        rw [hr]
      _ = _ := by
        change (∫ x, (fun η : Ω => A (η, r) 0)
          ((augTranslateEquiv (X θ)) x) ∂law D) = _
        exact MeasurePreserving.integral_comp' (G := ℝ)
          (f := augTranslateEquiv (X θ)) (measurePreserving_augTranslate D _)
          (fun η : Ω => A (η, r) 0)
  change (∫ θ, ∫ a, A (a, θ) (X θ) ∂law D ∂offsetLaw U) = _
  rw [integral_congr_ae (ae_of_all _ hi), integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul]

private def directCovariantCellVertexForm (U : Rect)
    (A : (Ω × GridOffset U) → Lattice → ℝ) (a : Ω × GridOffset U) : ℝ :=
  (Rect.area U)⁻¹ * ∑ v : Rect.Vertex U,
    Rect.vertexWeight U v * A a (cellVertexPoint U a.2 v)

private lemma integral_directCovariantCellVertexForm
    (D : StationaryModel) (U : Rect)
    (A : (Ω × GridOffset U) → Lattice → ℝ)
    (hA : ∀ z a x, A (augmentedJointTranslate U z a) (x - z) = A a x)
    (hInt : ∀ X : GridOffset U → Lattice,
      Integrable (fun a => A a (X a.2)) ((law D).prod (offsetLaw U))) :
    (∫ a, directCovariantCellVertexForm U A a ∂(law D).prod (offsetLaw U)) =
      ∫ a, A a 0 ∂(law D).prod (offsetLaw U) := by
  have he (v : Rect.Vertex U) :
      (∫ a, A a (cellVertexPoint U a.2 v) ∂(law D).prod (offsetLaw U)) =
        ∫ a, A (a, FiniteRangeJointField.vertexResidue U v) 0 ∂law D := by
    exact integral_directCovariant_atPoints D U A hA
      (fun θ => cellVertexPoint U θ v) (FiniteRangeJointField.vertexResidue U v)
      (by
        intro θ
        rw [offsetCast_cellVertexPoint]
        dsimp [FiniteRangeJointField.vertexResidue]
        abel; simp)
      (hInt (fun θ => cellVertexPoint U θ v))
  unfold directCovariantCellVertexForm
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [integral_const_mul, he]
    rw [integral_prod_symm _ (hInt (fun _ => 0)), integral_offset_eq_area_inv_sum]
    congr 1
    let Φ : GridOffset U → ℝ := fun θ => ∫ a, A (a, θ) 0 ∂law D
    calc
      (∑ v : Rect.Vertex U, Rect.vertexWeight U v *
          Φ (FiniteRangeJointField.vertexResidue U v)) =
          ∑ r : ZMod U.m, ∑ s : ZMod U.n, Φ (-r, -s) :=
        FiniteRangeJointField.sum_vertexWeight_vertexResidue U Φ
      _ = ∑ θ : GridOffset U, Φ (-θ) :=
        (Fintype.sum_prod_type (fun θ : GridOffset U => Φ (-θ))).symm
      _ = ∑ θ : GridOffset U, Φ θ := Equiv.sum_comp (Equiv.neg (GridOffset U)) Φ
      _ = _ := Fintype.sum_prod_type Φ
  · intro v _hv
    exact (hInt (fun θ => cellVertexPoint U θ v)).const_mul _

private lemma directCovariantCellVertexForm_potential_sq
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (a : Ω × GridOffset U) :
    directCovariantCellVertexForm U (fun b x =>
      augmentedTiledPotentialValue G U ν hν P b x ^ 2) a =
      Rect.vertexInner U
        (localPotential U ν hν (augmentedCellFaceData G U a 0) P).1
        (localPotential U ν hν (augmentedCellFaceData G U a 0) P).1 := by
  unfold directCovariantCellVertexForm Rect.vertexInner
  congr 1
  apply Finset.sum_congr rfl
  intro v _hv
  dsimp only
  rw [augmentedTiledPotentialValue_cellVertexPoint]
  ring

/-- Exact stationary-offset formula for the literal second moment. -/
theorem integral_augmentedTiledPotential_sq
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, augmentedTiledPotentialValue G U ν hν P a 0 ^ 2
      ∂(law D).prod (offsetLaw U)) =
      ∫ a, Rect.vertexInner U
        (localPotential U ν hν (augmentedCellFaceData G U a 0) P).1
        (localPotential U ν hν (augmentedCellFaceData G U a 0) P).1
        ∂(law D).prod (offsetLaw U) := by
  let A : (Ω × GridOffset U) → Lattice → ℝ := fun a x =>
    augmentedTiledPotentialValue G U ν hν P a x ^ 2
  have hA : ∀ z a x, A (augmentedJointTranslate U z a) (x - z) = A a x := by
    intro z a x
    dsimp [A]
    rw [augmentedTiledPotentialValue_translate]
  have hInt : ∀ X : GridOffset U → Lattice,
      Integrable (fun a => A a (X a.2)) ((law D).prod (offsetLaw U)) := by
    intro X
    exact integrable_augmentedTiledPotentialValue_sq_atPoints D G U ν hν P X
  calc
    _ = ∫ a, directCovariantCellVertexForm U A a
        ∂(law D).prod (offsetLaw U) :=
      (integral_directCovariantCellVertexForm D U A hA hInt).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => directCovariantCellVertexForm_potential_sq G U ν hν P a)

end

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal


namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectDualBudget
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeTiledTrialU4
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

local instance directPrimalNeZeroM₂ (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance directPrimalNeZeroN₂ (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance directPrimalEdgeMeasurableSpace (U : Rect) :
    MeasurableSpace (Rect.EdgeField U) := borel _
local instance directPrimalEdgeBorelSpace (U : Rect) :
    BorelSpace (Rect.EdgeField U) := ⟨rfl⟩
local instance directPrimalPairMeasurableSpace (U : Rect) :
    MeasurableSpace (PairSpace (Rect.EdgeField U)) := borel _
local instance directPrimalPairBorelSpace (U : Rect) :
    BorelSpace (PairSpace (Rect.EdgeField U)) := ⟨rfl⟩
local instance directPrimalOffsetProbability₂ (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance directPrimalJointProbability₂ (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- The original zero-boundary corrector gradient has the exact constant-
competitor second-moment bound, for every datum and every bounded field. -/
theorem augmentedDirichletGradient_sq_le
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (a : Ω × GridOffset U) :
    ‖Rect.dirichletGradient U (localPotential U ν hν
      (augmentedCellFaceData G U a 0) P)‖ ^ 2 ≤
      correctorGradientConstant ν G.bound * ‖P‖ ^ 2 := by
  rw [dirichletGradient_localPotential_eq_celmassG]
  exact Rect.celmassG_norm_sq_le_correctorGradientConstant U _
    (abs_augmentedCellFaceData_le G U a 0) ν hν P

/-- Integrability of the literal cell-gradient energy on every finite law. -/
theorem integrable_augmentedDirichletGradient_sq
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    {μ : Measure (Ω × GridOffset U)} [IsFiniteMeasure μ]
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Integrable (fun a : Ω × GridOffset U =>
      ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) P)‖ ^ 2) μ := by
  have hm : Measurable (fun a : Ω × GridOffset U =>
      ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) P)‖ ^ 2) :=
    (continuous_norm.pow 2).measurable.comp
      (measurable_augmentedDirichletGradient G U ν hν P)
  apply Integrable.of_bound hm.aestronglyMeasurable
    (correctorGradientConstant ν G.bound * ‖P‖ ^ 2)
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact augmentedDirichletGradient_sq_le G U ν hν P a

/-- The missing second-moment Poincare estimate on the literal bounded
augmented carrier. Its constant is `U.m²`, with no area factor. -/
theorem integral_augmentedTiledPotential_sq_le_gradient
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, augmentedTiledPotentialValue G U ν hν P a 0 ^ 2
      ∂(law D).prod (offsetLaw U)) ≤
      (U.m : ℝ) ^ 2 *
        ∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData G U a 0) P)‖ ^ 2
          ∂(law D).prod (offsetLaw U) := by
  let A : (Ω × GridOffset U) → Lattice → ℝ := fun a x =>
    augmentedTiledPotentialValue G U ν hν P a x ^ 2
  have hInt : ∀ X : GridOffset U → Lattice,
      Integrable (fun a => A a (X a.2)) ((law D).prod (offsetLaw U)) := by
    intro X
    exact integrable_augmentedTiledPotentialValue_sq_atPoints D G U ν hν P X
  have hform : Integrable (fun a : Ω × GridOffset U =>
      (Rect.area U)⁻¹ * ∑ v : Rect.Vertex U, Rect.vertexWeight U v *
        augmentedTiledPotentialValue G U ν hν P a (cellVertexPoint U a.2 v) ^ 2)
      ((law D).prod (offsetLaw U)) := by
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro v _hv
    exact (hInt (fun θ => cellVertexPoint U θ v)).const_mul _
  have hiV : Integrable (fun a : Ω × GridOffset U =>
      Rect.vertexInner U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) P).1
        (localPotential U ν hν (augmentedCellFaceData G U a 0) P).1)
      ((law D).prod (offsetLaw U)) := by
    apply hform.congr
    exact ae_of_all _ (fun a =>
      directCovariantCellVertexForm_potential_sq G U ν hν P a)
  have hiG := integrable_augmentedDirichletGradient_sq G U
    (μ := (law D).prod (offsetLaw U)) ν hν P
  rw [integral_augmentedTiledPotential_sq, ← integral_const_mul]
  apply integral_mono hiV (hiG.const_mul _)
  intro a
  exact FiniteCell.Response.Grid.dirichlet_poincare_horizontal U
    (localPotential U ν hν (augmentedCellFaceData G U a 0) P)

/-- Twice the geometric massive energy of the direct tiled representative,
with physical mass `2 * lambda`, is bounded by its cell-gradient energy.
This is the bounded-field counterpart of the existing finite-range identity;
it is not a new infinite-volume `hEnergy` declaration. -/
theorem two_augmentedDirectPrimalEnergy_le_poincare_gradient
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) {lambda : ℝ} (hlambda : 0 < lambda) :
    2 * lambda * (∫ a, augmentedTiledPotentialValue G U ν hν P a 0 ^ 2
        ∂(law D).prod (offsetLaw U)) +
      ν * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) P)‖ ^ 2
        ∂(law D).prod (offsetLaw U)) ≤
    (2 * lambda * (U.m : ℝ) ^ 2 + ν) *
      (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) P)‖ ^ 2
        ∂(law D).prod (offsetLaw U)) := by
  have hp := integral_augmentedTiledPotential_sq_le_gradient D G U ν hν P
  calc
    _ ≤ 2 * lambda * ((U.m : ℝ) ^ 2 *
        (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData G U a 0) P)‖ ^ 2
          ∂(law D).prod (offsetLaw U))) +
        ν * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData G U a 0) P)‖ ^ 2
          ∂(law D).prod (offsetLaw U)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hp (by positivity)) le_rfl
    _ = _ := by ring

/-- At common scale, the cell-gradient estimate supplies the primal factor
`(2 + ν) * CG * s`, with the same mass and gradient conventions as the
finite-range `celmass2` comparison. -/
theorem two_augmentedDirectPrimalEnergy_le_commonScale_of_cellGradient
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s lambda r CG : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hs : 1 ≤ s)
    (hscale : lambda * r ^ 2 * s ^ 2 = 1) (hmr : (U.m : ℝ) = r)
    (P : Datum2)
    (hG : (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) P)‖ ^ 2
        ∂(law D).prod (offsetLaw U)) ≤ CG * s) :
    2 * lambda * (∫ a, augmentedTiledPotentialValue G U ν hν P a 0 ^ 2
        ∂(law D).prod (offsetLaw U)) +
      ν * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) P)‖ ^ 2
        ∂(law D).prod (offsetLaw U)) ≤
      (2 + ν) * (CG * s) := by
  let X := ∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
    (augmentedCellFaceData G U a 0) P)‖ ^ 2 ∂(law D).prod (offsetLaw U)
  have hprimal := two_augmentedDirectPrimalEnergy_le_poincare_gradient
    D G U ν hν P hlambda
  rw [hmr] at hprimal
  have hX0 : 0 ≤ X := integral_nonneg fun a => sq_nonneg _
  have hlr0 : 0 ≤ lambda * r ^ 2 := by positivity
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hlr : lambda * r ^ 2 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hs2 hlr0
    simpa only [mul_one, hscale] using hmul
  have hcoeff : 2 * lambda * r ^ 2 + ν ≤ 2 + ν := by nlinarith
  change 2 * lambda * (∫ a, augmentedTiledPotentialValue G U ν hν P a 0 ^ 2
      ∂(law D).prod (offsetLaw U)) + ν * X ≤ (2 + ν) * (CG * s)
  calc
    _ ≤ (2 * lambda * r ^ 2 + ν) * X := hprimal
    _ ≤ (2 + ν) * X := mul_le_mul_of_nonneg_right hcoeff hX0
    _ ≤ (2 + ν) * (CG * s) := mul_le_mul_of_nonneg_left hG (by positivity)

/-- The direct mass and omitted-stream budget with the constant U4-to-U2 mass
step removed. Poincare and the supplied cell-gradient estimate give the mass
contribution `4 * CG * (s*d+s⁻¹)`. The two dual terms retain their literal
N4/N2 data and exact `2 * lambda` inversion. -/
theorem augmentedDirect_mass_add_dualStream_le_commonScale_of_cellGradient
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d lambda r B4 C2 CG N4 N2 : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d)
    (hscale : lambda * r ^ 2 * s ^ 2 = 1)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (hCG : 0 ≤ CG)
    (hG : (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
        ∂(law D).prod (offsetLaw U)) ≤ CG * s)
    (hN4 : (256 / ν) * (r * s * N4) ^ 2 ≤ B4 * (s * d + s⁻¹))
    (hN2 : 4 * (r * s * N2) ^ 2 ≤ C2 * (s * d + s⁻¹)) :
    4 * lambda * (∫ a, augmentedTiledPotentialValue G U ν hν
        (FiniteCell.pair p (s • p)) a 0 ^ 2 ∂(law D).prod (offsetLaw U)) +
      (8 * (((4 * Real.sqrt 2 * N4 *
        ‖augmentedTiledPotentialL4 G U ν hν (FiniteCell.pair p (s • p)) 0
          (μ := (law D).prod (offsetLaw U))‖) ^ 2) / ν) +
        8 * ((2 * lambda)⁻¹ * N2 ^ 2)) ≤
    (4 * CG + (4 * correctorGradientConstant ν G.bound) * B4 + C2) *
      (s * d + s⁻¹) := by
  let P := FiniteCell.pair p (s • p)
  let u2 := ∫ a, augmentedTiledPotentialValue G U ν hν P a 0 ^ 2
    ∂(law D).prod (offsetLaw U)
  let g := ∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
    (augmentedCellFaceData G U a 0) P)‖ ^ 2 ∂(law D).prod (offsetLaw U)
  let T := s * d + s⁻¹
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hsinv : 0 ≤ s⁻¹ := inv_nonneg.mpr hs0.le
  have hsd : 0 ≤ s * d := mul_nonneg hs0.le hd
  have hsinvT : s⁻¹ ≤ T := by dsimp [T]; linarith
  have hp2 := integral_augmentedTiledPotential_sq_le_gradient D G U ν hν P
  rw [hmr] at hp2
  have hu2 : u2 ≤ r ^ 2 * g := hp2
  have hmassScale : 4 * lambda * (r ^ 2 * g) = 4 * (g / s) / s := by
    have h := celmass2_cell_common_scale (lambda := lambda) (r := r) (s := s)
      (g := g) hscale
    linear_combination 2 * h
  have hgratio : g / s ≤ CG := (div_le_iff₀ hs0).2 hG
  have hmass : 4 * lambda * u2 ≤ 4 * CG * T := by
    calc
      4 * lambda * u2 ≤ 4 * lambda * (r ^ 2 * g) := by
        exact mul_le_mul_of_nonneg_left hu2 (by positivity)
      _ = 4 * (g / s) / s := hmassScale
      _ = 4 * (g / s) * s⁻¹ := by ring
      _ ≤ 4 * CG * s⁻¹ := by gcongr
      _ ≤ 4 * CG * T :=
        mul_le_mul_of_nonneg_left hsinvT (mul_nonneg (by norm_num) hCG)
  have hdual := augmentedDirect_dualStream_le_commonScale
    D G U ν hν hr hs hscale hmr hsquare p hp hN4 hN2
  change 4 * lambda * u2 + _ ≤ _
  calc
    _ ≤ 4 * CG * T +
        ((4 * correctorGradientConstant ν G.bound) * B4 + C2) * T :=
      add_le_add hmass hdual
    _ = _ := by ring

end

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal

#check @directPrimalNeZeroM
#check @directPrimalNeZeroN
#check @directPrimalOffsetProbability
#check @directPrimalJointProbability
#check @integrable_augmentedTiledPotentialValue_sq_atPoints
#check @integral_directCovariant_atPoints
#check @directCovariantCellVertexForm
#check @integral_directCovariantCellVertexForm
#check @directCovariantCellVertexForm_potential_sq
#check @integral_augmentedTiledPotential_sq
#check @directPrimalNeZeroM₂
#check @directPrimalNeZeroN₂
#check @directPrimalEdgeMeasurableSpace
#check @directPrimalEdgeBorelSpace
#check @directPrimalPairMeasurableSpace
#check @directPrimalPairBorelSpace
#check @directPrimalOffsetProbability₂
#check @directPrimalJointProbability₂
#check @augmentedDirichletGradient_sq_le
#check @integrable_augmentedDirichletGradient_sq
#check @integral_augmentedTiledPotential_sq_le_gradient
#check @two_augmentedDirectPrimalEnergy_le_poincare_gradient
#check @two_augmentedDirectPrimalEnergy_le_commonScale_of_cellGradient
#check @augmentedDirect_mass_add_dualStream_le_commonScale_of_cellGradient

#print axioms directPrimalNeZeroM
#print axioms directPrimalNeZeroN
#print axioms directPrimalOffsetProbability
#print axioms directPrimalJointProbability
#print axioms integrable_augmentedTiledPotentialValue_sq_atPoints
#print axioms integral_directCovariant_atPoints
#print axioms directCovariantCellVertexForm
#print axioms integral_directCovariantCellVertexForm
#print axioms directCovariantCellVertexForm_potential_sq
#print axioms integral_augmentedTiledPotential_sq
#print axioms directPrimalNeZeroM₂
#print axioms directPrimalNeZeroN₂
#print axioms directPrimalEdgeMeasurableSpace
#print axioms directPrimalEdgeBorelSpace
#print axioms directPrimalPairMeasurableSpace
#print axioms directPrimalPairBorelSpace
#print axioms directPrimalOffsetProbability₂
#print axioms directPrimalJointProbability₂
#print axioms augmentedDirichletGradient_sq_le
#print axioms integrable_augmentedDirichletGradient_sq
#print axioms integral_augmentedTiledPotential_sq_le_gradient
#print axioms two_augmentedDirectPrimalEnergy_le_poincare_gradient
#print axioms two_augmentedDirectPrimalEnergy_le_commonScale_of_cellGradient
#print axioms augmentedDirect_mass_add_dualStream_le_commonScale_of_cellGradient
