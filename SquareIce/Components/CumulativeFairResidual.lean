/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFixedPhaseCeliso
import SquareIce.Components.AEChangingCellResidualDirectDefect
import SquareIce.Components.AESaturatedFairCelener
import SquareIce.InfiniteVolume.NativeAugmentedDirectResidualObstruction

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option autoImplicit false

/-!
# Fixed-cutoff cumulative fair-phase residual statistics

This file transports the fixed-phase cumulative `celiso` evaluation to the
full environment/fair-phase/offset law and uses the exact area-uniform glued
residual on that same carrier.  The cumulative field is not packaged as a new
band and no base-generator response comparison is asserted.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.CumulativeFairResidual

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open ComponentNormalized RawCumulativePhysicalComparison RawCumulativeMeanCellCorrection
open RawCumulativeMeanCellDihedral
open CumulativeSameField CumulativeFixedPhaseCeliso
open SquareIce.CelisoDuality.AESaturatedSameField
open SquareIce.TorusLimit InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoReflection SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

local instance cumulativeFairNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance cumulativeFairNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance cumulativeFairOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance cumulativeFairJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- A fixed phase, offset and anchor of a bounded augmented field whose
scalar phase sections have finite range.  This is the actual cell restriction,
not a replacement field. -/
noncomputable def phaseCellDataFixedMapOfFiniteRange
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice) :
    FiniteRangeMap Environment (Rect.Face U → ℝ) where
  toFun ω := augmentedCellFaceData G U ((ω, σ), θ) x
  measurable_toFun := by
    apply measurable_pi_lambda
    intro f
    change Measurable (fun ω => G.toFun (ω, σ)
      (cellAnchor U θ x + (((f.1.val : ℤ), (f.2.val : ℤ)))))
    exact (G.measurable_toFun _).comp (measurable_id.prodMk measurable_const)
  finite_range := by
    let t : Rect.Face U → Set ℝ := fun f => Set.range (fun ω =>
      G.toFun (ω, σ) (cellAnchor U θ x + (((f.1.val : ℤ), (f.2.val : ℤ)))))
    apply (Set.Finite.pi (t := t) (fun f => hrange σ _)).subset
    rintro _ ⟨ω, rfl⟩
    intro f _hf
    exact ⟨ω, rfl⟩

/-- The corresponding jointly offset-varying fixed-phase cell map. -/
noncomputable def phaseJointCellDataMapOfFiniteRange
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (σ : Phase) (U : Rect) (x : Lattice) :
    FiniteRangeMap (Environment × GridOffset U) (Rect.Face U → ℝ) where
  toFun a := fixedPhaseCellFaceData G σ U a x
  measurable_toFun := by
    apply measurable_pi_lambda
    intro f
    exact (measurable_pi_apply f).comp
      ((measurable_augmentedCellFaceData_joint G U x).comp
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
  finite_range := by
    let t : GridOffset U → Set (Rect.Face U → ℝ) := fun θ =>
      Set.range (phaseCellDataFixedMapOfFiniteRange G hrange σ U θ x).toFun
    apply (Set.Finite.biUnion (s := Set.univ) Set.finite_univ (t := t)
      (fun θ _ => (phaseCellDataFixedMapOfFiniteRange G hrange σ U θ x).finite_range)).subset
    rintro g ⟨⟨ω, θ⟩, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_univ, exists_const]
    exact ⟨θ, ω, rfl⟩

/-- Fixed-offset full fair-phase cell data, with finite range obtained from
all (two) scalar phase sections. -/
noncomputable def augmentedCellDataFixedMapOfFiniteRange
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (θ : GridOffset U) (x : Lattice) :
    FiniteRangeMap Ω (Rect.Face U → ℝ) where
  toFun a := augmentedCellFaceData G U (a, θ) x
  measurable_toFun := by
    apply measurable_from_prod_countable_left
    intro σ
    exact (phaseCellDataFixedMapOfFiniteRange G hrange σ U θ x).measurable_toFun
  finite_range := by
    let t : Phase → Set (Rect.Face U → ℝ) := fun σ =>
      Set.range (phaseCellDataFixedMapOfFiniteRange G hrange σ U θ x).toFun
    apply (Set.Finite.biUnion (s := Set.univ) Set.finite_univ (t := t)
      (fun σ _ => (phaseCellDataFixedMapOfFiniteRange G hrange σ U θ x).finite_range)).subset
    rintro g ⟨⟨ω, σ⟩, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_univ, exists_const]
    exact ⟨σ, ω, rfl⟩

/-- Full fair-phase and independent-offset cell data for the same field. -/
noncomputable def augmentedJointCellDataMapOfFiniteRange
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (x : Lattice) :
    FiniteRangeMap (Ω × GridOffset U) (Rect.Face U → ℝ) where
  toFun a := augmentedCellFaceData G U a x
  measurable_toFun := by
    apply measurable_from_prod_countable_left
    intro θ
    exact (augmentedCellDataFixedMapOfFiniteRange G hrange U θ x).measurable_toFun
  finite_range := by
    let t : GridOffset U → Set (Rect.Face U → ℝ) := fun θ =>
      Set.range (augmentedCellDataFixedMapOfFiniteRange G hrange U θ x).toFun
    apply (Set.Finite.biUnion (s := Set.univ) Set.finite_univ (t := t)
      (fun θ _ => (augmentedCellDataFixedMapOfFiniteRange G hrange U θ x).finite_range)).subset
    rintro g ⟨a, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_univ, exists_const]
    exact ⟨a.2, a.1, rfl⟩

@[simp] theorem phaseJointCellDataMapOfFiniteRange_apply
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (σ : Phase) (U : Rect) (x : Lattice) (a : Environment × GridOffset U) :
    (phaseJointCellDataMapOfFiniteRange G hrange σ U x).toFun a =
      fixedPhaseCellFaceData G σ U a x := rfl

@[simp] theorem augmentedJointCellDataMapOfFiniteRange_apply
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (x : Lattice) (a : Ω × GridOffset U) :
    (augmentedJointCellDataMapOfFiniteRange G hrange U x).toFun a =
      augmentedCellFaceData G U a x := rfl

/-- At every fixed offset, a full fair-phase cell observable has the same law
at every anchor.  Odd anchors alter the actual checkerboard phase. -/
theorem integral_augmentedCellObservable_fixedOffset
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (Φ : (Rect.Face U → ℝ) → ℝ) (θ : GridOffset U) (x : Lattice) :
    (∫ a, Φ (augmentedCellFaceData G U (a, θ) x) ∂law D) =
      ∫ a, Φ (augmentedCellFaceData G U (a, 0) 0) ∂law D := by
  let z : Lattice := cellAnchor U θ x
  have hz : offsetCast U z = θ := offsetCast_cellAnchor U θ x
  have hz1 : localCoordinate θ.1 z.1 = 0 := by
    have h := congrArg Prod.fst hz
    change localCoordinate θ.1 z.1 = 0
    unfold localCoordinate
    rw [show (z.1 : ZMod U.m) = θ.1 from h]
    simp
  have hz2 : localCoordinate θ.2 z.2 = 0 := by
    have h := congrArg Prod.snd hz
    change localCoordinate θ.2 z.2 = 0
    unfold localCoordinate
    rw [show (z.2 : ZMod U.n) = θ.2 from h]
    simp
  have hzz : cellAnchor U θ z = z := by
    apply Prod.ext <;> simp [cellAnchor, hz1, hz2]
  have hanchor : cellAnchor U θ x = cellAnchor U θ z := hzz.symm
  have hcell (a : Ω) :
      augmentedCellFaceData G U (a, θ) x = augmentedCellFaceData G U (a, θ) z := by
    exact cellFaceData_of_anchor_eq U θ x z (G.toFun a) hanchor
  have htrans (a : Ω) :
      augmentedCellFaceData G U (a, θ) z =
        augmentedCellFaceData G U (augTranslate z a, 0) 0 := by
    have h := augmentedCellFaceData_translate G U z z (a, θ)
    simp only [sub_self] at h
    change augmentedCellFaceData G U (augTranslate z a, θ - offsetCast U z) 0 = _ at h
    rw [hz] at h
    simpa using h.symm
  calc
    (∫ a, Φ (augmentedCellFaceData G U (a, θ) x) ∂law D) =
        ∫ a, Φ (augmentedCellFaceData G U (a, θ) z) ∂law D := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => congrArg Φ (hcell a))
    _ = ∫ a, Φ (augmentedCellFaceData G U (augTranslate z a, 0) 0) ∂law D := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => congrArg Φ (htrans a))
    _ = ∫ a, Φ (augmentedCellFaceData G U (a, 0) 0) ∂law D := by
      exact MeasurePreserving.integral_comp' (G := ℝ) (f := augTranslateEquiv z)
        (measurePreserving_augTranslate D z)
        (fun a => Φ (augmentedCellFaceData G U (a, 0) 0))

/-- Fubini for an arbitrary observable of the actual origin cell on the full
fair-phase/environment/offset law. -/
theorem integral_augmentedCellObservable_eq_phase_integral_of_finiteRange
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Rect.Face U → ℝ) → ℝ) :
    (∫ a, Φ (augmentedCellFaceData G U a 0)
      ∂(law D).prod (offsetLaw U)) =
      ∫ σ, ∫ a, Φ ((phaseJointCellDataMapOfFiniteRange G hrange σ U 0).toFun a)
        ∂D.π.prod (offsetLaw U) ∂phaseLaw := by
  let f : Ω × GridOffset U → ℝ := fun a =>
    Φ (augmentedCellFaceData G U a 0)
  have hi : Integrable f ((law D).prod (offsetLaw U)) :=
    (augmentedJointCellDataMapOfFiniteRange G hrange U 0).integrable_comp Φ
  change (∫ a, f a ∂(law D).prod (offsetLaw U)) = _
  rw [integral_prod f hi, integral_prod_symm _ hi.integral_prod_left]
  apply integral_congr_ae
  exact ae_of_all _ (fun σ =>
    (integral_prod _ ((phaseJointCellDataMapOfFiniteRange G hrange σ U 0).integrable_comp
      Φ)).symm)

/-- Exact phase decomposition of the minimizing-gradient/residual difference. -/
theorem nu_mul_integral_augmentedLocalDifference_eq_phase_of_finiteRange
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ν * (∫ a, ‖localDifference (squareRect N hN) ν hν
        (augmentedCellFaceData G (squareRect N hN) a 0) P‖ ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) =
    ∫ σ, ν * localDifferenceMoment (squareRect N hN)
      (phaseJointCellDataMapOfFiniteRange G hrange σ (squareRect N hN) 0)
      (D.π.prod (offsetLaw (squareRect N hN))) ν hν P ∂phaseLaw := by
  rw [integral_const_mul]
  congr 1
  exact integral_augmentedCellObservable_eq_phase_integral_of_finiteRange
    D G hrange (squareRect N hN)
    (fun g => ‖localGradient (squareRect N hN) ν hν g P -
      localResidual (squareRect N hN) ν hν g P‖ ^ 2)

/-- Scalar local-difference defect on each fixed phase, written without a
common cross-phase scale or defect. -/
theorem nu_mul_phaseLocalDifference_eq_sub_of_finiteRange
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    {s d : ℝ} (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (σ : Phase)
    (hceliso : centreResponse D.π (fixedPhaseObservable G σ) hN ν hν
      (FiniteCell.pair p (s • p)) (FiniteCell.pair p (s • p)) = 2 * s + s * d / 2) :
    ν * localDifferenceMoment (squareRect N hN)
      (phaseJointCellDataMapOfFiniteRange G hrange σ (squareRect N hN) 0)
      (D.π.prod (offsetLaw (squareRect N hN))) ν hν (FiniteCell.pair p (s • p)) =
      s * d / 2 := by
  rw [localDifference_moment_eq]
  simp only [phaseJointCellDataMapOfFiniteRange_apply]
  rw [← centreResponse_fixedPhase_eq_joint G σ hN ν hν]
  have hpq : inner ℝ (WithLp.fst (FiniteCell.pair p (s • p)))
      (WithLp.snd (FiniteCell.pair p (s • p))) = s := by
    change inner ℝ p (s • p) = s
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    ring
  rw [hceliso, hpq]
  ring

/-- Exact horizontal incidence averaging on the full fair-phase law. -/
theorem integral_augmented_horizontalCellIncidence_of_finiteRange
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Rect.Face U → ℝ) → Rect.HEdge U → ℝ) (x : Lattice)
    (hi : Integrable (fun a : Ω × GridOffset U =>
      Rect.coordWeight U.n (gridHEdge U a.2 x).2 *
          Φ (augmentedCellFaceData G U a x) (gridHEdge U a.2 x) +
        (if localCoordinate (N := U.n) a.2.2 x.2 = 0 then
          Rect.coordWeight U.n (cellTopHEdge U a.2 x).2 *
            Φ (augmentedCellFaceData G U a (x - step 1)) (cellTopHEdge U a.2 x)
        else 0)) ((law D).prod (offsetLaw U))) :
    (∫ a, (Rect.coordWeight U.n (gridHEdge U a.2 x).2 *
          Φ (augmentedCellFaceData G U a x) (gridHEdge U a.2 x) +
        (if localCoordinate (N := U.n) a.2.2 x.2 = 0 then
          Rect.coordWeight U.n (cellTopHEdge U a.2 x).2 *
            Φ (augmentedCellFaceData G U a (x - step 1)) (cellTopHEdge U a.2 x)
        else 0)) ∂(law D).prod (offsetLaw U)) =
      (Rect.area U)⁻¹ * ∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
        (∫ a, Φ (augmentedCellFaceData G U (a, 0) 0) e ∂law D) := by
  let Ψ : Rect.HEdge U → ℝ := fun e =>
    ∫ a, Φ (augmentedCellFaceData G U (a, 0) 0) e ∂law D
  have hθ (θ : GridOffset U) :
      (∫ a, (Rect.coordWeight U.n (gridHEdge U θ x).2 *
          Φ (augmentedCellFaceData G U (a, θ) x) (gridHEdge U θ x) +
        (if localCoordinate (N := U.n) θ.2 x.2 = 0 then
          Rect.coordWeight U.n (cellTopHEdge U θ x).2 *
            Φ (augmentedCellFaceData G U (a, θ) (x - step 1)) (cellTopHEdge U θ x)
        else 0)) ∂law D) =
      Rect.coordWeight U.n (gridHEdge U θ x).2 * Ψ (gridHEdge U θ x) +
        (if localCoordinate (N := U.n) θ.2 x.2 = 0 then
          Rect.coordWeight U.n (cellTopHEdge U θ x).2 * Ψ (cellTopHEdge U θ x)
        else 0) := by
    have hiC : Integrable (fun a => Φ (augmentedCellFaceData G U (a, θ) x)
        (gridHEdge U θ x)) (law D) :=
      (augmentedCellDataFixedMapOfFiniteRange G hrange U θ x).integrable_comp
        (fun g => Φ g (gridHEdge U θ x))
    have hiP : Integrable (fun a => Φ (augmentedCellFaceData G U (a, θ) (x - step 1))
        (cellTopHEdge U θ x)) (law D) :=
      (augmentedCellDataFixedMapOfFiniteRange G hrange U θ (x - step 1)).integrable_comp
        (fun g => Φ g (cellTopHEdge U θ x))
    by_cases hb : localCoordinate (N := U.n) θ.2 x.2 = 0
    · simp only [hb, if_pos]
      rw [integral_add (hiC.const_mul _) (hiP.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_augmentedCellObservable_fixedOffset D G U
          (fun g => Φ g (gridHEdge U θ x)) θ x,
        integral_augmentedCellObservable_fixedOffset D G U
          (fun g => Φ g (cellTopHEdge U θ x)) θ (x - step 1)]
    · simp only [hb, if_false, add_zero]
      rw [integral_const_mul,
        integral_augmentedCellObservable_fixedOffset D G U
          (fun g => Φ g (gridHEdge U θ x)) θ x]
  rw [integral_prod_symm _ hi, integral_offset_eq_area_inv_sum]
  simp_rw [hθ]
  congr 1
  simpa only [Fintype.sum_prod_type] using
    AreaUniformBookkeeping.sum_horizontal_incidence U x Ψ

/-- Exact vertical incidence averaging on the same law, with the same
boundary-weight convention. -/
theorem integral_augmented_verticalCellIncidence_of_finiteRange
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Rect.Face U → ℝ) → Rect.VEdge U → ℝ) (x : Lattice)
    (hi : Integrable (fun a : Ω × GridOffset U =>
      Rect.coordWeight U.m (gridVEdge U a.2 x).1 *
          Φ (augmentedCellFaceData G U a x) (gridVEdge U a.2 x) +
        (if localCoordinate (N := U.m) a.2.1 x.1 = 0 then
          Rect.coordWeight U.m (cellRightVEdge U a.2 x).1 *
            Φ (augmentedCellFaceData G U a (x - step 0)) (cellRightVEdge U a.2 x)
        else 0)) ((law D).prod (offsetLaw U))) :
    (∫ a, (Rect.coordWeight U.m (gridVEdge U a.2 x).1 *
          Φ (augmentedCellFaceData G U a x) (gridVEdge U a.2 x) +
        (if localCoordinate (N := U.m) a.2.1 x.1 = 0 then
          Rect.coordWeight U.m (cellRightVEdge U a.2 x).1 *
            Φ (augmentedCellFaceData G U a (x - step 0)) (cellRightVEdge U a.2 x)
        else 0)) ∂(law D).prod (offsetLaw U)) =
      (Rect.area U)⁻¹ * ∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
        (∫ a, Φ (augmentedCellFaceData G U (a, 0) 0) e ∂law D) := by
  let Ψ : Rect.VEdge U → ℝ := fun e =>
    ∫ a, Φ (augmentedCellFaceData G U (a, 0) 0) e ∂law D
  have hθ (θ : GridOffset U) :
      (∫ a, (Rect.coordWeight U.m (gridVEdge U θ x).1 *
          Φ (augmentedCellFaceData G U (a, θ) x) (gridVEdge U θ x) +
        (if localCoordinate (N := U.m) θ.1 x.1 = 0 then
          Rect.coordWeight U.m (cellRightVEdge U θ x).1 *
            Φ (augmentedCellFaceData G U (a, θ) (x - step 0)) (cellRightVEdge U θ x)
        else 0)) ∂law D) =
      Rect.coordWeight U.m (gridVEdge U θ x).1 * Ψ (gridVEdge U θ x) +
        (if localCoordinate (N := U.m) θ.1 x.1 = 0 then
          Rect.coordWeight U.m (cellRightVEdge U θ x).1 * Ψ (cellRightVEdge U θ x)
        else 0) := by
    have hiC : Integrable (fun a => Φ (augmentedCellFaceData G U (a, θ) x)
        (gridVEdge U θ x)) (law D) :=
      (augmentedCellDataFixedMapOfFiniteRange G hrange U θ x).integrable_comp
        (fun g => Φ g (gridVEdge U θ x))
    have hiP : Integrable (fun a => Φ (augmentedCellFaceData G U (a, θ) (x - step 0))
        (cellRightVEdge U θ x)) (law D) :=
      (augmentedCellDataFixedMapOfFiniteRange G hrange U θ (x - step 0)).integrable_comp
        (fun g => Φ g (cellRightVEdge U θ x))
    by_cases hb : localCoordinate (N := U.m) θ.1 x.1 = 0
    · simp only [hb, if_pos]
      rw [integral_add (hiC.const_mul _) (hiP.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_augmentedCellObservable_fixedOffset D G U
          (fun g => Φ g (gridVEdge U θ x)) θ x,
        integral_augmentedCellObservable_fixedOffset D G U
          (fun g => Φ g (cellRightVEdge U θ x)) θ (x - step 0)]
    · simp only [hb, if_false, add_zero]
      rw [integral_const_mul,
        integral_augmentedCellObservable_fixedOffset D G U
          (fun g => Φ g (gridVEdge U θ x)) θ x]
  rw [integral_prod_symm _ hi, integral_offset_eq_area_inv_sum]
  simp_rw [hθ]
  congr 1
  simpa only [Fintype.sum_prod_type] using
    AreaUniformBookkeeping.sum_vertical_incidence U x Ψ

/-- A zero-anchor full-law cell observable equals its zero-offset fair-phase
section; offset averaging inserts no extra factor. -/
theorem integral_augmentedCellObservable_atZero_eq_fixedOffset
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (Φ : (Rect.Face U → ℝ) → ℝ) :
    (∫ a, Φ (augmentedCellFaceData G U a 0) ∂(law D).prod (offsetLaw U)) =
      ∫ a, Φ (augmentedCellFaceData G U (a, 0) 0) ∂law D := by
  have hi : Integrable (fun a => Φ (augmentedCellFaceData G U a 0))
      ((law D).prod (offsetLaw U)) :=
    (augmentedJointCellDataMapOfFiniteRange G hrange U 0).integrable_comp Φ
  rw [integral_prod_symm _ hi]
  simp_rw [integral_augmentedCellObservable_fixedOffset D G U Φ]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul]

/-- Two local cell configurations at arbitrary anchors of the same bounded
augmented field. -/
noncomputable def augmentedCellPairMapOfFiniteRange
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (y x : Lattice) : FiniteRangeMap (Ω × GridOffset U)
      ((Rect.Face U → ℝ) × (Rect.Face U → ℝ)) where
  toFun a := (augmentedCellFaceData G U a x, augmentedCellFaceData G U a y)
  measurable_toFun :=
    (augmentedJointCellDataMapOfFiniteRange G hrange U x).measurable_toFun.prodMk
      (augmentedJointCellDataMapOfFiniteRange G hrange U y).measurable_toFun
  finite_range := ((augmentedJointCellDataMapOfFiniteRange G hrange U x).finite_range.prod
    (augmentedJointCellDataMapOfFiniteRange G hrange U y).finite_range).subset (by
      rintro g ⟨a, rfl⟩
      exact ⟨⟨a, rfl⟩, ⟨a, rfl⟩⟩)

/-- The physical residual as a finite-range function of its two incident
actual cell configurations. -/
noncomputable def augmentedResidualZFiniteMapOfFiniteRange
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    FiniteRangeMap (Ω × GridOffset U) ℝ :=
  (augmentedCellPairMapOfFiniteRange G hrange U (transversePredecessor i x) x).prodSnd.map
    (fun gθ => incidentGluedResidualData U ν hν P i gθ.2 x gθ.1)

@[simp] theorem augmentedResidualZFiniteMapOfFiniteRange_apply
    (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice)
    (a : Ω × GridOffset U) :
    (augmentedResidualZFiniteMapOfFiniteRange G hrange U ν hν P i x).toFun a =
      NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
        G U ν hν P i a x := by
  fin_cases i <;>
    dsimp only [augmentedResidualZFiniteMapOfFiniteRange, transversePredecessor,
      FiniteRangeMap.map, FiniteRangeMap.prodSnd, augmentedCellPairMapOfFiniteRange,
      incidentGluedResidualData] <;>
    unfold NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue <;>
    rw [tiledResidualZData_eq_gluedCellData] <;> rfl

/-- Integrability of the literal physical residual square. -/
lemma integrable_augmentedResidualZValue_sq_of_finiteRange
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    Integrable (fun a =>
      (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
        G U ν hν P i a x) ^ 2) ((law D).prod (offsetLaw U)) := by
  have hi := (augmentedResidualZFiniteMapOfFiniteRange G hrange U ν hν P i x).integrable_comp
    (μ := (law D).prod (offsetLaw U)) (fun z : ℝ => z ^ 2)
  simpa only [augmentedResidualZFiniteMapOfFiniteRange_apply] using hi

/-- Area-uniform horizontal residual estimate on the bounded augmented
carrier.  Both incident cells and their exact seam weights are retained. -/
theorem integral_augmentedResidualZ_zero_sq_le_localDifference_of_finiteRange
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    (∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
      G U ν hν P 0 a x) ^ 2 ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, ‖localDifference U ν hν (augmentedCellFaceData G U a 0) P‖ ^ 2
        ∂(law D).prod (offsetLaw U) := by
  have hiZ := integrable_augmentedResidualZValue_sq_of_finiteRange
    D G hrange U ν hν P 0 x
  have hiC := ((augmentedJointCellDataMapOfFiniteRange G hrange U x).prodSnd).integrable_comp
    (μ := (law D).prod (offsetLaw U)) (fun gθ =>
      Rect.coordWeight U.n (gridHEdge U gθ.2 x).2 *
        (localDifference U ν hν gθ.1 P (Sum.inl (gridHEdge U gθ.2 x))) ^ 2)
  have hiP := ((augmentedJointCellDataMapOfFiniteRange G hrange U (x - step 1)).prodSnd).integrable_comp
    (μ := (law D).prod (offsetLaw U)) (fun gθ =>
      if localCoordinate gθ.2.2 x.2 = 0 then
        Rect.coordWeight U.n (cellTopHEdge U gθ.2 x).2 *
          (localDifference U ν hν gθ.1 P (Sum.inl (cellTopHEdge U gθ.2 x))) ^ 2
      else 0)
  have hiI : Integrable (fun a : Ω × GridOffset U =>
      tiledIncidentZeroSqData U ν hν P (G.toFun a.1) a.2 x)
      ((law D).prod (offsetLaw U)) := by
    exact hiC.add hiP
  have hInt : (∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
      G U ν hν P 0 a x) ^ 2 ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, tiledIncidentZeroSqData U ν hν P (G.toFun a.1) a.2 x
        ∂(law D).prod (offsetLaw U) := by
    apply integral_mono hiZ hiI
    intro a
    exact tiledResidualZData_zero_sq_le_incident U ν hν P (G.toFun a.1) a.2 x
  have hinc := integral_augmented_horizontalCellIncidence_of_finiteRange
    D G hrange U (fun g e => (localDifference U ν hν g P (Sum.inl e)) ^ 2) x hiI
  change (∫ a, tiledIncidentZeroSqData U ν hν P (G.toFun a.1) a.2 x
    ∂(law D).prod (offsetLaw U)) = _ at hinc
  calc
    (∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
      G U ν hν P 0 a x) ^ 2 ∂(law D).prod (offsetLaw U)) ≤
        ∫ a, tiledIncidentZeroSqData U ν hν P (G.toFun a.1) a.2 x
          ∂(law D).prod (offsetLaw U) := hInt
    _ = (Rect.area U)⁻¹ * ∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
        (∫ a, (localDifference U ν hν (augmentedCellFaceData G U (a, 0) 0) P
          (Sum.inl e)) ^ 2 ∂law D) := hinc
    _ = (Rect.area U)⁻¹ * ∫ a, Rect.horizontalEnergy U
        (localDifference U ν hν (augmentedCellFaceData G U (a, 0) 0) P) ∂law D := by
      congr 1
      calc
        (∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
            (∫ a, (localDifference U ν hν (augmentedCellFaceData G U (a, 0) 0) P
              (Sum.inl e)) ^ 2 ∂law D)) =
            ∫ a, ∑ e : Rect.HEdge U, Rect.coordWeight U.n e.2 *
              (localDifference U ν hν (augmentedCellFaceData G U (a, 0) 0) P
                (Sum.inl e)) ^ 2 ∂law D := by
          rw [integral_finsetSum]
          · simp_rw [integral_const_mul]
          · intro e _he
            exact ((augmentedCellDataFixedMapOfFiniteRange G hrange U 0 0).integrable_comp
              (fun g => (localDifference U ν hν g P (Sum.inl e)) ^ 2)).const_mul _
        _ = _ := by
          apply integral_congr_ae
          exact ae_of_all _ (fun a => by
            simp only [Rect.horizontalEnergy, pow_two, mul_assoc])
    _ ≤ ∫ a, ‖localDifference U ν hν (augmentedCellFaceData G U (a, 0) 0) P‖ ^ 2
        ∂law D := by
      rw [← integral_const_mul]
      apply integral_mono
      · exact ((augmentedCellDataFixedMapOfFiniteRange G hrange U 0 0).integrable_comp
          (fun g => Rect.horizontalEnergy U (localDifference U ν hν g P))).const_mul _
      · exact (augmentedCellDataFixedMapOfFiniteRange G hrange U 0 0).integrable_comp
          (fun g => ‖localDifference U ν hν g P‖ ^ 2)
      · intro a
        exact area_inv_mul_horizontalEnergy_le_norm_sq U
          (localDifference U ν hν (augmentedCellFaceData G U (a, 0) 0) P)
    _ = ∫ a, ‖localDifference U ν hν (augmentedCellFaceData G U a 0) P‖ ^ 2
        ∂(law D).prod (offsetLaw U) :=
      (integral_augmentedCellObservable_atZero_eq_fixedOffset D G hrange U
        (fun g => ‖localDifference U ν hν g P‖ ^ 2)).symm

/-- Area-uniform vertical residual estimate with the same physical local
boundary convention. -/
theorem integral_augmentedResidualZ_one_sq_le_localDifference_of_finiteRange
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    (∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
      G U ν hν P 1 a x) ^ 2 ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, ‖localDifference U ν hν (augmentedCellFaceData G U a 0) P‖ ^ 2
        ∂(law D).prod (offsetLaw U) := by
  have hiZ := integrable_augmentedResidualZValue_sq_of_finiteRange
    D G hrange U ν hν P 1 x
  have hiC := ((augmentedJointCellDataMapOfFiniteRange G hrange U x).prodSnd).integrable_comp
    (μ := (law D).prod (offsetLaw U)) (fun gθ =>
      Rect.coordWeight U.m (gridVEdge U gθ.2 x).1 *
        (localDifference U ν hν gθ.1 P (Sum.inr (gridVEdge U gθ.2 x))) ^ 2)
  have hiP := ((augmentedJointCellDataMapOfFiniteRange G hrange U (x - step 0)).prodSnd).integrable_comp
    (μ := (law D).prod (offsetLaw U)) (fun gθ =>
      if localCoordinate gθ.2.1 x.1 = 0 then
        Rect.coordWeight U.m (cellRightVEdge U gθ.2 x).1 *
          (localDifference U ν hν gθ.1 P (Sum.inr (cellRightVEdge U gθ.2 x))) ^ 2
      else 0)
  have hiI : Integrable (fun a : Ω × GridOffset U =>
      tiledIncidentOneSqData U ν hν P (G.toFun a.1) a.2 x)
      ((law D).prod (offsetLaw U)) := by
    exact hiC.add hiP
  have hInt : (∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
      G U ν hν P 1 a x) ^ 2 ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, tiledIncidentOneSqData U ν hν P (G.toFun a.1) a.2 x
        ∂(law D).prod (offsetLaw U) := by
    apply integral_mono hiZ hiI
    intro a
    exact tiledResidualZData_one_sq_le_incident U ν hν P (G.toFun a.1) a.2 x
  have hinc := integral_augmented_verticalCellIncidence_of_finiteRange
    D G hrange U (fun g e => (localDifference U ν hν g P (Sum.inr e)) ^ 2) x hiI
  change (∫ a, tiledIncidentOneSqData U ν hν P (G.toFun a.1) a.2 x
    ∂(law D).prod (offsetLaw U)) = _ at hinc
  calc
    (∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
      G U ν hν P 1 a x) ^ 2 ∂(law D).prod (offsetLaw U)) ≤
        ∫ a, tiledIncidentOneSqData U ν hν P (G.toFun a.1) a.2 x
          ∂(law D).prod (offsetLaw U) := hInt
    _ = (Rect.area U)⁻¹ * ∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
        (∫ a, (localDifference U ν hν (augmentedCellFaceData G U (a, 0) 0) P
          (Sum.inr e)) ^ 2 ∂law D) := hinc
    _ = (Rect.area U)⁻¹ * ∫ a, Rect.verticalEnergy U
        (localDifference U ν hν (augmentedCellFaceData G U (a, 0) 0) P) ∂law D := by
      congr 1
      calc
        (∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
            (∫ a, (localDifference U ν hν (augmentedCellFaceData G U (a, 0) 0) P
              (Sum.inr e)) ^ 2 ∂law D)) =
            ∫ a, ∑ e : Rect.VEdge U, Rect.coordWeight U.m e.1 *
              (localDifference U ν hν (augmentedCellFaceData G U (a, 0) 0) P
                (Sum.inr e)) ^ 2 ∂law D := by
          rw [integral_finsetSum]
          · simp_rw [integral_const_mul]
          · intro e _he
            exact ((augmentedCellDataFixedMapOfFiniteRange G hrange U 0 0).integrable_comp
              (fun g => (localDifference U ν hν g P (Sum.inr e)) ^ 2)).const_mul _
        _ = _ := by
          apply integral_congr_ae
          exact ae_of_all _ (fun a => by
            simp only [Rect.verticalEnergy, pow_two, mul_assoc])
    _ ≤ ∫ a, ‖localDifference U ν hν (augmentedCellFaceData G U (a, 0) 0) P‖ ^ 2
        ∂law D := by
      rw [← integral_const_mul]
      apply integral_mono
      · exact ((augmentedCellDataFixedMapOfFiniteRange G hrange U 0 0).integrable_comp
          (fun g => Rect.verticalEnergy U (localDifference U ν hν g P))).const_mul _
      · exact (augmentedCellDataFixedMapOfFiniteRange G hrange U 0 0).integrable_comp
          (fun g => ‖localDifference U ν hν g P‖ ^ 2)
      · intro a
        exact area_inv_mul_verticalEnergy_le_norm_sq U
          (localDifference U ν hν (augmentedCellFaceData G U (a, 0) 0) P)
    _ = ∫ a, ‖localDifference U ν hν (augmentedCellFaceData G U a 0) P‖ ^ 2
        ∂(law D).prod (offsetLaw U) :=
      (integral_augmentedCellObservable_atZero_eq_fixedOffset D G hrange U
        (fun g => ‖localDifference U ν hν g P‖ ^ 2)).symm

/-- Direct residual-defect comparison at one fixed datum.  The right side is
an actual fair-phase centre response; no common phase scale is assumed. -/
theorem augmentedResidualZ_sq_le_phaseCentreResponse_of_finiteRange
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    ν * (∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
      G (squareRect N hN) ν hν P i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
      (∫ σ, centreResponse D.π (fixedPhaseObservable G σ) hN ν hν P P ∂phaseLaw) -
        2 * inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  have harea :
      (∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
        G (squareRect N hN) ν hν P i a x) ^ 2
        ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
        ∫ a, ‖localDifference (squareRect N hN) ν hν
          (augmentedCellFaceData G (squareRect N hN) a 0) P‖ ^ 2
          ∂(law D).prod (offsetLaw (squareRect N hN)) := by
    fin_cases i
    · exact integral_augmentedResidualZ_zero_sq_le_localDifference_of_finiteRange
        D G hrange _ ν hν P x
    · exact integral_augmentedResidualZ_one_sq_le_localDifference_of_finiteRange
        D G hrange _ ν hν P x
  calc
    ν * (∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
      G (squareRect N hN) ν hν P i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ≤
        ν * (∫ a, ‖localDifference (squareRect N hN) ν hν
          (augmentedCellFaceData G (squareRect N hN) a 0) P‖ ^ 2
          ∂(law D).prod (offsetLaw (squareRect N hN))) :=
      mul_le_mul_of_nonneg_left harea hν.le
    _ = ∫ σ, ν * localDifferenceMoment (squareRect N hN)
        (phaseJointCellDataMapOfFiniteRange G hrange σ (squareRect N hN) 0)
        (D.π.prod (offsetLaw (squareRect N hN))) ν hν P ∂phaseLaw :=
      nu_mul_integral_augmentedLocalDifference_eq_phase_of_finiteRange D G hrange hN ν hν P
    _ = (∫ σ, centreResponse D.π (fixedPhaseObservable G σ) hN ν hν P P ∂phaseLaw) -
        2 * inner ℝ (WithLp.fst P) (WithLp.snd P) := by
      calc
        _ = ∫ σ, (centreResponse D.π (fixedPhaseObservable G σ) hN ν hν P P -
            2 * inner ℝ (WithLp.fst P) (WithLp.snd P)) ∂phaseLaw := by
          apply integral_congr_ae
          exact ae_of_all _ (fun σ => by
            dsimp only
            rw [localDifference_moment_eq]
            simp only [phaseJointCellDataMapOfFiniteRange_apply]
            rw [← centreResponse_fixedPhase_eq_joint G σ hN ν hν])
        _ = _ := by
          rw [integral_sub Integrable.of_finite (integrable_const _), integral_const]
          simp

/-- The phase-averaged mean-cell matrix.  It is defined from the actual fixed-
phase responses even when their inverse-flux scales differ. -/
noncomputable def fairPhaseMeanCellMatrix
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fun i j => ∫ σ, fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G σ)
    hN ν hν i j ∂phaseLaw

/-- Entrywise integrability supplied by an actual finite-range phase cell. -/
theorem integrable_fixedPhase_observableCoarse_entry_of_finiteRange
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (i j : Fin 2 ⊕ Fin 2) :
    Integrable (fun ω => inner ℝ (datum2Basis i)
      (observableCoarse (fixedPhaseObservable G σ) U ν hν θ x ω (datum2Basis j))) D.π := by
  have h := (phaseCellDataFixedMapOfFiniteRange G hrange σ U θ x).integrable_comp
    (μ := D.π) (fun g => coarseMatrix datum2Basis ν hν (Rect.streamOperator U g)
      (datumConstant U) (Rect.potZero U) (Rect.solZero U) i j)
  simpa only [coarseMatrix, observableCoarse, phaseCellDataFixedMapOfFiniteRange,
    fixedPhaseCellFaceData, augmentedCellFaceData, fixedPhaseObservable] using h

/-- Phase integration of a centre response gives the quadratic form of the
fair matrix, with all sixteen terms retained. -/
theorem phaseIntegral_centreResponse_eq_fairMatrix_quadratic
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (hint : ∀ (σ : Phase) (θ : GridOffset (squareRect N hN)) (i j : Fin 2 ⊕ Fin 2),
      Integrable (fun ω => inner ℝ (datum2Basis i)
        (observableCoarse (fixedPhaseObservable G σ) (squareRect N hN)
          ν hν θ 0 ω (datum2Basis j))) D.π)
    (P : Datum2) :
    (∫ σ, centreResponse D.π (fixedPhaseObservable G σ) hN ν hν P P ∂phaseLaw) =
      ∑ i, ∑ j, (datum2Basis.repr P) i *
        fairPhaseMeanCellMatrix D G hN ν hν i j * (datum2Basis.repr P) j := by
  have hquad (σ : Phase) : centreResponse D.π (fixedPhaseObservable G σ) hN ν hν P P =
      ∑ i, ∑ j, (datum2Basis.repr P) i *
        fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G σ) hN ν hν i j *
          (datum2Basis.repr P) j :=
    centreResponse_eq_fixedPhaseMeanCellMatrix_quadratic
      (fixedPhaseObservable G σ) hN ν hν (hint σ) P
  calc
    (∫ σ, centreResponse D.π (fixedPhaseObservable G σ) hN ν hν P P ∂phaseLaw) =
        ∫ σ, ∑ i, ∑ j, (datum2Basis.repr P) i *
          fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G σ) hN ν hν i j *
            (datum2Basis.repr P) j ∂phaseLaw := by
      apply integral_congr_ae
      exact ae_of_all _ (fun σ => hquad σ)
    _ = ∑ i, ∫ σ, ∑ j, (datum2Basis.repr P) i *
          fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G σ) hN ν hν i j *
            (datum2Basis.repr P) j ∂phaseLaw := by
      exact integral_finsetSum Finset.univ (fun i _hi => Integrable.of_finite)
    _ = ∑ i, ∑ j, ∫ σ, (datum2Basis.repr P) i *
          fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G σ) hN ν hν i j *
            (datum2Basis.repr P) j ∂phaseLaw := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact integral_finsetSum Finset.univ (fun j _hj => Integrable.of_finite)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_congr rfl
      intro j _hj
      rw [integral_mul_const, integral_const_mul]
      rfl

/-- Literal aligned-datum evaluation on the full fair-phase law.  The matrix
normalization is supplied independently of the integration argument. -/
theorem integral_augmentedCellCoarse_pair_of_fairMatrix
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    {s d : ℝ} (hs : 0 < s)
    (hM : fairPhaseMeanCellMatrix D G hN ν hν = fixedBandCelisoDiagonal s d)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    (∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (CelisoDuality.cellCoarse (squareRect N hN)
        (augmentedCellFaceData G (squareRect N hN) a 0) ν hν
        (FiniteCell.pair p (s • p))) ∂(law D).prod (offsetLaw (squareRect N hN))) =
      2 * s + s * d / 2 := by
  let P : Datum2 := FiniteCell.pair p (s • p)
  have hfull : (∫ a, inner ℝ P
      (CelisoDuality.cellCoarse (squareRect N hN)
        (augmentedCellFaceData G (squareRect N hN) a 0) ν hν P)
      ∂(law D).prod (offsetLaw (squareRect N hN))) =
      ∫ σ, centreResponse D.π (fixedPhaseObservable G σ) hN ν hν P P ∂phaseLaw := by
    calc
      _ = ∫ σ, ∫ a, inner ℝ P (CelisoDuality.cellCoarse (squareRect N hN)
          ((phaseJointCellDataMapOfFiniteRange G hrange σ (squareRect N hN) 0).toFun a)
          ν hν P) ∂D.π.prod (offsetLaw (squareRect N hN)) ∂phaseLaw :=
        integral_augmentedCellObservable_eq_phase_integral_of_finiteRange
          D G hrange (squareRect N hN)
          (fun g => inner ℝ P (CelisoDuality.cellCoarse (squareRect N hN) g ν hν P))
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun σ => by
          simp only [phaseJointCellDataMapOfFiniteRange_apply]
          exact (centreResponse_fixedPhase_eq_joint G σ hN ν hν P).symm)
  have hquad := phaseIntegral_centreResponse_eq_fairMatrix_quadratic
    D G hN ν hν (fun σ θ i j =>
      integrable_fixedPhase_observableCoarse_entry_of_finiteRange
        D G hrange σ (squareRect N hN) θ 0 ν hν i j) P
  rw [hM] at hquad
  have hz_inl (k : Fin 2) : (datum2Basis.repr P) (Sum.inl k) = p.ofLp k := by
    have h := datumCoordinates_pair_inl p (s • p) k
    simpa only [datumCoordinates, Equiv.symm_apply_apply, P] using h
  have hz_inr (k : Fin 2) : (datum2Basis.repr P) (Sum.inr k) = s * p.ofLp k := by
    have h := datumCoordinates_pair_inr p (s • p) k
    simpa only [datumCoordinates, Equiv.symm_apply_apply, PiLp.smul_apply,
      smul_eq_mul, P] using h
  have hnorm : (∑ k : Fin 2, p.ofLp k ^ 2) = 1 := by
    calc
      (∑ k : Fin 2, p.ofLp k ^ 2) = ‖p‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
          star_trivial]
        apply Finset.sum_congr rfl
        intro k _hk
        ring
      _ = 1 := hp
  change (∫ a, inner ℝ P
    (CelisoDuality.cellCoarse (squareRect N hN)
      (augmentedCellFaceData G (squareRect N hN) a 0) ν hν P)
    ∂(law D).prod (offsetLaw (squareRect N hN))) = _
  rw [hfull, hquad]
  simp only [fixedBandCelisoDiagonal, hz_inl, hz_inr,
    Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
    smul_eq_mul, zero_mul, mul_zero, add_zero, zero_add]
  norm_num
  have hss : s⁻¹ * s ^ 2 = s := by field_simp
  calc
    _ = (s * (1 + d / 2)) * (∑ k : Fin 2, p.ofLp k ^ 2) +
        s⁻¹ * s ^ 2 * (∑ k : Fin 2, p.ofLp k ^ 2) := by
      rw [Fin.sum_univ_two]
      ring
    _ = (s * (1 + d / 2) + s) * (∑ k : Fin 2, p.ofLp k ^ 2) := by
      rw [hss]
      ring
    _ = 2 * s + s * d / 2 := by rw [hnorm]; ring

/-- Scalar residual defect for a supplied fair-matrix normalization. -/
theorem augmentedResidualZ_sq_le_s_mul_d_div_two_of_fairMatrix
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    {s d : ℝ} (hs : 0 < s)
    (hM : fairPhaseMeanCellMatrix D G hN ν hν = fixedBandCelisoDiagonal s d)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (i : Axis) (x : Lattice) :
    ν * (∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
      G (squareRect N hN) ν hν (FiniteCell.pair p (s • p)) i a x) ^ 2
      ∂(law D).prod (offsetLaw (squareRect N hN))) ≤ s * d / 2 := by
  have h := augmentedResidualZ_sq_le_phaseCentreResponse_of_finiteRange
    D G hrange hN ν hν (FiniteCell.pair p (s • p)) i x
  have hceliso := integral_augmentedCellCoarse_pair_of_fairMatrix
    D G hrange hN ν hν hs hM p hp
  have hphase := integral_augmentedCellObservable_eq_phase_integral_of_finiteRange
    D G hrange (squareRect N hN)
    (fun g => inner ℝ (FiniteCell.pair p (s • p))
      (CelisoDuality.cellCoarse (squareRect N hN) g ν hν (FiniteCell.pair p (s • p))))
  have hcelisoPhase : (∫ σ, centreResponse D.π (fixedPhaseObservable G σ) hN ν hν
      (FiniteCell.pair p (s • p)) (FiniteCell.pair p (s • p)) ∂phaseLaw) =
      2 * s + s * d / 2 := by
    calc
      _ = ∫ a, inner ℝ (FiniteCell.pair p (s • p))
          (CelisoDuality.cellCoarse (squareRect N hN)
            (augmentedCellFaceData G (squareRect N hN) a 0) ν hν
            (FiniteCell.pair p (s • p))) ∂(law D).prod (offsetLaw (squareRect N hN)) := by
        rw [hphase]
        apply integral_congr_ae
        exact ae_of_all _ (fun σ => by
          simp only [phaseJointCellDataMapOfFiniteRange_apply]
          exact centreResponse_fixedPhase_eq_joint G σ hN ν hν _)
      _ = _ := hceliso
  have hpq : inner ℝ (WithLp.fst (FiniteCell.pair p (s • p)))
      (WithLp.snd (FiniteCell.pair p (s • p))) = s := by
    change inner ℝ p (s • p) = s
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    ring
  rw [hcelisoPhase, hpq] at h
  calc
    _ ≤ 2 * s + s * d / 2 - 2 * s := h
    _ = s * d / 2 := by ring

/-- Full-law coarse response is the phase integral of its fixed-phase centre
responses, before any scalar normalization is imposed. -/
theorem integral_augmentedCellCoarse_eq_phaseCentreResponse
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, inner ℝ P (CelisoDuality.cellCoarse (squareRect N hN)
        (augmentedCellFaceData G (squareRect N hN) a 0) ν hν P)
      ∂(law D).prod (offsetLaw (squareRect N hN))) =
      ∫ σ, centreResponse D.π (fixedPhaseObservable G σ) hN ν hν P P ∂phaseLaw := by
  calc
    _ = ∫ σ, ∫ a, inner ℝ P (CelisoDuality.cellCoarse (squareRect N hN)
        ((phaseJointCellDataMapOfFiniteRange G hrange σ (squareRect N hN) 0).toFun a)
        ν hν P) ∂D.π.prod (offsetLaw (squareRect N hN)) ∂phaseLaw :=
      integral_augmentedCellObservable_eq_phase_integral_of_finiteRange
        D G hrange (squareRect N hN)
        (fun g => inner ℝ P (CelisoDuality.cellCoarse (squareRect N hN) g ν hν P))
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun σ => by
        simp only [phaseJointCellDataMapOfFiniteRange_apply]
        exact (centreResponse_fixedPhase_eq_joint G σ hN ν hν P).symm)

/-- Fair-phase pressure follows from a Young family on the actual full cell;
no phase-independent fixed-phase scale is required. -/
theorem one_le_fairPhaseMeanCellPressure
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    1 ≤ meanCellPressure (fairPhaseMeanCellMatrix D G hN ν hν) := by
  let U := squareRect N hN
  let P : Datum2 := nativeMeanCellBasis (Sum.inl 0)
  let Q : Datum2 := nativeMeanCellBasis (Sum.inr 0)
  let a := ∫ a, inner ℝ P (CelisoDuality.cellCoarse U
      (augmentedCellFaceData G U a 0) ν hν P) ∂(law D).prod (offsetLaw U)
  let b := ∫ a, inner ℝ Q (CelisoDuality.cellCoarse U
      (augmentedCellFaceData G U a 0) ν hν Q) ∂(law D).prod (offsetLaw U)
  have hpp : a = meanCellPP00 (fairPhaseMeanCellMatrix D G hN ν hν) := by
    dsimp only [a, P, meanCellPP00, fairPhaseMeanCellMatrix, fixedPhaseMeanCellMatrix, U]
    exact integral_augmentedCellCoarse_eq_phaseCentreResponse D G hrange hN ν hν _
  have hqq : b = meanCellQQ00 (fairPhaseMeanCellMatrix D G hN ν hν) := by
    dsimp only [b, Q, meanCellQQ00, fairPhaseMeanCellMatrix, fixedPhaseMeanCellMatrix, U]
    exact integral_augmentedCellCoarse_eq_phaseCentreResponse D G hrange hN ν hν _
  have hPi : Integrable (fun a : Ω × GridOffset U => inner ℝ P
      (CelisoDuality.cellCoarse U (augmentedCellFaceData G U a 0) ν hν P))
      ((law D).prod (offsetLaw U)) :=
    (augmentedJointCellDataMapOfFiniteRange G hrange U 0).integrable_comp
      (μ := (law D).prod (offsetLaw U))
      (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))
  have hQi : Integrable (fun a : Ω × GridOffset U => inner ℝ Q
      (CelisoDuality.cellCoarse U (augmentedCellFaceData G U a 0) ν hν Q))
      ((law D).prod (offsetLaw U)) :=
    (augmentedJointCellDataMapOfFiniteRange G hrange U 0).integrable_comp
      (μ := (law D).prod (offsetLaw U))
      (fun g => inner ℝ Q (CelisoDuality.cellCoarse U g ν hν Q))
  have ha : 0 ≤ a := by
    apply integral_nonneg
    intro a
    exact CelisoDuality.cellCoarse_quadratic_nonneg U _ ν hν P
  have hb : 0 ≤ b := by
    apply integral_nonneg
    intro a
    exact CelisoDuality.cellCoarse_quadratic_nonneg U _ ν hν Q
  have hyoung (t : ℝ) : 2 * t ≤ a + t ^ 2 * b := by
    have hQt : Integrable (fun a : Ω × GridOffset U => inner ℝ (t • Q)
        (CelisoDuality.cellCoarse U (augmentedCellFaceData G U a 0) ν hν (t • Q)))
        ((law D).prod (offsetLaw U)) := by
      have heq : (fun a : Ω × GridOffset U => inner ℝ (t • Q)
          (CelisoDuality.cellCoarse U (augmentedCellFaceData G U a 0) ν hν (t • Q))) =
          (fun a => t ^ 2 * inner ℝ Q
            (CelisoDuality.cellCoarse U (augmentedCellFaceData G U a 0) ν hν Q)) := by
        funext a
        simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
        ring
      rw [heq]
      exact hQi.const_mul _
    have hy := CelisoDuality.integral_cellCoarse_young U
      (fun a : Ω × GridOffset U => augmentedCellFaceData G U a 0)
      ν hν P (t • Q) hPi hQt
    have hleft : 2 * inner ℝ P (FiniteCell.exchange (EuclideanSpace ℝ (Fin 2)) (t • Q)) =
        2 * t := by
      dsimp only [P, Q, nativeMeanCellBasis]
      rw [map_smul, real_inner_smul_right]
      simp
    have hscale : (∫ a, inner ℝ (t • Q) (CelisoDuality.cellCoarse U
        (augmentedCellFaceData G U a 0) ν hν (t • Q)) ∂(law D).prod (offsetLaw U)) =
        t ^ 2 * b := by
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right,
        integral_const_mul]
      dsimp only [b, U]
      ring
    rw [hleft, hscale] at hy
    exact hy
  unfold meanCellPressure
  rw [← hpp, ← hqq]
  exact CelisoDuality.one_le_mul_of_nonneg_of_young_family ha hb hyoung

/-- Positive fair pure-flux response, derived from pressure and nonnegative
quadratics rather than from nonvanishing of the stream field. -/
theorem fairPhaseMeanCellMatrix_qq00_pos
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    0 < meanCellQQ00 (fairPhaseMeanCellMatrix D G hN ν hν) := by
  let U := squareRect N hN
  let Q : Datum2 := nativeMeanCellBasis (Sum.inr 0)
  let A := augmentedJointCellDataMapOfFiniteRange G hrange U 0
  have hQ : Q ≠ 0 := by
    rw [show Q = datum2Basis (Sum.inr 0) from nativeMeanCellBasis_eq_datum2Basis _]
    exact datum2Basis.toBasis.ne_zero (Sum.inr 0)
  have hp : 0 < ∫ a, inner ℝ Q (CelisoDuality.cellCoarse U (A.toFun a) ν hν Q)
      ∂(law D).prod (offsetLaw U) :=
    integral_cellCoarse_quadratic_pos U A ((law D).prod (offsetLaw U)) ν hν Q hQ
  have hqq : (∫ a, inner ℝ Q (CelisoDuality.cellCoarse U
      (augmentedCellFaceData G U a 0) ν hν Q) ∂(law D).prod (offsetLaw U)) =
      meanCellQQ00 (fairPhaseMeanCellMatrix D G hN ν hν) := by
    dsimp only [Q, meanCellQQ00, fairPhaseMeanCellMatrix, fixedPhaseMeanCellMatrix, U]
    exact integral_augmentedCellCoarse_eq_phaseCentreResponse D G hrange hN ν hν _
  rw [← hqq]
  exact hp

/-- The full-cell zero trial gives the mass lower bound for the fair inverse
flux coefficient. -/
theorem nu_le_fairPhaseMeanCellInverseFlux
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    (hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    ν ≤ meanCellInverseFlux (fairPhaseMeanCellMatrix D G hN ν hν) := by
  let Q : Datum2 := nativeMeanCellBasis (Sum.inr 0)
  have hbpos := fairPhaseMeanCellMatrix_qq00_pos D G hrange hN ν hν
  have hb : meanCellQQ00 (fairPhaseMeanCellMatrix D G hN ν hν) ≤ ν⁻¹ := by
    have hqq : (∫ a, inner ℝ Q (CelisoDuality.cellCoarse (squareRect N hN)
        (augmentedCellFaceData G (squareRect N hN) a 0) ν hν Q)
        ∂(law D).prod (offsetLaw (squareRect N hN))) =
        meanCellQQ00 (fairPhaseMeanCellMatrix D G hN ν hν) := by
      dsimp only [Q, meanCellQQ00, fairPhaseMeanCellMatrix, fixedPhaseMeanCellMatrix]
      exact integral_augmentedCellCoarse_eq_phaseCentreResponse D G hrange hN ν hν _
    rw [← hqq]
    calc
      _ ≤ ∫ _a : Ω × GridOffset (squareRect N hN), ν⁻¹
          ∂(law D).prod (offsetLaw (squareRect N hN)) := by
        apply integral_mono
        · exact (augmentedJointCellDataMapOfFiniteRange G hrange
            (squareRect N hN) 0).integrable_comp
            (μ := (law D).prod (offsetLaw (squareRect N hN)))
            (fun g => inner ℝ Q (CelisoDuality.cellCoarse (squareRect N hN) g ν hν Q))
        · exact integrable_const _
        · intro a
          have hz := CelisoDuality.cellCoarse_zeroTrial_qq_le (squareRect N hN)
            (augmentedCellFaceData G (squareRect N hN) a 0) ν hν
            CelisoTranspose.SquareOrbit.e0
          simpa [Q, nativeMeanCellBasis] using hz
      _ = ν⁻¹ := by simp
  have hi := (inv_le_inv₀ (inv_pos.mpr hν) hbpos).mpr hb
  simpa only [meanCellInverseFlux, inv_inv] using hi

/-- Finite scalar range of the actual normalized cumulative phase sections. -/
theorem cumulativeNormalized_finiteRange
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) :
    (Set.range (fun ω => (cumulativeAugmentedFaceField D hfinite N).toFun
      (ω, σ) x)).Finite := by
  exact finite_range_cumulativeNormalizedPhaseObservable D hfinite N σ x

/-- Full fair-phase normalization of the actual cumulative one-copy field.
The fair matrix is used on the right, not any one fixed phase's matrix. -/
theorem cumulativeNormalized_fairMeanCellMatrix_celiso
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν) :
    let G := cumulativeAugmentedFaceField D hfinite Ncut
    let M := fairPhaseMeanCellMatrix D G hNcell ν hν
    0 ≤ meanCellDefect M ∧ 0 < meanCellQQ00 M ∧ ν ≤ meanCellInverseFlux M ∧
      M = fixedBandCelisoDiagonal (meanCellInverseFlux M) (meanCellDefect M) := by
  dsimp only
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  let M := fairPhaseMeanCellMatrix D G hNcell ν hν
  let s : Phase → ℝ := fun σ => meanCellInverseFlux
    (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν)
  let d : Phase → ℝ := fun σ => meanCellDefect
    (cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν)
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite := by
    intro σ x
    exact cumulativeNormalized_finiteRange D hfinite Ncut σ x
  have hpoint (σ : Phase) :
      fixedPhaseMeanCellMatrix D.π (fixedPhaseObservable G σ) hNcell ν hν =
        fixedBandCelisoDiagonal (s σ) (d σ) := by
    exact (cumulativeNormalizedMeanCellMatrix_celiso_fixedPhase
      D hfinite hreflect htrans hrev Ncut σ hNcell ν hν).2.2.2
  have hshape : M = scalarMeanCellFourBlock (meanCellPP00 M) (meanCellQQ00 M) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;>
        simp [M, fairPhaseMeanCellMatrix, hpoint, fixedBandCelisoDiagonal,
          scalarMeanCellFourBlock, meanCellPP00]
    · simp [M, fairPhaseMeanCellMatrix, hpoint, fixedBandCelisoDiagonal,
        scalarMeanCellFourBlock]
    · simp [M, fairPhaseMeanCellMatrix, hpoint, fixedBandCelisoDiagonal,
        scalarMeanCellFourBlock]
    · fin_cases i <;> fin_cases j <;>
        simp [M, fairPhaseMeanCellMatrix, hpoint, fixedBandCelisoDiagonal,
          scalarMeanCellFourBlock, meanCellQQ00]
  have hpressure : 1 ≤ meanCellPressure M :=
    one_le_fairPhaseMeanCellPressure D G hrange hNcell ν hν
  have hd : 0 ≤ meanCellDefect M := meanCellDefect_nonneg_of_one_le_pressure hpressure
  have hq : 0 < meanCellQQ00 M :=
    fairPhaseMeanCellMatrix_qq00_pos D G hrange hNcell ν hν
  have hνs : ν ≤ meanCellInverseFlux M :=
    nu_le_fairPhaseMeanCellInverseFlux D G hrange hNcell ν hν
  have ha : meanCellPP00 M = meanCellInverseFlux M * (1 + meanCellDefect M / 2) :=
    meanCellPP00_eq_inverseFlux_mul_one_add_defect_half M hq.ne'
  rw [ha] at hshape
  refine ⟨hd, hq, hνs, ?_⟩
  simpa only [scalarMeanCellFourBlock, fixedBandCelisoDiagonal,
    meanCellInverseFlux, inv_inv] using hshape

/-- The literal full two-axis residual-current dual term on the normalized
cumulative augmented field, bounded by its own fair fixed-cutoff defect. -/
theorem cumulativeNormalized_eight_nu_residualCurrent_le_fairDefect
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    let G := cumulativeAugmentedFaceField D hfinite Ncut
    let M := fairPhaseMeanCellMatrix D G hNcell ν hν
    let s := meanCellInverseFlux M
    let d := meanCellDefect M
    8 * ν * NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualCurrentSq
      D G (squareRect Ncell hNcell) ν hν (FiniteCell.pair p (s • p)) ≤ 8 * s * d := by
  dsimp only
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  let M := fairPhaseMeanCellMatrix D G hNcell ν hν
  let s := meanCellInverseFlux M
  let d := meanCellDefect M
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite := by
    intro σ x
    exact cumulativeNormalized_finiteRange D hfinite Ncut σ x
  obtain ⟨hd, hq, hνs, hM⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D hfinite hreflect htrans hrev Ncut hNcell ν hν
  have hs : 0 < s := hν.trans_le hνs
  have h0 := augmentedResidualZ_sq_le_s_mul_d_div_two_of_fairMatrix
    D G hrange hNcell ν hν hs hM p hp 0 0
  have h1 := augmentedResidualZ_sq_le_s_mul_d_div_two_of_fairMatrix
    D G hrange hNcell ν hν hs hM p hp 1 0
  change 8 * ν * ((∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
      G (squareRect Ncell hNcell) ν hν (FiniteCell.pair p (s • p)) 0 a 0) ^ 2
      ∂(law D).prod (offsetLaw (squareRect Ncell hNcell))) +
    ∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
      G (squareRect Ncell hNcell) ν hν (FiniteCell.pair p (s • p)) 1 a 0) ^ 2
      ∂(law D).prod (offsetLaw (squareRect Ncell hNcell))) ≤ 8 * s * d
  have hadd : ν * ((∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
      G (squareRect Ncell hNcell) ν hν (FiniteCell.pair p (s • p)) 0 a 0) ^ 2
      ∂(law D).prod (offsetLaw (squareRect Ncell hNcell))) +
    ∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
      G (squareRect Ncell hNcell) ν hν (FiniteCell.pair p (s • p)) 1 a 0) ^ 2
      ∂(law D).prod (offsetLaw (squareRect Ncell hNcell))) ≤ s * d := by
    nlinarith
  calc
    _ = 8 * (ν * ((∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
        G (squareRect Ncell hNcell) ν hν (FiniteCell.pair p (s • p)) 0 a 0) ^ 2
        ∂(law D).prod (offsetLaw (squareRect Ncell hNcell))) +
      ∫ a, (NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualZValue
        G (squareRect Ncell hNcell) ν hν (FiniteCell.pair p (s • p)) 1 a 0) ^ 2
        ∂(law D).prod (offsetLaw (squareRect Ncell hNcell)))) := by ring
    _ ≤ 8 * (s * d) := mul_le_mul_of_nonneg_left hadd (by norm_num)
    _ = 8 * s * d := by ring

/-- Fixed-cell `celener` estimate on the same normalized cumulative augmented
field.  The additional `d ≤ 1` hypothesis is used only for `sqrt d ≤ 1`. -/
theorem cumulativeNormalized_abs_fairCellGradient_sub_celiso_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν)
    (hd1 : meanCellDefect (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    let G := cumulativeAugmentedFaceField D hfinite Ncut
    let M := fairPhaseMeanCellMatrix D G hNcell ν hν
    let s := meanCellInverseFlux M
    let d := meanCellDefect M
    |ν * cellGradientMoment (squareRect Ncell hNcell)
        (augmentedJointCellDataMapOfFiniteRange G (cumulativeNormalized_finiteRange
          D hfinite Ncut) (squareRect Ncell hNcell) 0)
        ((law D).prod (offsetLaw (squareRect Ncell hNcell))) ν hν
        (FiniteCell.pair p (s • p)) - (s - ν)| ≤ s * Real.sqrt d := by
  dsimp only
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  let M := fairPhaseMeanCellMatrix D G hNcell ν hν
  let s := meanCellInverseFlux M
  let d := meanCellDefect M
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite := by
    intro σ x
    exact cumulativeNormalized_finiteRange D hfinite Ncut σ x
  obtain ⟨hd, hq, hνs, hM⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D hfinite hreflect htrans hrev Ncut hNcell ν hν
  have hs : 0 < s := hν.trans_le hνs
  have hceliso := integral_augmentedCellCoarse_pair_of_fairMatrix
    D G hrange hNcell ν hν hs hM p hp
  exact abs_cellGradientMoment_sub_celiso_le (squareRect Ncell hNcell)
    (augmentedJointCellDataMapOfFiniteRange G hrange (squareRect Ncell hNcell) 0)
    ((law D).prod (offsetLaw (squareRect Ncell hNcell)))
    ν hν hνs hd hd1 p hp hceliso

/-- Native `hG` form of the corrector-gradient budget for the cumulative
augmented field, avoiding any conversion through a whole finite-range field. -/
theorem cumulativeNormalized_cellGradient_le_two_inv_nu
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell) (ν : ℝ) (hν : 0 < ν)
    (hd1 : meanCellDefect (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν) ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    let G := cumulativeAugmentedFaceField D hfinite Ncut
    let M := fairPhaseMeanCellMatrix D G hNcell ν hν
    let s := meanCellInverseFlux M
    (∫ a, ‖Rect.dirichletGradient (squareRect Ncell hNcell) (localPotential
      (squareRect Ncell hNcell) ν hν
      (augmentedCellFaceData G (squareRect Ncell hNcell) a 0)
      (FiniteCell.pair p (s • p)))‖ ^ 2 ∂(law D).prod (offsetLaw (squareRect Ncell hNcell))) ≤
      (2 * ν⁻¹) * s := by
  dsimp only
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  let M := fairPhaseMeanCellMatrix D G hNcell ν hν
  let s := meanCellInverseFlux M
  let d := meanCellDefect M
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite := by
    intro σ x
    exact cumulativeNormalized_finiteRange D hfinite Ncut σ x
  obtain ⟨hd, hq, hνs, hM⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D hfinite hreflect htrans hrev Ncut hNcell ν hν
  have hs : 0 < s := hν.trans_le hνs
  have hceliso := integral_augmentedCellCoarse_pair_of_fairMatrix
    D G hrange hNcell ν hν hs hM p hp
  have hgrad := cellGradientMoment_le_two_inv_nu_mul_of_celiso
    (squareRect Ncell hNcell)
    (augmentedJointCellDataMapOfFiniteRange G hrange (squareRect Ncell hNcell) 0)
    ((law D).prod (offsetLaw (squareRect Ncell hNcell)))
    ν hν hνs hd hd1 p hp hceliso
  exact hgrad

/-- Full common-scale residual-channel budget on the actual cumulative
augmented field.  The physical residual current is included explicitly; the
only remaining probabilistic inputs are the unchanged `N4` and `N2` bounds. -/
theorem cumulativeNormalized_fullDualResidual_le_commonScale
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
          (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν))⁻¹)) :
    let G := cumulativeAugmentedFaceField D hfinite Ncut
    let M := fairPhaseMeanCellMatrix D G hNcell ν hν
    let s := meanCellInverseFlux M
    let d := meanCellDefect M
    let U := squareRect Ncell hNcell
    4 * lambda * (∫ a, NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.augmentedTiledPotentialValue
        G U ν hν (FiniteCell.pair p (s • p)) a 0 ^ 2
        ∂(law D).prod (offsetLaw U)) +
      (8 * ν * NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualCurrentSq
        D G U ν hν (FiniteCell.pair p (s • p)) +
      (8 * (((4 * Real.sqrt 2 * N4 *
        ‖NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.augmentedTiledPotentialL4
          G U ν hν (FiniteCell.pair p (s • p)) 0
          (μ := (law D).prod (offsetLaw U))‖) ^ 2) / ν) +
        8 * ((2 * lambda)⁻¹ * N2 ^ 2))) ≤
      (4 * (2 * ν⁻¹) + 8 +
        (4 * correctorGradientConstant ν G.bound) * B4 + C2) * (s * d + s⁻¹) := by
  dsimp only
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  let M := fairPhaseMeanCellMatrix D G hNcell ν hν
  let s := meanCellInverseFlux M
  let d := meanCellDefect M
  let U := squareRect Ncell hNcell
  obtain ⟨hd, hq, hνs, hM⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D hfinite hreflect htrans hrev Ncut hNcell ν hν
  have hs0 : 0 < s := hν.trans_le hνs
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite := by
    intro σ x
    exact cumulativeNormalized_finiteRange D hfinite Ncut σ x
  have hceliso := integral_augmentedCellCoarse_pair_of_fairMatrix
    D G hrange hNcell ν hν hs0 hM p hp
  have hG : (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
      (augmentedCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
      ∂(law D).prod (offsetLaw U)) ≤ (2 * ν⁻¹) * s :=
    cellGradientMoment_le_two_inv_nu_mul_of_celiso U
      (augmentedJointCellDataMapOfFiniteRange G hrange U 0)
      ((law D).prod (offsetLaw U)) ν hν hνs hd hd1 p hp hceliso
  have hmass := NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.augmentedDirect_mass_add_dualStream_le_commonScale_of_cellGradient
    D G U ν hν hlambda hr hs hd hscale hmr hsquare p hp
    (by positivity : 0 ≤ 2 * ν⁻¹) hG hN4 hN2
  have hcurrent0 := cumulativeNormalized_eight_nu_residualCurrent_le_fairDefect
    D hfinite hreflect htrans hrev Ncut hNcell ν hν p hp
  have hcurrent : 8 * ν *
      NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualCurrentSq
        D G U ν hν (FiniteCell.pair p (s • p)) ≤ 8 * (s * d + s⁻¹) := by
    calc
      _ ≤ 8 * s * d := hcurrent0
      _ ≤ 8 * (s * d + s⁻¹) := by
        have hi : 0 ≤ s⁻¹ := inv_nonneg.mpr hs0.le
        nlinarith
  calc
    _ = (4 * lambda * (∫ a, NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.augmentedTiledPotentialValue
        G U ν hν (FiniteCell.pair p (s • p)) a 0 ^ 2 ∂(law D).prod (offsetLaw U)) +
      (8 * (((4 * Real.sqrt 2 * N4 *
        ‖NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.augmentedTiledPotentialL4
          G U ν hν (FiniteCell.pair p (s • p)) 0
          (μ := (law D).prod (offsetLaw U))‖) ^ 2) / ν) +
        8 * ((2 * lambda)⁻¹ * N2 ^ 2))) +
      8 * ν * NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction.augmentedResidualCurrentSq
        D G U ν hν (FiniteCell.pair p (s • p)) := by ring
    _ ≤ (4 * (2 * ν⁻¹) +
        (4 * correctorGradientConstant ν G.bound) * B4 + C2) * (s * d + s⁻¹) +
        8 * (s * d + s⁻¹) := add_le_add hmass hcurrent
    _ = _ := by ring

end
end SquareIce.ComponentBandBridge.CumulativeFairResidual
