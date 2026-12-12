/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFixedPhaseCeliso
import SquareIce.Components.AEChangingCellResidualDirectDefect
import SquareIce.Components.AESaturatedFairCelener
import SquareIce.InfiniteVolume.AugmentedResidualCurrent

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option autoImplicit false

/-!
# Cell averages for the cumulative height field

We integrate the cell observables over the phase and the independent offset.
We also verify that the field at a fixed cutoff has finite range at each face.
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

/-- Finite scalar range of the actual normalized cumulative phase sections. -/
theorem cumulativeNormalized_finiteRange
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (x : Lattice) :
    (Set.range (fun ω => (cumulativeAugmentedFaceField D hfinite N).toFun
      (ω, σ) x)).Finite := by
  exact finite_range_cumulativeNormalizedPhaseObservable D hfinite N σ x

end
end SquareIce.ComponentBandBridge.CumulativeFairResidual
