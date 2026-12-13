import SquareIce.Components.CellSymmetry.PhaseAnchorCellReflection

set_option maxHeartbeats 400000

/-!
# Fixed-centre phase-cell reflection with the correct marked representative

The previous file shows that reflecting an arbitrary fixed marked band leaves
an even spatial displacement in the odd phase.  The genuine phase-covariant
representative removes it: reflect `B.phaseTranslatedData σ dσ`, not merely
`B`.  This file proves the resulting fixed-centre, phase-conditional cell law.
No equality in distribution between `B` and `B.reflect` is used.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce.CelisoReflection.PhaseResponse

open InfiniteVolume _root_.SquareIce.ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open BandResponse

noncomputable section

/-- The marked band transported by reflection on a fixed phase sector.  The
odd phase uses a shifted-seed representative before reflecting the geometry. -/
noncomputable def phaseReflectedData {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) : ActualBandData ι :=
  CelisoReflection.ComponentBandBridge.ActualBandData.reflect
    (B.phaseTranslatedData σ (reflectionAnchorDisplacement σ))

/-- Fixed-centre phase-value covariance with all seed translation explicit. -/
theorem phaseValue_phaseReflectedData {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (x : Lattice) (ω : Environment) :
    (phaseReflectedData B σ).phaseValue σ x ω =
      B.phaseValue σ (reflectPoint x) (reflectEnvironment ω) := by
  let d := reflectionAnchorDisplacement σ
  let C := B.phaseTranslatedData σ d
  have hd : InfiniteVolume.PhaseAugmented.phaseIncrement d = 0 := by
    dsimp [d]
    exact phaseIncrement_reflectionAnchorDisplacement σ
  have hR := phaseValue_reflect_reanchor C σ x ω
  have hT := B.phaseValue_phaseTranslatedData_translate σ d
    (reflectPoint x - d) (reflectEnvironment ω)
  rw [hd, add_zero, sub_add_cancel] at hT
  exact hR.trans hT

/-- The fixed-centre local face-data identity induced by the phase-covariant
marked representative. -/
theorem phaseCellFaceData_phaseReflectedData {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    phaseCellFaceData (phaseReflectedData B σ) σ U
        (reflectOffset U θ) (reflectPoint x) ω =
      reflectFaceHeight U
        (phaseCellFaceData B σ U θ x (reflectEnvironment ω)) := by
  unfold phaseCellFaceData
  have hfun : (fun y => (phaseReflectedData B σ).phaseValue σ y ω) =
      (fun y => B.phaseValue σ (reflectPoint y) (reflectEnvironment ω)) := by
    funext y
    exact phaseValue_phaseReflectedData B σ y ω
  rw [hfun]
  exact cellFaceData_reflect U θ x
    (fun z => B.phaseValue σ z (reflectEnvironment ω))

/-- Oriented coarse-response identity with the correctly reflected phase data. -/
theorem negPhaseBandCoarse_phaseReflectedData_inner {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (P Q : Datum2) :
    inner ℝ (pairEquiv GridReflection.reflectDatumAxis P)
      (negPhaseBandCoarse (phaseReflectedData B σ) σ U ν hν
        (reflectOffset U θ) (reflectPoint x) ω
        (pairEquiv GridReflection.reflectDatumAxis Q)) =
    inner ℝ P (phaseBandCoarse B σ U ν hν θ x (reflectEnvironment ω) Q) := by
  unfold negPhaseBandCoarse phaseBandCoarse
  rw [phaseCellFaceData_phaseReflectedData]
  exact GridReflection.coarseOperator_reflect_inner U ν hν
    (phaseCellFaceData B σ U θ x (reflectEnvironment ω)) P Q

/-- Phase-conditional pp covariance at the same cell centre. -/
theorem phaseBandCoarse_phaseReflectedData_pp {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (phaseBandCoarse (phaseReflectedData B σ) σ U ν hν
        (reflectOffset U θ) (reflectPoint x) ω
        (pair (GridReflection.reflectDatumAxis q) 0)) =
    inner ℝ (pair p 0)
      (phaseBandCoarse B σ U ν hν θ x (reflectEnvironment ω) (pair q 0)) := by
  have hneg := negPhaseBandCoarse_phaseReflectedData_inner B σ U ν hν θ x ω
    (pair p 0) (pair q 0)
  simp only [pairEquiv_reflectDatumAxis_pair_zero] at hneg
  exact (phaseBandCoarse_neg_pp (phaseReflectedData B σ) σ U ν hν
    (reflectOffset U θ) (reflectPoint x) ω
    (GridReflection.reflectDatumAxis p) (GridReflection.reflectDatumAxis q)).trans hneg

/-- Phase-conditional qq covariance at the same cell centre. -/
theorem phaseBandCoarse_phaseReflectedData_qq {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (phaseBandCoarse (phaseReflectedData B σ) σ U ν hν
        (reflectOffset U θ) (reflectPoint x) ω
        (pair 0 (GridReflection.reflectDatumAxis q))) =
    inner ℝ (pair 0 p)
      (phaseBandCoarse B σ U ν hν θ x (reflectEnvironment ω) (pair 0 q)) := by
  have hneg := negPhaseBandCoarse_phaseReflectedData_inner B σ U ν hν θ x ω
    (pair 0 p) (pair 0 q)
  simp only [pairEquiv_reflectDatumAxis_zero_pair] at hneg
  exact (phaseBandCoarse_neg_qq (phaseReflectedData B σ) σ U ν hν
    (reflectOffset U θ) (reflectPoint x) ω
    (GridReflection.reflectDatumAxis p) (GridReflection.reflectDatumAxis q)).trans hneg

/-- Expected phase-conditional pp law on an arbitrary reflection-invariant
environment measure; no translation stationarity is needed. -/
theorem integral_phaseBandCoarse_phaseReflectedData_pp {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment} (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (phaseBandCoarse (phaseReflectedData B σ) σ U ν hν
        (reflectOffset U θ) (reflectPoint x) ω
        (pair (GridReflection.reflectDatumAxis q) 0)) ∂μ) =
    ∫ ω, inner ℝ (pair p 0)
      (phaseBandCoarse B σ U ν hν θ x ω (pair q 0)) ∂μ := by
  have hcomp := MeasurePreserving.integral_comp'
    (f := reflectMeasurableEquiv) hreflect
    (fun ω => inner ℝ (pair p 0) (phaseBandCoarse B σ U ν hν θ x ω (pair q 0)))
  change (∫ ω, inner ℝ (pair p 0)
      (phaseBandCoarse B σ U ν hν θ x (reflectEnvironment ω) (pair q 0)) ∂μ) = _ at hcomp
  calc
    _ = ∫ ω, inner ℝ (pair p 0)
        (phaseBandCoarse B σ U ν hν θ x (reflectEnvironment ω) (pair q 0)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => phaseBandCoarse_phaseReflectedData_pp B σ U ν hν θ x ω p q)
    _ = _ := hcomp

/-- Expected phase-conditional qq law at a fixed offset and centre. -/
theorem integral_phaseBandCoarse_phaseReflectedData_qq {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment} (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (phaseBandCoarse (phaseReflectedData B σ) σ U ν hν
        (reflectOffset U θ) (reflectPoint x) ω
        (pair 0 (GridReflection.reflectDatumAxis q))) ∂μ) =
    ∫ ω, inner ℝ (pair 0 p)
      (phaseBandCoarse B σ U ν hν θ x ω (pair 0 q)) ∂μ := by
  have hcomp := MeasurePreserving.integral_comp'
    (f := reflectMeasurableEquiv) hreflect
    (fun ω => inner ℝ (pair 0 p) (phaseBandCoarse B σ U ν hν θ x ω (pair 0 q)))
  change (∫ ω, inner ℝ (pair 0 p)
      (phaseBandCoarse B σ U ν hν θ x (reflectEnvironment ω) (pair 0 q)) ∂μ) = _ at hcomp
  calc
    _ = ∫ ω, inner ℝ (pair 0 p)
        (phaseBandCoarse B σ U ν hν θ x (reflectEnvironment ω) (pair 0 q)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => phaseBandCoarse_phaseReflectedData_qq B σ U ν hν θ x ω p q)
    _ = _ := hcomp

/-- Phase-conditional pp covariance after the actual uniform-offset average. -/
theorem integral_offset_phaseBandCoarse_phaseReflectedData_pp {ι : Type*}
    (B : ActualBandData ι) {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (x : Lattice) (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ, ∫ ω, inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (phaseBandCoarse (phaseReflectedData B σ) σ U ν hν θ (reflectPoint x) ω
        (pair (GridReflection.reflectDatumAxis q) 0)) ∂μ ∂offsetLaw U) =
    ∫ θ, ∫ ω, inner ℝ (pair p 0)
      (phaseBandCoarse B σ U ν hν θ x ω (pair q 0)) ∂μ ∂offsetLaw U := by
  let L : GridOffset U → ℝ := fun η => ∫ ω,
    inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (phaseBandCoarse (phaseReflectedData B σ) σ U ν hν η (reflectPoint x) ω
        (pair (GridReflection.reflectDatumAxis q) 0)) ∂μ
  let F : GridOffset U → ℝ := fun η => ∫ ω, inner ℝ (pair p 0)
    (phaseBandCoarse B σ U ν hν η x ω (pair q 0)) ∂μ
  have hcomp := MeasurePreserving.integral_comp'
    (f := reflectOffsetEquiv U) (measurePreserving_reflectOffset U) L
  change (∫ η, L (reflectOffset U η) ∂offsetLaw U) = ∫ η, L η ∂offsetLaw U at hcomp
  calc
    ∫ η, L η ∂offsetLaw U = ∫ η, L (reflectOffset U η) ∂offsetLaw U := hcomp.symm
    _ = ∫ η, F η ∂offsetLaw U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun η => integral_phaseBandCoarse_phaseReflectedData_pp
        B hreflect σ U ν hν η x p q)

/-- Phase-conditional qq covariance after the actual uniform-offset average. -/
theorem integral_offset_phaseBandCoarse_phaseReflectedData_qq {ι : Type*}
    (B : ActualBandData ι) {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (x : Lattice) (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ, ∫ ω, inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (phaseBandCoarse (phaseReflectedData B σ) σ U ν hν θ (reflectPoint x) ω
        (pair 0 (GridReflection.reflectDatumAxis q))) ∂μ ∂offsetLaw U) =
    ∫ θ, ∫ ω, inner ℝ (pair 0 p)
      (phaseBandCoarse B σ U ν hν θ x ω (pair 0 q)) ∂μ ∂offsetLaw U := by
  let L : GridOffset U → ℝ := fun η => ∫ ω,
    inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (phaseBandCoarse (phaseReflectedData B σ) σ U ν hν η (reflectPoint x) ω
        (pair 0 (GridReflection.reflectDatumAxis q))) ∂μ
  let F : GridOffset U → ℝ := fun η => ∫ ω, inner ℝ (pair 0 p)
    (phaseBandCoarse B σ U ν hν η x ω (pair 0 q)) ∂μ
  have hcomp := MeasurePreserving.integral_comp'
    (f := reflectOffsetEquiv U) (measurePreserving_reflectOffset U) L
  change (∫ η, L (reflectOffset U η) ∂offsetLaw U) = ∫ η, L η ∂offsetLaw U at hcomp
  calc
    ∫ η, L η ∂offsetLaw U = ∫ η, L (reflectOffset U η) ∂offsetLaw U := hcomp.symm
    _ = ∫ η, F η ∂offsetLaw U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun η => integral_phaseBandCoarse_phaseReflectedData_qq
        B hreflect σ U ν hν η x p q)

end
end SquareIce.CelisoReflection.PhaseResponse

namespace SquareIce.CelisoReflection.PhaseResponse

open InfiniteVolume _root_.SquareIce.ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open BandResponse

noncomputable section

/-- Actual finite-torus phase-conditional pp law at fixed centre, with the
correct phase-dependent reflected seeds and the real uniform offset average. -/
theorem integral_offset_phaseReflectedData_pp_finiteVolume {ι : Type*}
    (B : ActualBandData ι) (n : ℕ) [NeZero n]
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (x : Lattice) (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ, ∫ ω, inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (phaseBandCoarse (phaseReflectedData B σ) σ U ν hν θ (reflectPoint x) ω
        (pair (GridReflection.reflectDatumAxis q) 0))
      ∂TorusLimit.finiteVolumeMeasure n ∂offsetLaw U) =
    ∫ θ, ∫ ω, inner ℝ (pair p 0)
      (phaseBandCoarse B σ U ν hν θ x ω (pair q 0))
      ∂TorusLimit.finiteVolumeMeasure n ∂offsetLaw U := by
  exact integral_offset_phaseBandCoarse_phaseReflectedData_pp B
    (measurePreserving_reflect_finiteVolume n) σ U ν hν x p q

/-- Actual finite-torus phase-conditional qq law at fixed centre. -/
theorem integral_offset_phaseReflectedData_qq_finiteVolume {ι : Type*}
    (B : ActualBandData ι) (n : ℕ) [NeZero n]
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (x : Lattice) (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ, ∫ ω, inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (phaseBandCoarse (phaseReflectedData B σ) σ U ν hν θ (reflectPoint x) ω
        (pair 0 (GridReflection.reflectDatumAxis q)))
      ∂TorusLimit.finiteVolumeMeasure n ∂offsetLaw U) =
    ∫ θ, ∫ ω, inner ℝ (pair 0 p)
      (phaseBandCoarse B σ U ν hν θ x ω (pair 0 q))
      ∂TorusLimit.finiteVolumeMeasure n ∂offsetLaw U := by
  exact integral_offset_phaseBandCoarse_phaseReflectedData_qq B
    (measurePreserving_reflect_finiteVolume n) σ U ν hν x p q

/-- Weak torus-cluster phase-conditional pp law at fixed centre. -/
theorem integral_offset_phaseReflectedData_pp_of_torus_cluster {ι : Type*}
    (B : ActualBandData ι) {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (TorusLimit.torusProbability ∘ φ)
      Filter.atTop (nhds π))
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (x : Lattice) (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ, ∫ ω, inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (phaseBandCoarse (phaseReflectedData B σ) σ U ν hν θ (reflectPoint x) ω
        (pair (GridReflection.reflectDatumAxis q) 0))
      ∂(π : Measure Environment) ∂offsetLaw U) =
    ∫ θ, ∫ ω, inner ℝ (pair p 0)
      (phaseBandCoarse B σ U ν hν θ x ω (pair q 0))
      ∂(π : Measure Environment) ∂offsetLaw U := by
  exact integral_offset_phaseBandCoarse_phaseReflectedData_pp B
    (measurePreserving_reflect_of_torus_cluster hlim) σ U ν hν x p q

/-- Weak torus-cluster phase-conditional qq law at fixed centre. -/
theorem integral_offset_phaseReflectedData_qq_of_torus_cluster {ι : Type*}
    (B : ActualBandData ι) {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (TorusLimit.torusProbability ∘ φ)
      Filter.atTop (nhds π))
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (x : Lattice) (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ, ∫ ω, inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (phaseBandCoarse (phaseReflectedData B σ) σ U ν hν θ (reflectPoint x) ω
        (pair 0 (GridReflection.reflectDatumAxis q)))
      ∂(π : Measure Environment) ∂offsetLaw U) =
    ∫ θ, ∫ ω, inner ℝ (pair 0 p)
      (phaseBandCoarse B σ U ν hν θ x ω (pair 0 q))
      ∂(π : Measure Environment) ∂offsetLaw U := by
  exact integral_offset_phaseBandCoarse_phaseReflectedData_qq B
    (measurePreserving_reflect_of_torus_cluster hlim) σ U ν hν x p q

end
end SquareIce.CelisoReflection.PhaseResponse
