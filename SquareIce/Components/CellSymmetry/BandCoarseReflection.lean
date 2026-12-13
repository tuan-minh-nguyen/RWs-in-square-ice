import SquareIce.Components.CellSymmetry.FiniteRangeCellReflection

set_option maxHeartbeats 400000

/-!
# Coarse variational covariance of the actual component band

The oriented stream identity involves `-h ∘ r`.  We first transport every
entry in that exact form.  Positive-stream statements are then restricted to
potential/potential and flux/flux blocks, which are even under stream negation.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce.CelisoReflection.BandResponse

open InfiniteVolume _root_.SquareIce.ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner

noncomputable section

local instance bandResponseNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance bandResponseNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

/-- The literal actual-band coarse response. -/
def bandCoarse {ι : Type*} (B : ActualBandData ι) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    Datum2 →ₗ[ℝ] Datum2 :=
  coarseOperator ν hν
    (Rect.streamOperator U (CelisoSignSymmetry.bandCellFaceData B U θ x ω))
    (datumConstant U) (Rect.potZero U) (Rect.solZero U)

/-- The same response for the negated literal band, retained explicitly for
oriented reflection. -/
def negBandCoarse {ι : Type*} (B : ActualBandData ι) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    Datum2 →ₗ[ℝ] Datum2 :=
  coarseOperator ν hν
    (Rect.streamOperator U (-CelisoSignSymmetry.bandCellFaceData B U θ x ω))
    (datumConstant U) (Rect.potZero U) (Rect.solZero U)

/-- Every coarse entry transports under the actual oriented band reflection. -/
theorem negBandCoarse_reflect_inner {ι : Type*} (B : ActualBandData ι)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (P Q : Datum2) :
    inner ℝ (pairEquiv GridReflection.reflectDatumAxis P)
      (negBandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B) U ν hν
        (reflectOffset U θ) (reflectPoint x) ω (pairEquiv GridReflection.reflectDatumAxis Q)) =
    inner ℝ P (bandCoarse B U ν hν θ x (reflectEnvironment ω) Q) := by
  unfold negBandCoarse bandCoarse
  rw [bandCellFaceData_reflect]
  exact GridReflection.coarseOperator_reflect_inner U ν hν
    (CelisoSignSymmetry.bandCellFaceData B U θ x (reflectEnvironment ω)) P Q

/-- Fixed-offset response covariance on any explicitly reflection-invariant law. -/
theorem integral_negBandCoarse_reflect_inner {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment} (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (P Q : Datum2) :
    (∫ ω, inner ℝ (pairEquiv GridReflection.reflectDatumAxis P)
      (negBandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B) U ν hν
        (reflectOffset U θ) (reflectPoint x) ω (pairEquiv GridReflection.reflectDatumAxis Q)) ∂μ) =
    ∫ ω, inner ℝ P (bandCoarse B U ν hν θ x ω Q) ∂μ := by
  have hcomp := MeasurePreserving.integral_comp'
    (f := reflectMeasurableEquiv) hreflect
    (fun ω => inner ℝ P (bandCoarse B U ν hν θ x ω Q))
  change (∫ ω, inner ℝ P
      (bandCoarse B U ν hν θ x (reflectEnvironment ω) Q) ∂μ) = _ at hcomp
  calc
    _ = ∫ ω, inner ℝ P
        (bandCoarse B U ν hν θ x (reflectEnvironment ω) Q) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => negBandCoarse_reflect_inner B U ν hν θ x ω P Q)
    _ = _ := hcomp

@[simp] lemma pairEquiv_reflectDatumAxis_pair_zero (p : EuclideanSpace ℝ (Fin 2)) :
    pairEquiv GridReflection.reflectDatumAxis (pair p 0) =
      pair (GridReflection.reflectDatumAxis p) 0 := by
  apply pair_ext <;> simp [pairEquiv]

@[simp] lemma pairEquiv_reflectDatumAxis_zero_pair (q : EuclideanSpace ℝ (Fin 2)) :
    pairEquiv GridReflection.reflectDatumAxis (pair 0 q) =
      pair 0 (GridReflection.reflectDatumAxis q) := by
  apply pair_ext <;> simp [pairEquiv]

lemma bandCoarse_neg_pp {ι : Type*} (B : ActualBandData ι)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair p 0) (bandCoarse B U ν hν θ x ω (pair q 0)) =
      inner ℝ (pair p 0) (negBandCoarse B U ν hν θ x ω (pair q 0)) := by
  unfold bandCoarse negBandCoarse
  rw [FiniteCell.SignSymmetry.Grid.streamOperator_neg]
  exact (FiniteCell.SignSymmetry.coarseOperator_neg_pp ν hν
    (Rect.streamOperator U (CelisoSignSymmetry.bandCellFaceData B U θ x ω))
    (datumConstant U) (Rect.potZero U) (Rect.solZero U) p q).symm

lemma bandCoarse_neg_qq {ι : Type*} (B : ActualBandData ι)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair 0 p) (bandCoarse B U ν hν θ x ω (pair 0 q)) =
      inner ℝ (pair 0 p) (negBandCoarse B U ν hν θ x ω (pair 0 q)) := by
  unfold bandCoarse negBandCoarse
  rw [FiniteCell.SignSymmetry.Grid.streamOperator_neg]
  exact (FiniteCell.SignSymmetry.coarseOperator_neg_qq ν hν
    (Rect.streamOperator U (CelisoSignSymmetry.bandCellFaceData B U θ x ω))
    (datumConstant U) (Rect.potZero U) (Rect.solZero U) p q).symm

/-- Positive-stream potential/potential covariance: the two diagonal blocks
are even under the stream sign required by oriented reflection. -/
theorem bandCoarse_reflect_pp {ι : Type*} (B : ActualBandData ι)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (bandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B) U ν hν
        (reflectOffset U θ) (reflectPoint x) ω (pair (GridReflection.reflectDatumAxis q) 0)) =
    inner ℝ (pair p 0) (bandCoarse B U ν hν θ x (reflectEnvironment ω) (pair q 0)) := by
  have hneg := negBandCoarse_reflect_inner B U ν hν θ x ω (pair p 0) (pair q 0)
  simp only [pairEquiv_reflectDatumAxis_pair_zero] at hneg
  exact (bandCoarse_neg_pp (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
    U ν hν (reflectOffset U θ) (reflectPoint x) ω
    (GridReflection.reflectDatumAxis p) (GridReflection.reflectDatumAxis q)).trans hneg

/-- Positive-stream flux/flux covariance. -/
theorem bandCoarse_reflect_qq {ι : Type*} (B : ActualBandData ι)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (bandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B) U ν hν
        (reflectOffset U θ) (reflectPoint x) ω (pair 0 (GridReflection.reflectDatumAxis q))) =
    inner ℝ (pair 0 p) (bandCoarse B U ν hν θ x (reflectEnvironment ω) (pair 0 q)) := by
  have hneg := negBandCoarse_reflect_inner B U ν hν θ x ω (pair 0 p) (pair 0 q)
  simp only [pairEquiv_reflectDatumAxis_zero_pair] at hneg
  exact (bandCoarse_neg_qq (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B)
    U ν hν (reflectOffset U θ) (reflectPoint x) ω
    (GridReflection.reflectDatumAxis p) (GridReflection.reflectDatumAxis q)).trans hneg

/-- Expected positive-stream potential/potential covariance at a fixed offset. -/
theorem integral_bandCoarse_reflect_pp {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment} (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (bandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B) U ν hν
        (reflectOffset U θ) (reflectPoint x) ω (pair (GridReflection.reflectDatumAxis q) 0)) ∂μ) =
    ∫ ω, inner ℝ (pair p 0) (bandCoarse B U ν hν θ x ω (pair q 0)) ∂μ := by
  calc
    _ = ∫ ω, inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
        (negBandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B) U ν hν
          (reflectOffset U θ) (reflectPoint x) ω (pair (GridReflection.reflectDatumAxis q) 0)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => bandCoarse_neg_pp
        (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B) U ν hν
        (reflectOffset U θ) (reflectPoint x) ω
        (GridReflection.reflectDatumAxis p) (GridReflection.reflectDatumAxis q))
    _ = _ := by
      simpa only [pairEquiv_reflectDatumAxis_pair_zero] using
        integral_negBandCoarse_reflect_inner B hreflect U ν hν θ x (pair p 0) (pair q 0)

/-- Expected positive-stream flux/flux covariance at a fixed offset. -/
theorem integral_bandCoarse_reflect_qq {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment} (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (bandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B) U ν hν
        (reflectOffset U θ) (reflectPoint x) ω (pair 0 (GridReflection.reflectDatumAxis q))) ∂μ) =
    ∫ ω, inner ℝ (pair 0 p) (bandCoarse B U ν hν θ x ω (pair 0 q)) ∂μ := by
  calc
    _ = ∫ ω, inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
        (negBandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B) U ν hν
          (reflectOffset U θ) (reflectPoint x) ω (pair 0 (GridReflection.reflectDatumAxis q))) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => bandCoarse_neg_qq
        (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B) U ν hν
        (reflectOffset U θ) (reflectPoint x) ω
        (GridReflection.reflectDatumAxis p) (GridReflection.reflectDatumAxis q))
    _ = _ := by
      simpa only [pairEquiv_reflectDatumAxis_zero_pair] using
        integral_negBandCoarse_reflect_inner B hreflect U ν hν θ x (pair 0 p) (pair 0 q)

/-- Actual finite-torus potential/potential specialization. -/
theorem integral_bandCoarse_reflect_pp_finiteVolume {ι : Type*} (B : ActualBandData ι)
    (n : ℕ) [NeZero n] (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (θ : GridOffset U) (x : Lattice) (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (bandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B) U ν hν
        (reflectOffset U θ) (reflectPoint x) ω (pair (GridReflection.reflectDatumAxis q) 0))
      ∂TorusLimit.finiteVolumeMeasure n) =
    ∫ ω, inner ℝ (pair p 0) (bandCoarse B U ν hν θ x ω (pair q 0))
      ∂TorusLimit.finiteVolumeMeasure n :=
  integral_bandCoarse_reflect_pp B (measurePreserving_reflect_finiteVolume n)
    U ν hν θ x p q

/-- Every supplied weak torus-cluster law has the same diagonal covariance. -/
theorem integral_bandCoarse_reflect_pp_of_torus_cluster {ι : Type*} (B : ActualBandData ι)
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (TorusLimit.torusProbability ∘ φ)
      Filter.atTop (nhds π))
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (bandCoarse (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B) U ν hν
        (reflectOffset U θ) (reflectPoint x) ω (pair (GridReflection.reflectDatumAxis q) 0))
      ∂(π : Measure Environment)) =
    ∫ ω, inner ℝ (pair p 0) (bandCoarse B U ν hν θ x ω (pair q 0))
      ∂(π : Measure Environment) :=
  integral_bandCoarse_reflect_pp B (measurePreserving_reflect_of_torus_cluster hlim)
    U ν hν θ x p q

/-- Exact phase-value reflection before deleting the remaining odd-anchor
translation.  Phase zero is the actual band; phase one retains its reflected
odd anchor, so no conditional-phase scalarity is inferred here. -/
theorem phaseValue_reflect {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (x : Lattice) (ω : Environment) :
    (CelisoReflection.ComponentBandBridge.ActualBandData.reflect B).phaseValue σ x ω =
      B.value (reflectPoint (x - phaseAnchor σ))
        (translate (reflectPoint (phaseAnchor σ)) (reflectEnvironment ω)) := by
  rw [ActualBandData.phaseValue, CelisoReflection.ComponentBandBridge.ActualBandData.value_reflect,
    reflectEnvironment_translate]

end
end SquareIce.CelisoReflection.BandResponse
