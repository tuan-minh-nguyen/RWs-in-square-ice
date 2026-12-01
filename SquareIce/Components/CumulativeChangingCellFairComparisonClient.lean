import SquareIce.Components.CumulativeChangingCellFairComparison
import SquareIce.TorusLimit.CommonLawCoherentGeometry

set_option autoImplicit false

/- Literal and actual-model clients for the fair protected comparison. -/
open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter Topology

namespace SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison

open SquareIce Components InfiniteVolume
open SquareIce.TorusLimit
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCoherentGeometry
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellQuadraticShearMoment
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.RawCumulativePhysicalComparison
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments
open InfiniteVolume.NativeAbsoluteBandKhintchineRate
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CellGrid SquareIce.FiniteCell
open FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance clientNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance clientNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

example
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (U : Rect) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs) :
    let A : Set (Ω × GridOffset U) := {a |
      CumulativeCellConstantBetween D hfinite M N a.1.2 U a.2 x a.1.1}
    let c := fun a : Ω × GridOffset U => cumulativeIntervalPhaseValue D hfinite M N
      a.1.2 (cellAnchor U a.2 x) a.1.1
    let J := potentialShearDatum P
    let old := fun a : Ω × GridOffset U => observableCoarse
      (cumulativeNormalizedPhaseObservable D hfinite M a.1.2) U ν hν a.2 x a.1.1
    let new := fun a : Ω × GridOffset U => observableCoarse
      (cumulativeNormalizedPhaseObservable D hfinite N a.1.2) U ν hν a.2 x a.1.1
    let q := fun a : Ω × GridOffset U => A.indicator
      (fun a => c a ^ 2 * inner ℝ J (old a J)) a
    ((∫ a, A.indicator (fun a => inner ℝ P (new a P) - inner ℝ P (old a P)) a
        ∂(law D).prod (offsetLaw U)) = ∫ a, q a ∂(law D).prod (offsetLaw U)) ∧
      0 ≤ (∫ a, q a ∂(law D).prod (offsetLaw U)) ∧
      (∫ a, q a ∂(law D).prod (offsetLaw U)) ≤
        4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
          ((ComponentSigns.oddDF 1 : ℝ) * Cs *
            (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) := by
  exact integral_fair_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadratic
    D E hcross S hfinite hMN U x ν hν P Cs hCs hsource

example
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (U : Rect) (x : Lattice) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    let J := potentialShearDatum P
    let q := fun (σ : Phase) (θ : GridOffset U) (ω : Environment) =>
      {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
        (fun ω => cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω ^ 2 *
          inner ℝ J (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
            U ν hν θ x ω J)) ω
    (∫ a : Ω × GridOffset U,
      {a | CumulativeCellConstantBetween D hfinite M N a.1.2 U a.2 x a.1.1}.indicator
        (fun a => cumulativeIntervalPhaseValue D hfinite M N a.1.2
          (cellAnchor U a.2 x) a.1.1 ^ 2 *
          inner ℝ J (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M a.1.2)
            U ν hν a.2 x a.1.1 J)) a ∂(law D).prod (offsetLaw U)) =
      (Rect.area U)⁻¹ * ∑ r : ZMod U.m, ∑ s : ZMod U.n,
        ∫ σ, ∫ ω, q σ (r, s) ω ∂D.π ∂phaseLaw := by
  exact integral_fair_protective_quadraticShear_eq_area_inv_sum
    D hfinite M N U x ν hν P

/-- The area-uniform denominator in the offset-sum statement is nonzero for
every genuine rectangle. -/
example (U : Rect) : 0 < Rect.area U := Rect.area_pos U
example (U : Rect) : (Rect.area U)⁻¹ ≠ 0 := inv_ne_zero (Rect.area_ne_zero U)

/- Actual common-law client.  The sign law and finiteness witness are
obtained from the accepted common-law package; crossing and source estimates
remain explicit hypotheses of the comparison. -/
example
    (E₀ : E1.BalancedPlaneLimit)
    (hraw : Tendsto evenTorusProbability atTop (𝓝 E₀.law))
    {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    {arrows : ι → Environment} (harrows : AEMeasurable arrows μ)
    (hπ : Measure.map arrows μ = E₀.model.π) (height : ι → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    {β : ℝ} (hβ : 0 < β)
    (htail : ∀ v : Lattice, OddFace v → ∀ R : ℕ, 8 ≤ R →
      μ {s | ¬ Nonempty (JordanNestedAlternatingCircuits (height s) v 4 R)} ≤
        ENNReal.ofReal ((4 / (R : ℝ)) ^ β))
    (C : CrossingArmTails Environment Lattice Lattice E₀.model.π)
    (hcross : ActualSameScaleCrossingInterface E₀.model C)
    {M N : ℕ} (hMN : M ≤ N) (U : Rect) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂E₀.model.π) ≤ Cs) :
    ∃ hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂E₀.model.π, FiniteComponentAt seed.1 ω,
      let A : Set (Ω × GridOffset U) := {a |
        CumulativeCellConstantBetween E₀.model hfinite M N a.1.2 U a.2 x a.1.1}
      let c := fun a : Ω × GridOffset U => cumulativeIntervalPhaseValue E₀.model hfinite M N
        a.1.2 (cellAnchor U a.2 x) a.1.1
      let J := potentialShearDatum P
      let old := fun a : Ω × GridOffset U => observableCoarse
        (cumulativeNormalizedPhaseObservable E₀.model hfinite M a.1.2) U ν hν a.2 x a.1.1
      let new := fun a : Ω × GridOffset U => observableCoarse
        (cumulativeNormalizedPhaseObservable E₀.model hfinite N a.1.2) U ν hν a.2 x a.1.1
      let q := fun a : Ω × GridOffset U => A.indicator
        (fun a => c a ^ 2 * inner ℝ J (old a J)) a
      ((∫ a, A.indicator (fun a => inner ℝ P (new a P) - inner ℝ P (old a P)) a
          ∂(law E₀.model).prod (offsetLaw U)) =
        ∫ a, q a ∂(law E₀.model).prod (offsetLaw U)) ∧
        0 ≤ (∫ a, q a ∂(law E₀.model).prod (offsetLaw U)) ∧
        (∫ a, q a ∂(law E₀.model).prod (offsetLaw U)) ≤
          4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
            ((ComponentSigns.oddDF 1 : ℝ) * Cs *
              (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) := by
  obtain ⟨hflip, S, hfinite, hgeometry, hcov, hne, hmarked⟩ :=
    commonLimit_nativeDLR_coherentE3_planar_oneCopy_unsignedCovariance
      E₀ hraw harrows hπ height hheight hβ htail
  exact ⟨hfinite,
    integral_fair_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadratic
      E₀.model C hcross S hfinite hMN U x ν hν P Cs hCs hsource⟩


end
end SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison
