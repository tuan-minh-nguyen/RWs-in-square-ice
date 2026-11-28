/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeChangingCellGauge
import SquareIce.Components.RawCumulativeMeanCellDihedral
import SquareIce.Components.AEChangingCellResidualDihedralClient

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Reversal statistics for the changing-cutoff cell gauge

Height reversal negates every added normalized dyadic value and preserves the
native component-potential equalities defining the protective cell event.  On a
reversal-invariant law this gives exact cancellation of the full cutoff-interval
value on every reversal-invariant subevent, even after multiplication by any
reversal-invariant old statistic.

This does not make the whole shear correction cancel.  The mixed potential/flux
coefficient of the old response is also reversal-odd, so its product with the
added value is reversal-even.  Thus the genuinely missing input for cancellation
of that product is an added-sign symmetry holding the old mixed coefficient
fixed, not merely global height reversal.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.CumulativeChangingCellGaugeStatistics

open SquareIce Components InfiniteVolume
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralClient
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation FiniteCell.ConstantStreamResponse FiniteCell.CellIsotropy

noncomputable section

/-- The native phase protective condition is invariant under actual height
reversal.  Both activity and the zero-on-infinite component potentials are
transported by the existing pointwise reversal identities. -/
theorem phaseShellConstantBetween_reverse_iff {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (σ : Phase)
    (x y : Lattice) (ω : Environment) :
    PhaseShellConstantBetween B σ x y (SquareIce.reverse ω) ↔
      PhaseShellConstantBetween B σ x y ω := by
  unfold PhaseShellConstantBetween ShellConstantBetween
  rw [show SquareIce.translate (phaseAnchor σ) (SquareIce.reverse ω) =
    SquareIce.reverse (SquareIce.translate (phaseAnchor σ) ω) from rfl]
  simp only [B.isActiveAt_reverse_iff, componentPotentialOrZero_reverse]

/-- Preservation protects every added level and every face of the original
cell simultaneously; no interval or face is discarded. -/
theorem cumulativeCellConstantBetween_reverse_iff
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ω : Environment) :
    CumulativeCellConstantBetween D hfinite M N σ U θ x (SquareIce.reverse ω) ↔
      CumulativeCellConstantBetween D hfinite M N σ U θ x ω := by
  simp only [CumulativeCellConstantBetween, phaseShellConstantBetween_reverse_iff]

/-- The full signed interval value is measurable for every pair of cutoffs. -/
theorem measurable_cumulativeIntervalPhaseValue
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (x : Lattice) :
    Measurable (fun ω => cumulativeIntervalPhaseValue D hfinite M N σ x ω) := by
  unfold cumulativeIntervalPhaseValue
  apply Finset.measurable_sum
  intro n _hn
  exact measurable_normalizedPhaseValue
    (AEActualBandData.dyadicBand D hfinite n) σ x

/-- Height reversal negates the complete sum of all added dyadic levels. -/
theorem cumulativeIntervalPhaseValue_reverse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (x : Lattice) (ω : Environment) :
    cumulativeIntervalPhaseValue D hfinite M N σ x (SquareIce.reverse ω) =
      -cumulativeIntervalPhaseValue D hfinite M N σ x ω := by
  unfold cumulativeIntervalPhaseValue
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _hn
  exact normalizedPhaseValue_reverse
    (AEActualBandData.dyadicBand D hfinite n) σ x ω

/-- General invariant-set form of sign cancellation.  The observable `g` may
retain arbitrary old information, provided that information is fixed by the
same reversal that negates `c`.  No integrability or independent signs are
assumed. -/
theorem integral_indicator_mul_eq_zero_of_reversal
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (S : Set Environment) (g c : Environment → ℝ)
    (hS : ∀ ω, (SquareIce.reverse ω ∈ S) ↔ (ω ∈ S))
    (hg : ∀ ω, g (SquareIce.reverse ω) = g ω)
    (hc : ∀ ω, c (SquareIce.reverse ω) = -c ω) :
    ∫ ω, S.indicator (fun ω => g ω * c ω) ω ∂μ = 0 := by
  classical
  apply CelisoSignSymmetry.integral_eq_zero_of_sign
    InfiniteVolume.reverseEquiv hrev
  intro ω
  rw [show InfiniteVolume.reverseEquiv ω = SquareIce.reverse ω from rfl]
  by_cases hω : ω ∈ S
  · have hrω : SquareIce.reverse ω ∈ S := (hS ω).mpr hω
    simp [Set.indicator_of_mem hω, Set.indicator_of_mem hrω, hg, hc]
  · have hrω : SquareIce.reverse ω ∉ S := fun h => hω ((hS ω).mp h)
    simp [Set.indicator_of_notMem hω, Set.indicator_of_notMem hrω]

/-- The full added interval is orthogonal to every reversal-invariant
observable on every reversal-invariant measurable or nonmeasurable set. -/
theorem integral_cumulativeInterval_mul_invariant_indicator_eq_zero
    {D : StationaryModel} (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (x : Lattice)
    (S : Set Environment) (g : Environment → ℝ)
    (hS : ∀ ω, (SquareIce.reverse ω ∈ S) ↔ (ω ∈ S))
    (hg : ∀ ω, g (SquareIce.reverse ω) = g ω) :
    ∫ ω, S.indicator (fun ω => g ω *
      cumulativeIntervalPhaseValue D hfinite M N σ x ω) ω ∂D.π = 0 := by
  exact integral_indicator_mul_eq_zero_of_reversal hrev S g _ hS hg
    (cumulativeIntervalPhaseValue_reverse D hfinite M N σ x)

/-- Conditional sign cancellation on the actual changing-cell protective
event.  The conditioning observable is any statistic invariant under reversal;
in particular it may be an old diagonal coarse-response coefficient. -/
theorem integral_cumulativeInterval_protective_mul_invariant_eq_zero
    {D : StationaryModel} (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (g : Environment → ℝ) (hg : ∀ ω, g (SquareIce.reverse ω) = g ω) :
    ∫ ω, {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
      (fun ω => g ω * cumulativeIntervalPhaseValue D hfinite M N σ
        (cellAnchor U θ x) ω) ω ∂D.π = 0 := by
  apply integral_cumulativeInterval_mul_invariant_indicator_eq_zero
    hrev hfinite M N σ (cellAnchor U θ x) _ g _ hg
  intro ω
  exact cumulativeCellConstantBetween_reverse_iff D hfinite M N σ U θ x ω

/-- Pure-potential coarse-response coefficients are reversal-even for every
reversal-odd face observable. -/
theorem observableCoarse_reverse_pp_of_odd {H : FaceObservable}
    (hodd : ∀ y ω, H y (SquareIce.reverse ω) = -H y ω)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U)
    (x : Lattice) (ω : Environment) (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (FiniteCell.pair p 0)
      (observableCoarse H U ν hν θ x (SquareIce.reverse ω)
        (FiniteCell.pair q 0)) =
    inner ℝ (FiniteCell.pair p 0)
      (observableCoarse H U ν hν θ x ω (FiniteCell.pair q 0)) := by
  unfold observableCoarse
  have hdata : cellFaceData U θ x (fun y => H y (SquareIce.reverse ω)) =
      -cellFaceData U θ x (fun y => H y ω) := by
    funext f
    exact hodd _ _
  rw [hdata, FiniteCell.SignSymmetry.Grid.streamOperator_neg]
  exact FiniteCell.SignSymmetry.coarseOperator_neg_pp ν hν
    (Rect.streamOperator U (cellFaceData U θ x (fun y => H y ω)))
    (datumConstant U) (Rect.potZero U) (Rect.solZero U) p q

/-- Mixed flux/potential coarse-response coefficients are reversal-odd for
every reversal-odd face observable. -/
theorem observableCoarse_reverse_qp_of_odd {H : FaceObservable}
    (hodd : ∀ y ω, H y (SquareIce.reverse ω) = -H y ω)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U)
    (x : Lattice) (ω : Environment) (q p : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (FiniteCell.pair 0 q)
      (observableCoarse H U ν hν θ x (SquareIce.reverse ω)
        (FiniteCell.pair p 0)) =
    -inner ℝ (FiniteCell.pair 0 q)
      (observableCoarse H U ν hν θ x ω (FiniteCell.pair p 0)) := by
  unfold observableCoarse
  have hdata : cellFaceData U θ x (fun y => H y (SquareIce.reverse ω)) =
      -cellFaceData U θ x (fun y => H y ω) := by
    funext f
    exact hodd _ _
  rw [hdata]
  exact FiniteCell.SignSymmetry.Grid.coarseOperator_streamNeg_qp U
    (cellFaceData U θ x (fun y => H y ω)) ν hν q p

/-- Protected cancellation against the actual old pure-potential coarse
response.  This uses the full cumulative interval and full protective event. -/
theorem integral_cumulativeInterval_protective_mul_oldPP_eq_zero
    {D : StationaryModel} (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (p : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
      (fun ω =>
        inner ℝ (FiniteCell.pair p 0)
          (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
            U ν hν θ x ω (FiniteCell.pair p 0)) *
        cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω) ω
      ∂D.π = 0 := by
  apply integral_cumulativeInterval_protective_mul_invariant_eq_zero
    hrev hfinite M N σ U θ x _ _
  intro ω
  exact observableCoarse_reverse_pp_of_odd
    (cumulativeNormalizedPhaseObservable_reverse D hfinite M σ)
    U ν hν θ x ω p p

/-- Reversal does **not** cancel the actual shear cross term.  Both the added
interval and the old mixed flux/potential coefficient change sign, so their
product is unchanged.  Here `q` is exactly the flux coordinate that arises
from `potentialShearDatum` on the pure-potential datum `pair p 0`. -/
theorem cumulativeInterval_qp_reverse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (q p : EuclideanSpace ℝ (Fin 2)) (ω : Environment) :
    cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x)
        (SquareIce.reverse ω) *
      inner ℝ (FiniteCell.pair 0 q)
        (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
          U ν hν θ x (SquareIce.reverse ω) (FiniteCell.pair p 0)) =
    cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω *
      inner ℝ (FiniteCell.pair 0 q)
        (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
          U ν hν θ x ω (FiniteCell.pair p 0)) := by
  rw [cumulativeIntervalPhaseValue_reverse,
    observableCoarse_reverse_qp_of_odd
      (cumulativeNormalizedPhaseObservable_reverse D hfinite M σ)]
  ring

/-- The signed linear shear correction itself is reversal-even, retaining the
exact factor and sign from the two-cutoff polarization. -/
theorem cumulativeInterval_linearCorrection_qp_reverse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (q p : EuclideanSpace ℝ (Fin 2)) (ω : Environment) :
    -2 * cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x)
        (SquareIce.reverse ω) *
      inner ℝ (FiniteCell.pair 0 q)
        (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
          U ν hν θ x (SquareIce.reverse ω) (FiniteCell.pair p 0)) =
    -2 * cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω *
      inner ℝ (FiniteCell.pair 0 q)
        (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
          U ν hν θ x ω (FiniteCell.pair p 0)) := by
  rw [cumulativeIntervalPhaseValue_reverse,
    observableCoarse_reverse_qp_of_odd
      (cumulativeNormalizedPhaseObservable_reverse D hfinite M σ)]
  ring

/-- The exact potential-only shear coefficient is reversal-even.  This is the
`q`-specialization determined by `potentialShearDatum` itself, rather than a
surrogate mixed response. -/
theorem cumulativeInterval_potentialShearDatum_linearCorrection_reverse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (p : EuclideanSpace ℝ (Fin 2)) (ω : Environment) :
    -2 * cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x)
        (SquareIce.reverse ω) *
      inner ℝ (potentialShearDatum (FiniteCell.pair p 0))
        (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
          U ν hν θ x (SquareIce.reverse ω) (FiniteCell.pair p 0)) =
    -2 * cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω *
      inner ℝ (potentialShearDatum (FiniteCell.pair p 0))
        (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
          U ν hν θ x ω (FiniteCell.pair p 0)) := by
  simpa only [potentialShearDatum, withLp_fst_pair] using
    (cumulativeInterval_linearCorrection_qp_reverse D hfinite M N σ U θ x ν hν
      (vectorOf (constantData 1 (planeOf p))) p ω)

/-- Nonvacuous concrete-law client on the existing dihedral-and-reversal
augmented square-ice orbit.  Its reversal invariance and original all-odd
finite-component field are proved inputs, not freshly assumed sign data. -/
theorem symmetricModel_integral_cumulativeInterval_protective_mul_oldPP_eq_zero
    (M N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (p : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, {ω | CumulativeCellConstantBetween symmetricModel symmetricOddFiniteField
        M N σ U θ x ω}.indicator
      (fun ω =>
        inner ℝ (FiniteCell.pair p 0)
          (observableCoarse
            (cumulativeNormalizedPhaseObservable symmetricModel symmetricOddFiniteField M σ)
            U ν hν θ x ω (FiniteCell.pair p 0)) *
        cumulativeIntervalPhaseValue symmetricModel symmetricOddFiniteField M N σ
          (cellAnchor U θ x) ω) ω ∂symmetricModel.π = 0 := by
  exact integral_cumulativeInterval_protective_mul_oldPP_eq_zero
    measurePreserving_reverse_symmetricModel symmetricOddFiniteField
    M N σ U θ x ν hν p

end
end SquareIce.ComponentBandBridge.CumulativeChangingCellGaugeStatistics
