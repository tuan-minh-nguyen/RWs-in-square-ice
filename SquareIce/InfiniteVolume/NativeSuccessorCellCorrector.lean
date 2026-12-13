/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativePhaseJointMultiplicityDictionary
import SquareIce.Analysis.FiniteCell.CellGridPerturbation
import SquareIce.Components.SaturatedBands.FairLocalStatistics

set_option maxHeartbeats 800000

/-!
# The successor-cutoff cell corrector

At a successor cutoff the coefficient field is the old cumulative normalized
field plus the new normalized dyadic band. The local corrector is not additive
in that field: the field also occurs in the skew stream operator. This file
subtracts the two actual minimizer Euler equations. The resulting linear weak
system has the new operator applied to the minimizer difference and an explicit
source built from the new-band operator and the old minimizer.

The second part retains both mixed Dirichlet terms in the massive-primal
energy of the corrector difference. Its integrated form is measure-free apart
from the displayed integrability hypotheses. In particular, it neither
constructs a finite-range higher normalized band nor assumes multiplicity one.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseJointFidelity
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- Cell restriction of the one-copy normalized phase field. Unlike the raw
`phaseCellFaceData`, this contains the reciprocal component multiplicities. -/
def normalizedPhaseCellFaceData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (σ : Phase) (U : Rect)
    (θ : GridOffset U) (x : Lattice) (ω : Environment) : Rect.Face U → ℝ :=
  cellFaceData U θ x (fun y => normalizedPhaseValue B σ y ω)

/-- The literal cell data of the native cumulative normalized phase cutoff on
its phase-augmented environment and independent offset. -/
def cumulativeNormalizedPhaseCellFaceData (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (a : Ω × GridOffset U) (x : Lattice) : Rect.Face U → ℝ :=
  cellFaceData U a.2 x (fun y =>
    (cumulativeNormalizedPhaseField D hfinite N).toFun a.1.2 a.1.1 y)

/-- At a successor cutoff the cell datum is the old datum plus the literal
one-copy normalized next band, pointwise on every cell face. -/
theorem cumulativeNormalizedPhaseCellFaceData_succ_apply
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (a : Ω × GridOffset U) (x : Lattice) (f : Rect.Face U) :
    cumulativeNormalizedPhaseCellFaceData D hfinite (N + 1) U a x f =
      cumulativeNormalizedPhaseCellFaceData D hfinite N U a x f +
        normalizedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite (N + 1))
          a.1.2 U a.2 x a.1.1 f := by
  unfold cumulativeNormalizedPhaseCellFaceData normalizedPhaseCellFaceData cellFaceData
  exact cumulativeNormalizedPhaseField_succ_apply D hfinite N a.1.2 a.1.1
    (cellAnchor U a.2 x + ((f.1.val : ℤ), (f.2.val : ℤ)))

/-- Function-level form of the successor cell-data decomposition. -/
theorem cumulativeNormalizedPhaseCellFaceData_succ
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (a : Ω × GridOffset U) (x : Lattice) :
    cumulativeNormalizedPhaseCellFaceData D hfinite (N + 1) U a x =
      fun f => cumulativeNormalizedPhaseCellFaceData D hfinite N U a x f +
        normalizedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite (N + 1))
          a.1.2 U a.2 x a.1.1 f := by
  funext f
  exact cumulativeNormalizedPhaseCellFaceData_succ_apply D hfinite N U a x f

/-- The stream operator of the successor is exactly the old operator plus the
operator of the literal next normalized band. -/
theorem streamOperator_cumulativeNormalizedPhaseCellFaceData_succ
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (a : Ω × GridOffset U) (x : Lattice) :
    Rect.streamOperator U (cumulativeNormalizedPhaseCellFaceData D hfinite (N + 1) U a x) =
      Rect.streamOperator U (cumulativeNormalizedPhaseCellFaceData D hfinite N U a x) +
        Rect.streamOperator U
          (normalizedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite (N + 1))
            a.1.2 U a.2 x a.1.1) := by
  rw [cumulativeNormalizedPhaseCellFaceData_succ D hfinite N U a x]
  exact Rect.streamOperator_add U _ _

variable {E D₂ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D₂] [InnerProductSpace ℝ D₂]
  [FiniteDimensional ℝ D₂]

/-- The source in the exact minimizer-difference equation. It uses the old
minimizer and residual and the new-band operator; no band-corrector minimizer is
inserted in place of the actual difference of the two cumulative minimizers. -/
def bandMinimizerSource (ν : ℝ) (K₀ Kb : E →ₗ[ℝ] E) (X₀ : PairSpace E) : PairSpace E :=
  FiniteCell.pair
    (-ν⁻¹ • (Kb.adjoint (WithLp.snd X₀ - K₀ (WithLp.fst X₀)) -
      (K₀ + Kb).adjoint (Kb (WithLp.fst X₀))))
    (-ν⁻¹ • Kb (WithLp.fst X₀))

/-- Algebraic operator increment, with both skew and mass terms retained. -/
theorem cellOperator_add_sub_eq_bandMinimizerSource
    (ν : ℝ) (K₀ Kb : E →ₗ[ℝ] E) (X₀ : PairSpace E) :
    cellOperator ν (K₀ + Kb) X₀ - cellOperator ν K₀ X₀ =
      bandMinimizerSource ν K₀ Kb X₀ := by
  apply FiniteCell.pair_ext <;>
    simp [FiniteCell.cellOperator, bandMinimizerSource, sub_eq_add_neg] <;> module

/-- Exact linear weak elliptic system for the difference of two minimizers
whose skew operators differ by `Kb`. -/
theorem primalMinimizer_sub_euler_add_operator
    (ν : ℝ) (hν : 0 < ν) (K₀ Kb : E →ₗ[ℝ] E)
    (c : D₂ →ₗ[ℝ] E) (V S : Submodule ℝ E) (Q : PairSpace D₂)
    (v : PairSpace E) (hv : v ∈ pairSubspace V S) :
    inner ℝ v
      (cellOperator ν (K₀ + Kb)
          (primalMinimizer ν hν (K₀ + Kb) c V S Q - primalMinimizer ν hν K₀ c V S Q) +
        bandMinimizerSource ν K₀ Kb (primalMinimizer ν hν K₀ c V S Q)) = 0 := by
  have hnew := primalMinimizer_euler_operator ν hν (K₀ + Kb) c V S Q v hv
  have hold := primalMinimizer_euler_operator ν hν K₀ c V S Q v hv
  rw [← cellOperator_add_sub_eq_bandMinimizerSource]
  simp only [map_sub, inner_add_right, inner_sub_right]
  linear_combination hnew - hold

/-- The same weak system on an actual rectangular local cell. -/
theorem localPrimalMinimizer_sub_euler_add_cellData
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g₀ gb : Rect.Face U → ℝ) (Q : Datum2)
    (v : PairSpace (Rect.EdgeField U)) (hv : v ∈ pairSubspace (Rect.potZero U) (Rect.solZero U)) :
    inner ℝ v
      (cellOperator ν
          (Rect.streamOperator U g₀ + Rect.streamOperator U gb)
          (localPrimalMinimizer U ν hν (fun f => g₀ f + gb f) Q -
            localPrimalMinimizer U ν hν g₀ Q) +
        bandMinimizerSource ν (Rect.streamOperator U g₀) (Rect.streamOperator U gb)
          (localPrimalMinimizer U ν hν g₀ Q)) = 0 := by
  simpa only [localPrimalMinimizer, Rect.streamOperator_add] using
    (primalMinimizer_sub_euler_add_operator ν hν
      (Rect.streamOperator U g₀) (Rect.streamOperator U gb)
      (datumConstant U) (Rect.potZero U) (Rect.solZero U) Q v hv)

/-- **Native successor corrector equation.** The unknown is the literal
successor-minus-predecessor minimizer. The source uses only the old minimizer
and the literal normalized next-band stream operator. -/
theorem cumulativeSuccessor_minimizer_euler
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (a : Ω × GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    (v : PairSpace (Rect.EdgeField U)) (hv : v ∈ pairSubspace (Rect.potZero U) (Rect.solZero U)) :
    let g₀ := cumulativeNormalizedPhaseCellFaceData D hfinite N U a x
    let gb := normalizedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite (N + 1))
      a.1.2 U a.2 x a.1.1
    let K₀ := Rect.streamOperator U g₀
    let Kb := Rect.streamOperator U gb
    inner ℝ v
      (cellOperator ν (K₀ + Kb)
          (localPrimalMinimizer U ν hν
              (cumulativeNormalizedPhaseCellFaceData D hfinite (N + 1) U a x) Q -
            localPrimalMinimizer U ν hν g₀ Q) +
        bandMinimizerSource ν K₀ Kb (localPrimalMinimizer U ν hν g₀ Q)) = 0 := by
  dsimp only
  rw [cumulativeNormalizedPhaseCellFaceData_succ D hfinite N U a x]
  exact localPrimalMinimizer_sub_euler_add_cellData U ν hν _ _ Q v hv

/-- The gradient of the actual potential difference is the difference of the
minimizing potential components. -/
theorem dirichletGradient_localPotential_sub
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (g₀ g₁ : Rect.Face U → ℝ) (Q : Datum2) :
    Rect.dirichletGradient U
        (localPotential U ν hν g₁ Q - localPotential U ν hν g₀ Q) =
      localGradient U ν hν g₁ Q - localGradient U ν hν g₀ Q := by
  rw [map_sub]
  unfold localGradient
  rw [gradient_localPotential, gradient_localPotential]
  abel

/-- Exact polarization of the vertex quadratic for a potential difference. -/
theorem vertexInner_dirichlet_sub
    (U : Rect) (u₀ u₁ : Rect.dirichlet U) :
    Rect.vertexInner U (u₁ - u₀).1 (u₁ - u₀).1 =
      Rect.vertexInner U u₁.1 u₁.1 - 2 * Rect.vertexInner U u₁.1 u₀.1 +
        Rect.vertexInner U u₀.1 u₀.1 := by
  unfold Rect.vertexInner
  calc
    (Rect.area U)⁻¹ * ∑ x, Rect.vertexWeight U x * (u₁ - u₀).1 x * (u₁ - u₀).1 x =
        (Rect.area U)⁻¹ * ∑ x,
          (Rect.vertexWeight U x * u₁.1 x * u₁.1 x -
            2 * (Rect.vertexWeight U x * u₁.1 x * u₀.1 x) +
            Rect.vertexWeight U x * u₀.1 x * u₀.1 x) := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      change Rect.vertexWeight U x * (u₁.1 x - u₀.1 x) * (u₁.1 x - u₀.1 x) = _
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      simp only [← Finset.mul_sum]
      ring

/-- Exact polarization of the Dirichlet-gradient quadratic. -/
theorem norm_dirichletGradient_sub_sq
    (U : Rect) (u₀ u₁ : Rect.dirichlet U) :
    ‖Rect.dirichletGradient U (u₁ - u₀)‖ ^ 2 =
      ‖Rect.dirichletGradient U u₁‖ ^ 2 -
        2 * inner ℝ (Rect.dirichletGradient U u₁) (Rect.dirichletGradient U u₀) +
        ‖Rect.dirichletGradient U u₀‖ ^ 2 := by
  rw [map_sub, norm_sub_sq_real]

/-- Zero-boundary Poincare for the actual corrector difference, retaining the
mixed gradient term and the literal rectangle width squared. -/
theorem dirichlet_sub_poincare
    (U : Rect) (u₀ u₁ : Rect.dirichlet U) :
    Rect.vertexInner U (u₁ - u₀).1 (u₁ - u₀).1 ≤
      (U.m : ℝ) ^ 2 *
        (‖Rect.dirichletGradient U u₁‖ ^ 2 -
          2 * inner ℝ (Rect.dirichletGradient U u₁) (Rect.dirichletGradient U u₀) +
          ‖Rect.dirichletGradient U u₀‖ ^ 2) := by
  have hp := FiniteCell.Response.Grid.dirichlet_poincare_horizontal U (u₁ - u₀)
  change Rect.vertexInner U (u₁ - u₀).1 (u₁ - u₀).1 ≤
    (U.m : ℝ) ^ 2 * ‖Rect.dirichletGradient U (u₁ - u₀)‖ ^ 2 at hp
  rw [norm_dirichletGradient_sub_sq] at hp
  exact hp

/-- The square-cell form has radius exactly `N`, not a hidden enlarged radius. -/
theorem cumulativeSuccessor_dirichlet_sub_poincare_square
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncell N : ℕ) (hNcell : 0 < Ncell) (a : Ω × GridOffset (squareRect Ncell hNcell))
    (x : Lattice) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    let U := squareRect Ncell hNcell
    let u₀ := localPotential U ν hν
      (cumulativeNormalizedPhaseCellFaceData D hfinite N U a x) Q
    let u₁ := localPotential U ν hν
      (cumulativeNormalizedPhaseCellFaceData D hfinite (N + 1) U a x) Q
    Rect.vertexInner U (u₁ - u₀).1 (u₁ - u₀).1 ≤
      (Ncell : ℝ) ^ 2 *
        (‖Rect.dirichletGradient U u₁‖ ^ 2 -
          2 * inner ℝ (Rect.dirichletGradient U u₁) (Rect.dirichletGradient U u₀) +
          ‖Rect.dirichletGradient U u₀‖ ^ 2) := by
  dsimp only
  exact dirichlet_sub_poincare _ _ _

/-- Massive-primal energy of the zero-boundary potential of a cell datum. -/
def cellMassivePrimalIntegral {α : Type*} [MeasurableSpace α]
    (U : Rect) (g : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) (lambda : ℝ) : ℝ :=
  2 * lambda * (∫ b, Rect.vertexInner U (localPotential U ν hν (g b) Q).1
      (localPotential U ν hν (g b) Q).1 ∂μ) +
    ν * (∫ b, ‖Rect.dirichletGradient U (localPotential U ν hν (g b) Q)‖ ^ 2 ∂μ)

/-- On a genuine finite-range map the new measure-light definition is exactly
the established `cellMassivePrimalMoment`; hence `celener` bounds can be fed to
the interfaces below without changing normalization. -/
theorem cellMassivePrimalIntegral_eq_cellMassivePrimalMoment
    {α : Type*} [MeasurableSpace α]
    (U : Rect) (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) (lambda : ℝ) :
    cellMassivePrimalIntegral U A.toFun μ ν hν Q lambda =
      SquareIce.CelisoDuality.AEChangingCellResidual.cellMassivePrimalMoment
        U A μ ν hν Q lambda := rfl

/-- Massive-primal energy of the successor-minus-predecessor potential. -/
def cellMassivePrimalDifferenceIntegral {α : Type*} [MeasurableSpace α]
    (U : Rect) (g₀ g₁ : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) (lambda : ℝ) : ℝ :=
  2 * lambda * (∫ b, Rect.vertexInner U
      (localPotential U ν hν (g₁ b) Q - localPotential U ν hν (g₀ b) Q).1
      (localPotential U ν hν (g₁ b) Q - localPotential U ν hν (g₀ b) Q).1 ∂μ) +
    ν * (∫ b, ‖Rect.dirichletGradient U
      (localPotential U ν hν (g₁ b) Q - localPotential U ν hν (g₀ b) Q)‖ ^ 2 ∂μ)

/-- Exact integrated massive-primal polarization. The two mixed integrals are
not discarded. All hypotheses concern integrability only; no finite-range
cell-data map or probability law is needed. -/
theorem cellMassivePrimalDifferenceIntegral_eq
    {α : Type*} [MeasurableSpace α]
    (U : Rect) (g₀ g₁ : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) (lambda : ℝ)
    (hV₀ : Integrable (fun b => Rect.vertexInner U (localPotential U ν hν (g₀ b) Q).1
      (localPotential U ν hν (g₀ b) Q).1) μ)
    (hV₁ : Integrable (fun b => Rect.vertexInner U (localPotential U ν hν (g₁ b) Q).1
      (localPotential U ν hν (g₁ b) Q).1) μ)
    (hVc : Integrable (fun b => Rect.vertexInner U (localPotential U ν hν (g₁ b) Q).1
      (localPotential U ν hν (g₀ b) Q).1) μ)
    (hG₀ : Integrable (fun b => ‖Rect.dirichletGradient U
      (localPotential U ν hν (g₀ b) Q)‖ ^ 2) μ)
    (hG₁ : Integrable (fun b => ‖Rect.dirichletGradient U
      (localPotential U ν hν (g₁ b) Q)‖ ^ 2) μ)
    (hGc : Integrable (fun b => inner ℝ
      (Rect.dirichletGradient U (localPotential U ν hν (g₁ b) Q))
      (Rect.dirichletGradient U (localPotential U ν hν (g₀ b) Q))) μ) :
    cellMassivePrimalDifferenceIntegral U g₀ g₁ μ ν hν Q lambda =
      cellMassivePrimalIntegral U g₁ μ ν hν Q lambda +
        cellMassivePrimalIntegral U g₀ μ ν hν Q lambda -
      4 * lambda * (∫ b, Rect.vertexInner U (localPotential U ν hν (g₁ b) Q).1
        (localPotential U ν hν (g₀ b) Q).1 ∂μ) -
      2 * ν * (∫ b, inner ℝ
        (Rect.dirichletGradient U (localPotential U ν hν (g₁ b) Q))
        (Rect.dirichletGradient U (localPotential U ν hν (g₀ b) Q)) ∂μ) := by
  unfold cellMassivePrimalDifferenceIntegral cellMassivePrimalIntegral
  have hV : (fun b => Rect.vertexInner U
      (localPotential U ν hν (g₁ b) Q - localPotential U ν hν (g₀ b) Q).1
      (localPotential U ν hν (g₁ b) Q - localPotential U ν hν (g₀ b) Q).1) =
      (fun b => Rect.vertexInner U (localPotential U ν hν (g₁ b) Q).1
          (localPotential U ν hν (g₁ b) Q).1 -
        2 * Rect.vertexInner U (localPotential U ν hν (g₁ b) Q).1
          (localPotential U ν hν (g₀ b) Q).1 +
        Rect.vertexInner U (localPotential U ν hν (g₀ b) Q).1
          (localPotential U ν hν (g₀ b) Q).1) := by
    funext b
    exact vertexInner_dirichlet_sub U _ _
  have hG : (fun b => ‖Rect.dirichletGradient U
      (localPotential U ν hν (g₁ b) Q - localPotential U ν hν (g₀ b) Q)‖ ^ 2) =
      (fun b => ‖Rect.dirichletGradient U (localPotential U ν hν (g₁ b) Q)‖ ^ 2 -
        2 * inner ℝ (Rect.dirichletGradient U (localPotential U ν hν (g₁ b) Q))
          (Rect.dirichletGradient U (localPotential U ν hν (g₀ b) Q)) +
        ‖Rect.dirichletGradient U (localPotential U ν hν (g₀ b) Q)‖ ^ 2) := by
    funext b
    exact norm_dirichletGradient_sub_sq U _ _
  rw [hV, hG]
  have hVi : (∫ b, Rect.vertexInner U (localPotential U ν hν (g₁ b) Q).1
        (localPotential U ν hν (g₁ b) Q).1 -
      2 * Rect.vertexInner U (localPotential U ν hν (g₁ b) Q).1
        (localPotential U ν hν (g₀ b) Q).1 +
      Rect.vertexInner U (localPotential U ν hν (g₀ b) Q).1
        (localPotential U ν hν (g₀ b) Q).1 ∂μ) =
      (∫ b, Rect.vertexInner U (localPotential U ν hν (g₁ b) Q).1
        (localPotential U ν hν (g₁ b) Q).1 ∂μ) -
      2 * (∫ b, Rect.vertexInner U (localPotential U ν hν (g₁ b) Q).1
        (localPotential U ν hν (g₀ b) Q).1 ∂μ) +
      (∫ b, Rect.vertexInner U (localPotential U ν hν (g₀ b) Q).1
        (localPotential U ν hν (g₀ b) Q).1 ∂μ) := by
    calc
      _ = (∫ b, Rect.vertexInner U (localPotential U ν hν (g₁ b) Q).1
          (localPotential U ν hν (g₁ b) Q).1 -
        2 * Rect.vertexInner U (localPotential U ν hν (g₁ b) Q).1
          (localPotential U ν hν (g₀ b) Q).1 ∂μ) +
        (∫ b, Rect.vertexInner U (localPotential U ν hν (g₀ b) Q).1
          (localPotential U ν hν (g₀ b) Q).1 ∂μ) :=
        integral_add (hV₁.sub (hVc.const_mul 2)) hV₀
      _ = _ := by
        rw [integral_sub hV₁ (hVc.const_mul 2), integral_const_mul]
  have hGi : (∫ b, ‖Rect.dirichletGradient U (localPotential U ν hν (g₁ b) Q)‖ ^ 2 -
      2 * inner ℝ (Rect.dirichletGradient U (localPotential U ν hν (g₁ b) Q))
        (Rect.dirichletGradient U (localPotential U ν hν (g₀ b) Q)) +
      ‖Rect.dirichletGradient U (localPotential U ν hν (g₀ b) Q)‖ ^ 2 ∂μ) =
      (∫ b, ‖Rect.dirichletGradient U (localPotential U ν hν (g₁ b) Q)‖ ^ 2 ∂μ) -
      2 * (∫ b, inner ℝ (Rect.dirichletGradient U (localPotential U ν hν (g₁ b) Q))
        (Rect.dirichletGradient U (localPotential U ν hν (g₀ b) Q)) ∂μ) +
      (∫ b, ‖Rect.dirichletGradient U (localPotential U ν hν (g₀ b) Q)‖ ^ 2 ∂μ) := by
    calc
      _ = (∫ b, ‖Rect.dirichletGradient U (localPotential U ν hν (g₁ b) Q)‖ ^ 2 -
        2 * inner ℝ (Rect.dirichletGradient U (localPotential U ν hν (g₁ b) Q))
          (Rect.dirichletGradient U (localPotential U ν hν (g₀ b) Q)) ∂μ) +
        (∫ b, ‖Rect.dirichletGradient U (localPotential U ν hν (g₀ b) Q)‖ ^ 2 ∂μ) :=
        integral_add (hG₁.sub (hGc.const_mul 2)) hG₀
      _ = _ := by
        rw [integral_sub hG₁ (hGc.const_mul 2), integral_const_mul]
  rw [hVi, hGi]
  ring

/-- A matched old/new cumulative-cutoff interface. The two bounds must concern
the actual old and new *cumulative* data, not isolated bands. Their difference
then controls the corresponding massive-primal response increment; the exact
mixed terms of the corrector difference remain those displayed above. -/
theorem abs_cellMassivePrimalIntegral_increment_le_of_matched
    {α : Type*} [MeasurableSpace α]
    (U : Rect) (g₀ g₁ : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q₀ Q₁ : Datum2) (lambda : ℝ)
    {a₀ a₁ e₀ e₁ : ℝ}
    (h₀ : |cellMassivePrimalIntegral U g₀ μ ν hν Q₀ lambda - a₀| ≤ e₀)
    (h₁ : |cellMassivePrimalIntegral U g₁ μ ν hν Q₁ lambda - a₁| ≤ e₁) :
    |(cellMassivePrimalIntegral U g₁ μ ν hν Q₁ lambda -
        cellMassivePrimalIntegral U g₀ μ ν hν Q₀ lambda) - (a₁ - a₀)| ≤ e₀ + e₁ := by
  calc
    _ = |(cellMassivePrimalIntegral U g₁ μ ν hν Q₁ lambda - a₁) -
        (cellMassivePrimalIntegral U g₀ μ ν hν Q₀ lambda - a₀)| := by
      congr 1
      ring
    _ ≤ |cellMassivePrimalIntegral U g₁ μ ν hν Q₁ lambda - a₁| +
        |cellMassivePrimalIntegral U g₀ μ ν hν Q₀ lambda - a₀| := abs_sub _ _
    _ ≤ e₁ + e₀ := add_le_add h₁ h₀
    _ = e₀ + e₁ := add_comm _ _

/-- Two matched `celener` inputs on the old and new cumulative finite-range
maps control their massive-primal increment. Each error retains its own
common-scale Poincare term, actual square radius and defect square root. -/
theorem abs_cellMassivePrimalIntegral_increment_le_of_two_celiso
    {α : Type*} [MeasurableSpace α]
    (U : Rect) (A₀ A₁ : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : ℝ) (hν : 0 < ν)
    {s₀ d₀ s₁ d₁ : ℝ}
    (hνs₀ : ν ≤ s₀) (hd₀ : 0 ≤ d₀) (hd₁₀ : d₀ ≤ 1)
    (hνs₁ : ν ≤ s₁) (hd₁ : 0 ≤ d₁) (hd₁₁ : d₁ ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hceliso₀ : ∫ b, inner ℝ (FiniteCell.pair p (s₀ • p))
      (CelisoDuality.cellCoarse U (A₀.toFun b) ν hν (FiniteCell.pair p (s₀ • p)))
      ∂μ = 2 * s₀ + s₀ * d₀ / 2)
    (hceliso₁ : ∫ b, inner ℝ (FiniteCell.pair p (s₁ • p))
      (CelisoDuality.cellCoarse U (A₁.toFun b) ν hν (FiniteCell.pair p (s₁ • p)))
      ∂μ = 2 * s₁ + s₁ * d₁ / 2) :
    |(cellMassivePrimalIntegral U A₁.toFun μ ν hν (FiniteCell.pair p (s₁ • p)) lambda -
        cellMassivePrimalIntegral U A₀.toFun μ ν hν (FiniteCell.pair p (s₀ • p)) lambda) -
      ((s₁ - ν) - (s₀ - ν))| ≤
      (2 * lambda * (U.m : ℝ) ^ 2 *
        SquareIce.CelisoDuality.AEChangingCellResidual.cellGradientMoment
          U A₀ μ ν hν (FiniteCell.pair p (s₀ • p)) + s₀ * Real.sqrt d₀) +
      (2 * lambda * (U.m : ℝ) ^ 2 *
        SquareIce.CelisoDuality.AEChangingCellResidual.cellGradientMoment
          U A₁ μ ν hν (FiniteCell.pair p (s₁ • p)) + s₁ * Real.sqrt d₁) := by
  apply abs_cellMassivePrimalIntegral_increment_le_of_matched
  · rw [cellMassivePrimalIntegral_eq_cellMassivePrimalMoment]
    exact SquareIce.CelisoDuality.AEChangingCellResidual.abs_cellMassivePrimalMoment_sub_celiso_le
      U A₀ μ ν hν hνs₀ hd₀ hd₁₀ p hp hlambda hceliso₀
  · rw [cellMassivePrimalIntegral_eq_cellMassivePrimalMoment]
    exact SquareIce.CelisoDuality.AEChangingCellResidual.abs_cellMassivePrimalMoment_sub_celiso_le
      U A₁ μ ν hν hνs₁ hd₁ hd₁₁ p hp hlambda hceliso₁

end
end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
