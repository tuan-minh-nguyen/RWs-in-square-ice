/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFairResidualProductDefect

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option autoImplicit false

/-!
# Dual-energy control of the fair residual product defect

The fair phase/offset mismatch is written as the negative of the four literal
fibre product defects.  The datum forcing is retained in the same formula.
No product factorization or smallness of the mismatch is assumed.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace InnerProduct ComplexConjugate Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.CumulativeFairResidualDefectEnergy

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open InfiniteVolume.StationaryModel InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.ComponentBandBridge.CumulativeFairBaseResponse
open SquareIce.ComponentBandBridge.CumulativeFairBaseCorrector
open SquareIce.ComponentBandBridge.CumulativeFairOmittedDual
open SquareIce.ComponentBandBridge.CumulativeFairResidualProductDefect
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

local instance defectEnergyNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance defectEnergyNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

local instance defectEnergyOffsetProbability (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

local instance defectEnergyPhaseOffsetProbability (U : Rect) :
    IsProbabilityMeasure (phaseLaw.prod (offsetLaw U)) := by
  infer_instance

/-- Expanded literal divergence of the full minimizing-field current.  Both
its corrector-gradient and constant-datum parts are retained. -/
theorem fairCurrentDivergenceValue_stream_eq_raw
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (a : Ω × GridOffset U) :
    fairCurrentDivergenceValue (fairTiledStreamCurrentValue G U ν hν P) a 0 =
      rawDiagonalStream (G.toFun a.1) (augmentedTiledPotentialValue G U ν hν P a) +
        rawHeightForcing (G.toFun a.1) (fun i => (WithLp.fst P).ofLp i) := by
  let u : Lattice → ℝ := augmentedTiledPotentialValue G U ν hν P a
  let xi : Axis → ℝ := fun i => (WithLp.fst P).ofLp i
  have hF : (fun j y => tiledGradientData U ν hν P (G.toFun a.1) j a.2 y) =
      (fun j y => xi j + forwardGradient u j y) := by
    funext j y
    change fairTiledMinimizingValue G U ν hν P j a y = _
    rw [fairTiledMinimizingValue_eq_datum_add_gradient]
    rfl
  have hc := backwardDivergence_fullStreamData_forwardGradient (G.toFun a.1) u
  have hd := backwardDivergence_datumStream (G.toFun a.1) xi
  unfold fairCurrentDivergenceValue currentDivergenceData fairTiledStreamCurrentValue
  change backwardDivergence (fun i x => fullStreamData (G.toFun a.1)
    (fun j y => tiledGradientData U ν hν P (G.toFun a.1) j a.2 y) i x) 0 = _
  rw [hF]
  simp_rw [fullStreamData_add]
  change _ = rawDiagonalStream (G.toFun a.1) u + rawHeightForcing (G.toFun a.1) xi
  rw [← hc, ← hd]
  unfold backwardDivergence datumStream
  ring

/-- Translation of the actual fair trial, evaluated with its concrete bounded
phase/offset representative. -/
theorem fairTiledTrial_translate_ae
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (z : Lattice) :
    (fun ω => fairTiledTrial G D U ν hν P (translate z ω)) =ᵐ[D.π]
      fun ω => ∫ σ, ∫ θ, (augmentedTiledPotentialValue G U ν hν P
        ((ω, σ), θ) z : ℂ) ∂offsetLaw U ∂phaseLaw := by
  have ht := D.coeFn_translateL z (fairTiledTrial G D U ν hν P)
  rw [translateL_fairTiledTrial] at ht
  have hm := coeFn_fairEnvironmentMarginal_of_ae D U
    (coeFn_augmentedTiledPotentialL2 G U ν hν P z
      (μ := (law D).prod (offsetLaw U)))
  filter_upwards [ht, hm] with ω hω hmω
  exact hω.symm.trans hmω

/-- Product-fibre integration of an observable independent of the offset. -/
theorem integral_phaseOffset_fst
    (U : Rect) (f : Phase → ℝ) :
    (∫ a, f a.1 ∂phaseLaw.prod (offsetLaw U)) = ∫ σ, f σ ∂phaseLaw := by
  rw [integral_prod _ MeasureTheory.Integrable.of_finite]
  apply integral_congr_ae
  filter_upwards with σ
  simp [measureReal_def]

/-- Nested phase/offset integration is integration on the product fibre. -/
theorem integral_phaseOffset_eq_prod (U : Rect) (f : Phase × GridOffset U → ℝ) :
    (∫ σ, ∫ θ, f (σ, θ) ∂offsetLaw U ∂phaseLaw) =
      ∫ a, f a ∂phaseLaw.prod (offsetLaw U) := by
  symm
  exact integral_prod f MeasureTheory.Integrable.of_finite

/-- Fair phase mean of the augmented face at one lattice point. -/
noncomputable def fairMeanFace (G : AugmentedBoundedCovariantFaceField)
    (ω : Environment) (x : Lattice) : ℝ :=
  ∫ σ, G.toFun (ω, σ) x ∂phaseLaw

/-- Fair phase/offset mean of the literal tiled potential. -/
noncomputable def fairMeanPotential (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (ω : Environment) (x : Lattice) : ℝ :=
  ∫ σ, ∫ θ, augmentedTiledPotentialValue G U ν hν P ((ω, σ), θ) x
    ∂offsetLaw U ∂phaseLaw

/-- The signed sum of the four same-fibre products in the actual fair tiled
stream.  The measure is the phase/offset product law; the base environment is
fixed, not integrated into these covariances. -/
noncomputable def fairResidualFiberDefect
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (ω : Environment) : ℝ :=
  let H : Phase × GridOffset U → Lattice → ℝ := fun a x => G.toFun (ω, a.1) x
  let u : Phase × GridOffset U → Lattice → ℝ := fun a x =>
    augmentedTiledPotentialValue G U ν hν P ((ω, a.1), a.2) x
  let μ := phaseLaw.prod (offsetLaw U)
  fiberProductDefect μ (fun a => H a 0)
      (fun a => u a (step 1) - u a (step 0)) +
    fiberProductDefect μ (fun a => H a (-step 1))
      (fun a => u a (step 0) - u a (-step 1)) -
    fiberProductDefect μ (fun a => H a (-step 0))
      (fun a => u a (step 1) - u a (-step 0)) -
    fiberProductDefect μ (fun a => H a (-step 0 - step 1))
      (fun a => u a (-step 0) - u a (-step 1))

/-- Expanded pointwise representative of a bounded-face forcing. -/
theorem coeFn_streamForcing_raw (D : StationaryModel) (ψ : StreamBoundedFace D)
    (xi : Axis → ℝ) :
    streamForcing D ψ xi =ᵐ[D.π] fun ω =>
      rawHeightForcingC (fun x => (ψ.toFun (translate x ω) : ℂ)) xi := by
  rw [streamForcing_eq_increments]
  filter_upwards [
    Lp.coeFn_add
      (((xi 0 + xi 1 : ℝ) : ℂ) •
        ((ψ.increment (-step 1)).toLp 2 - (ψ.increment (-step 0)).toLp 2))
      (((xi 0 - xi 1 : ℝ) : ℂ) • (ψ.increment (-(step 0 + step 1))).toLp 2),
    Lp.coeFn_smul (((xi 0 + xi 1 : ℝ) : ℂ))
      ((ψ.increment (-step 1)).toLp 2 - (ψ.increment (-step 0)).toLp 2),
    Lp.coeFn_smul (((xi 0 - xi 1 : ℝ) : ℂ))
      ((ψ.increment (-(step 0 + step 1))).toLp 2),
    Lp.coeFn_sub ((ψ.increment (-step 1)).toLp 2) ((ψ.increment (-step 0)).toLp 2),
    (ψ.increment (-step 1)).coeFn_toLp 2,
    (ψ.increment (-step 0)).coeFn_toLp 2,
    (ψ.increment (-(step 0 + step 1))).coeFn_toLp 2]
    with ω hadd hsmul₁ hsmul₂ hsub hY hX hD
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hsmul₁, hsmul₂]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hY, hX, hD]
  unfold rawHeightForcingC
  simp only [StreamBoundedFace.complex, StreamBoundedFace.increment]
  have hz : -(step 0 + step 1) = -step 0 - step 1 := by abel
  rw [hz]
  simp only [translate_zero]
  push_cast
  ring

/-- The marginalized literal current divergence is the fibre integral of the
raw diagonal stream and raw datum forcing. -/
theorem coeFn_fairMarginal_streamDivergence
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    fairEnvironmentMarginal D U (fairJointBackwardDivergence D U
      (fairTiledStreamCurrentL2 G D U ν hν P 0 0)
      (fairTiledStreamCurrentL2 G D U ν hν P 1 0)) =ᵐ[D.π]
      fun ω => ((∫ a,
        rawDiagonalStream (fun x => G.toFun (ω, a.1) x)
          (fun x => augmentedTiledPotentialValue G U ν hν P ((ω, a.1), a.2) x) +
        rawHeightForcing (fun x => G.toFun (ω, a.1) x)
          (fun i => (WithLp.fst P).ofLp i)
        ∂phaseLaw.prod (offsetLaw U) : ℝ) : ℂ) := by
  have hraw : fairJointBackwardDivergence D U
      (fairTiledStreamCurrentL2 G D U ν hν P 0 0)
      (fairTiledStreamCurrentL2 G D U ν hν P 1 0) =ᵐ[(law D).prod (offsetLaw U)]
      fun a => ((rawDiagonalStream (G.toFun a.1)
          (augmentedTiledPotentialValue G U ν hν P a) +
        rawHeightForcing (G.toFun a.1) (fun i => (WithLp.fst P).ofLp i) : ℝ) : ℂ) := by
    filter_upwards [coeFn_fairJointBackwardDivergence D _ _
      (fairTiledStreamCurrentValue G U ν hν P 0)
      (fairTiledStreamCurrentValue G U ν hν P 1)
      (coeFn_fairTiledStreamCurrentL2 G D U ν hν P 0 0)
      (coeFn_fairTiledStreamCurrentL2 G D U ν hν P 1 0)
      (fairTiledStreamCurrentValue_translate G U ν hν P 0)
      (fairTiledStreamCurrentValue_translate G U ν hν P 1)] with a ha
    rw [ha]
    change ((fairCurrentDivergenceValue
      (fairTiledStreamCurrentValue G U ν hν P) a 0 : ℝ) : ℂ) = _
    rw [fairCurrentDivergenceValue_stream_eq_raw]
  have hm := coeFn_fairEnvironmentMarginal_of_ae D U hraw
  filter_upwards [hm] with ω hω
  rw [hω]
  let f : Phase × GridOffset U → ℝ := fun a =>
    rawDiagonalStream (fun x => G.toFun (ω, a.1) x)
      (fun x => augmentedTiledPotentialValue G U ν hν P ((ω, a.1), a.2) x) +
    rawHeightForcing (fun x => G.toFun (ω, a.1) x)
      (fun i => (WithLp.fst P).ofLp i)
  change (∫ σ, ∫ θ, (f (σ, θ) : ℂ) ∂offsetLaw U ∂phaseLaw) =
    ((∫ a, f a ∂phaseLaw.prod (offsetLaw U) : ℝ) : ℂ)
  calc
    (∫ σ, ∫ θ, (f (σ, θ) : ℂ) ∂offsetLaw U ∂phaseLaw) =
        ∫ σ, ((∫ θ, f (σ, θ) ∂offsetLaw U : ℝ) : ℂ) ∂phaseLaw := by
      apply integral_congr_ae
      filter_upwards with σ
      exact integral_ofReal
    _ = ((∫ σ, ∫ θ, f (σ, θ) ∂offsetLaw U ∂phaseLaw : ℝ) : ℂ) :=
      integral_ofReal
    _ = _ := by
      congr 1
      exact integral_phaseOffset_eq_prod U f

/-- The translated fair trial is the cast of the real fair mean potential. -/
theorem fairTiledTrial_translate_mean_ae
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (z : Lattice) :
    (fun ω => fairTiledTrial G D U ν hν P (translate z ω)) =ᵐ[D.π]
      fun ω => (fairMeanPotential G U ν hν P ω z : ℂ) := by
  filter_upwards [fairTiledTrial_translate_ae G D U ν hν P z] with ω hω
  rw [hω]
  unfold fairMeanPotential
  calc
    (∫ σ, ∫ θ, (augmentedTiledPotentialValue G U ν hν P ((ω, σ), θ) z : ℂ)
        ∂offsetLaw U ∂phaseLaw) =
        ∫ σ, ((∫ θ, augmentedTiledPotentialValue G U ν hν P ((ω, σ), θ) z
          ∂offsetLaw U : ℝ) : ℂ) ∂phaseLaw := by
      apply integral_congr_ae
      filter_upwards with σ
      exact integral_ofReal
    _ = _ := integral_ofReal

/-- Exact translated representative of the phase-mean cutoff face. -/
theorem fairCutoffFace_toFun_translate (G : AugmentedBoundedCovariantFaceField)
    (D : StationaryModel) (z : Lattice) (ω : Environment) :
    (fairCutoffFace G D).toFun (translate z ω) = fairMeanFace G ω z := by
  exact fairCutoffFaceValue_translate G z ω

/-- The base cutoff stream is the raw diagonal stream of the two separately
marginalized fields.  This is only a dictionary identity; it does not assert
that the literal current has the same marginal. -/
theorem coeFn_fairCutoff_stream
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    streamOperator D (fairCutoffFace G D) (fairTiledTrial G D U ν hν P) =ᵐ[D.π]
      fun ω => (rawDiagonalStream (fairMeanFace G ω)
        (fairMeanPotential G U ν hν P ω) : ℂ) := by
  filter_upwards [
    StationaryCellTrial.StationaryModel.StreamEstimates.coeFn_streamOperator
      D (fairCutoffFace G D) (fairTiledTrial G D U ν hν P),
    fairTiledTrial_translate_mean_ae G D U ν hν P (step 0),
    fairTiledTrial_translate_mean_ae G D U ν hν P (step 1),
    fairTiledTrial_translate_mean_ae G D U ν hν P (-step 0),
    fairTiledTrial_translate_mean_ae G D U ν hν P (-step 1)]
    with ω hstream h0 h1 hn0 hn1
  rw [hstream]
  simp only [fairCutoffFace_toFun_translate]
  unfold rawDiagonalStreamC
  dsimp only
  rw [h0, h1, hn0, hn1]
  change rawDiagonalStreamC (fun x => (fairMeanFace G ω x : ℂ))
    (fun x => (fairMeanPotential G U ν hν P ω x : ℂ)) = _
  exact (ofReal_rawDiagonalStream (fairMeanFace G ω)
    (fairMeanPotential G U ν hν P ω)).symm

/-- The base cutoff forcing uses exactly the same marginalized face and both
axis weights. -/
theorem coeFn_fairCutoff_forcing
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (xi : Axis → ℝ) :
    streamForcing D (fairCutoffFace G D) xi =ᵐ[D.π]
      fun ω => (rawHeightForcing (fairMeanFace G ω) xi : ℂ) := by
  filter_upwards [coeFn_streamForcing_raw D (fairCutoffFace G D) xi] with ω hω
  rw [hω]
  simp only [fairCutoffFace_toFun_translate]
  rw [← ofReal_rawHeightForcing]

/-- Complete scalar representative of the operator defect.  The second raw
forcing subtracts the datum retained inside the literal tiled minimizer. -/
noncomputable def fairResidualScalarDefect
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (xi : Axis → ℝ) (ω : Environment) : ℝ :=
  rawHeightForcing (fairMeanFace G ω) xi -
    rawHeightForcing (fairMeanFace G ω) (fun i => (WithLp.fst P).ofLp i) -
    fairResidualFiberDefect G U ν hν P ω

/-- **Exact phase/offset covariance form of the residual defect on `D.H`.**
The four products use the same phase/offset fibre.  For an independently
supplied `xi`, the linear forcing mismatch is kept explicitly. -/
theorem coeFn_fairResidualCutoffDefect
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (xi : Axis → ℝ) :
    fairResidualCutoffDefect G D U ν hν P xi =ᵐ[D.π]
      fun ω => (fairResidualScalarDefect G U ν hν P xi ω : ℂ) := by
  unfold fairResidualCutoffDefect
  filter_upwards [
    Lp.coeFn_sub
      (streamOperator D (fairCutoffFace G D) (fairTiledTrial G D U ν hν P) +
        streamForcing D (fairCutoffFace G D) xi)
      (fairEnvironmentMarginal D U (fairJointBackwardDivergence D U
        (fairTiledStreamCurrentL2 G D U ν hν P 0 0)
        (fairTiledStreamCurrentL2 G D U ν hν P 1 0))),
    Lp.coeFn_add
      (streamOperator D (fairCutoffFace G D) (fairTiledTrial G D U ν hν P))
      (streamForcing D (fairCutoffFace G D) xi),
    coeFn_fairCutoff_stream G D U ν hν P,
    coeFn_fairCutoff_forcing G D xi,
    coeFn_fairMarginal_streamDivergence G D U ν hν P]
    with ω hsub hadd hstream hforcing hmarginal
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hstream, hforcing, hmarginal]
  let μ := phaseLaw.prod (offsetLaw U)
  let H : Phase × GridOffset U → Lattice → ℝ := fun a x => G.toFun (ω, a.1) x
  let u : Phase × GridOffset U → Lattice → ℝ := fun a x =>
    augmentedTiledPotentialValue G U ν hν P ((ω, a.1), a.2) x
  have hH (x : Lattice) : (∫ a, H a x ∂μ) = fairMeanFace G ω x := by
    exact integral_phaseOffset_fst U (fun σ => G.toFun (ω, σ) x)
  have hu (x : Lattice) : (∫ a, u a x ∂μ) = fairMeanPotential G U ν hν P ω x := by
    exact (integral_phaseOffset_eq_prod U (fun a => u a x)).symm
  have hdiag := integral_rawDiagonalStream_eq_marginal_add_defects μ H u
  simp_rw [hH, hu] at hdiag
  have hdatum := integral_rawHeightForcing_eq_marginal μ H
    (fun i => (WithLp.fst P).ofLp i)
  simp_rw [hH] at hdatum
  change (rawDiagonalStream (fairMeanFace G ω)
      (fairMeanPotential G U ν hν P ω) : ℂ) +
      (rawHeightForcing (fairMeanFace G ω) xi : ℂ) -
      ((∫ a, rawDiagonalStream (H a) (u a) +
        rawHeightForcing (H a) (fun i => (WithLp.fst P).ofLp i) ∂μ : ℝ) : ℂ) = _
  rw [integral_add MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite,
    hdiag, hdatum]
  unfold fairResidualScalarDefect fairResidualFiberDefect
  dsimp only
  push_cast
  ring

/-- With the datum actually used in the tiled residual equation, the entire
operator defect is minus the four-product fair-fibre covariance. -/
theorem coeFn_fairResidualCutoffDefect_datum
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    fairResidualCutoffDefect G D U ν hν P (fun i => (WithLp.fst P).ofLp i) =ᵐ[D.π]
      fun ω => (-fairResidualFiberDefect G U ν hν P ω : ℂ) := by
  filter_upwards [coeFn_fairResidualCutoffDefect G D U ν hν P
    (fun i => (WithLp.fst P).ofLp i)] with ω hω
  rw [hω]
  unfold fairResidualScalarDefect
  push_cast
  ring

/-- Root product of the two centred second moments on a probability fibre. -/
noncomputable def fiberCovarianceRadius {ι : Type*} [MeasurableSpace ι]
    (μ : Measure ι) (f g : ι → ℝ) : ℝ :=
  Real.sqrt (∫ a, (f a - ∫ b, f b ∂μ) ^ 2 ∂μ) *
    Real.sqrt (∫ a, (g a - ∫ b, g b ∂μ) ^ 2 ∂μ)

/-- Cauchy--Schwarz for the exact centred fibre product.  There is no
assumption that the original, uncentred product factors. -/
theorem abs_fiberProductDefect_le_radius
    {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Finite ι]
    (μ : Measure ι) [IsProbabilityMeasure μ] (f g : ι → ℝ) :
    |fiberProductDefect μ f g| ≤ fiberCovarianceRadius μ f g := by
  rw [fiberProductDefect_eq_centered_covariance]
  unfold fiberCovarianceRadius
  let fc : ι → ℝ := fun a => f a - ∫ b, f b ∂μ
  let gc : ι → ℝ := fun a => g a - ∫ b, g b ∂μ
  have h := InfiniteVolume.StationaryCellTrial.abs_integral_le_sqrt_integral_mul_sqrt_integral
    (μ := μ) (e := fun a => fc a * gc a) (A := fun a => fc a ^ 2)
    (B := fun a => gc a ^ 2) MeasureTheory.Integrable.of_finite
    MeasureTheory.Integrable.of_finite
    (ae_of_all _ fun a => sq_nonneg (fc a)) (ae_of_all _ fun a => sq_nonneg (gc a))
    (ae_of_all _ fun a => by
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_mul])
  exact h

/-- Sum of the four covariance radii attached to the actual fair tiled
height/potential pairs. -/
noncomputable def fairResidualCovarianceBudget
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (ω : Environment) : ℝ :=
  let H : Phase × GridOffset U → Lattice → ℝ := fun a x => G.toFun (ω, a.1) x
  let u : Phase × GridOffset U → Lattice → ℝ := fun a x =>
    augmentedTiledPotentialValue G U ν hν P ((ω, a.1), a.2) x
  let μ := phaseLaw.prod (offsetLaw U)
  fiberCovarianceRadius μ (fun a => H a 0)
      (fun a => u a (step 1) - u a (step 0)) +
    fiberCovarianceRadius μ (fun a => H a (-step 1))
      (fun a => u a (step 0) - u a (-step 1)) +
    fiberCovarianceRadius μ (fun a => H a (-step 0))
      (fun a => u a (step 1) - u a (-step 0)) +
    fiberCovarianceRadius μ (fun a => H a (-step 0 - step 1))
      (fun a => u a (-step 0) - u a (-step 1))

/-- The signed four-product defect is controlled by the sum of its centred
second-moment radii, with unchanged signs in the definition of the defect. -/
theorem abs_fairResidualFiberDefect_le_budget
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (ω : Environment) :
    |fairResidualFiberDefect G U ν hν P ω| ≤
      fairResidualCovarianceBudget G U ν hν P ω := by
  let μ := phaseLaw.prod (offsetLaw U)
  let H : Phase × GridOffset U → Lattice → ℝ := fun a x => G.toFun (ω, a.1) x
  let u : Phase × GridOffset U → Lattice → ℝ := fun a x =>
    augmentedTiledPotentialValue G U ν hν P ((ω, a.1), a.2) x
  let f₀ := fun a => H a 0
  let g₀ := fun a => u a (step 1) - u a (step 0)
  let f₁ := fun a => H a (-step 1)
  let g₁ := fun a => u a (step 0) - u a (-step 1)
  let f₂ := fun a => H a (-step 0)
  let g₂ := fun a => u a (step 1) - u a (-step 0)
  let f₃ := fun a => H a (-step 0 - step 1)
  let g₃ := fun a => u a (-step 0) - u a (-step 1)
  have h₀ := abs_fiberProductDefect_le_radius μ f₀ g₀
  have h₁ := abs_fiberProductDefect_le_radius μ f₁ g₁
  have h₂ := abs_fiberProductDefect_le_radius μ f₂ g₂
  have h₃ := abs_fiberProductDefect_le_radius μ f₃ g₃
  change |fiberProductDefect μ f₀ g₀ + fiberProductDefect μ f₁ g₁ -
    fiberProductDefect μ f₂ g₂ - fiberProductDefect μ f₃ g₃| ≤ _
  change _ ≤ fiberCovarianceRadius μ f₀ g₀ + fiberCovarianceRadius μ f₁ g₁ +
    fiberCovarianceRadius μ f₂ g₂ + fiberCovarianceRadius μ f₃ g₃
  calc
    _ ≤ |fiberProductDefect μ f₀ g₀ + fiberProductDefect μ f₁ g₁ -
        fiberProductDefect μ f₂ g₂| + |fiberProductDefect μ f₃ g₃| := abs_sub _ _
    _ ≤ (|fiberProductDefect μ f₀ g₀ + fiberProductDefect μ f₁ g₁| +
        |fiberProductDefect μ f₂ g₂|) + |fiberProductDefect μ f₃ g₃| := by
      gcongr
      exact abs_sub _ _
    _ ≤ ((|fiberProductDefect μ f₀ g₀| + |fiberProductDefect μ f₁ g₁|) +
        |fiberProductDefect μ f₂ g₂|) + |fiberProductDefect μ f₃ g₃| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ _ := by linarith

/-- Pointwise square form of the covariance-radius estimate. -/
theorem fairResidualFiberDefect_sq_le_budget_sq
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (ω : Environment) :
    fairResidualFiberDefect G U ν hν P ω ^ 2 ≤
      fairResidualCovarianceBudget G U ν hν P ω ^ 2 := by
  have h := abs_fairResidualFiberDefect_le_budget G U ν hν P ω
  have hB : 0 ≤ fairResidualCovarianceBudget G U ν hν P ω := by
    unfold fairResidualCovarianceBudget fiberCovarianceRadius
    dsimp only
    positivity
  have hs := (sq_le_sq₀ (abs_nonneg _) hB).mpr h
  simpa only [sq_abs] using hs

/-- Second-moment formula induced by an almost-everywhere real representative. -/
theorem norm_sq_eq_integral_sq_of_ae_real {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (v : Lp ℂ 2 μ) {f : α → ℝ}
    (hf : v =ᵐ[μ] fun a => (f a : ℂ)) :
    ‖v‖ ^ 2 = ∫ a, f a ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards [hf] with a ha
  rw [ha]
  simp [pow_two]

/-- Exact base `L²` second moment of the full scalar residual defect. -/
theorem norm_sq_fairResidualCutoffDefect
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (xi : Axis → ℝ) :
    ‖fairResidualCutoffDefect G D U ν hν P xi‖ ^ 2 =
      ∫ ω, fairResidualScalarDefect G U ν hν P xi ω ^ 2 ∂D.π :=
  norm_sq_eq_integral_sq_of_ae_real _ (coeFn_fairResidualCutoffDefect G D U ν hν P xi)

/-- Mass-form dual-energy estimate on the actual `D.H` carrier.  The right
side is the literal scalar defect moment, not an omitted-residual substitute. -/
theorem four_scaledStreamDualEnergy_fairResidualCutoffDefect_le
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (xi : Axis → ℝ)
    {mass : ℝ} (hmass : 0 < mass) :
    4 * D.scaledStreamDualEnergy hν.le hmass
        (fairResidualCutoffDefect G D U ν hν P xi) ≤
      4 * (mass⁻¹ * ∫ ω, fairResidualScalarDefect G U ν hν P xi ω ^ 2 ∂D.π) := by
  have h := D.scaledStreamDualEnergy_le_inv_mass_norm_sq hν.le hmass
    (fairResidualCutoffDefect G D U ν hν P xi)
  rw [norm_sq_fairResidualCutoffDefect] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Common-scale form for the aligned residual datum.  It keeps the exact
fair-product-defect moment and the augmented-mass factor `2 * lambda`. -/
theorem four_scaledStreamDualEnergy_fairResidualCutoffDefect_commonScale_le
    (G : AugmentedBoundedCovariantFaceField) (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) {lambda r s : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hs : 1 ≤ s)
    (hscale : lambda * r ^ 2 * s ^ 2 = 1) :
    4 * D.scaledStreamDualEnergy hν.le
        (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda)
        (fairResidualCutoffDefect G D U ν hν P (fun i => (WithLp.fst P).ofLp i)) ≤
      2 * r ^ 2 * s ^ 2 *
        (∫ ω, fairResidualFiberDefect G U ν hν P ω ^ 2 ∂D.π) := by
  have hmass : 0 < 2 * lambda := mul_pos (by norm_num) hlambda
  have h := four_scaledStreamDualEnergy_fairResidualCutoffDefect_le
    G D U ν hν P (fun i => (WithLp.fst P).ofLp i) hmass
  have hinv : lambda⁻¹ = r ^ 2 * s ^ 2 := by
    calc
      lambda⁻¹ = lambda⁻¹ * (lambda * r ^ 2 * s ^ 2) := by rw [hscale, mul_one]
      _ = r ^ 2 * s ^ 2 := by field_simp
  calc
    _ ≤ 4 * ((2 * lambda)⁻¹ * ∫ ω,
        fairResidualScalarDefect G U ν hν P (fun i => (WithLp.fst P).ofLp i) ω ^ 2
        ∂D.π) := h
    _ = 2 * r ^ 2 * s ^ 2 *
        (∫ ω, fairResidualFiberDefect G U ν hν P ω ^ 2 ∂D.π) := by
      have hsimple : (fun ω => fairResidualScalarDefect G U ν hν P
          (fun i => (WithLp.fst P).ofLp i) ω ^ 2) =
          (fun ω => fairResidualFiberDefect G U ν hν P ω ^ 2) := by
        funext ω
        unfold fairResidualScalarDefect
        ring
      rw [hsimple, mul_inv, hinv]
      field_simp
      ring

/-- Conditional changing-field convergence at common scale.  `hmoment` is the
remaining statistical tail input on the literal fair product defect; it is not
inferred here from omitted-face `N4`/`N2` convergence or from boundedness. -/
theorem tendsto_four_scaledStreamDualEnergy_fairResidualCutoffDefect_commonScale
    (D : StationaryModel) (G : ℕ → AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : ℕ → Datum2) (lambda s : ℕ → ℝ) {r S : ℝ}
    (hlambda : ∀ N, 0 < lambda N) (hr : 0 < r) (hs : ∀ N, 1 ≤ s N)
    (hscale : ∀ N, lambda N * r ^ 2 * s N ^ 2 = 1) (hS : ∀ N, s N ≤ S)
    (hmoment : Tendsto (fun N => ∫ ω,
      fairResidualFiberDefect (G N) U ν hν (P N) ω ^ 2 ∂D.π) atTop (𝓝 0)) :
    Tendsto (fun N => 4 * D.scaledStreamDualEnergy hν.le
      (mul_pos (by norm_num : (0 : ℝ) < 2) (hlambda N))
      (fairResidualCutoffDefect (G N) D U ν hν (P N)
        (fun i => (WithLp.fst (P N)).ofLp i))) atTop (𝓝 0) := by
  have hS0 : 0 ≤ S := by
    have h := (hs 0).trans (hS 0)
    linarith
  have hnonneg (N : ℕ) : 0 ≤ ∫ ω,
      fairResidualFiberDefect (G N) U ν hν (P N) ω ^ 2 ∂D.π := by
    exact integral_nonneg (fun ω => sq_nonneg _)
  have hpoint (N : ℕ) :
      4 * D.scaledStreamDualEnergy hν.le
          (mul_pos (by norm_num : (0 : ℝ) < 2) (hlambda N))
          (fairResidualCutoffDefect (G N) D U ν hν (P N)
            (fun i => (WithLp.fst (P N)).ofLp i)) ≤
        (2 * r ^ 2 * S ^ 2) * ∫ ω,
          fairResidualFiberDefect (G N) U ν hν (P N) ω ^ 2 ∂D.π := by
    have hbase := four_scaledStreamDualEnergy_fairResidualCutoffDefect_commonScale_le
      (G N) D U ν hν (P N) (hlambda N) hr (hs N) (hscale N)
    have hs0 : 0 < s N := zero_lt_one.trans_le (hs N)
    have hs2 : s N ^ 2 ≤ S ^ 2 := by nlinarith [hS N]
    have hcoef : 2 * r ^ 2 * s N ^ 2 ≤ 2 * r ^ 2 * S ^ 2 := by
      exact mul_le_mul_of_nonneg_left hs2 (by positivity)
    exact hbase.trans (mul_le_mul_of_nonneg_right hcoef (hnonneg N))
  have hmajorant : Tendsto (fun N => (2 * r ^ 2 * S ^ 2) * ∫ ω,
      fairResidualFiberDefect (G N) U ν hν (P N) ω ^ 2 ∂D.π) atTop (𝓝 0) := by
    simpa using hmoment.const_mul (2 * r ^ 2 * S ^ 2)
  apply squeeze_zero (fun N => ?_) hpoint hmajorant
  exact mul_nonneg (by norm_num)
    (D.scaledStreamDualEnergy_nonneg hν.le
      (mul_pos (by norm_num : (0 : ℝ) < 2) (hlambda N)) _)

end
end SquareIce.ComponentBandBridge.CumulativeFairResidualDefectEnergy
