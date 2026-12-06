/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeChangingCellFirstDefect
import SquareIce.Components.CumulativeChangingCellFairInitialEnergy

set_option warningAsError true
set_option autoImplicit false

/-!
# First-defect rough and fair changing-cell comparisons

These are the current rough-response, fair phase/offset response, and uniform
constant fair `celstart` inequalities with the strict arm-count identification
replaced only by the first-defect probability estimate. Cutoffs, cells, real
radii, pointwise crossing inputs, source budgets, and scale terms are unchanged.
-/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter Set
open scoped Classical

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CumulativeFixedPhaseCeliso
open SquareIce.ComponentBandBridge.CumulativeSameField
open SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart
open SquareIce.ComponentBandBridge.O3ChangingCellMeanMatrix
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellQuadraticShearMoment
open SquareIce.ComponentBandBridge.CumulativeChangingCellCircuitTransport
open SquareIce.ComponentBandBridge.CumulativeChangingCellFairComparison
open SquareIce.ComponentBandBridge.O3ProtectedCutoffComparison
open SquareIce.ComponentBandBridge.O1O3CoherentBatch
open SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment
open SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open InfiniteVolume.NativeO3LocalMoments
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

open SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect
open SquareIce.ComponentBandBridge.CumulativeChangingCellFairInitialEnergy

namespace SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair

noncomputable section

/-- One common fourth-height-moment constant makes the first-defect rough
response bound uniform in checkerboard phase and cell-grid offset. -/
theorem exists_integral_cumulativeNativeCoarseResponse_abs_sub_compl_le_uniform_of_firstDefect
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ E.beta))
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L)
    (M N : ℕ) (U : Rect) (x : Lattice)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hcutM : (M + 1 : ℝ) ≤ L * s ^ 2) (hcutN : (N + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hcircuit : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (σ : Phase) (θ : GridOffset U),
      (∫ ω, {ω | CumulativeCellConstantBetween D
        (actualOddFiniteField D E hradius) M N σ U θ x ω}ᶜ.indicator
          (fun ω => |cumulativeNativeCoarseResponse D
              (actualOddFiniteField D E hradius) N σ U θ x ν (by linarith) P ω -
            cumulativeNativeCoarseResponse D
              (actualOddFiniteField D E hradius) M σ U θ x ν (by linarith) P ω|) ω ∂D.π) ≤
        Real.sqrt (4 * (2 * (18 + 128 * C₀ * L ^ 2))) * s * Real.sqrt 2 *
          (r / R) ^ (E.beta / 2) := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨C₀, hC₀, hmoment⟩ :=
    coherent_exists_cumulativeOriginalNormalizedValue_even_bound
      D E hradius hcross S 2 (by norm_num)
  let C := 2 * (18 + 128 * C₀ * L ^ 2)
  refine ⟨C₀, hC₀, ?_⟩
  intro σ θ
  have hν0 : 0 < ν := by linarith
  have hs : 0 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  let qN : Environment → ℝ := cumulativeNativeCoarseResponse D hfinite N σ U θ x ν hν0 P
  let qM : Environment → ℝ := cumulativeNativeCoarseResponse D hfinite M σ U θ x ν hν0 P
  let A : Set Environment := {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
  have hraw (K : ℕ) (hscale : (K + 1 : ℝ) ≤ L * s ^ 2) :
      (∫ ω, cumulativeNativeCoarseResponse D hfinite K σ U θ x ν hν0 P ω ^ 2 ∂D.π) ≤
        (18 + 128 * C₀ * L ^ 2) * s ^ 2 := by
    let G := cumulativeAugmentedFaceField D hfinite K
    have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
      cumulativeNormalized_finiteRange D hfinite K
    let F := phaseCellDataFixedMapOfFiniteRange G hrange σ U θ x
    have hface (z : Rect.Face U) : (∫ ω, F.toFun ω z ^ 4 ∂D.π) ≤
        C₀ * (K + 1 : ℝ) ^ 2 := by
      change (∫ ω, ((cumulativeNormalizedPhaseField D hfinite K).toFun σ ω
        (cellAnchor U θ x + ((z.1.val : ℤ), (z.2.val : ℤ)))) ^ (2 * 2) ∂D.π) ≤ _
      rw [integral_cumulativePhase_even_eq_original]
      exact hmoment K _
    have hbase := integral_normalizedCoarse_sq_le
      D.π U F ν s hν hνs P hp hq hface
    have hK2 : (K + 1 : ℝ) ^ 2 ≤ (L * s ^ 2) ^ 2 :=
      (sq_le_sq₀ (by positivity) (mul_nonneg hL (sq_nonneg s))).mpr hscale
    change (∫ ω, (inner ℝ P (CelisoDuality.cellCoarse U
      (augmentedCellFaceData G U ((ω, σ), θ) x) ν hν0 P)) ^ 2 ∂D.π) ≤ _
    calc
      _ ≤ 18 * s ^ 2 + 128 * (s⁻¹) ^ 2 * (C₀ * (K + 1 : ℝ) ^ 2) := hbase
      _ ≤ 18 * s ^ 2 + 128 * (s⁻¹) ^ 2 * (C₀ * (L * s ^ 2) ^ 2) := by
        exact add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hK2 hC₀.le) (by positivity))
      _ = (18 + 128 * C₀ * L ^ 2) * s ^ 2 := by
        field_simp [hs0.ne']
  have hmomN : (∫ ω, qN ω ^ 2 ∂D.π) ≤ C * s ^ 2 := by
    apply (hraw N hcutN).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
    dsimp only [C]
    nlinarith [show 0 ≤ 18 + 128 * C₀ * L ^ 2 by positivity]
  have hmomM : (∫ ω, qM ω ^ 2 ∂D.π) ≤ C * s ^ 2 := by
    apply (hraw M hcutM).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
    dsimp only [C]
    nlinarith [show 0 ≤ 18 + 128 * C₀ * L ^ 2 by positivity]
  have hpair := integral_nativeCoarseResponse_abs_sub_sq_le
    D hfinite M N σ U θ x ν hν0 P
  have hQ : MemLp (fun ω => |qN ω - qM ω|) 2 D.π := hpair.1
  have hsecond : (∫ ω, |qN ω - qM ω| ^ 2 ∂D.π) ≤ (4 * C) * s ^ 2 := by
    calc
      _ ≤ 2 * ((∫ ω, qN ω ^ 2 ∂D.π) + (∫ ω, qM ω ^ 2 ∂D.π)) := hpair.2
      _ ≤ (4 * C) * s ^ 2 := by nlinarith
  have hA : MeasurableSet A := measurableSet_cumulativeCellConstantBetween
    D hfinite M N σ U θ x
  have hcs := integral_indicator_response_le_of_sq_bound hQ
    (fun ω => abs_nonneg (qN ω - qM ω)) hA.compl (by positivity : 0 ≤ 4 * C) hs hsecond
  have hfail : D.π.real Aᶜ ≤ 2 * (r / R) ^ E.beta :=
    CumulativeChangingCellFirstDefect.measureReal_cumulativeCellConstantBetween_compl_le_of_firstDefect
      D hfinite M N σ U θ x E.beta_pos hfirst hr hrR hmr hnr hmR hnR hcircuit
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ r := by linarith
  have ht : 0 ≤ r / R := div_nonneg hr0 hR0.le
  have hsqrt : Real.sqrt (2 * (r / R) ^ E.beta) =
      Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by
    calc
      Real.sqrt (2 * (r / R) ^ E.beta) =
          Real.sqrt 2 * Real.sqrt ((r / R) ^ E.beta) :=
        Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * ((r / R) ^ E.beta) ^ (1 / (2 : ℝ)) := by
        congr 1
        exact Real.sqrt_eq_rpow _
      _ = Real.sqrt 2 * (r / R) ^ (E.beta * (1 / (2 : ℝ))) := by
        rw [← Real.rpow_mul ht]
      _ = Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by ring_nf
  change (∫ ω, Aᶜ.indicator (fun ω => |qN ω - qM ω|) ω ∂D.π) ≤ _
  calc
    _ ≤ Real.sqrt (4 * C) * s * Real.sqrt (D.π.real Aᶜ) := hcs
    _ ≤ Real.sqrt (4 * C) * s * Real.sqrt (2 * (r / R) ^ E.beta) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfail)
        (mul_nonneg (Real.sqrt_nonneg _) hs)
    _ = _ := by rw [hsqrt]; ring




local instance fairNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance fairNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance fairOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance fairJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- Finite-range cell data give joint fair phase/offset `Lp` control of the
literal cumulative coarse response. -/
lemma memLp_fairCumulativeNativeCoarseResponse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (p : ℝ≥0∞) :
    MemLp (fun a : Ω × GridOffset U => cumulativeNativeCoarseResponse D hfinite N
      a.1.2 U a.2 x ν hν P a.1.1) p ((law D).prod (offsetLaw U)) := by
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite N
  let F := augmentedJointCellDataMapOfFiniteRange G hrange U x
  have h := F.memLp_comp (μ := (law D).prod (offsetLaw U)) p
    (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P))
  simpa only [cumulativeNativeCoarseResponse, F,
    augmentedJointCellDataMapOfFiniteRange_apply] using h

/-- Joint measurability of the native protected event. -/
lemma measurableSet_fairCellConstantBetween_initial
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (U : Rect) (x : Lattice) :
    MeasurableSet {a : Ω × GridOffset U |
      CumulativeCellConstantBetween D hfinite M N a.1.2 U a.2 x a.1.1} := by
  rw [measurableSet_setOfPred]
  apply measurable_from_prod_countable_left
  intro θ
  apply measurable_from_prod_countable_left
  intro σ
  exact measurableSet_setOfPred.mp
    (measurableSet_cumulativeCellConstantBetween D hfinite M N σ U θ x)

/-- Fubini in the order used by the fixed-phase/fixed-offset estimates. -/
lemma integral_fair_initial_eq_offset_phase
    (D : StationaryModel) (U : Rect) (f : (Ω × GridOffset U) → ℝ)
    (hf : Integrable f ((law D).prod (offsetLaw U))) :
    (∫ a, f a ∂(law D).prod (offsetLaw U)) =
      ∫ θ, ∫ σ, ∫ ω, f ((ω, σ), θ) ∂D.π ∂phaseLaw ∂offsetLaw U := by
  rw [integral_prod_symm f hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_left_ae] with θ hθ
  exact integral_prod_symm _ hθ


/-- **Full fair phase/offset `celstart` comparison.**  The unrestricted
new-minus-old response on the actual independent-offset law is bounded by the
protected pure-flux shear and the first-defect rough complement.  Both terms
use one common environment and one common fourth-moment constant. -/
theorem exists_integral_fair_cumulativeNativeCoarseResponse_sub_le_of_firstDefect
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ E.beta))
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L)
    {M N : ℕ} (hMN : M ≤ N) (U : Rect) (x : Lattice)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hcutM : (M + 1 : ℝ) ≤ L * s ^ 2) (hcutN : (N + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : U.m ≤ ⌊r⌋₊) (hnr : U.n ≤ ⌊r⌋₊)
    (hmR : U.m ≤ ⌊R⌋₊) (hnR : U.n ≤ ⌊R⌋₊)
    (hcircuit : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∫ a : Ω × GridOffset U,
        cumulativeNativeCoarseResponse D (actualOddFiniteField D E hradius)
          N a.1.2 U a.2 x ν (by linarith) P a.1.1 -
        cumulativeNativeCoarseResponse D (actualOddFiniteField D E hradius)
          M a.1.2 U a.2 x ν (by linarith) P a.1.1
        ∂(law D).prod (offsetLaw U)) ≤
        4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
          ((ComponentSigns.oddDF 1 : ℝ) * Cs *
            (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) +
        Real.sqrt (4 * (2 * (18 + 128 * C₀ * L ^ 2))) * s * Real.sqrt 2 *
          (r / R) ^ (E.beta / 2) := by
  let hfinite := actualOddFiniteField D E hradius
  have hν0 : 0 < ν := by linarith
  obtain ⟨C₀, hC₀, hbadSection⟩ :=
    exists_integral_cumulativeNativeCoarseResponse_abs_sub_compl_le_uniform_of_firstDefect
      D E hradius hfirst hcross S L hL M N U x ν s hν hνs P
      hcutM hcutN hp hq hr hrR hmr hnr hmR hnR hcircuit
  let C := 2 * (18 + 128 * C₀ * L ^ 2)
  refine ⟨C₀, hC₀, ?_⟩
  let A : Set (Ω × GridOffset U) := {a |
    CumulativeCellConstantBetween D hfinite M N a.1.2 U a.2 x a.1.1}
  let c : (Ω × GridOffset U) → ℝ := fun a => cumulativeIntervalPhaseValue D hfinite M N
    a.1.2 (cellAnchor U a.2 x) a.1.1
  let J := potentialShearDatum P
  let qN : (Ω × GridOffset U) → ℝ := fun a =>
    cumulativeNativeCoarseResponse D hfinite N a.1.2 U a.2 x ν hν0 P a.1.1
  let qM : (Ω × GridOffset U) → ℝ := fun a =>
    cumulativeNativeCoarseResponse D hfinite M a.1.2 U a.2 x ν hν0 P a.1.1
  let old : (Ω × GridOffset U) → Datum2 →ₗ[ℝ] Datum2 := fun a => observableCoarse
    (cumulativeNormalizedPhaseObservable D hfinite M a.1.2) U ν hν0 a.2 x a.1.1
  let q : (Ω × GridOffset U) → ℝ := A.indicator
    (fun a => c a ^ 2 * inner ℝ J (old a J))
  have hA : MeasurableSet A := measurableSet_fairCellConstantBetween_initial
    D hfinite M N U x
  have hqN : Integrable qN ((law D).prod (offsetLaw U)) :=
    (memLp_fairCumulativeNativeCoarseResponse D hfinite N U x ν hν0 P 1).integrable
      (by norm_num)
  have hqM : Integrable qM ((law D).prod (offsetLaw U)) :=
    (memLp_fairCumulativeNativeCoarseResponse D hfinite M U x ν hν0 P 1).integrable
      (by norm_num)
  have hprotected := integral_fair_protective_cumulativeNormalized_twoCutoffs_sub_eq_quadratic
    D E hcross S hfinite hMN U x ν hν0 P Cs hCs hsource
  have hgood : (∫ a, A.indicator (fun a => qN a - qM a) a
      ∂(law D).prod (offsetLaw U)) = ∫ a, q a ∂(law D).prod (offsetLaw U) := by
    simpa only [A, c, J, qN, qM, old, q,
      cumulativeNativeCoarseResponse_eq_observable] using hprotected.1
  have hgoodle : (∫ a, q a ∂(law D).prod (offsetLaw U)) ≤
      4 * ν⁻¹ * ‖WithLp.fst P‖ ^ 2 *
        ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) := by
    simpa only [A, c, J, old, q] using hprotected.2.2
  have hsplit (a : Ω × GridOffset U) : qN a - qM a =
      A.indicator (fun a => qN a - qM a) a +
        Aᶜ.indicator (fun a => qN a - qM a) a := by
    by_cases ha : a ∈ A <;> simp [ha]
  have hdecomp : (∫ a, qN a - qM a ∂(law D).prod (offsetLaw U)) =
      (∫ a, q a ∂(law D).prod (offsetLaw U)) +
        ∫ a, Aᶜ.indicator (fun a => qN a - qM a) a
          ∂(law D).prod (offsetLaw U) := by
    calc
      _ = ∫ a, A.indicator (fun a => qN a - qM a) a +
          Aᶜ.indicator (fun a => qN a - qM a) a
          ∂(law D).prod (offsetLaw U) := integral_congr_ae (ae_of_all _ hsplit)
      _ = (∫ a, A.indicator (fun a => qN a - qM a) a
          ∂(law D).prod (offsetLaw U)) +
          ∫ a, Aᶜ.indicator (fun a => qN a - qM a) a
            ∂(law D).prod (offsetLaw U) :=
        integral_add ((hqN.sub hqM).indicator hA) ((hqN.sub hqM).indicator hA.compl)
      _ = _ := by rw [hgood]
  have hbadInt : Integrable (Aᶜ.indicator (fun a => qN a - qM a))
      ((law D).prod (offsetLaw U)) := (hqN.sub hqM).indicator hA.compl
  have habsInt : Integrable (Aᶜ.indicator (fun a => |qN a - qM a|))
      ((law D).prod (offsetLaw U)) := (hqN.sub hqM).abs.indicator hA.compl
  have hsigned : (∫ a, Aᶜ.indicator (fun a => qN a - qM a) a
      ∂(law D).prod (offsetLaw U)) ≤
      ∫ a, Aᶜ.indicator (fun a => |qN a - qM a|) a
        ∂(law D).prod (offsetLaw U) := by
    apply integral_mono hbadInt habsInt
    intro a
    by_cases ha : a ∈ Aᶜ
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
      exact le_abs_self _
    · simp only [Set.indicator_of_notMem ha, le_refl]
  have hbadFixed (σ : Phase) (θ : GridOffset U) :
      (∫ ω, Aᶜ.indicator (fun a => |qN a - qM a|) ((ω, σ), θ) ∂D.π) ≤
        Real.sqrt (4 * C) * s * Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by
    dsimp only [A, qN, qM, hfinite]
    exact hbadSection σ θ
  have hbad : (∫ a, Aᶜ.indicator (fun a => |qN a - qM a|) a
      ∂(law D).prod (offsetLaw U)) ≤
      Real.sqrt (4 * C) * s * Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by
    rw [integral_fair_initial_eq_offset_phase D U _ habsInt]
    calc
      _ ≤ ∫ _θ : GridOffset U, ∫ _σ : Phase,
          Real.sqrt (4 * C) * s * Real.sqrt 2 * (r / R) ^ (E.beta / 2)
          ∂phaseLaw ∂offsetLaw U := by
        apply integral_mono_of_nonneg
        · filter_upwards [] with θ
          exact integral_nonneg (fun σ => integral_nonneg (fun ω => by
            by_cases ha : ((ω, σ), θ) ∈ Aᶜ <;> simp [ha, abs_nonneg]))
        · exact integrable_const _
        · filter_upwards [] with θ
          have h := integral_mono_of_nonneg
            (μ := phaseLaw)
            (f := fun σ => ∫ ω, Aᶜ.indicator (fun a => |qN a - qM a|)
              ((ω, σ), θ) ∂D.π)
            (g := fun _ => Real.sqrt (4 * C) * s * Real.sqrt 2 *
              (r / R) ^ (E.beta / 2))
            (ae_of_all _ (fun σ => integral_nonneg (fun ω => by
              by_cases ha : ((ω, σ), θ) ∈ Aᶜ <;> simp [ha, abs_nonneg])))
            (integrable_const _)
            (ae_of_all _ (fun σ => hbadFixed σ θ))
          simpa using h
      _ = _ := by simp
  change (∫ a, qN a - qM a ∂(law D).prod (offsetLaw U)) ≤ _
  rw [hdecomp]
  exact add_le_add hgoodle (hsigned.trans hbad)




/-- The fair native response integral is exactly the older phase-then-independent-offset
response integral.  No additional constant is chosen in this change of order. -/
lemma integral_fairNativeCoarseResponse_eq_phase_jointResponse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a : Ω × GridOffset U, cumulativeNativeCoarseResponse D hfinite N
      a.1.2 U a.2 0 ν hν P a.1.1 ∂(law D).prod (offsetLaw U)) =
      ∫ σ, ∫ a, cumulativeCelstartJointResponse D hfinite N σ U ν hν P a
        ∂D.π.prod (offsetLaw U) ∂phaseLaw := by
  have hf : Integrable (fun a : Ω × GridOffset U =>
      cumulativeNativeCoarseResponse D hfinite N a.1.2 U a.2 0 ν hν P a.1.1)
      ((law D).prod (offsetLaw U)) :=
    (memLp_fairCumulativeNativeCoarseResponse D hfinite N U 0 ν hν P 1).integrable
      (by norm_num)
  rw [integral_fair_initial_eq_offset_phase D U _ hf]
  let F : Phase × GridOffset U → ℝ := fun z =>
    ∫ ω, cumulativeNativeCoarseResponse D hfinite N z.1 U z.2 0 ν hν P ω ∂D.π
  have hswap := integral_prod_symm F (μ := phaseLaw) (ν := offsetLaw U)
    (Integrable.of_finite)
  rw [integral_prod F (Integrable.of_finite)] at hswap
  calc
    _ = ∫ σ, ∫ θ, ∫ ω, cumulativeNativeCoarseResponse D hfinite N σ U θ 0 ν hν P ω
        ∂D.π ∂offsetLaw U ∂phaseLaw := hswap.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with σ
      symm
      exact integral_prod_symm _
        (integrable_cumulativeCelstartJointResponse D hfinite N σ U ν hν P)


/-- The dual energy at a fixed cutoff, shifted by two, is the full fair
phase/offset native coarse response. -/
lemma integral_dualCellEnergy_add_two_eq_fairNativeResponse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : t ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    let U := squareRect Ncell hNcell
    let G := cumulativeAugmentedFaceField D hfinite Ncut
    let P := datumDiagonalScale t (pair p p)
    (∫ a, dualCellEnergy U (anchoredAugmentedCellFaceData G U a) ν hν P ∂law D) + 2 =
      ∫ a : Ω × GridOffset U, cumulativeNativeCoarseResponse D hfinite Ncut
        a.1.2 U a.2 0 ν hν P a.1.1 ∂(law D).prod (offsetLaw U) := by
  classical
  dsimp only
  let U := squareRect Ncell hNcell
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  let P := datumDiagonalScale t (pair p p)
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut
  have hEint : Integrable (fun a =>
      dualCellEnergy U (anchoredAugmentedCellFaceData G U a) ν hν P) (law D) :=
    integrable_anchoredAugmentedCellFaceData_ofFiniteRange D G hrange U
      (fun g => dualCellEnergy U g ν hν P)
  have hnorm := integral_anchored_normalizedCellCoarse_quadratic
    D G hrange hNcell ν hν t (pair p p)
  calc
    (∫ a, dualCellEnergy U (anchoredAugmentedCellFaceData G U a) ν hν P ∂law D) + 2 =
        ∫ a, (dualCellEnergy U (anchoredAugmentedCellFaceData G U a) ν hν P +
          2 * ‖p‖ ^ 2) ∂law D := by
      rw [integral_add hEint (integrable_const _), integral_const]
      simp [hp]
    _ = ∫ a, inner ℝ (pair p p) (normalizedCellCoarse U
        (anchoredAugmentedCellFaceData G U a) ν hν t (pair p p)) ∂law D := by
      apply integral_congr_ae
      filter_upwards [] with a
      exact dualCellEnergy_normalized_add U (anchoredAugmentedCellFaceData G U a)
        ν hν ht p
    _ = ∫ σ, centreResponse D.π (fixedPhaseObservable G σ) hNcell ν hν P P
        ∂phaseLaw := hnorm
    _ = ∫ σ, ∫ a, cumulativeCelstartJointResponse D hfinite Ncut σ U ν hν P a
        ∂D.π.prod (offsetLaw U) ∂phaseLaw := by
      apply integral_congr_ae
      filter_upwards [] with σ
      simpa only [cumulativeCelstartJointResponse, cumulativeNativeCoarseResponse,
        fixedPhaseCellFaceData, P, U] using
        (centreResponse_fixedPhase_eq_joint G σ hNcell ν hν P)
    _ = _ := (integral_fairNativeCoarseResponse_eq_phase_jointResponse
      D hfinite Ncut U ν hν P).symm


/-- **Uniform-constant fair `celstart` energy.**  Compared with the older
`exists_fairCelstart_dualCellEnergy_band`, no sum of separately selected
constants over `GridOffset U` or `Phase` occurs.  The only moment constant is
the single corrected-coherent fourth-height bound `C₀`. -/
theorem exists_fairCelstart_dualCellEnergy_band_uniformFourthMoment_of_firstDefect
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ E.beta))
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (L : ℝ) (hL : 0 ≤ L) {Ncut₀ Ncut : ℕ} (hMN : Ncut₀ ≤ Ncut)
    {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 1 ≤ ν) (t : ℝ)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        hNcell ν (by linarith)))⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hcutM : (Ncut₀ + 1 : ℝ) ≤ L * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        hNcell ν (by linarith))) ^ 2)
    (hcutN : (Ncut + 1 : ℝ) ≤ L * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut₀)
        hNcell ν (by linarith))) ^ 2)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : Ncell ≤ ⌊r⌋₊) (hnr : Ncell ≤ ⌊r⌋₊)
    (hmR : Ncell ≤ ⌊R⌋₊) (hnR : Ncell ≤ ⌊R⌋₊)
    (hcircuit : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (Ncut₀ + 1)) :
    let hfinite := actualOddFiniteField D E hradius
    let U := squareRect Ncell hNcell
    let M₀ := fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D hfinite Ncut₀) hNcell ν (by linarith)
    let s := meanCellInverseFlux M₀
    let P := datumDiagonalScale t (pair p p)
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∫ a, dualCellEnergy U
        (anchoredAugmentedCellFaceData
          (cumulativeAugmentedFaceField D hfinite Ncut) U a) ν (by linarith) P ∂law D) ≤
      meanCellDefect M₀ / 2 +
        (4 * ν⁻¹ * s⁻¹ * ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ Ncut₀) ((2 : ℝ) ^ Ncut))) +
        Real.sqrt (4 * (2 * (18 + 128 * C₀ * L ^ 2))) * s * Real.sqrt 2 *
          (r / R) ^ (E.beta / 2)) := by
  classical
  dsimp only
  let hfinite := actualOddFiniteField D E hradius
  let U := squareRect Ncell hNcell
  let G₀ := cumulativeAugmentedFaceField D hfinite Ncut₀
  let G₁ := cumulativeAugmentedFaceField D hfinite Ncut
  let M₀ := fairPhaseMeanCellMatrix D G₀ hNcell ν (by linarith)
  let s := meanCellInverseFlux M₀
  let P := datumDiagonalScale t (pair p p)
  have hν0 : 0 < ν := by linarith
  obtain ⟨hd₀, hq₀, hνs, hM₀⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D hfinite hreflect htrans hrev Ncut₀ hNcell ν hν0
  have hs : 0 < s := hν0.trans_le hνs
  have ht : t ≠ 0 := by
    intro ht
    subst t
    norm_num at hts
    have hpos : 0 < s⁻¹ := inv_pos.mpr hs
    change (0 : ℝ) = s at hts
    linarith
  have hPfst : ‖WithLp.fst P‖ ^ 2 = s⁻¹ := by
    rw [show WithLp.fst P = t • p from rfl, norm_smul, Real.norm_eq_abs,
      mul_pow, hp, mul_one, sq_abs]
    exact hts
  have hPsnd : ‖WithLp.snd P‖ ^ 2 = s := by
    rw [show WithLp.snd P = t⁻¹ • p from rfl, norm_smul, Real.norm_eq_abs,
      mul_pow, hp, mul_one, sq_abs, inv_pow]
    rw [hts, inv_inv]
  obtain ⟨C₀, hC₀, hinc⟩ :=
    exists_integral_fair_cumulativeNativeCoarseResponse_sub_le_of_firstDefect
    D E hradius hfirst hcross S L hL hMN U 0 ν s hν hνs P
    (by simpa only [s, M₀, G₀] using hcutM)
    (by simpa only [s, M₀, G₀] using hcutN) hPfst.le hPsnd.le Cs hCs hsource
    hr hrR (by simpa only [U, squareRect] using hmr)
    (by simpa only [U, squareRect] using hnr)
    (by simpa only [U, squareRect] using hmR)
    (by simpa only [U, squareRect] using hnR) hcircuit
  have hqN : Integrable (fun a : Ω × GridOffset U => cumulativeNativeCoarseResponse
      D hfinite Ncut a.1.2 U a.2 0 ν hν0 P a.1.1) ((law D).prod (offsetLaw U)) :=
    (memLp_fairCumulativeNativeCoarseResponse D hfinite Ncut U 0 ν hν0 P 1).integrable
      (by norm_num)
  have hqM : Integrable (fun a : Ω × GridOffset U => cumulativeNativeCoarseResponse
      D hfinite Ncut₀ a.1.2 U a.2 0 ν hν0 P a.1.1) ((law D).prod (offsetLaw U)) :=
    (memLp_fairCumulativeNativeCoarseResponse D hfinite Ncut₀ U 0 ν hν0 P 1).integrable
      (by norm_num)
  rw [integral_sub hqN hqM] at hinc
  have hnew := integral_dualCellEnergy_add_two_eq_fairNativeResponse
    D hfinite Ncut hNcell ν hν0 ht p hp
  have holdResponse := integral_dualCellEnergy_add_two_eq_fairNativeResponse
    D hfinite Ncut₀ hNcell ν hν0 ht p hp
  dsimp only at hnew holdResponse
  have hold := integral_cumulativeNormalized_dualCellEnergy_eq_oldScaleEquatorResidual
    D hfinite hreflect htrans hrev Ncut₀ Ncut₀ hNcell hNcell ν hν0 t hts p hp
  dsimp only at hold
  have hsame : oldScaleEquatorResidual M₀ M₀ = meanCellDefect M₀ / 2 := by
    unfold oldScaleEquatorResidual oldScalePotential oldScaleFlux
    unfold meanCellDefect meanCellPressure
    rw [div_self hq₀.ne']
    ring
  have hE₀ : (∫ a, dualCellEnergy U (anchoredAugmentedCellFaceData G₀ U a)
      ν hν0 P ∂law D) = meanCellDefect M₀ / 2 := hold.trans hsame
  refine ⟨C₀, hC₀, ?_⟩
  simp only [hPfst] at hinc
  dsimp only [P, U, G₀, G₁, M₀, s] at hinc ⊢
  linarith

end
end SquareIce.ComponentBandBridge.CumulativeChangingCellFirstDefect.Fair
