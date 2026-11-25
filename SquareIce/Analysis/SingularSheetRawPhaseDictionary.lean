import SquareIce.Analysis.SingularSheetRawConvolution
import SquareIce.InfiniteVolume.PhaseSectorBridge
import SquareIce.InfiniteVolume.StreamGradientB1A1B2A2PhaseL2

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# An exact raw/phase dictionary for the sharp reciprocal-sheet cutoffs

The raw reflected phase series is reindexed to the literal augmented lattice
translation. For the sharp sheet cutoff this is the finite sum with
coefficient `1/x` and translation `(x,0)`. At cutoff one, the even and odd
phase-sector formulas differ by a base-space sign and consequently have equal
norm. This is a finite-cutoff dictionary, not a singular-cutoff limit,
operator-norm approximation, Mikhlin theorem, or CCW transference theorem.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawPhaseDictionary

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawBridge
open SquareIce SquareIce.MassiveMultiplier
open SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePTransference

noncomputable section

local instance fact_one_le_two : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance fact_one_le_coe_two : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 800000

private lemma finTwoArrowEquiv_symm_pair (x y : ℤ) :
    (finTwoArrowEquiv ℤ).symm (x, y) = sheetPoint x y := by
  rfl

/-- The raw reflected phase series of every sharp sheet cutoff is literally
its finite convolution by augmented translations `(x,0)`. In particular the
`rawReflect` and the negative translation in `phaseTranslateLp` cancel. -/
theorem phaseSeries_truncatedSheetKernel
    (D : StationaryModel) (N : ℕ) :
    RowTransferenceL2.phaseSeries D (truncatedSheetKernel N) =
      ∑ x ∈ frequencyWindow N, (reciprocalKernel x : ℂ) •
        (translateLp D 2 (twoIndexLattice (sheetPoint x 0))).toContinuousLinearMap := by
  let KLat : Lattice → ℂ := fun z => truncatedSheetKernel N (sheetPoint z.1 z.2)
  have hrepr : ∀ z, KLat z = truncatedSheetKernel N ((finTwoArrowEquiv ℤ).symm z) := by
    intro z
    rcases z with ⟨x, y⟩
    exact congrArg (truncatedSheetKernel N) (finTwoArrowEquiv_symm_pair x y).symm
  rw [RowTransferenceL2.phaseSeries_eq_actual D _ KLat hrepr]
  unfold convolutionOperator
  rw [tsum_eq_sum (s := frequencyWindow N ×ˢ ({0} : Finset ℤ)) (by
    intro z hz
    have hz' : z.1 ∉ frequencyWindow N ∨ z.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (Finset.mem_product.mpr ⟨h.1, Finset.mem_singleton.mpr h.2⟩)
    rcases hz' with hx | hy
    · simp [KLat, truncatedSheetKernel, truncatedReciprocalKernel, hx]
    · simp [KLat, truncatedSheetKernel, hy])]
  rw [Finset.sum_product]
  simp only [Finset.sum_singleton]
  apply Finset.sum_congr rfl
  intro x hx
  simp [KLat, truncatedSheetKernel, truncatedReciprocalKernel, hx, twoIndexLattice,
    sheetPoint]

private lemma frequencyWindow_one :
    frequencyWindow 1 = ({-1, 0, 1} : Finset ℤ) := by
  decide

/-- The cutoff-one phase operator is exactly the forward minus backward
horizontal augmented translation. -/
theorem phaseSeries_truncatedSheetKernel_one
    (D : StationaryModel) :
    RowTransferenceL2.phaseSeries D (truncatedSheetKernel 1) =
      (translateLp D 2 (step 0)).toContinuousLinearMap -
        (translateLp D 2 (-step 0)).toContinuousLinearMap := by
  rw [phaseSeries_truncatedSheetKernel, frequencyWindow_one]
  norm_num [reciprocalKernel, sheetPoint, twoIndexLattice, step]
  module

/-- On an arrow-only (phase-even) input, cutoff one is the even lift of the
same two base translations. -/
theorem phaseSeries_truncatedSheetKernel_one_evenLift
    (D : StationaryModel) (v : D.H) :
    RowTransferenceL2.phaseSeries D (truncatedSheetKernel 1) (evenLift D 2 v) =
      evenLift D 2 (D.translateL (step 0) v - D.translateL (-step 0) v) := by
  rw [phaseSeries_truncatedSheetKernel_one]
  simp only [sub_apply]
  change phaseTranslate D (step 0) (evenLift D 2 v) -
    phaseTranslate D (-step 0) (evenLift D 2 v) = _
  rw [phaseTranslate_evenLift, phaseTranslate_evenLift, map_sub]

/-- On the checkerboard-odd lift the two translations acquire the same sign
`-1`; the result is the odd lift of the negative base-space expression. -/
theorem phaseSeries_truncatedSheetKernel_one_oddLift
    (D : StationaryModel) (v : D.H) :
    RowTransferenceL2.phaseSeries D (truncatedSheetKernel 1) (oddLift D v) =
      oddLift D (-(D.translateL (step 0) v - D.translateL (-step 0) v)) := by
  rw [phaseSeries_truncatedSheetKernel_one]
  simp only [sub_apply]
  change phaseTranslate D (step 0) (oddLift D v) -
    phaseTranslate D (-step 0) (oddLift D v) = _
  rw [phaseTranslate_oddLift, phaseTranslate_oddLift]
  have hplus : phaseSign (phaseIncrement (step 0 : Lattice)) = -1 := by
    norm_num [phaseSign, phaseIncrement, step]
  have hminus : phaseSign (phaseIncrement (-step 0 : Lattice)) = -1 := by
    norm_num [phaseSign, phaseIncrement, step]
  rw [hplus, hminus, map_neg, map_sub]
  module

/-- Exact norm compatibility at cutoff one between the two canonical phase
sectors of the same base observable. -/
theorem norm_phaseSeries_truncatedSheetKernel_one_oddLift
    (D : StationaryModel) (v : D.H) :
    ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 1) (oddLift D v)‖ =
      ‖RowTransferenceL2.phaseSeries D (truncatedSheetKernel 1) (evenLift D 2 v)‖ := by
  rw [phaseSeries_truncatedSheetKernel_one_oddLift,
    phaseSeries_truncatedSheetKernel_one_evenLift]
  rw [(oddLift D).norm_map, norm_neg, norm_evenLift]


/-- Unit raw input at the origin sheet point. -/
def rawCutoffOneDeltaInput : RawLp 2 :=
  sheetToRaw (lp.single 2 (sheetPoint 0 0) (1 : ℂ))

/-- The exact two-site output of the sharp cutoff-one sheet on that input. -/
def rawCutoffOneDeltaOutput : RawLp 2 :=
  sheetToRaw (lp.single 2 (sheetPoint 1 0) (1 : ℂ) -
    lp.single 2 (sheetPoint (-1) 0) (1 : ℂ))

private lemma sheetPoint_zero_zero : sheetPoint 0 0 = (0 : TwoIndex) := by
  funext i
  fin_cases i <;> rfl

private lemma sheetPoint_one_zero_ne_neg_one_zero :
    sheetPoint 1 0 ≠ sheetPoint (-1) 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [sheetPoint] at h0

/-- Literal raw convolution sends the unit origin input to the unit vector at
`(1,0)` minus the unit vector at `(-1,0)`.  There is no boundary truncation or
finite-support hypothesis left in the convolution operator. -/
theorem rawConvolutionOperator_truncatedSheetKernel_one_delta :
    rawConvolutionOperator 2 (truncatedSheetKernel 1) rawCutoffOneDeltaInput =
      rawCutoffOneDeltaOutput := by
  apply Lp.ext
  filter_upwards with n
  have hrep := Measure.ae_count_iff.mp
    (coeFn_rawConvolutionOperator 2 (summable_truncatedSheetKernel 1)
      rawCutoffOneDeltaInput) n
  rw [hrep]
  change kernelConvolution (truncatedSheetKernel 1)
    (fun m => rawCutoffOneDeltaInput m) n = rawCutoffOneDeltaOutput n
  simp only [rawCutoffOneDeltaInput, sheetToRaw_apply]
  unfold kernelConvolution
  rw [tsum_eq_single (sheetPoint 0 0) (by
    intro b hb
    simp [lp.single_apply, hb])]
  rw [sheetPoint_zero_zero, sub_zero]
  simp only [lp.single_apply, Pi.single_eq_same, mul_one]
  rw [rawCutoffOneDeltaOutput, sheetToRaw_apply]
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.single_apply]
  by_cases hp : n = sheetPoint 1 0
  · subst n
    norm_num [truncatedSheetKernel, truncatedReciprocalKernel,
      frequencyWindow_one, reciprocalKernel, sheetPoint, lp.single_apply,
      Pi.single_apply, sheetPoint_one_zero_ne_neg_one_zero,
      Ne.symm sheetPoint_one_zero_ne_neg_one_zero]
  by_cases hm : n = sheetPoint (-1) 0
  · subst n
    norm_num [truncatedSheetKernel, truncatedReciprocalKernel,
      frequencyWindow_one, reciprocalKernel, sheetPoint, lp.single_apply,
      Pi.single_apply, sheetPoint_one_zero_ne_neg_one_zero,
      Ne.symm sheetPoint_one_zero_ne_neg_one_zero]
  have hzero : truncatedSheetKernel 1 n = 0 := by
    by_cases hy : n 1 = 0
    · by_cases hx0 : n 0 = 0
      · simp [truncatedSheetKernel, truncatedReciprocalKernel, hy, hx0,
          reciprocalKernel]
      · have hx : n 0 ∉ frequencyWindow 1 := by
          intro hx
          rw [frequencyWindow_one] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx | hx
          · apply hm
            calc
              n = sheetPoint (n 0) (n 1) := by
                funext i
                fin_cases i <;> rfl
              _ = sheetPoint (-1) 0 := by rw [hx, hy]
          · exact hx0 hx
          · apply hp
            calc
              n = sheetPoint (n 0) (n 1) := by
                funext i
                fin_cases i <;> rfl
              _ = sheetPoint 1 0 := by rw [hx, hy]
        simp [truncatedSheetKernel, truncatedReciprocalKernel, hy, hx]
    · simp [truncatedSheetKernel, hy]
  rw [hzero]
  simp [hp, hm]

/-- The singleton raw input has unit norm. -/
theorem norm_rawCutoffOneDeltaInput : ‖rawCutoffOneDeltaInput‖ = 1 := by
  rw [rawCutoffOneDeltaInput, norm_sheetToRaw, lp.norm_single (by norm_num)]
  norm_num

/-- The nonzero raw output has squared norm exactly two. -/
theorem norm_rawCutoffOneDeltaOutput_sq : ‖rawCutoffOneDeltaOutput‖ ^ 2 = 2 := by
  rw [rawCutoffOneDeltaOutput, norm_sheetToRaw]
  let a : SheetLp := lp.single 2 (sheetPoint 1 0) (1 : ℂ) -
    lp.single 2 (sheetPoint (-1) 0) (1 : ℂ)
  change ‖a‖ ^ 2 = 2
  have hnorm : ‖a‖ ^ 2 = ∑' z : TwoIndex, ‖a z‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) a
  rw [hnorm]
  rw [tsum_eq_sum (s := ({sheetPoint 1 0, sheetPoint (-1) 0} : Finset TwoIndex)) (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    simp [a, lp.single_apply, hz.1, hz.2])]
  simp [a, lp.single_apply, sheetPoint_one_zero_ne_neg_one_zero]
  norm_num


/-- The concrete singleton computation gives a genuine raw `L²` operator-norm
lower bound at cutoff one.  It is only a fixed-cutoff statement. -/
theorem sqrt_two_le_norm_rawConvolutionOperator_truncatedSheetKernel_one :
    Real.sqrt 2 ≤ ‖rawConvolutionOperator 2 (truncatedSheetKernel 1)‖ := by
  have hout : ‖rawCutoffOneDeltaOutput‖ = Real.sqrt 2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [norm_rawCutoffOneDeltaOutput_sq, Real.sq_sqrt (by norm_num)]
  calc
    Real.sqrt 2 = ‖rawCutoffOneDeltaOutput‖ := hout.symm
    _ = ‖rawConvolutionOperator 2 (truncatedSheetKernel 1)
        rawCutoffOneDeltaInput‖ := by rw [rawConvolutionOperator_truncatedSheetKernel_one_delta]
    _ ≤ ‖rawConvolutionOperator 2 (truncatedSheetKernel 1)‖ *
        ‖rawCutoffOneDeltaInput‖ :=
      (rawConvolutionOperator 2 (truncatedSheetKernel 1)).le_opNorm _
    _ = ‖rawConvolutionOperator 2 (truncatedSheetKernel 1)‖ := by
      rw [norm_rawCutoffOneDeltaInput, mul_one]

end

end DiscreteMikhlin.SingularSheetRawPhaseDictionary
