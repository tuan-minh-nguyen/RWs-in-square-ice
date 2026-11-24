/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.GridComplexCellContinuation
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Normalized expected finite-cell continuation

This module integrates the entries of the literal finite-cell holomorphic
continuation. It uses Morera's rectangle criterion: compact-local `L¹`
envelopes give continuity, and product integrability on the four rectangle
sides permits the exchanges of integration needed for Fubini.

The expected matrix is normalized on both sides by the same real diagonal
weight. No statistical estimate is supplied by these definitions: the
measurability, envelope and rectangle-side integrability assumptions remain
explicit in every application theorem.
-/

open Set Function Matrix Complex Filter
open scoped Topology BigOperators ComplexOrder InnerProductSpace

namespace SquareIce.Analysis.NormalizedExpectedCellContinuation

noncomputable section

open MeasureTheory
open SquareIce.Analysis.ComplexCellContinuation
open SquareIce.Analysis.GridComplexCellContinuation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]

/-- On every compact subset of `s`, one integrable function dominates all
values of the parameterized family almost everywhere. -/
def CompactL1Dominated (F : ℂ → Ω → ℂ) (μ : Measure Ω) (s : Set ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ s →
    ∃ B : Ω → ℝ, Integrable B μ ∧
      ∀ z ∈ K, ∀ᵐ ω ∂μ, ‖F z ω‖ ≤ B ω

/-- Product integrability on the four oriented sides of a complex rectangle.
These are precisely the hypotheses consumed by interval Fubini in the Morera
argument. -/
def RectangleFubiniIntegrable (F : ℂ → Ω → ℂ) (μ : Measure Ω) (z w : ℂ) : Prop :=
  Integrable (uncurry (fun (x : ℝ) (ω : Ω) => F (x + z.im * I) ω))
      ((volume.restrict (uIoc z.re w.re)).prod μ) ∧
  Integrable (uncurry (fun (x : ℝ) (ω : Ω) => F (x + w.im * I) ω))
      ((volume.restrict (uIoc z.re w.re)).prod μ) ∧
  Integrable (uncurry (fun (y : ℝ) (ω : Ω) => F (w.re + y * I) ω))
      ((volume.restrict (uIoc z.im w.im)).prod μ) ∧
  Integrable (uncurry (fun (y : ℝ) (ω : Ω) => F (z.re + y * I) ω))
      ((volume.restrict (uIoc z.im w.im)).prod μ)

omit [SFinite μ] in
private lemma continuousOn_integral_of_compactL1Dominated
    {F : ℂ → Ω → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hmeas : ∀ z ∈ s, AEStronglyMeasurable (F z) μ)
    (hdom : CompactL1Dominated F μ s)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun z => F z ω) s) :
    ContinuousOn (fun z => ∫ ω, F z ω ∂μ) s := by
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs z hz
  let K := Metric.closedBall z (r / 2)
  have hKsub : K ⊆ s := by
    exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨B, hBint, hB⟩ := hdom K (isCompact_closedBall z (r / 2)) hKsub
  have hnear : K ∈ 𝓝[s] z :=
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds z (half_pos hr))
  apply continuousWithinAt_of_dominated (bound := B)
  · filter_upwards [hnear] with w hw
    exact hmeas w (hKsub hw)
  · filter_upwards [hnear] with w hw
    exact hB w hw
  · exact hBint
  · exact hcont.mono fun ω hω => hω z hz

private lemma integrable_intervalIntegral_right {F : ℝ → Ω → ℂ} {a b : ℝ}
    (h : Integrable (uncurry F) ((volume.restrict (uIoc a b)).prod μ)) :
    Integrable (fun ω => ∫ x in a..b, F x ω) μ := by
  rcases le_total a b with hab | hab
  · rw [Set.uIoc_of_le hab] at h
    simp_rw [intervalIntegral.integral_of_le hab]
    exact h.integral_prod_right
  · rw [Set.uIoc_of_ge hab] at h
    simp_rw [intervalIntegral.integral_of_ge hab]
    exact h.integral_prod_right.neg

/-- Morera's criterion proves holomorphicity of a parameterized Bochner
integral from compact-local `L¹` envelopes and exact rectangle-side Fubini
hypotheses. -/
theorem differentiableOn_integral_of_compactL1Dominated
    {F : ℂ → Ω → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hmeas : ∀ z ∈ s, AEStronglyMeasurable (F z) μ)
    (hdom : CompactL1Dominated F μ s)
    (hFubini : ∀ z w, Rectangle z w ⊆ s → RectangleFubiniIntegrable F μ z w)
    (hdiff : ∀ᵐ ω ∂μ, DifferentiableOn ℂ (fun z => F z ω) s) :
    DifferentiableOn ℂ (fun z => ∫ ω, F z ω ∂μ) s := by
  apply (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hs).mp
  refine ⟨?_, continuousOn_integral_of_compactL1Dominated hs hmeas hdom
    (hdiff.mono fun ω hω => hω.continuousOn)⟩
  intro z w hzw
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hFubini z w hzw
  have hi₁ := integrable_intervalIntegral_right h₁
  have hi₂ := integrable_intervalIntegral_right h₂
  have hi₃ := integrable_intervalIntegral_right h₃
  have hi₄ := integrable_intervalIntegral_right h₄
  have hI₃ : Integrable (fun ω => I • ∫ y in z.im..w.im, F (w.re + y * I) ω) μ :=
    hi₃.smul I
  have hI₄ : Integrable (fun ω => I • ∫ y in z.im..w.im, F (z.re + y * I) ω) μ :=
    hi₄.smul I
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
  rw [MeasureTheory.intervalIntegral_integral_swap h₁,
    MeasureTheory.intervalIntegral_integral_swap h₂,
    MeasureTheory.intervalIntegral_integral_swap h₃,
    MeasureTheory.intervalIntegral_integral_swap h₄]
  rw [← MeasureTheory.integral_smul, ← MeasureTheory.integral_smul]
  rw [← MeasureTheory.integral_sub hi₁ hi₂, add_sub_assoc,
    ← MeasureTheory.integral_sub hI₃ hI₄,
    ← MeasureTheory.integral_add (hi₁.sub' hi₂) (hI₃.sub' hI₄)]
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards [hdiff] with ω hω
  simpa only [Pi.zero_apply, add_sub_assoc] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn _ z w (hω.mono hzw)

omit [SFinite μ] in
/-- A compact-local envelope also bounds the integral by the integral of its
dominator, without requiring a finite or probability measure. -/
theorem integral_boundedOn_compact_of_compactL1Dominated
    {F : ℂ → Ω → ℂ} {s : Set ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hsub : K ⊆ s) (hdom : CompactL1Dominated F μ s) :
    ∃ M : ℝ, ∀ z ∈ K, ‖∫ ω, F z ω ∂μ‖ ≤ M := by
  obtain ⟨B, hBint, hB⟩ := hdom K hK hsub
  exact ⟨∫ ω, B ω ∂μ, fun z hz => MeasureTheory.norm_integral_le_of_norm_le hBint (hB z hz)⟩

private abbrev gridDatumIndex :=
  Fin (Module.finrank ℝ (SquareIce.FiniteCell.PairSpace (EuclideanSpace ℝ (Fin 2))))

/-- The actual two-sided diagonal normalization of one continued grid entry. -/
def normalizedGridEntry (R : SquareIce.CellGrid.Rect) (w : gridDatumIndex → ℝ)
    (i j : gridDatumIndex) : ℂ → (R.Face → ℝ) → ℂ :=
  fun z h => (w i : ℂ) * gridCoarseContinuation R h z i j * (w j : ℂ)

/-- Entrywise expectation of the two-sided diagonally normalized coarse
matrix. The integrand is the literal continued response of the random cell. -/
def normalizedExpectedGridCoarseMatrix (R : SquareIce.CellGrid.Rect)
    (μ : Measure (R.Face → ℝ)) (w : gridDatumIndex → ℝ) (z : ℂ) :
    Matrix gridDatumIndex gridDatumIndex ℂ :=
  fun i j => ∫ h, normalizedGridEntry R w i j z h ∂μ

/-- The normalized expectation is exactly the two-sided diagonal congruence
of the entrywise expected coarse matrix. -/
@[simp] theorem normalizedExpectedGridCoarseMatrix_apply
    (R : SquareIce.CellGrid.Rect) (μ : Measure (R.Face → ℝ))
    (w : gridDatumIndex → ℝ) (z : ℂ) (i j : gridDatumIndex) :
    normalizedExpectedGridCoarseMatrix R μ w z i j =
      (w i : ℂ) * (∫ h, gridCoarseContinuation R h z i j ∂μ) * (w j : ℂ) := by
  simp only [normalizedExpectedGridCoarseMatrix, normalizedGridEntry,
    MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]

private lemma matrix_differentiableOn_entry {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : ℂ → Matrix ι κ ℂ} {s : Set ℂ} (hF : DifferentiableOn ℂ F s) (i : ι) (j : κ) :
    DifferentiableOn ℂ (fun z => F z i j) s := by
  exact (differentiableOn_pi (𝕜 := ℂ) (Φ := fun z => F z i)).mp
    ((differentiableOn_pi (𝕜 := ℂ) (Φ := F)).mp hF i) j

private lemma differentiableOn_matrix_of_entry {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : ℂ → Matrix ι κ ℂ} {s : Set ℂ}
    (hF : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) s) :
    DifferentiableOn ℂ F s := by
  apply (differentiableOn_pi (𝕜 := ℂ) (Φ := F)).mpr
  intro i
  exact (differentiableOn_pi (𝕜 := ℂ) (Φ := fun z => F z i)).mpr (hF i)

private lemma normalizedGridEntry_compactL1Dominated
    (R : SquareIce.CellGrid.Rect) (μ : Measure (R.Face → ℝ))
    (w : gridDatumIndex → ℝ) (i j : gridDatumIndex)
    (hdom : CompactL1Dominated (fun z h => gridCoarseContinuation R h z i j)
      μ rightHalfPlane) :
    CompactL1Dominated (normalizedGridEntry R w i j) μ rightHalfPlane := by
  intro K hK hsub
  obtain ⟨B, hBint, hB⟩ := hdom K hK hsub
  refine ⟨fun h => |w i * w j| * B h, hBint.const_mul _, ?_⟩
  intro z hz
  filter_upwards [hB z hz] with h hh
  calc
    ‖normalizedGridEntry R w i j z h‖ =
        |w i| * ‖gridCoarseContinuation R h z i j‖ * |w j| := by
      simp [normalizedGridEntry]
    _ ≤ |w i| * B h * |w j| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh (abs_nonneg _)) (abs_nonneg _)
    _ = |w i * w j| * B h := by rw [abs_mul]; ring

private lemma normalizedGridEntry_rectangleFubiniIntegrable
    (R : SquareIce.CellGrid.Rect) (μ : Measure (R.Face → ℝ))
    (w : gridDatumIndex → ℝ) (i j : gridDatumIndex) (z₁ z₂ : ℂ)
    (hF : RectangleFubiniIntegrable (fun z h => gridCoarseContinuation R h z i j)
      μ z₁ z₂) :
    RectangleFubiniIntegrable (normalizedGridEntry R w i j) μ z₁ z₂ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hF
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [normalizedGridEntry, Function.uncurry_def] using
      (h₁.const_mul (w i : ℂ)).mul_const (w j : ℂ)
  · simpa only [normalizedGridEntry, Function.uncurry_def] using
      (h₂.const_mul (w i : ℂ)).mul_const (w j : ℂ)
  · simpa only [normalizedGridEntry, Function.uncurry_def] using
      (h₃.const_mul (w i : ℂ)).mul_const (w j : ℂ)
  · simpa only [normalizedGridEntry, Function.uncurry_def] using
      (h₄.const_mul (w i : ℂ)).mul_const (w j : ℂ)

private lemma isOpen_rightHalfPlane : IsOpen rightHalfPlane := by
  exact isOpen_lt continuous_const Complex.continuous_re

/-- The complete normalized expected matrix is holomorphic whenever every raw
cell entry has the stated measurability, compact-local `L¹` envelope and
rectangle-side product integrability. These are the remaining random-cell
hypotheses, not properties asserted here for a statistical law. -/
theorem normalizedExpectedGridCoarseMatrix_differentiableOn
    (R : SquareIce.CellGrid.Rect) (μ : Measure (R.Face → ℝ)) [SFinite μ]
    (w : gridDatumIndex → ℝ)
    (hmeas : ∀ i j, ∀ z ∈ rightHalfPlane,
      AEStronglyMeasurable (fun h => gridCoarseContinuation R h z i j) μ)
    (hdom : ∀ i j, CompactL1Dominated (fun z h => gridCoarseContinuation R h z i j)
      μ rightHalfPlane)
    (hFubini : ∀ i j z₁ z₂, Rectangle z₁ z₂ ⊆ rightHalfPlane →
      RectangleFubiniIntegrable (fun z h => gridCoarseContinuation R h z i j) μ z₁ z₂) :
    DifferentiableOn ℂ (normalizedExpectedGridCoarseMatrix R μ w) rightHalfPlane := by
  apply differentiableOn_matrix_of_entry
  intro i j
  apply differentiableOn_integral_of_compactL1Dominated isOpen_rightHalfPlane
  · intro z hz
    exact ((hmeas i j z hz).const_mul (w i : ℂ)).mul_const (w j : ℂ)
  · exact normalizedGridEntry_compactL1Dominated R μ w i j (hdom i j)
  · intro z₁ z₂ hzw
    exact normalizedGridEntry_rectangleFubiniIntegrable R μ w i j z₁ z₂
      (hFubini i j z₁ z₂ hzw)
  · filter_upwards [] with h
    exact ((matrix_differentiableOn_entry
      (gridCoarseContinuation_differentiableOn R h) i j).const_mul
        (w i : ℂ)).mul_const (w j : ℂ)

/-- Compact-local bounds for the normalized expected entries, with no fixed-
in-`z` integrability assumption hidden in the conclusion. -/
theorem normalizedExpectedGridCoarseMatrix_boundedOn_compact
    (R : SquareIce.CellGrid.Rect) (μ : Measure (R.Face → ℝ))
    (w : gridDatumIndex → ℝ) {K : Set ℂ}
    (hK : IsCompact K) (hsub : K ⊆ rightHalfPlane)
    (hdom : ∀ i j, CompactL1Dominated (fun z h => gridCoarseContinuation R h z i j)
      μ rightHalfPlane) (i j : gridDatumIndex) :
    ∃ M : ℝ, ∀ z ∈ K, ‖normalizedExpectedGridCoarseMatrix R μ w z i j‖ ≤ M := by
  exact integral_boundedOn_compact_of_compactL1Dominated hK hsub
    (normalizedGridEntry_compactL1Dominated R μ w i j (hdom i j))

end
end SquareIce.Analysis.NormalizedExpectedCellContinuation
