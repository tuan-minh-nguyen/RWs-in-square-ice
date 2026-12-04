/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3CelnewCentreGeometryClient
import SquareIce.Analysis.O3ContiguousCellChangedL2

/-!
# Fixed moments for the changed-cutoff residual calculation

This module supplies the fair-phase even moments needed after the regularized
maximum theorem.  It does not repeat the maximum/Markov-tail argument.  The
only two-phase cost in the moment estimate is the exact pointwise bound for a
maximum of two nonnegative observables.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct ENNReal
open Finset MeasureTheory ProbabilityTheory
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation
open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Grid

namespace SquareIce.ComponentBandBridge.O3CelnewResidualMoments

open SquareIce.Components SquareIce.InfiniteVolume SquareIce.Environment
open SquareIce.TorusLimit
open CompatibleO1 CompatibleO1.CoherentE3 CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ActualFineCellContraction
open SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum
open SquareIce.ComponentBandBridge.O3CelnewRegularizedMaximum.Client
open SquareIce.ComponentBandBridge.O3CelnewCentreGeometry
open SquareIce.ComponentBandBridge.O3ContiguousCellChangedL2
open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData.Client
open SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent.Client
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Every shifted maximum inherits every power integrability from the explicit
finite deterministic amplitude cap. -/
lemma integrable_shiftedOriginalRegularizedHeight_pow
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (z : Lattice) (V : Finset Lattice) (hV : V.Nonempty) (k : ℕ) :
    Integrable (fun ω => shiftedOriginalRegularizedHeight
      D hfinite I s η z V hV ω ^ k) D.π := by
  apply Integrable.of_bound
    ((measurable_shiftedOriginalRegularizedHeight
      D hfinite I s η z V hV).pow_const k).aestronglyMeasurable
    (originalRegularizedValueCap D hfinite I s η ^ k)
  filter_upwards with ω
  change |originalRegularizedHeight D hfinite I s η (shiftedLatticeRegion V z)
    (shiftedLatticeRegion_nonempty hV z) (translate z ω) ^ k| ≤ _
  have hH := originalRegularizedHeight_nonneg D hfinite I s η
    (shiftedLatticeRegion V z) (shiftedLatticeRegion_nonempty hV z) (translate z ω)
  rw [abs_of_nonneg (pow_nonneg hH k)]
  exact pow_le_pow_left₀ hH
    (originalRegularizedHeight_le_cap D hfinite I s η
      (shiftedLatticeRegion V z) (shiftedLatticeRegion_nonempty hV z) (translate z ω)) k

/-- Translation identifies every shifted maximum moment with the unshifted
one on the corresponding translated region. -/
lemma integral_shiftedOriginalRegularizedHeight_pow
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (z : Lattice) (V : Finset Lattice) (hV : V.Nonempty) (k : ℕ) :
    (∫ ω, shiftedOriginalRegularizedHeight
        D hfinite I s η z V hV ω ^ k ∂D.π) =
      ∫ ω, originalRegularizedHeight D hfinite I s η
        (shiftedLatticeRegion V z) (shiftedLatticeRegion_nonempty hV z) ω ^ k ∂D.π := by
  exact MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z)
    (fun ω => originalRegularizedHeight D hfinite I s η
      (shiftedLatticeRegion V z) (shiftedLatticeRegion_nonempty hV z) ω ^ k)

/-- The environment-level maximum over both shifts is bounded by the same
explicit deterministic cap and hence has every power integrable. -/
lemma integrable_phaseRegularizedHeight_pow
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (V : Finset Lattice) (hV : V.Nonempty) (k : ℕ) :
    Integrable (fun ω => phaseRegularizedHeight D hfinite I s η V hV ω ^ k) D.π := by
  apply Integrable.of_bound
    ((measurable_phaseRegularizedHeight D hfinite I s η V hV).pow_const k).aestronglyMeasurable
    (originalRegularizedValueCap D hfinite I s η ^ k)
  filter_upwards with ω
  have h0 := originalRegularizedHeight_nonneg D hfinite I s η
    (shiftedLatticeRegion V 0) (shiftedLatticeRegion_nonempty hV 0) (translate 0 ω)
  have hle : phaseRegularizedHeight D hfinite I s η V hV ω ≤
      originalRegularizedValueCap D hfinite I s η := by
    apply max_le
    · exact originalRegularizedHeight_le_cap D hfinite I s η
        (shiftedLatticeRegion V 0) (shiftedLatticeRegion_nonempty hV 0) (translate 0 ω)
    · exact originalRegularizedHeight_le_cap D hfinite I s η
        (shiftedLatticeRegion V phaseOneAnchor) (shiftedLatticeRegion_nonempty hV phaseOneAnchor)
        (translate phaseOneAnchor ω)
  have hp0 : 0 ≤ phaseRegularizedHeight D hfinite I s η V hV ω :=
    h0.trans (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp0 k)]
  exact pow_le_pow_left₀ hp0 hle k

/-- The actual fair-phase maximum has the same even-moment bound as the
original phase, with exactly the two-phase factor two. -/
theorem exists_phaseRegularizedHeight_pow_two_mul_bound
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ (I : Finset ℕ), I.Nonempty →
      ∀ (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      ∀ (V : Finset Lattice) (hV : V.Nonempty),
      (∫ a, phaseRegularizedHeight D hfinite I s η V hV a.1 ^ (2 * k) ∂law D) ≤
        2 * A * (B * (I.card : ℝ)) ^ k *
          ((k : ℝ) + 1 + Real.logb 2 (2 + (V.card : ℝ))) ^ (2 * k) := by
  obtain ⟨A, B, hA, hB, hmom⟩ :=
    exists_originalRegularizedHeight_pow_two_mul_bound D S E hcross hfinite
  refine ⟨A, B, hA, hB, ?_⟩
  intro k hk I hI s η hIj hη hsum V hV
  let X := shiftedOriginalRegularizedHeight D hfinite I s η 0 V hV
  let Y := shiftedOriginalRegularizedHeight D hfinite I s η phaseOneAnchor V hV
  let K : ℝ := A * (B * (I.card : ℝ)) ^ k *
    ((k : ℝ) + 1 + Real.logb 2 (2 + (V.card : ℝ))) ^ (2 * k)
  have hXint : Integrable (fun ω => X ω ^ (2 * k)) D.π :=
    integrable_shiftedOriginalRegularizedHeight_pow D hfinite I s η 0 V hV (2 * k)
  have hYint : Integrable (fun ω => Y ω ^ (2 * k)) D.π :=
    integrable_shiftedOriginalRegularizedHeight_pow D hfinite I s η phaseOneAnchor V hV (2 * k)
  have hpoint (ω : Environment) :
      phaseRegularizedHeight D hfinite I s η V hV ω ^ (2 * k) ≤
        X ω ^ (2 * k) + Y ω ^ (2 * k) := by
    have hX0 : 0 ≤ X ω := originalRegularizedHeight_nonneg D hfinite I s η
      (shiftedLatticeRegion V 0) (shiftedLatticeRegion_nonempty hV 0) (translate 0 ω)
    have hY0 : 0 ≤ Y ω := originalRegularizedHeight_nonneg D hfinite I s η
      (shiftedLatticeRegion V phaseOneAnchor) (shiftedLatticeRegion_nonempty hV phaseOneAnchor)
      (translate phaseOneAnchor ω)
    rcases le_total (X ω) (Y ω) with hxy | hyx
    · rw [show phaseRegularizedHeight D hfinite I s η V hV ω = Y ω from max_eq_right hxy]
      exact le_add_of_nonneg_left (pow_nonneg hX0 _)
    · rw [show phaseRegularizedHeight D hfinite I s η V hV ω = X ω from max_eq_left hyx]
      exact le_add_of_nonneg_right (pow_nonneg hY0 _)
  have hX : (∫ ω, X ω ^ (2 * k) ∂D.π) ≤ K := by
    rw [integral_shiftedOriginalRegularizedHeight_pow D hfinite I s η 0 V hV]
    simpa only [K, card_shiftedLatticeRegion] using
      hmom k hk I hI s η hIj hη hsum (shiftedLatticeRegion V 0)
        (shiftedLatticeRegion_nonempty hV 0)
  have hY : (∫ ω, Y ω ^ (2 * k) ∂D.π) ≤ K := by
    rw [integral_shiftedOriginalRegularizedHeight_pow D hfinite I s η phaseOneAnchor V hV]
    simpa only [K, card_shiftedLatticeRegion] using
      hmom k hk I hI s η hIj hη hsum (shiftedLatticeRegion V phaseOneAnchor)
        (shiftedLatticeRegion_nonempty hV phaseOneAnchor)
  have hfst : (∫ a, phaseRegularizedHeight D hfinite I s η V hV a.1 ^ (2 * k) ∂law D) =
      ∫ ω, phaseRegularizedHeight D hfinite I s η V hV ω ^ (2 * k) ∂D.π := by
    change (∫ a, (fun ω : Environment => phaseRegularizedHeight
      D hfinite I s η V hV ω ^ (2 * k)) a.1 ∂D.π.prod phaseLaw) = _
    have hf := integral_fun_fst (μ := D.π) (ν := phaseLaw)
      (fun ω : Environment => phaseRegularizedHeight D hfinite I s η V hV ω ^ (2 * k))
    simpa using hf
  rw [hfst]
  calc
    _ ≤ ∫ ω, (X ω ^ (2 * k) + Y ω ^ (2 * k)) ∂D.π := by
      apply integral_mono
      · exact integrable_phaseRegularizedHeight_pow D hfinite I s η V hV (2 * k)
      · exact hXint.add hYint
      · exact hpoint
    _ = (∫ ω, X ω ^ (2 * k) ∂D.π) + ∫ ω, Y ω ^ (2 * k) ∂D.π :=
      integral_add hXint hYint
    _ ≤ K + K := add_le_add hX hY
    _ = 2 * A * (B * (I.card : ℝ)) ^ k *
        ((k : ℝ) + 1 + Real.logb 2 (2 + (V.card : ℝ))) ^ (2 * k) := by
      dsimp only [K]
      ring

/-- Pointwise expansion of one literal tile residual.  Only the two elementary
bounds `(x+y)^2 ≤ 2x^2+2y^2` and `2u ≤ 1+u^2` are used. -/
lemma changedCell_tileResidual_sq_le_polynomial
    {N r : ℕ} {hN : 0 < N} {hr : 0 < r}
    (Z : ChangedCellTileData N r hN hr) (q : Fin N × Fin N)
    {ν s : ℝ} (hν : 0 < ν) (t : ℝ) :
    (24 * (Z.oscillation q / ν + Z.oscillation q ^ 2 / ν ^ 2) *
      (1 + Z.cutoffHeight ^ 2 / s ^ 2) * ‖Z.oldMatrix ν hν t q‖) ^ 2 ≤
      2304 * (Z.oscillation q ^ 2 * ‖Z.oldMatrix ν hν t q‖ ^ 2 / ν ^ 2 +
        Z.oscillation q ^ 2 * Z.cutoffHeight ^ 4 * ‖Z.oldMatrix ν hν t q‖ ^ 2 /
          (ν ^ 2 * s ^ 4) +
        Z.oscillation q ^ 4 * ‖Z.oldMatrix ν hν t q‖ ^ 2 / ν ^ 4 +
        Z.oscillation q ^ 4 * Z.cutoffHeight ^ 4 * ‖Z.oldMatrix ν hν t q‖ ^ 2 /
          (ν ^ 4 * s ^ 4)) := by
  let δ := Z.oscillation q
  let H := Z.cutoffHeight
  let B := ‖Z.oldMatrix ν hν t q‖
  let A := δ / ν + δ ^ 2 / ν ^ 2
  let C := 1 + H ^ 2 / s ^ 2
  have hδ : 0 ≤ δ := Z.oscillation_nonneg q
  have hH : 0 ≤ H := Z.cutoffHeight_nonneg
  have hB : 0 ≤ B := norm_nonneg _
  have hA : A ^ 2 ≤ 2 * δ ^ 2 / ν ^ 2 + 2 * δ ^ 4 / ν ^ 4 := by
    dsimp only [A]
    calc
      _ ≤ 2 * (δ / ν) ^ 2 + 2 * (δ ^ 2 / ν ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (δ / ν - δ ^ 2 / ν ^ 2)]
      _ = _ := by ring
  have hC : C ^ 2 ≤ 2 + 2 * H ^ 4 / s ^ 4 := by
    dsimp only [C]
    calc
      _ ≤ 2 + 2 * (H ^ 2 / s ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (H ^ 2 / s ^ 2 - 1)]
      _ = _ := by ring
  change (24 * A * C * B) ^ 2 ≤ _
  calc
    (24 * A * C * B) ^ 2 = 576 * (A ^ 2 * C ^ 2) * B ^ 2 := by ring
    _ ≤ 576 * ((2 * δ ^ 2 / ν ^ 2 + 2 * δ ^ 4 / ν ^ 4) *
        (2 + 2 * H ^ 4 / s ^ 4)) * B ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg B)
      apply mul_le_mul_of_nonneg_left _ (by norm_num : 0 ≤ (576 : ℝ))
      exact mul_le_mul hA hC (sq_nonneg C) (by positivity)
    _ = _ := by ring

/-- The literal residual `e_V` has an area-weighted polynomial bound with no
cell-cardinality factor. -/
lemma changedCell_residualError_sq_le_polynomial
    {N r : ℕ} {hN : 0 < N} {hr : 0 < r}
    (Z : ChangedCellTileData N r hN hr) {ν s : ℝ} (hν : 0 < ν) (t : ℝ) :
    (Z.residualError (s := s) hν t) ^ 2 ≤
      ∑ q : Fin N × Fin N, tileMass N r hN hr * (2304 * (
        Z.oscillation q ^ 2 * ‖Z.oldMatrix ν hν t q‖ ^ 2 / ν ^ 2 +
        Z.oscillation q ^ 2 * Z.cutoffHeight ^ 4 * ‖Z.oldMatrix ν hν t q‖ ^ 2 /
          (ν ^ 2 * s ^ 4) +
        Z.oscillation q ^ 4 * ‖Z.oldMatrix ν hν t q‖ ^ 2 / ν ^ 4 +
        Z.oscillation q ^ 4 * Z.cutoffHeight ^ 4 * ‖Z.oldMatrix ν hν t q‖ ^ 2 /
          (ν ^ 4 * s ^ 4))) := by
  apply (changedCell_residualError_sq_le_weighted Z hν t).trans
  apply Finset.sum_le_sum
  intro q _hq
  exact mul_le_mul_of_nonneg_left
    (changedCell_tileResidual_sq_le_polynomial Z q hν t)
    (tileMass_nonneg N r hN hr)

/-- Three-factor weighted Young at exactly the `8/16/4` moment orders. -/
lemma sq_mul_fourth_mul_sq_le_eight_sixteen_four
    {δ H B : ℝ} (hδ : 0 ≤ δ) (hH : 0 ≤ H) (hB : 0 ≤ B) :
    δ ^ 2 * H ^ 4 * B ^ 2 ≤ δ ^ 8 / 4 + H ^ 16 / 4 + B ^ 4 / 2 := by
  have hδroot : (δ ^ 8) ^ (1 / 4 : ℝ) = δ ^ 2 := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      show δ ^ 8 = (δ ^ 2) ^ 4 by ring]
    exact Real.pow_rpow_inv_natCast (sq_nonneg δ) (by norm_num)
  have hHroot : (H ^ 16) ^ (1 / 4 : ℝ) = H ^ 4 := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      show H ^ 16 = (H ^ 4) ^ 4 by ring]
    exact Real.pow_rpow_inv_natCast (pow_nonneg hH 4) (by norm_num)
  have hBroot : (B ^ 4) ^ (1 / 2 : ℝ) = B ^ 2 := by
    rw [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      show B ^ 4 = (B ^ 2) ^ 2 by ring]
    exact Real.pow_rpow_inv_natCast (sq_nonneg B) (by norm_num)
  have h := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := 1 / 4) (w₂ := 1 / 4) (w₃ := 1 / 2)
    (p₁ := δ ^ 8) (p₂ := H ^ 16) (p₃ := B ^ 4)
    (by norm_num) (by norm_num) (by norm_num)
    (pow_nonneg hδ 8) (pow_nonneg hH 16) (pow_nonneg hB 4) (by norm_num)
  calc
    δ ^ 2 * H ^ 4 * B ^ 2 ≤
        (1 / 4) * δ ^ 8 + (1 / 4) * H ^ 16 + (1 / 2) * B ^ 4 := by
      simpa only [hδroot, hHroot, hBroot] using h
    _ = _ := by ring

/-- The same weighted Young estimate after replacing `δ` by `δ²`. -/
lemma fourth_mul_fourth_mul_sq_le_sixteen_sixteen_four
    {δ H B : ℝ} (hδ : 0 ≤ δ) (hH : 0 ≤ H) (hB : 0 ≤ B) :
    δ ^ 4 * H ^ 4 * B ^ 2 ≤ δ ^ 16 / 4 + H ^ 16 / 4 + B ^ 4 / 2 := by
  simpa only [← pow_mul] using
    (sq_mul_fourth_mul_sq_le_eight_sixteen_four
      (δ := δ ^ 2) (H := H) (B := B) (pow_nonneg hδ 2) hH hB)

/-- One tile residual after all four Young bounds.  Terms without `H` use
ordinary two-factor Young, so no nonvanishing constant is introduced. -/
lemma changedCell_tileResidual_sq_le_momentBudget
    {N r : ℕ} {hN : 0 < N} {hr : 0 < r}
    (Z : ChangedCellTileData N r hN hr) (q : Fin N × Fin N)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (t : ℝ) :
    (24 * (Z.oscillation q / ν + Z.oscillation q ^ 2 / ν ^ 2) *
      (1 + Z.cutoffHeight ^ 2 / s ^ 2) * ‖Z.oldMatrix ν hν t q‖) ^ 2 ≤
      2304 * ((Z.oscillation q ^ 4 / 2 + ‖Z.oldMatrix ν hν t q‖ ^ 4 / 2) / ν ^ 2 +
        (Z.oscillation q ^ 8 / 4 + Z.cutoffHeight ^ 16 / 4 +
          ‖Z.oldMatrix ν hν t q‖ ^ 4 / 2) / (ν ^ 2 * s ^ 4) +
        (Z.oscillation q ^ 8 / 2 + ‖Z.oldMatrix ν hν t q‖ ^ 4 / 2) / ν ^ 4 +
        (Z.oscillation q ^ 16 / 4 + Z.cutoffHeight ^ 16 / 4 +
          ‖Z.oldMatrix ν hν t q‖ ^ 4 / 2) / (ν ^ 4 * s ^ 4)) := by
  have hδ : 0 ≤ Z.oscillation q := Z.oscillation_nonneg q
  have hH : 0 ≤ Z.cutoffHeight := Z.cutoffHeight_nonneg
  have hB : 0 ≤ ‖Z.oldMatrix ν hν t q‖ := norm_nonneg _
  have h1 : Z.oscillation q ^ 2 * ‖Z.oldMatrix ν hν t q‖ ^ 2 / ν ^ 2 ≤
      (Z.oscillation q ^ 4 / 2 + ‖Z.oldMatrix ν hν t q‖ ^ 4 / 2) / ν ^ 2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg ν)
    nlinarith [sq_nonneg (Z.oscillation q ^ 2 - ‖Z.oldMatrix ν hν t q‖ ^ 2)]
  have h2 := sq_mul_fourth_mul_sq_le_eight_sixteen_four
    (δ := Z.oscillation q) (H := Z.cutoffHeight) (B := ‖Z.oldMatrix ν hν t q‖) hδ hH hB
  have h3 : Z.oscillation q ^ 4 * ‖Z.oldMatrix ν hν t q‖ ^ 2 / ν ^ 4 ≤
      (Z.oscillation q ^ 8 / 2 + ‖Z.oldMatrix ν hν t q‖ ^ 4 / 2) / ν ^ 4 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg (Z.oscillation q ^ 4 - ‖Z.oldMatrix ν hν t q‖ ^ 2)]
  have h4 := fourth_mul_fourth_mul_sq_le_sixteen_sixteen_four
    (δ := Z.oscillation q) (H := Z.cutoffHeight) (B := ‖Z.oldMatrix ν hν t q‖) hδ hH hB
  apply (changedCell_tileResidual_sq_le_polynomial Z q hν t).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : 0 ≤ (2304 : ℝ))
  exact add_le_add (add_le_add (add_le_add h1
    (div_le_div_of_nonneg_right h2 (by positivity))) h3)
    (div_le_div_of_nonneg_right h4 (by positivity))

/-- The full native residual bound before integration, with only the five
moment kinds needed downstream. -/
lemma changedCell_residualError_sq_le_momentBudget
    {N r : ℕ} {hN : 0 < N} {hr : 0 < r}
    (Z : ChangedCellTileData N r hN hr) {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (t : ℝ) :
    (Z.residualError (s := s) hν t) ^ 2 ≤
      ∑ q : Fin N × Fin N, tileMass N r hN hr * (2304 * (
        (Z.oscillation q ^ 4 / 2 + ‖Z.oldMatrix ν hν t q‖ ^ 4 / 2) / ν ^ 2 +
        (Z.oscillation q ^ 8 / 4 + Z.cutoffHeight ^ 16 / 4 +
          ‖Z.oldMatrix ν hν t q‖ ^ 4 / 2) / (ν ^ 2 * s ^ 4) +
        (Z.oscillation q ^ 8 / 2 + ‖Z.oldMatrix ν hν t q‖ ^ 4 / 2) / ν ^ 4 +
        (Z.oscillation q ^ 16 / 4 + Z.cutoffHeight ^ 16 / 4 +
          ‖Z.oldMatrix ν hν t q‖ ^ 4 / 2) / (ν ^ 4 * s ^ 4))) := by
  apply (changedCell_residualError_sq_le_weighted Z hν t).trans
  apply Finset.sum_le_sum
  intro q _hq
  exact mul_le_mul_of_nonneg_left
    (changedCell_tileResidual_sq_le_momentBudget Z q hν hs t)
    (tileMass_nonneg N r hN hr)

/-- The scalar tile integrand produced by the five-moment residual bound. -/
noncomputable def changedCellTileMomentBudget
    {N r : ℕ} {hN : 0 < N} {hr : 0 < r}
    (Z : ChangedCellTileData N r hN hr) (q : Fin N × Fin N)
    {ν s : ℝ} (hν : 0 < ν) (t : ℝ) : ℝ :=
  (Z.oscillation q ^ 4 / 2 + ‖Z.oldMatrix ν hν t q‖ ^ 4 / 2) / ν ^ 2 +
  (Z.oscillation q ^ 8 / 4 + Z.cutoffHeight ^ 16 / 4 +
    ‖Z.oldMatrix ν hν t q‖ ^ 4 / 2) / (ν ^ 2 * s ^ 4) +
  (Z.oscillation q ^ 8 / 2 + ‖Z.oldMatrix ν hν t q‖ ^ 4 / 2) / ν ^ 4 +
  (Z.oscillation q ^ 16 / 4 + Z.cutoffHeight ^ 16 / 4 +
    ‖Z.oldMatrix ν hν t q‖ ^ 4 / 2) / (ν ^ 4 * s ^ 4)

/-- The cap obtained by replacing each of the six native moments in a tile by
its uniform upper bound. -/
noncomputable def changedCellMomentCap
    (ν s K4 K8 K16 KH KB : ℝ) : ℝ :=
  (K4 / 2 + KB / 2) / ν ^ 2 +
  (K8 / 4 + KH / 4 + KB / 2) / (ν ^ 2 * s ^ 4) +
  (K8 / 2 + KB / 2) / ν ^ 4 +
  (K16 / 4 + KH / 4 + KB / 2) / (ν ^ 4 * s ^ 4)

/-- Actual changed-cell residual second moment from literal tile moments.
Every oscillation power refers to the native increment, and every old matrix is
the normalized matrix of the native old field. -/
theorem integral_cumulativeChangedCell_residualError_sq_le_of_moment_caps
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (t K4 K8 K16 KH KB : ℝ)
    (hδ4 : ∀ q : Fin N × Fin N,
      (∫ a, (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oscillation
        q ^ 4 ∂law D) ≤ K4)
    (hδ8 : ∀ q : Fin N × Fin N,
      (∫ a, (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oscillation
        q ^ 8 ∂law D) ≤ K8)
    (hδ16 : ∀ q : Fin N × Fin N,
      (∫ a, (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oscillation
        q ^ 16 ∂law D) ≤ K16)
    (hH16 : (∫ a, (cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).cutoffHeight ^ 16 ∂law D) ≤ KH)
    (hB4 : ∀ q : Fin N × Fin N,
      (∫ a, ‖(cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).oldMatrix
        ν hν t q‖ ^ 4 ∂law D) ≤ KB) :
    (∫ a, ((cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a).residualError (s := s) hν t) ^ 2 ∂law D) ≤
      2304 * changedCellMomentCap ν s K4 K8 K16 KH KB := by
  let Z := fun a => cumulativeChangedCellTileData D hfinite oldCut newCut N r hN hr a
  have htile (q : Fin N × Fin N) :
      (∫ a, changedCellTileMomentBudget (Z a) q (s := s) hν t ∂law D) ≤
        changedCellMomentCap ν s K4 K8 K16 KH KB := by
    let δ : Ω → ℝ := fun a => (Z a).oscillation q
    let H : Ω → ℝ := fun a => (Z a).cutoffHeight
    let B : Ω → ℝ := fun a => ‖(Z a).oldMatrix ν hν t q‖
    have hiδ4 : Integrable (fun a => δ a ^ 4) (law D) :=
      integrable_cumulativeChangedCell_comp D hfinite oldCut newCut N r hN hr
        (fun A => A.oscillation q ^ 4)
    have hiδ8 : Integrable (fun a => δ a ^ 8) (law D) :=
      integrable_cumulativeChangedCell_comp D hfinite oldCut newCut N r hN hr
        (fun A => A.oscillation q ^ 8)
    have hiδ16 : Integrable (fun a => δ a ^ 16) (law D) :=
      integrable_cumulativeChangedCell_comp D hfinite oldCut newCut N r hN hr
        (fun A => A.oscillation q ^ 16)
    have hiH16 : Integrable (fun a => H a ^ 16) (law D) :=
      integrable_cumulativeChangedCell_comp D hfinite oldCut newCut N r hN hr
        (fun A => A.cutoffHeight ^ 16)
    have hiB4 : Integrable (fun a => B a ^ 4) (law D) :=
      integrable_cumulativeChangedCell_comp D hfinite oldCut newCut N r hN hr
        (fun A => ‖A.oldMatrix ν hν t q‖ ^ 4)
    have h1 : (∫ a, (δ a ^ 4 / 2 + B a ^ 4 / 2) / ν ^ 2 ∂law D) ≤
        (K4 / 2 + KB / 2) / ν ^ 2 := by
      rw [integral_div, integral_add (hiδ4.div_const 2) (hiB4.div_const 2),
        integral_div, integral_div]
      exact div_le_div_of_nonneg_right
        (add_le_add (div_le_div_of_nonneg_right (hδ4 q) (by norm_num : 0 ≤ (2 : ℝ)))
          (div_le_div_of_nonneg_right (hB4 q) (by norm_num : 0 ≤ (2 : ℝ))))
        (sq_nonneg ν)
    have h2 : (∫ a, (δ a ^ 8 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2) /
        (ν ^ 2 * s ^ 4) ∂law D) ≤ (K8 / 4 + KH / 4 + KB / 2) / (ν ^ 2 * s ^ 4) := by
      rw [integral_div]
      have hadd : (∫ a, δ a ^ 8 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2 ∂law D) =
          (∫ a, (δ a ^ 8 / 4 + H a ^ 16 / 4) ∂law D) + ∫ a, B a ^ 4 / 2 ∂law D :=
        integral_add ((hiδ8.div_const 4).add (hiH16.div_const 4)) (hiB4.div_const 2)
      have hadd' : (∫ a, (δ a ^ 8 / 4 + H a ^ 16 / 4) ∂law D) =
          (∫ a, δ a ^ 8 / 4 ∂law D) + ∫ a, H a ^ 16 / 4 ∂law D :=
        integral_add (hiδ8.div_const 4) (hiH16.div_const 4)
      rw [hadd, hadd', integral_div, integral_div, integral_div]
      exact div_le_div_of_nonneg_right
        (add_le_add (add_le_add (div_le_div_of_nonneg_right (hδ8 q) (by norm_num : 0 ≤ (4 : ℝ)))
          (div_le_div_of_nonneg_right hH16 (by norm_num : 0 ≤ (4 : ℝ))))
          (div_le_div_of_nonneg_right (hB4 q) (by norm_num : 0 ≤ (2 : ℝ))))
        (by positivity)
    have h3 : (∫ a, (δ a ^ 8 / 2 + B a ^ 4 / 2) / ν ^ 4 ∂law D) ≤
        (K8 / 2 + KB / 2) / ν ^ 4 := by
      rw [integral_div, integral_add (hiδ8.div_const 2) (hiB4.div_const 2),
        integral_div, integral_div]
      exact div_le_div_of_nonneg_right
        (add_le_add (div_le_div_of_nonneg_right (hδ8 q) (by norm_num : 0 ≤ (2 : ℝ)))
          (div_le_div_of_nonneg_right (hB4 q) (by norm_num : 0 ≤ (2 : ℝ))))
        (by positivity)
    have h4 : (∫ a, (δ a ^ 16 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2) /
        (ν ^ 4 * s ^ 4) ∂law D) ≤ (K16 / 4 + KH / 4 + KB / 2) / (ν ^ 4 * s ^ 4) := by
      rw [integral_div]
      have hadd : (∫ a, δ a ^ 16 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2 ∂law D) =
          (∫ a, (δ a ^ 16 / 4 + H a ^ 16 / 4) ∂law D) + ∫ a, B a ^ 4 / 2 ∂law D :=
        integral_add ((hiδ16.div_const 4).add (hiH16.div_const 4)) (hiB4.div_const 2)
      have hadd' : (∫ a, (δ a ^ 16 / 4 + H a ^ 16 / 4) ∂law D) =
          (∫ a, δ a ^ 16 / 4 ∂law D) + ∫ a, H a ^ 16 / 4 ∂law D :=
        integral_add (hiδ16.div_const 4) (hiH16.div_const 4)
      rw [hadd, hadd', integral_div, integral_div, integral_div]
      exact div_le_div_of_nonneg_right
        (add_le_add (add_le_add (div_le_div_of_nonneg_right (hδ16 q) (by norm_num : 0 ≤ (4 : ℝ)))
          (div_le_div_of_nonneg_right hH16 (by norm_num : 0 ≤ (4 : ℝ))))
          (div_le_div_of_nonneg_right (hB4 q) (by norm_num : 0 ≤ (2 : ℝ))))
        (by positivity)
    have hi1 : Integrable (fun a => (δ a ^ 4 / 2 + B a ^ 4 / 2) / ν ^ 2) (law D) :=
      ((hiδ4.div_const 2).add (hiB4.div_const 2)).div_const (ν ^ 2)
    have hi2 : Integrable (fun a => (δ a ^ 8 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2) /
        (ν ^ 2 * s ^ 4)) (law D) :=
      (((hiδ8.div_const 4).add (hiH16.div_const 4)).add (hiB4.div_const 2)).div_const
        (ν ^ 2 * s ^ 4)
    have hi3 : Integrable (fun a => (δ a ^ 8 / 2 + B a ^ 4 / 2) / ν ^ 4) (law D) :=
      ((hiδ8.div_const 2).add (hiB4.div_const 2)).div_const (ν ^ 4)
    have hi4 : Integrable (fun a => (δ a ^ 16 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2) /
        (ν ^ 4 * s ^ 4)) (law D) :=
      (((hiδ16.div_const 4).add (hiH16.div_const 4)).add (hiB4.div_const 2)).div_const
        (ν ^ 4 * s ^ 4)
    change (∫ a, ((δ a ^ 4 / 2 + B a ^ 4 / 2) / ν ^ 2 +
      (δ a ^ 8 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2) / (ν ^ 2 * s ^ 4) +
      (δ a ^ 8 / 2 + B a ^ 4 / 2) / ν ^ 4 +
      (δ a ^ 16 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2) / (ν ^ 4 * s ^ 4)) ∂law D) ≤ _
    calc
      (∫ a, ((δ a ^ 4 / 2 + B a ^ 4 / 2) / ν ^ 2 +
        (δ a ^ 8 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2) / (ν ^ 2 * s ^ 4) +
        (δ a ^ 8 / 2 + B a ^ 4 / 2) / ν ^ 4 +
        (δ a ^ 16 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2) / (ν ^ 4 * s ^ 4)) ∂law D) =
      (∫ a, ((δ a ^ 4 / 2 + B a ^ 4 / 2) / ν ^ 2 +
        (δ a ^ 8 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2) / (ν ^ 2 * s ^ 4) +
        (δ a ^ 8 / 2 + B a ^ 4 / 2) / ν ^ 4) ∂law D) +
        ∫ a, (δ a ^ 16 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2) / (ν ^ 4 * s ^ 4) ∂law D :=
        integral_add ((hi1.add hi2).add hi3) hi4
      _ = (((∫ a, (δ a ^ 4 / 2 + B a ^ 4 / 2) / ν ^ 2 ∂law D) +
        (∫ a, (δ a ^ 8 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2) / (ν ^ 2 * s ^ 4) ∂law D)) +
        (∫ a, (δ a ^ 8 / 2 + B a ^ 4 / 2) / ν ^ 4 ∂law D)) +
        (∫ a, (δ a ^ 16 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2) / (ν ^ 4 * s ^ 4) ∂law D) := by
        have hadd123 : (∫ a, ((δ a ^ 4 / 2 + B a ^ 4 / 2) / ν ^ 2 +
          (δ a ^ 8 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2) / (ν ^ 2 * s ^ 4) +
          (δ a ^ 8 / 2 + B a ^ 4 / 2) / ν ^ 4) ∂law D) =
          (∫ a, ((δ a ^ 4 / 2 + B a ^ 4 / 2) / ν ^ 2 +
            (δ a ^ 8 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2) / (ν ^ 2 * s ^ 4)) ∂law D) +
            ∫ a, (δ a ^ 8 / 2 + B a ^ 4 / 2) / ν ^ 4 ∂law D :=
          integral_add (hi1.add hi2) hi3
        have hadd12 : (∫ a, ((δ a ^ 4 / 2 + B a ^ 4 / 2) / ν ^ 2 +
          (δ a ^ 8 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2) / (ν ^ 2 * s ^ 4)) ∂law D) =
          (∫ a, (δ a ^ 4 / 2 + B a ^ 4 / 2) / ν ^ 2 ∂law D) +
            ∫ a, (δ a ^ 8 / 4 + H a ^ 16 / 4 + B a ^ 4 / 2) / (ν ^ 2 * s ^ 4) ∂law D :=
          integral_add hi1 hi2
        rw [hadd123, hadd12]
      _ ≤ changedCellMomentCap ν s K4 K8 K16 KH KB :=
        add_le_add (add_le_add (add_le_add h1 h2) h3) h4
  have hpoint (a : Ω) : ((Z a).residualError (s := s) hν t) ^ 2 ≤
      ∑ q : Fin N × Fin N, tileMass N (1 * r) hN (Nat.mul_pos (by norm_num) hr) *
        (2304 * changedCellTileMomentBudget (Z a) q (s := s) hν t) :=
    changedCell_residualError_sq_le_momentBudget (Z a) hν hs t
  have hL := integrable_cumulativeChangedCell_comp D hfinite oldCut newCut N r hN hr
    (fun A => (A.residualError (s := s) hν t) ^ 2)
  have hR := integrable_cumulativeChangedCell_comp D hfinite oldCut newCut N r hN hr
    (fun A => ∑ q : Fin N × Fin N, tileMass N (1 * r) hN (Nat.mul_pos (by norm_num) hr) *
      (2304 * changedCellTileMomentBudget A q (s := s) hν t))
  have hint (q : Fin N × Fin N) :=
    integrable_cumulativeChangedCell_comp D hfinite oldCut newCut N r hN hr
      (fun A => tileMass N (1 * r) hN (Nat.mul_pos (by norm_num) hr) *
        (2304 * changedCellTileMomentBudget A q (s := s) hν t))
  change Integrable (fun a => ((Z a).residualError (s := s) hν t) ^ 2) (law D) at hL
  change Integrable (fun a => ∑ q : Fin N × Fin N,
    tileMass N (1 * r) hN (Nat.mul_pos (by norm_num) hr) *
      (2304 * changedCellTileMomentBudget (Z a) q (s := s) hν t)) (law D) at hR
  change ∀ q, Integrable (fun a => tileMass N (1 * r) hN (Nat.mul_pos (by norm_num) hr) *
    (2304 * changedCellTileMomentBudget (Z a) q (s := s) hν t)) (law D) at hint
  change (∫ a, ((Z a).residualError (s := s) hν t) ^ 2 ∂law D) ≤ _
  calc
    _ ≤ ∫ a, ∑ q : Fin N × Fin N, tileMass N (1 * r) hN (Nat.mul_pos (by norm_num) hr) *
        (2304 * changedCellTileMomentBudget (Z a) q (s := s) hν t) ∂law D :=
      integral_mono hL hR hpoint
    _ = ∑ q : Fin N × Fin N, tileMass N (1 * r) hN (Nat.mul_pos (by norm_num) hr) *
        (2304 * ∫ a, changedCellTileMomentBudget (Z a) q (s := s) hν t ∂law D) := by
      rw [integral_finsetSum Finset.univ]
      · apply Finset.sum_congr rfl
        intro q _hq
        rw [integral_const_mul, integral_const_mul]
      · intro q _hq
        exact hint q
    _ ≤ ∑ _q : Fin N × Fin N, tileMass N (1 * r) hN (Nat.mul_pos (by norm_num) hr) *
        (2304 * changedCellMomentCap ν s K4 K8 K16 KH KB) := by
      apply Finset.sum_le_sum
      intro q _hq
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (htile q) (by norm_num : 0 ≤ (2304 : ℝ)))
        (tileMass_nonneg _ _ _ _)
    _ = 2304 * changedCellMomentCap ν s K4 K8 K16 KH KB := by
      rw [← Finset.sum_mul, sum_tileMass, one_mul]

end
end SquareIce.ComponentBandBridge.O3CelnewResidualMoments
