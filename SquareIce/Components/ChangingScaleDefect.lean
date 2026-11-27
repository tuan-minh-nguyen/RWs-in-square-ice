import SquareIce.Components.RawCumulativeMeanCellDihedral

/-!
# The defect correction after a change of old-cell normalization

Let `a` and `b` be the potential/flux diagonal coefficients of a new mean
cell, and let `b₀` be the flux coefficient of the old reference cell. In the
old normalization the new coefficients are `a' = a*b₀` and `b' = b/b₀`.
Thus the new pressure is `a'b' = ab`, while its balanced energy residual is
`a'+b'-2` and its current normalization residual is `b'-1`.

We prove `d = 2*b'*(a'+b'-2) - 2*(b'-1)^2`, with `d = 2*(ab-1)`.
Consequently a balanced-residual estimate gives a defect estimate only after
controlling `b'`; the negative current square is retained. Nonnegativity of
the new defect also gives `(b'-1)^2 ≤ b'*(a'+b'-2)`.

The correction is instantiated for the literal one-copy cumulative mean-cell
matrices, with independent cutoffs, cell sizes, offset laws and common mass.
A separate one-parameter scalar family has equal positive defects and
nonzero current residual. It shows that positive blocks, duality and the
mass/inverse-flux ordering alone do not force contraction. That arithmetic
obstruction is not claimed to be a square-ice field computation. No
`celshort`, `celwide`, `celall`, physical response or `2λ` mass estimate is
asserted here.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open ComponentNormalized RawCumulativePhysicalComparison RawCumulativeMeanCellCorrection
open SquareIce.TorusLimit InfiniteVolume.PhaseAugmented
open SquareIce.CelisoReflection GridTranspose
open InfiniteVolume.StationaryCellTrial
open SquareIce.CelisoDuality

noncomputable section

/-- New potential coefficient viewed in the old inverse-flux normalization. -/
def oldScalePotential (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : ℝ :=
  meanCellPP00 M * meanCellQQ00 M₀

/-- New flux coefficient viewed in the old inverse-flux normalization. -/
def oldScaleFlux (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : ℝ :=
  meanCellQQ00 M / meanCellQQ00 M₀

/-- The balanced response residual in the old normalization. -/
def oldScaleEquatorResidual (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : ℝ :=
  oldScalePotential M₀ M + oldScaleFlux M₀ M - 2

/-- The current normalization residual in the old normalization. -/
def oldScaleCurrentResidual (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : ℝ :=
  oldScaleFlux M₀ M - 1

/-- Old-scale normalization preserves the literal finite-cell pressure. -/
theorem oldScalePotential_mul_oldScaleFlux
    (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hb₀ : meanCellQQ00 M₀ ≠ 0) :
    oldScalePotential M₀ M * oldScaleFlux M₀ M = meanCellPressure M := by
  unfold oldScalePotential oldScaleFlux meanCellPressure
  field_simp

/-- The new inverse flux is the old inverse flux divided by `b'`. -/
theorem oldScaleFlux_inverseFlux
    (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hb₀ : meanCellQQ00 M₀ ≠ 0) (hb : meanCellQQ00 M ≠ 0) :
    meanCellInverseFlux M = meanCellInverseFlux M₀ / oldScaleFlux M₀ M := by
  unfold meanCellInverseFlux oldScaleFlux
  field_simp

/-- Exact new-defect formula in the old-scale coefficients. -/
theorem meanCellDefect_eq_oldScale_coefficients
    (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hb₀ : meanCellQQ00 M₀ ≠ 0) :
    meanCellDefect M =
      2 * (oldScalePotential M₀ M * oldScaleFlux M₀ M - 1) := by
  rw [oldScalePotential_mul_oldScaleFlux M₀ M hb₀]
  rfl

/-- The exact equator/current correction used at the end of `celshort`.
The negative current square is not discarded. -/
theorem meanCellDefect_eq_equator_sub_current_sq
    (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hb₀ : meanCellQQ00 M₀ ≠ 0) :
    meanCellDefect M =
      2 * oldScaleFlux M₀ M * oldScaleEquatorResidual M₀ M -
        2 * (oldScaleCurrentResidual M₀ M) ^ 2 := by
  unfold oldScaleEquatorResidual oldScaleCurrentResidual
  rw [meanCellDefect_eq_oldScale_coefficients M₀ M hb₀]
  ring

/-- A nonnegative defect forces the current error to be paid for by balanced
response surplus. In particular, zero balanced residual and nonnegative
defect force exact current normalization. -/
theorem currentResidual_sq_le_flux_mul_equator_of_defect_nonneg
    (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hb₀ : meanCellQQ00 M₀ ≠ 0) (hd : 0 ≤ meanCellDefect M) :
    (oldScaleCurrentResidual M₀ M) ^ 2 ≤
      oldScaleFlux M₀ M * oldScaleEquatorResidual M₀ M := by
  rw [meanCellDefect_eq_equator_sub_current_sq M₀ M hb₀] at hd
  linarith

/-- If the balanced residual is exactly zero, nonnegative duality defect
implies that the current normalization residual is exactly zero. -/
theorem currentResidual_eq_zero_of_equator_eq_zero_of_defect_nonneg
    (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hb₀ : meanCellQQ00 M₀ ≠ 0) (hd : 0 ≤ meanCellDefect M)
    (he : oldScaleEquatorResidual M₀ M = 0) :
    oldScaleCurrentResidual M₀ M = 0 := by
  have hs := currentResidual_sq_le_flux_mul_equator_of_defect_nonneg M₀ M hb₀ hd
  rw [he, mul_zero] at hs
  exact sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))

/-- **Finite-cell defect correction.** An upper bound on the balanced
response residual contracts the old defect, with the current normalization
square kept explicitly on the right. The hypothesis controls the equator,
not the new defect appearing in the conclusion. -/
theorem meanCellDefect_le_of_equator_and_current
    (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    {c θ ε : ℝ} (hb₀ : 0 < meanCellQQ00 M₀) (hb : 0 < meanCellQQ00 M)
    (hc : 0 ≤ c) (hcurrent : |oldScaleCurrentResidual M₀ M| ≤ c)
    (hθ : 0 ≤ θ) (hd₀ : 0 ≤ meanCellDefect M₀) (hε : 0 ≤ ε)
    (he : oldScaleEquatorResidual M₀ M ≤
      θ * meanCellDefect M₀ / (2 * (1 + c)) + ε) :
    meanCellDefect M ≤
      θ * meanCellDefect M₀ + 2 * (1 + c) * ε -
        2 * (oldScaleCurrentResidual M₀ M) ^ 2 := by
  let E : ℝ := θ * meanCellDefect M₀ / (2 * (1 + c)) + ε
  have hb' : 0 < oldScaleFlux M₀ M := div_pos hb hb₀
  have hcpos : 0 < 1 + c := by linarith
  have hE : 0 ≤ E := by
    exact add_nonneg
      (div_nonneg (mul_nonneg hθ hd₀) (by positivity)) hε
  have hb'_le : oldScaleFlux M₀ M ≤ 1 + c := by
    have hu := (abs_le.mp hcurrent).2
    unfold oldScaleCurrentResidual at hu
    linarith
  have hmul₁ : oldScaleFlux M₀ M * oldScaleEquatorResidual M₀ M ≤
      oldScaleFlux M₀ M * E :=
    mul_le_mul_of_nonneg_left he hb'.le
  have hmul₂ : oldScaleFlux M₀ M * E ≤ (1 + c) * E :=
    mul_le_mul_of_nonneg_right hb'_le hE
  have hid := meanCellDefect_eq_equator_sub_current_sq M₀ M hb₀.ne'
  have htwo : 2 * (1 + c) * E =
      θ * meanCellDefect M₀ + 2 * (1 + c) * ε := by
    dsimp only [E]
    field_simp
  calc
    meanCellDefect M =
        2 * (oldScaleFlux M₀ M * oldScaleEquatorResidual M₀ M) -
          2 * (oldScaleCurrentResidual M₀ M) ^ 2 := by
            rw [hid]
            ring
    _ ≤ 2 * (oldScaleFlux M₀ M * E) -
          2 * (oldScaleCurrentResidual M₀ M) ^ 2 := by linarith
    _ ≤ 2 * ((1 + c) * E) -
          2 * (oldScaleCurrentResidual M₀ M) ^ 2 := by linarith
    _ = θ * meanCellDefect M₀ + 2 * (1 + c) * ε -
          2 * (oldScaleCurrentResidual M₀ M) ^ 2 := by rw [← htwo]; ring

/-- Actual one-copy cumulative mean-cell specialization. The two cutoff
indices and the two square-cell sizes are independent; their respective
uniform grid-offset measures remain inside the original definitions. -/
theorem cumulativeNormalizedMeanCellDefect_le_of_equator_and_current
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N₀ N : ℕ) (σ : Phase) {Ncell₀ Ncell : ℕ}
    (hNcell₀ : 0 < Ncell₀) (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) {c θ ε : ℝ}
    (hc : 0 ≤ c)
    (hcurrent : |oldScaleCurrentResidual
      (cumulativeNormalizedMeanCellMatrix D hfinite N₀ σ hNcell₀ ν hν)
      (cumulativeNormalizedMeanCellMatrix D hfinite N σ hNcell ν hν)| ≤ c)
    (hθ : 0 ≤ θ) (hε : 0 ≤ ε)
    (he : oldScaleEquatorResidual
      (cumulativeNormalizedMeanCellMatrix D hfinite N₀ σ hNcell₀ ν hν)
      (cumulativeNormalizedMeanCellMatrix D hfinite N σ hNcell ν hν) ≤
      θ * meanCellDefect
        (cumulativeNormalizedMeanCellMatrix D hfinite N₀ σ hNcell₀ ν hν) /
        (2 * (1 + c)) + ε) :
    meanCellDefect (cumulativeNormalizedMeanCellMatrix D hfinite N σ hNcell ν hν) ≤
      θ * meanCellDefect
        (cumulativeNormalizedMeanCellMatrix D hfinite N₀ σ hNcell₀ ν hν) +
      2 * (1 + c) * ε -
      2 * (oldScaleCurrentResidual
        (cumulativeNormalizedMeanCellMatrix D hfinite N₀ σ hNcell₀ ν hν)
        (cumulativeNormalizedMeanCellMatrix D hfinite N σ hNcell ν hν)) ^ 2 := by
  apply meanCellDefect_le_of_equator_and_current _ _ _ _ hc hcurrent hθ _ hε he
  · exact cumulativeNormalizedMeanCellMatrix_qq00_pos D hfinite N₀ σ hNcell₀ ν hν
  · exact cumulativeNormalizedMeanCellMatrix_qq00_pos D hfinite N σ hNcell ν hν
  · exact cumulativeNormalizedMeanCellDefect_nonneg D hfinite N₀ σ hNcell₀ ν hν

/-- On the same actual cells, nonnegative new defect supplies the reverse
current/equator constraint with no smallness assumption. -/
theorem cumulativeNormalized_currentResidual_sq_le_equator
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N₀ N : ℕ) (σ : Phase) {Ncell₀ Ncell : ℕ}
    (hNcell₀ : 0 < Ncell₀) (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    (oldScaleCurrentResidual
      (cumulativeNormalizedMeanCellMatrix D hfinite N₀ σ hNcell₀ ν hν)
      (cumulativeNormalizedMeanCellMatrix D hfinite N σ hNcell ν hν)) ^ 2 ≤
    oldScaleFlux
      (cumulativeNormalizedMeanCellMatrix D hfinite N₀ σ hNcell₀ ν hν)
      (cumulativeNormalizedMeanCellMatrix D hfinite N σ hNcell ν hν) *
    oldScaleEquatorResidual
      (cumulativeNormalizedMeanCellMatrix D hfinite N₀ σ hNcell₀ ν hν)
      (cumulativeNormalizedMeanCellMatrix D hfinite N σ hNcell ν hν) := by
  exact currentResidual_sq_le_flux_mul_equator_of_defect_nonneg _ _
    (ne_of_gt (cumulativeNormalizedMeanCellMatrix_qq00_pos
      D hfinite N₀ σ hNcell₀ ν hν))
    (cumulativeNormalizedMeanCellDefect_nonneg D hfinite N σ hNcell ν hν)

/-- Reference scalar block with pressure `1 + δ/2`. -/
def referenceScalarBlock (δ : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  scalarMeanCellFourBlock (1 + δ / 2) 1

/-- A flux change `b ↦ 1-t`, compensated in the potential coefficient so that
pressure and defect are exactly unchanged. -/
def equalPressureScalarBlock (δ t : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  scalarMeanCellFourBlock ((1 + δ / 2) / (1 - t)) (1 - t)

/-- The reference scalar block has defect exactly `δ`. -/
theorem meanCellDefect_referenceScalarBlock (δ : ℝ) :
    meanCellDefect (referenceScalarBlock δ) = δ := by
  rw [referenceScalarBlock, meanCellDefect_scalarMeanCellFourBlock]
  ring

/-- Compensating the two diagonal coefficients leaves defect exactly fixed. -/
theorem meanCellDefect_equalPressureScalarBlock {δ t : ℝ} (ht : t ≠ 1) :
    meanCellDefect (equalPressureScalarBlock δ t) = δ := by
  rw [equalPressureScalarBlock, meanCellDefect_scalarMeanCellFourBlock]
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  field_simp
  ring

/-- The current residual of the equal-pressure family is exactly `-t`. -/
theorem oldScaleCurrentResidual_equalPressureScalarBlock (δ t : ℝ) :
    oldScaleCurrentResidual (referenceScalarBlock δ) (equalPressureScalarBlock δ t) = -t := by
  simp [oldScaleCurrentResidual, oldScaleFlux, meanCellQQ00,
    referenceScalarBlock, equalPressureScalarBlock, scalarMeanCellFourBlock]

/-- Exact balanced residual in the equal-pressure family. The identity
`d = 2b'e-2(b'-1)^2` gives `e = (δ/2+t^2)/(1-t)`; in particular it is
strictly positive throughout the admissible parameter range. -/
theorem oldScaleEquatorResidual_equalPressureScalarBlock
    {δ t : ℝ} (ht : t ≠ 1) :
    oldScaleEquatorResidual (referenceScalarBlock δ) (equalPressureScalarBlock δ t) =
      (δ / 2 + t ^ 2) / (1 - t) := by
  have hb₀ : 0 < meanCellQQ00 (referenceScalarBlock δ) := by
    simp [meanCellQQ00, referenceScalarBlock, scalarMeanCellFourBlock]
  have hcur := oldScaleCurrentResidual_equalPressureScalarBlock δ t
  have hb' : oldScaleFlux (referenceScalarBlock δ) (equalPressureScalarBlock δ t) = 1 - t := by
    unfold oldScaleCurrentResidual at hcur
    linarith
  have hid := meanCellDefect_eq_equator_sub_current_sq
    (referenceScalarBlock δ) (equalPressureScalarBlock δ t) hb₀.ne'
  rw [meanCellDefect_equalPressureScalarBlock ht, hb', hcur] at hid
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm ht))).2
  nlinarith

/-- The equal-pressure obstruction has strictly positive balanced response
residual, not merely positive diagonal blocks and pressure. -/
theorem oldScaleEquatorResidual_equalPressureScalarBlock_pos
    {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 < t) (ht1 : t < 1) :
    0 < oldScaleEquatorResidual (referenceScalarBlock δ) (equalPressureScalarBlock δ t) := by
  rw [oldScaleEquatorResidual_equalPressureScalarBlock (by linarith)]
  have ht0 : 0 < 1 - t := by linarith
  exact div_pos (by positivity) ht0

/-- **One-parameter obstruction to scale-only contraction.** For every
positive initial defect `δ`, every `0<t<1`, and every `θ<1`, these positive
scalar blocks have dual pressure at least one, unit-mass inverse-flux bounds
at both ends, nonzero current residual `-t`, and exactly the same defect `δ`.
No physical field realization is asserted by this arithmetic family. -/
theorem equalPressureScalarBlock_obstructs_positivity_only_contraction
    {δ t θ : ℝ} (hδ : 0 < δ) (ht : 0 < t) (ht1 : t < 1) (hθ : θ < 1) :
    0 < meanCellPP00 (referenceScalarBlock δ) ∧
    0 < meanCellQQ00 (referenceScalarBlock δ) ∧
    0 < meanCellPP00 (equalPressureScalarBlock δ t) ∧
    0 < meanCellQQ00 (equalPressureScalarBlock δ t) ∧
    1 ≤ meanCellPressure (referenceScalarBlock δ) ∧
    1 ≤ meanCellPressure (equalPressureScalarBlock δ t) ∧
    1 ≤ meanCellInverseFlux (referenceScalarBlock δ) ∧
    1 ≤ meanCellInverseFlux (equalPressureScalarBlock δ t) ∧
    oldScaleCurrentResidual (referenceScalarBlock δ) (equalPressureScalarBlock δ t) = -t ∧
    oldScaleCurrentResidual (referenceScalarBlock δ) (equalPressureScalarBlock δ t) ≠ 0 ∧
    θ * meanCellDefect (referenceScalarBlock δ) <
      meanCellDefect (equalPressureScalarBlock δ t) := by
  have ht0 : 0 < 1 - t := by linarith
  have hδ2 : 0 < 1 + δ / 2 := by linarith
  have hdt := meanCellDefect_equalPressureScalarBlock (δ := δ) (t := t) (by linarith)
  have hd0 := meanCellDefect_referenceScalarBlock δ
  have hpressure0 : meanCellPressure (referenceScalarBlock δ) = 1 + δ / 2 := by
    have h := hd0
    unfold meanCellDefect at h
    linarith
  have hpressuret : meanCellPressure (equalPressureScalarBlock δ t) = 1 + δ / 2 := by
    have h := hdt
    unfold meanCellDefect at h
    linarith
  have hinverse0 : meanCellInverseFlux (referenceScalarBlock δ) = 1 := by
    simp [meanCellInverseFlux, meanCellQQ00, referenceScalarBlock,
      scalarMeanCellFourBlock]
  have hinverset : meanCellInverseFlux (equalPressureScalarBlock δ t) = (1 - t)⁻¹ := by
    simp [meanCellInverseFlux, meanCellQQ00, equalPressureScalarBlock,
      scalarMeanCellFourBlock]
  have hone_inv : 1 ≤ (1 - t)⁻¹ :=
    (one_le_inv₀ ht0).2 (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [meanCellPP00, referenceScalarBlock, scalarMeanCellFourBlock, hδ2]
  · simp [meanCellQQ00, referenceScalarBlock, scalarMeanCellFourBlock]
  · simpa [meanCellPP00, equalPressureScalarBlock, scalarMeanCellFourBlock] using
      (div_pos hδ2 ht0)
  · simpa [meanCellQQ00, equalPressureScalarBlock, scalarMeanCellFourBlock] using ht0
  · rw [hpressure0]
    linarith
  · rw [hpressuret]
    linarith
  · rw [hinverse0]
  · rw [hinverset]
    exact hone_inv
  · exact oldScaleCurrentResidual_equalPressureScalarBlock δ t
  · rw [oldScaleCurrentResidual_equalPressureScalarBlock]
    exact neg_ne_zero.mpr ht.ne'
  · rw [hd0, hdt]
    simpa using mul_lt_mul_of_pos_right hθ hδ

end
end SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect
