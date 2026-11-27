import SquareIce.Components.ChangingScaleDefect

/-!
# Exact two-scale equator residual and mixed-scale input

For an old mean cell `M₀` and a new mean cell `M`, write `b'` for the old-scale
flux and `c=b'-1` for the current residual. With new defect `d`, the equator
residual is exactly `(d/2+c²)/b'`, whenever `b'` is nonzero. Consequently,
positive flux and nonnegative new defect make the weak-equator condition
`e≤0` equivalent to simultaneous `d=0` and `c=0`.

A second exact identity exposes the input needed for an upper bound:
`e=d₀/2+q₀(p-p₀)+c`. Thus bounds on the mixed potential response and the
current give an explicit upper estimate involving the old defect. These are
finite-cell algebraic consequences, not a proof that either mixed input is
small and not a `celshort` contraction.

The cumulative specializations use the original normalized phase-augmented
field, common positive mass `ν`, independent cutoffs and positive square-cell
sizes, and their original AE finite-component witness. No raw-field equality,
fourfold defect-sign assertion, scale limit, or numerical response is claimed.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect.TwoScaleEquator

open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open ComponentNormalized RawCumulativePhysicalComparison RawCumulativeMeanCellCorrection
open SquareIce.TorusLimit InfiniteVolume.PhaseAugmented
open SquareIce.CelisoReflection GridTranspose
open InfiniteVolume.StationaryCellTrial
open SquareIce.CelisoDuality

noncomputable section

/-- The equator residual is the old semi-defect plus the mixed potential
response and current mismatch. No nonzero-denominator hypothesis is needed. -/
theorem oldScaleEquatorResidual_eq_oldDefect_add_mixed
    (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    oldScaleEquatorResidual M₀ M =
      meanCellDefect M₀ / 2 +
        meanCellQQ00 M₀ * (meanCellPP00 M - meanCellPP00 M₀) +
        oldScaleCurrentResidual M₀ M := by
  unfold oldScaleEquatorResidual oldScalePotential oldScaleCurrentResidual
    meanCellDefect meanCellPressure oldScaleFlux
  ring

/-- Exact equator/defect/current formula in the old flux normalization. -/
theorem oldScaleEquatorResidual_eq_defect_add_current_sq_div_flux
    (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hb₀ : meanCellQQ00 M₀ ≠ 0) (hb : oldScaleFlux M₀ M ≠ 0) :
    oldScaleEquatorResidual M₀ M =
      (meanCellDefect M / 2 + (oldScaleCurrentResidual M₀ M) ^ 2) /
        oldScaleFlux M₀ M := by
  rw [meanCellDefect_eq_oldScale_coefficients M₀ M hb₀]
  unfold oldScaleEquatorResidual oldScaleCurrentResidual
  field_simp [hb]
  ring

/-- A positive old-scale flux and nonnegative new defect force nonnegative
old-scale equator residual. -/
theorem oldScaleEquatorResidual_nonneg
    (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hb₀ : meanCellQQ00 M₀ ≠ 0) (hb : 0 < oldScaleFlux M₀ M)
    (hd : 0 ≤ meanCellDefect M) :
    0 ≤ oldScaleEquatorResidual M₀ M := by
  rw [oldScaleEquatorResidual_eq_defect_add_current_sq_div_flux M₀ M hb₀ hb.ne']
  exact div_nonneg
    (add_nonneg (div_nonneg hd (by norm_num)) (sq_nonneg _)) hb.le

/-- Weak equator detects precisely simultaneous vanishing of the new defect
and current normalization residual. -/
theorem oldScaleEquatorResidual_eq_zero_iff
    (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hb₀ : meanCellQQ00 M₀ ≠ 0) (hb : 0 < oldScaleFlux M₀ M)
    (hd : 0 ≤ meanCellDefect M) :
    oldScaleEquatorResidual M₀ M = 0 ↔
      meanCellDefect M = 0 ∧ oldScaleCurrentResidual M₀ M = 0 := by
  rw [oldScaleEquatorResidual_eq_defect_add_current_sq_div_flux M₀ M hb₀ hb.ne']
  constructor
  · intro he
    have hnum : meanCellDefect M / 2 + (oldScaleCurrentResidual M₀ M) ^ 2 = 0 := by
      rcases div_eq_zero_iff.mp he with h | h
      · exact h
      · exact (hb.ne' h).elim
    constructor <;> nlinarith [sq_nonneg (oldScaleCurrentResidual M₀ M)]
  · rintro ⟨hd0, hc0⟩
    rw [hd0, hc0]
    norm_num

/-- The nonpositive weak-equator formulation, including the otherwise missing
strict obstruction whenever the new defect or current mismatch is nonzero. -/
theorem oldScaleEquatorResidual_nonpos_iff
    (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hb₀ : meanCellQQ00 M₀ ≠ 0) (hb : 0 < oldScaleFlux M₀ M)
    (hd : 0 ≤ meanCellDefect M) :
    oldScaleEquatorResidual M₀ M ≤ 0 ↔
      meanCellDefect M = 0 ∧ oldScaleCurrentResidual M₀ M = 0 := by
  constructor
  · intro he
    apply (oldScaleEquatorResidual_eq_zero_iff M₀ M hb₀ hb hd).mp
    exact le_antisymm he (oldScaleEquatorResidual_nonneg M₀ M hb₀ hb hd)
  · intro h
    rw [(oldScaleEquatorResidual_eq_zero_iff M₀ M hb₀ hb hd).mpr h]

/-- Explicit upper input for the changing-scale equator estimate. The two
bounds concern different quantities: potential response and current flux. -/
theorem oldScaleEquatorResidual_le_oldDefect_add_mixed_bound
    (M₀ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    {η κ : ℝ} (hq₀ : 0 ≤ meanCellQQ00 M₀)
    (hp : |meanCellPP00 M - meanCellPP00 M₀| ≤ η)
    (hc : |oldScaleCurrentResidual M₀ M| ≤ κ) :
    oldScaleEquatorResidual M₀ M ≤
      meanCellDefect M₀ / 2 + meanCellQQ00 M₀ * η + κ := by
  rw [oldScaleEquatorResidual_eq_oldDefect_add_mixed]
  have hpq : meanCellQQ00 M₀ * (meanCellPP00 M - meanCellPP00 M₀) ≤
      meanCellQQ00 M₀ * η := by
    calc
      _ ≤ meanCellQQ00 M₀ * |meanCellPP00 M - meanCellPP00 M₀| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hq₀
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hq₀
  have hc' : oldScaleCurrentResidual M₀ M ≤ κ := (le_abs_self _).trans hc
  linarith

/-- Literal normalized cumulative cells have nonnegative equator residual at
any two independent cutoffs and square sizes with the same positive mass. -/
theorem cumulativeNormalized_oldScaleEquatorResidual_nonneg
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N₀ N : ℕ) (σ : Phase) {Ncell₀ Ncell : ℕ}
    (hNcell₀ : 0 < Ncell₀) (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    0 ≤ oldScaleEquatorResidual
      (cumulativeNormalizedMeanCellMatrix D hfinite N₀ σ hNcell₀ ν hν)
      (cumulativeNormalizedMeanCellMatrix D hfinite N σ hNcell ν hν) := by
  apply oldScaleEquatorResidual_nonneg
  · exact (cumulativeNormalizedMeanCellMatrix_qq00_pos
      D hfinite N₀ σ hNcell₀ ν hν).ne'
  · exact div_pos
      (cumulativeNormalizedMeanCellMatrix_qq00_pos D hfinite N σ hNcell ν hν)
      (cumulativeNormalizedMeanCellMatrix_qq00_pos D hfinite N₀ σ hNcell₀ ν hν)
  · exact cumulativeNormalizedMeanCellDefect_nonneg D hfinite N σ hNcell ν hν

/-- On actual normalized cumulative cells, nonpositive weak equator is
simultaneous zero new defect and zero current mismatch. -/
theorem cumulativeNormalized_oldScaleEquatorResidual_nonpos_iff
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N₀ N : ℕ) (σ : Phase) {Ncell₀ Ncell : ℕ}
    (hNcell₀ : 0 < Ncell₀) (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    oldScaleEquatorResidual
      (cumulativeNormalizedMeanCellMatrix D hfinite N₀ σ hNcell₀ ν hν)
      (cumulativeNormalizedMeanCellMatrix D hfinite N σ hNcell ν hν) ≤ 0 ↔
    meanCellDefect
      (cumulativeNormalizedMeanCellMatrix D hfinite N σ hNcell ν hν) = 0 ∧
    oldScaleCurrentResidual
      (cumulativeNormalizedMeanCellMatrix D hfinite N₀ σ hNcell₀ ν hν)
      (cumulativeNormalizedMeanCellMatrix D hfinite N σ hNcell ν hν) = 0 := by
  apply oldScaleEquatorResidual_nonpos_iff
  · exact (cumulativeNormalizedMeanCellMatrix_qq00_pos
      D hfinite N₀ σ hNcell₀ ν hν).ne'
  · exact div_pos
      (cumulativeNormalizedMeanCellMatrix_qq00_pos D hfinite N σ hNcell ν hν)
      (cumulativeNormalizedMeanCellMatrix_qq00_pos D hfinite N₀ σ hNcell₀ ν hν)
  · exact cumulativeNormalizedMeanCellDefect_nonneg D hfinite N σ hNcell ν hν

/-- Actual cumulative-cell form of the explicit mixed-scale upper input. -/
theorem cumulativeNormalized_oldScaleEquatorResidual_le_mixed
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N₀ N : ℕ) (σ : Phase) {Ncell₀ Ncell : ℕ}
    (hNcell₀ : 0 < Ncell₀) (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) {η κ : ℝ}
    (hp : |meanCellPP00
        (cumulativeNormalizedMeanCellMatrix D hfinite N σ hNcell ν hν) -
      meanCellPP00
        (cumulativeNormalizedMeanCellMatrix D hfinite N₀ σ hNcell₀ ν hν)| ≤ η)
    (hc : |oldScaleCurrentResidual
      (cumulativeNormalizedMeanCellMatrix D hfinite N₀ σ hNcell₀ ν hν)
      (cumulativeNormalizedMeanCellMatrix D hfinite N σ hNcell ν hν)| ≤ κ) :
    oldScaleEquatorResidual
      (cumulativeNormalizedMeanCellMatrix D hfinite N₀ σ hNcell₀ ν hν)
      (cumulativeNormalizedMeanCellMatrix D hfinite N σ hNcell ν hν) ≤
    meanCellDefect
        (cumulativeNormalizedMeanCellMatrix D hfinite N₀ σ hNcell₀ ν hν) / 2 +
      meanCellQQ00
        (cumulativeNormalizedMeanCellMatrix D hfinite N₀ σ hNcell₀ ν hν) * η + κ := by
  apply oldScaleEquatorResidual_le_oldDefect_add_mixed_bound
  · exact (cumulativeNormalizedMeanCellMatrix_qq00_pos
      D hfinite N₀ σ hNcell₀ ν hν).le
  · exact hp
  · exact hc

end
end SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect.TwoScaleEquator
