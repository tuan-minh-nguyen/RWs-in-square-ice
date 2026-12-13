import SquareIce.Analysis.Comparison.WideInterval
import SquareIce.Probability.PaperTransverseScaleBridge

/-!
# Zero-gradient spectral mass in the physical transverse comparison

The existing finite spectral sandwich excludes zero-gradient modes. This file
keeps those modes instead of silently adding a no-atom hypothesis. If `Z` is
the mass with `a + b = 0`, the sharp leading term is `4 * (M - Z)`, and the
remaining one-sided error is half the gradient mass. In particular, any lower
sandwich which uses the uncorrected mass `M` must pay at least `4 * Z`.

The `qhcomp` corollary retains the literal original-height energy and its
factor two and `floor r` point. The spectral mass identification and gradient
estimate are explicit hypotheses: this file does not construct the full-plane
translation spectral measure or prove the geometric `qhtail` estimate.
-/

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

namespace SquareIce.Transverse

noncomputable section

variable {Θ : Type*}

/-- Modes at which the half-angle gradient denominator vanishes. -/
noncomputable def degenerateModes (T : Finset Θ) (a b : Θ → ℝ) : Finset Θ := by
  classical
  exact T.filter (fun θ => a θ + b θ = 0)

/-- Spectral mass carried by zero-gradient modes. -/
noncomputable def degenerateMass (T : Finset Θ) (a b : Θ → ℝ) (w : Θ → ℝ) : ℝ :=
  ∑ θ ∈ degenerateModes T a b, w θ

theorem degenerateMass_nonneg (T : Finset Θ) (a b : Θ → ℝ) (w : Θ → ℝ)
    (hw : ∀ θ ∈ T, 0 ≤ w θ) : 0 ≤ degenerateMass T a b w := by
  unfold degenerateMass
  apply Finset.sum_nonneg
  intro θ hθ
  exact hw θ (Finset.mem_filter.mp hθ).1

private lemma massSum_sub_degenerateMass (T : Finset Θ) (a b : Θ → ℝ)
    (w : Θ → ℝ) :
    massSum T w - degenerateMass T a b w =
      ∑ θ ∈ T.filter (fun θ => a θ + b θ ≠ 0), w θ := by
  classical
  have h := Finset.sum_filter_add_sum_filter_not T
    (fun θ => a θ + b θ = 0) w
  unfold massSum degenerateMass degenerateModes
  linarith

private lemma energySum_eq_nondegenerate (T : Finset Θ) (a b : Θ → ℝ)
    (w : Θ → ℝ) :
    energySum T a b w =
      energySum (T.filter (fun θ => a θ + b θ ≠ 0)) a b w := by
  classical
  unfold energySum
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro θ hT hθ
  have hs : a θ + b θ = 0 := by
    by_contra hne
    exact hθ (Finset.mem_filter.mpr ⟨hT, hne⟩)
  simp [harmonicMultiplier, hs]

private lemma gradientMassSum_eq_nondegenerate (T : Finset Θ) (a b : Θ → ℝ)
    (w : Θ → ℝ) :
    gradientMassSum T a b w =
      gradientMassSum (T.filter (fun θ => a θ + b θ ≠ 0)) a b w := by
  classical
  unfold gradientMassSum
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro θ hT hθ
  have hs : a θ + b θ = 0 := by
    by_contra hne
    exact hθ (Finset.mem_filter.mpr ⟨hT, hne⟩)
  simp [gradientSymbol, hs]

/-- The finite spectral sandwich including, rather than excluding, degenerate
modes. Both inequalities subtract their mass from the leading `4 * M` term. -/
theorem energySum_bounds_with_degenerateMass (T : Finset Θ) (a b : Θ → ℝ)
    (w : Θ → ℝ) (hw : ∀ θ ∈ T, 0 ≤ w θ)
    (ha : ∀ θ ∈ T, 0 ≤ a θ) (hb : ∀ θ ∈ T, 0 ≤ b θ) :
    4 * (massSum T w - degenerateMass T a b w) -
          (1 / 2 : ℝ) * gradientMassSum T a b w ≤ energySum T a b w ∧
      energySum T a b w ≤ 4 * (massSum T w - degenerateMass T a b w) := by
  classical
  let N := T.filter (fun θ => a θ + b θ ≠ 0)
  have hwN : ∀ θ ∈ N, 0 ≤ w θ := by
    intro θ hθ
    exact hw θ (Finset.mem_filter.mp hθ).1
  have haN : ∀ θ ∈ N, 0 ≤ a θ := by
    intro θ hθ
    exact ha θ (Finset.mem_filter.mp hθ).1
  have hbN : ∀ θ ∈ N, 0 ≤ b θ := by
    intro θ hθ
    exact hb θ (Finset.mem_filter.mp hθ).1
  have hsN : ∀ θ ∈ N, 0 < a θ + b θ := by
    intro θ hθ
    have hne : a θ + b θ ≠ 0 := (Finset.mem_filter.mp hθ).2
    exact lt_of_le_of_ne (add_nonneg (ha θ (Finset.mem_filter.mp hθ).1)
      (hb θ (Finset.mem_filter.mp hθ).1)) (Ne.symm hne)
  have h := energySum_bounds N a b w hwN haN hbN hsN
  rw [massSum_sub_degenerateMass, energySum_eq_nondegenerate,
    gradientMassSum_eq_nondegenerate]
  exact h

/-- Degenerate mass cannot exceed total mass when all weights are
nonnegative. -/
theorem degenerateMass_le_massSum (T : Finset Θ) (a b : Θ → ℝ) (w : Θ → ℝ)
    (hw : ∀ θ ∈ T, 0 ≤ w θ) : degenerateMass T a b w ≤ massSum T w := by
  unfold degenerateMass massSum degenerateModes
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun θ hθ _ => hw θ hθ)

/-- Physical finite-spectrum mass on all zero-gradient frequencies. -/
noncomputable def zeroGradientMass (T : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) : ℝ :=
  degenerateMass T (fun θ => Real.sin (θ.1 / 2) ^ 2)
    (fun θ => Real.sin (θ.2 / 2) ^ 2) w

/-- Transverse energy is nonnegative on every finite nonnegative spectrum,
including zero-gradient modes. -/
theorem physicalEnergySum_nonneg (T : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ)
    (hw : ∀ θ ∈ T, 0 ≤ w θ) : 0 ≤ physicalEnergySum T w := by
  unfold physicalEnergySum
  apply Finset.sum_nonneg
  intro θ hθ
  by_cases hs : Real.sin (θ.1 / 2) ^ 2 + Real.sin (θ.2 / 2) ^ 2 = 0
  · simp [multiplier, harmonicMultiplier, hs]
  · have hspos : 0 < Real.sin (θ.1 / 2) ^ 2 + Real.sin (θ.2 / 2) ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hs)
    exact mul_nonneg
      (harmonicMultiplier_nonneg (Real.sin_sq_le_one _) (Real.sin_sq_le_one _) hspos)
      (hw θ hθ)

/-- The actual physical multiplier has the zero-mode-aware sandwich without a
nonzero-mode assumption. -/
theorem physicalEnergySum_bounds_with_zeroGradientMass
    (T : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) (hw : ∀ θ ∈ T, 0 ≤ w θ) :
    4 * (massSum T w - zeroGradientMass T w) -
          (1 / 2 : ℝ) * physicalGradientMassSum T w ≤ physicalEnergySum T w ∧
      physicalEnergySum T w ≤ 4 * (massSum T w - zeroGradientMass T w) := by
  simpa only [physicalEnergySum, physicalGradientMassSum, energySum,
    gradientMassSum, zeroGradientMass, multiplier, complexGradientSymbol_eq] using
    (energySum_bounds_with_degenerateMass T
      (fun θ : ℝ × ℝ => Real.sin (θ.1 / 2) ^ 2)
      (fun θ : ℝ × ℝ => Real.sin (θ.2 / 2) ^ 2) w hw
      (fun θ _ => sq_nonneg _) (fun θ _ => sq_nonneg _))

/-- Half the gradient mass controls the absolute error around the corrected
leading term `4 * (M - Z)`. -/
theorem abs_physicalEnergySum_sub_four_mul_correctedMass_le
    (T : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) (hw : ∀ θ ∈ T, 0 ≤ w θ) :
    |physicalEnergySum T w - 4 * (massSum T w - zeroGradientMass T w)| ≤
      (1 / 2 : ℝ) * physicalGradientMassSum T w := by
  have h := physicalEnergySum_bounds_with_zeroGradientMass T w hw
  have hG : 0 ≤ physicalGradientMassSum T w := by
    unfold physicalGradientMassSum complexGradientSymbol
    apply Finset.sum_nonneg
    intro θ hθ
    exact mul_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (hw θ hθ)
  rw [abs_le]
  constructor <;> nlinarith [h.1, h.2]

/-- Necessary cost of omitting zero-gradient mass from the old uncorrected
lower sandwich. -/
theorem four_mul_zeroGradientMass_le_of_uncorrected_lower
    (T : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) {δ : ℝ}
    (hw : ∀ θ ∈ T, 0 ≤ w θ)
    (hlower : 4 * massSum T w - δ ≤ physicalEnergySum T w) :
    4 * zeroGradientMass T w ≤ δ := by
  have hupper := (physicalEnergySum_bounds_with_zeroGradientMass T w hw).2
  nlinarith

end

end SquareIce.Transverse

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume SquareIce.FullPlaneWalk

noncomputable section

/-- The literal scale amplitude squares to the actual radius-dependent
physical energy, with no exclusion of a zero-gradient atom. -/
theorem transverseEnergyAmplitude_physicalEnergySum_sq
    (T : ℝ → Finset (ℝ × ℝ)) (w : ℝ → ℝ × ℝ → ℝ)
    (hw : ∀ r : ℝ, ∀ θ ∈ T r, 0 ≤ w r θ) (r : ℝ) :
    transverseEnergyAmplitude
      (fun r => SquareIce.Transverse.physicalEnergySum (T r) (w r)) r ^ 2 =
        SquareIce.Transverse.physicalEnergySum (T r) (w r) := by
  exact transverseEnergyAmplitude_sq
    (SquareIce.Transverse.physicalEnergySum_nonneg (T r) (w r) (hw r))

/-- The finite-spectrum part of `qhcomp`, including zero-gradient modes. The
leading mass is identified with the literal original-height energy, and the
remaining gradient estimate is supplied separately, exactly as in the paper. -/
theorem physicalEnergySum_manuscriptHeightEnergy_abs_le
    {π : ProbabilityMeasure Environment} (r : ℝ)
    (T : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) {K : ℝ}
    (hw : ∀ θ ∈ T, 0 ≤ w θ)
    (hmass : 4 * (SquareIce.Transverse.massSum T w -
      SquareIce.Transverse.zeroGradientMass T w) =
        manuscriptHeightEnergy (π : Measure Environment) r)
    (hgradient : SquareIce.Transverse.physicalGradientMassSum T w ≤ 2 * K) :
    |SquareIce.Transverse.physicalEnergySum T w -
      manuscriptHeightEnergy (π : Measure Environment) r| ≤ K := by
  rw [← hmass]
  exact (SquareIce.Transverse.abs_physicalEnergySum_sub_four_mul_correctedMass_le
    T w hw).trans (by nlinarith)

/-- Radius-family form of the preceding reduction, with the exact premise
shape used by `PaperTransverseScaleBridge`. -/
theorem physicalEnergySum_qhcomp_of_correctedMass_identification
    {π : ProbabilityMeasure Environment} (R K : ℝ)
    (T : ℝ → Finset (ℝ × ℝ)) (w : ℝ → ℝ × ℝ → ℝ)
    (hw : ∀ r : ℝ, R ≤ r → ∀ θ ∈ T r, 0 ≤ w r θ)
    (hmass : ∀ r : ℝ, R ≤ r →
      4 * (SquareIce.Transverse.massSum (T r) (w r) -
        SquareIce.Transverse.zeroGradientMass (T r) (w r)) =
          manuscriptHeightEnergy (π : Measure Environment) r)
    (hgradient : ∀ r : ℝ, R ≤ r →
      SquareIce.Transverse.physicalGradientMassSum (T r) (w r) ≤ 2 * K) :
    ∀ r : ℝ, R ≤ r →
      |SquareIce.Transverse.physicalEnergySum (T r) (w r) -
        manuscriptHeightEnergy (π : Measure Environment) r| ≤ K := by
  intro r hr
  exact physicalEnergySum_manuscriptHeightEnergy_abs_le r (T r) (w r)
    (hw r hr) (hmass r hr) (hgradient r hr)

end

end SquareIce.FullPlaneWalk.QuenchedJ1
