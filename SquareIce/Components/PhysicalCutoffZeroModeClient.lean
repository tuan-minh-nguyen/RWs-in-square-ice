import SquareIce.Components.PhysicalCutoffZeroMode

/-!
# A genuinely zero-and-nonzero-mode spectral client

The finite spectrum has mass `1/4` at the zero frequency and `3/4` at
`(π, 0)`. Its total mass is one, zero-gradient mass is `1/4`, and its actual
transverse energy is three. The corrected leading term `4(M-Z)` is therefore
sharp here, while an uncorrected lower estimate at total mass must lose at
least one. This is a spectral-sum diagnostic, not a full-plane square-ice
spectral measure.
-/

open scoped BigOperators ENNReal NNReal
open Finset

namespace SquareIce.Transverse

noncomputable section

/-- Two-point spectrum containing both a zero and a nonzero frequency. -/
noncomputable def zeroPiSupport : Finset (ℝ × ℝ) := by
  classical
  exact {(0, 0), (Real.pi, 0)}

/-- Nonconstant nonnegative weights on `zeroPiSupport`. -/
noncomputable def zeroPiWeight (θ : ℝ × ℝ) : ℝ := by
  classical
  exact if θ = (0, 0) then 1 / 4 else 3 / 4

private lemma zeroPair_ne_piPair : (0, (0 : ℝ)) ≠ (Real.pi, 0) := by
  intro h
  have hf := congrArg Prod.fst h
  exact Real.pi_ne_zero (by simpa using hf.symm)

theorem zeroPiWeight_nonneg : ∀ θ ∈ zeroPiSupport, 0 ≤ zeroPiWeight θ := by
  intro θ hθ
  classical
  by_cases h : θ = (0, 0) <;> norm_num [zeroPiWeight, h]

theorem zeroPi_massSum : massSum zeroPiSupport zeroPiWeight = 1 := by
  classical
  unfold massSum
  rw [zeroPiSupport, Finset.sum_pair zeroPair_ne_piPair]
  norm_num [zeroPiWeight, zeroPair_ne_piPair, zeroPair_ne_piPair.symm]

theorem zeroPi_zeroGradientMass :
    zeroGradientMass zeroPiSupport zeroPiWeight = 1 / 4 := by
  classical
  have hfilter : zeroPiSupport.filter (fun θ : ℝ × ℝ =>
      Real.sin (θ.1 / 2) ^ 2 + Real.sin (θ.2 / 2) ^ 2 = 0) = {(0, 0)} := by
    ext θ
    constructor
    · intro hθ
      rcases Finset.mem_filter.mp hθ with ⟨hT, hmode⟩
      rw [zeroPiSupport] at hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT ⊢
      rcases hT with rfl | rfl
      · rfl
      · norm_num at hmode
    · intro hθ
      have hz : θ = (0, 0) := by simpa using hθ
      subst θ
      apply Finset.mem_filter.mpr
      constructor
      · simp [zeroPiSupport]
      · norm_num
  unfold zeroGradientMass degenerateMass degenerateModes
  rw [hfilter]
  simp [zeroPiWeight]

/-- At the zero mode energy is zero; at `(π,0)` the multiplier is four. -/
theorem zeroPi_physicalEnergySum :
    physicalEnergySum zeroPiSupport zeroPiWeight = 3 := by
  classical
  norm_num [physicalEnergySum, multiplier, harmonicMultiplier,
    zeroPiSupport, zeroPiWeight, Real.pi_ne_zero]

/-- The literal amplitude recovers the energy three on the client. -/
theorem zeroPi_transverseEnergyAmplitude_sq (r : ℝ) :
    FullPlaneWalk.QuenchedJ1.transverseEnergyAmplitude
      (fun _ : ℝ => physicalEnergySum zeroPiSupport zeroPiWeight) r ^ 2 = 3 := by
  rw [FullPlaneWalk.QuenchedJ1.transverseEnergyAmplitude_physicalEnergySum_sq
    (fun _ : ℝ => zeroPiSupport) (fun _ : ℝ => zeroPiWeight)
    (fun _ => zeroPiWeight_nonneg) r]
  exact zeroPi_physicalEnergySum

/-- The same spectrum has nonzero gradient mass from its `(π,0)` atom. -/
theorem zeroPi_physicalGradientMassSum :
    physicalGradientMassSum zeroPiSupport zeroPiWeight = 3 := by
  classical
  norm_num [physicalGradientMassSum, complexGradientSymbol,
    normSq_unitExp_sub_one, zeroPiSupport, zeroPiWeight, Real.pi_ne_zero]

/-- The zero-mode correction makes the leading term exact on this client. -/
theorem zeroPi_correctedMass_eq_energy :
    4 * (massSum zeroPiSupport zeroPiWeight -
      zeroGradientMass zeroPiSupport zeroPiWeight) =
        physicalEnergySum zeroPiSupport zeroPiWeight := by
  rw [zeroPi_massSum, zeroPi_zeroGradientMass, zeroPi_physicalEnergySum]
  norm_num

/-- Quantified obstruction to simply deleting the zero-gradient correction. -/
theorem one_le_of_zeroPi_uncorrected_lower {δ : ℝ}
    (hlower : 4 * massSum zeroPiSupport zeroPiWeight - δ ≤
      physicalEnergySum zeroPiSupport zeroPiWeight) : 1 ≤ δ := by
  have h := four_mul_zeroGradientMass_le_of_uncorrected_lower
    zeroPiSupport zeroPiWeight zeroPiWeight_nonneg hlower
  rw [zeroPi_zeroGradientMass] at h
  norm_num at h ⊢
  exact h

end

end SquareIce.Transverse
