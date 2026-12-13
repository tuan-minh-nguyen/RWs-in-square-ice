import SquareIce.Components.Heights.ActualFullPlaneComponentStatistics

/-! # Moments of the actual count from almost-sure crossing domination -/

set_option warningAsError true
set_option maxHeartbeats 800000

open scoped ENNReal
open MeasureTheory Set

namespace SquareIce.TorusLimit.O1AECount

open InfiniteVolume ComponentBandBridge
noncomputable section

def AEInterface (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π) : Prop :=
  ∀ (x : Lattice) (t : ℝ), 32 ≤ t →
    ∀ᵐ ω ∂D.π, sourceSameScaleCount (normalizedHeight ω) x t ≤
      2 + ∑ d, E.Z ω x t d

/-- A pointwise-bounded representative equal to the original count a.e.
The original field itself is not changed. -/
def countData (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π) :
    ComponentCountData Environment Lattice Lattice D.π where
  toCrossingArmTails := E
  N := fun ω x t =>
    if 32 ≤ t then min (sourceSameScaleCount (normalizedHeight ω) x t)
      (2 + ∑ d, E.Z ω x t d)
    else sourceSameScaleCount (normalizedHeight ω) x t
  smallScaleBound := sourceSmallScaleBound
  large_scale_interface := by
    intro ω x t ht
    simp only [if_pos ht]
    exact min_le_right _ _
  small_scale_interface := by
    intro ω x t ht hts
    simp only [if_neg (not_le.mpr hts)]
    exact sourceSameScaleCount_le_small (normalizedHeight ω) x ht hts

theorem countData_ae_eq (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : AEInterface D E) (x : Lattice) (t : ℝ) :
    (fun ω => (countData D E).N ω x t) =ᵐ[D.π]
      fun ω => sourceSameScaleCount (normalizedHeight ω) x t := by
  by_cases ht : 32 ≤ t
  · filter_upwards [hcross x t ht] with ω hw
    simp [countData, ht, min_eq_left hw]
  · exact ae_of_all _ (fun ω => by simp [countData, ht])

/-- The actual count tail transfers by a.e. equality, so no measurability
assumption is needed on the representative used for the pointwise bound. -/
theorem measure_sourceSameScaleCount_ge_le_exp (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : AEInterface D E)
    (x : Lattice) {t : ℝ} (ht : 1 ≤ t) (m : ℕ) :
    D.π {ω | m ≤ sourceSameScaleCount (normalizedHeight ω) x t} ≤
      ENNReal.ofReal (ComponentCountData.uniformTailPrefactor
          (countData D E) *
        Real.exp (-ComponentCountData.countRate
          (countData D E) * (m : ℝ))) := by
  have heq : {ω | m ≤ sourceSameScaleCount (normalizedHeight ω) x t} =ᵐ[D.π]
      {ω | m ≤ (countData D E).N ω x t} := by
    filter_upwards [countData_ae_eq D E hcross x t] with ω hw
    apply propext
    change m ≤ sourceSameScaleCount (normalizedHeight ω) x t ↔
      m ≤ (countData D E).N ω x t
    rw [hw]
  rw [measure_congr heq]
  exact (countData D E).measure_count_ge_le_exp x ht m


/-- The tail constants are common to all roots and scales. -/
private def sameScaleCountTail (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : AEInterface D E) (x : Lattice) {t : ℝ} (ht : 1 ≤ t) :
    NatExponentialTail Environment D.π where
  N := fun ω => sourceSameScaleCount (normalizedHeight ω) x t
  measurable_N := measurable_sourceSameScaleCount x t
  C := (countData D E).uniformTailPrefactor
  c := (countData D E).countRate
  C_pos := (countData D E).uniformTailPrefactor_pos
  c_pos := (countData D E).countRate_pos
  tail := measure_sourceSameScaleCount_ge_le_exp D E hcross x ht

theorem exists_uniform_sourceSameScaleCount_momentBound (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : AEInterface D E) (p : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (t : ℝ), 1 ≤ t →
      (∫ ω, (sourceSameScaleCount (normalizedHeight ω) x t : ℝ)^p ∂D.π) ≤ Cp := by
  let T := sameScaleCountTail D E hcross 0 (le_rfl : (1 : ℝ) ≤ 1)
  refine ⟨T.momentBound p, T.momentBound_pos p, ?_⟩
  intro x t ht
  let X := sameScaleCountTail D E hcross x ht
  have he : X.momentBound p = T.momentBound p := rfl
  have hx := X.integral_moment_le p
  rw [he] at hx
  exact hx

/-- Both constants are uniform in the root, scale, and moment order. -/
theorem exists_uniform_sourceDyadicEnergy_factorial_bound (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : AEInterface D E) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (p : ℕ) (x : Lattice) (j : ℕ),
      (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p ∂D.π) ≤
        A * B ^ p * (p.factorial : ℝ) := by
  let T := sameScaleCountTail D E hcross 0 (le_rfl : (1 : ℝ) ≤ 1)
  let A := T.exponentialMomentBound
  let c := T.c / 2
  let B := max 36 (4 / c)
  have hA : 0 < A := T.exponentialMomentBound_pos
  have hc : 0 < c := half_pos T.c_pos
  have hB : 36 ≤ B := le_max_left _ _
  refine ⟨1 + A, B, by linarith, by linarith, fun p x j => ?_⟩
  have hfac : 1 ≤ (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  cases j with
  | zero =>
    calc
      _ ≤ ∫ _ : Environment, (36 : ℝ) ^ p ∂D.π :=
        integral_mono_of_nonneg
          (ae_of_all _ fun ω => pow_nonneg (sourceDyadicEnergy_nonneg _ _ _) _)
          (integrable_const _) (ae_of_all _ fun ω =>
            pow_le_pow_left₀ (sourceDyadicEnergy_nonneg _ _ _)
              (sourceDyadicEnergy_zero_le_thirtySix (normalizedHeight ω) x) p)
      _ = (36 : ℝ) ^ p := by simp
      _ ≤ B ^ p := pow_le_pow_left₀ (by norm_num) hB p
      _ ≤ B ^ p * (p.factorial : ℝ) := le_mul_of_one_le_right (by positivity) hfac
      _ ≤ (1 + A) * B ^ p * (p.factorial : ℝ) := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
  | succ j =>
    have ht : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
    let X := sameScaleCountTail D E hcross x ht
    have hcount := X.integral_moment_le p
    have hXc : X.c / 2 = c := rfl
    have hXA : X.exponentialMomentBound = A := rfl
    rw [NatExponentialTail.momentBound, NatExponentialTail.polynomialFactor, hXc, hXA] at hcount
    let f (ω : Environment) : ℝ := sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1))
    change (∫ ω, f ω ^ p ∂D.π) ≤ _ at hcount
    have hi : Integrable (fun ω => f ω ^ p) D.π := X.integrable_moment p
    calc
      _ ≤ ∫ ω, (4 : ℝ) ^ p * f ω ^ p ∂D.π := by
        apply integral_mono_of_nonneg
          (ae_of_all _ fun ω => pow_nonneg (sourceDyadicEnergy_nonneg _ _ _) _)
          (hi.const_mul _)
        exact ae_of_all _ fun ω => by
          simpa only [f, mul_pow] using
            pow_le_pow_left₀ (sourceDyadicEnergy_nonneg _ _ _)
              (sourceDyadicEnergy_succ_le_four_mul_sourceSameScaleCount (normalizedHeight ω) x j) p
      _ = (4 : ℝ) ^ p * (∫ ω, f ω ^ p ∂D.π) := integral_const_mul _ _
      _ ≤ (4 : ℝ) ^ p * ((p.factorial : ℝ) / c ^ p * A) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = A * (4 / c) ^ p * (p.factorial : ℝ) := by
        simp only [div_eq_mul_inv, mul_pow, inv_pow]
        ac_rfl
      _ ≤ (1 + A) * B ^ p * (p.factorial : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ ?_ ?_) (by positivity)
        · linarith
        · exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) p
        · positivity
        · positivity

theorem exists_uniform_sourceDyadicEnergy_momentBound (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : AEInterface D E) (p : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (j : ℕ),
      (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p ∂D.π) ≤ Cp := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_uniform_sourceDyadicEnergy_factorial_bound D E hcross
  exact ⟨A * B ^ p * (p.factorial : ℝ), by positivity, h p⟩

theorem integrable_sourceDyadicEnergy_pow (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : AEInterface D E)
    (x : Lattice) (j p : ℕ) :
    Integrable (fun ω => (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p) D.π := by
  have hmeas : AEStronglyMeasurable
      (fun ω => (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p) D.π :=
    ((measurable_sourceDyadicEnergy x j).pow_const p).aestronglyMeasurable
  cases j with
  | zero =>
      apply Integrable.of_bound hmeas ((36 : ℝ) ^ p)
      filter_upwards [] with ω
      rw [Real.norm_eq_abs, abs_of_nonneg
        (pow_nonneg (sourceDyadicEnergy_nonneg _ _ _) _)]
      exact pow_le_pow_left₀ (sourceDyadicEnergy_nonneg _ _ _)
        (sourceDyadicEnergy_zero_le_thirtySix _ _) p
  | succ j =>
      have ht : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
      let T := sameScaleCountTail D E hcross x ht
      have hNi : Integrable (fun ω =>
          (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p) D.π :=
        T.integrable_moment p
      have hg : Integrable (fun ω => (4 : ℝ) ^ p *
          (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p) D.π :=
        hNi.const_mul _
      apply Integrable.mono' hg hmeas
      filter_upwards [] with ω
      rw [Real.norm_eq_abs, abs_of_nonneg
        (pow_nonneg (sourceDyadicEnergy_nonneg _ _ _) _)]
      have hpow := pow_le_pow_left₀ (sourceDyadicEnergy_nonneg _ _ _)
        (sourceDyadicEnergy_succ_le_four_mul_sourceSameScaleCount
          (normalizedHeight ω) x j) p
      simpa only [mul_pow] using hpow


end
end SquareIce.TorusLimit.O1AECount
