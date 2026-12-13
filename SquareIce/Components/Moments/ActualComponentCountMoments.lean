import SquareIce.Components.Heights.ActualFullPlaneComponentStatistics

/-! # Moments of the actual count from almost-sure crossing domination -/

set_option warningAsError true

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


/-- For all counts with a common exponential tail we take the same
coefficient in the factorial moment bound. -/
private theorem moments_of_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (T : NatExponentialTail Ω μ)
    (N : Ω → ℕ) (hm : Measurable N)
    (ht : ∀ m : ℕ, μ {ω | m ≤ N ω} ≤ ENNReal.ofReal (T.C * Real.exp (-T.c * (m : ℝ))))
    (p : ℕ) :
    Integrable (fun ω => (N ω : ℝ) ^ p) μ ∧
      (∫ ω, (N ω : ℝ) ^ p ∂μ) ≤ (p.factorial : ℝ) / (T.c / 2) ^ p * T.exponentialMomentBound := by
  let X : NatExponentialTail Ω μ := { T with N := N, measurable_N := hm, tail := ht }
  exact ⟨X.integrable_moment p, X.integral_moment_le p⟩

private theorem count_moments (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : AEInterface D E) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ (x : Lattice) (t : ℝ), 1 ≤ t → ∀ p : ℕ,
      Integrable (fun ω => (sourceSameScaleCount (normalizedHeight ω) x t : ℝ) ^ p) D.π ∧
      (∫ ω, (sourceSameScaleCount (normalizedHeight ω) x t : ℝ) ^ p ∂D.π) ≤
        (p.factorial : ℝ) / c ^ p * A := by
  let T : NatExponentialTail Environment D.π := {
    N := fun ω => sourceSameScaleCount (normalizedHeight ω) 0 1
    measurable_N := measurable_sourceSameScaleCount 0 1
    C := (countData D E).uniformTailPrefactor
    c := (countData D E).countRate
    C_pos := (countData D E).uniformTailPrefactor_pos
    c_pos := (countData D E).countRate_pos
    tail := measure_sourceSameScaleCount_ge_le_exp D E hcross 0 le_rfl }
  exact ⟨T.exponentialMomentBound, T.c / 2, T.exponentialMomentBound_pos, half_pos T.c_pos,
    fun x t ht => moments_of_tail T _ (measurable_sourceSameScaleCount x t)
      (measure_sourceSameScaleCount_ge_le_exp D E hcross x ht)⟩

theorem exists_uniform_sourceSameScaleCount_momentBound (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : AEInterface D E) (p : ℕ) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (t : ℝ), 1 ≤ t →
      (∫ ω, (sourceSameScaleCount (normalizedHeight ω) x t : ℝ)^p ∂D.π) ≤ Cp := by
  obtain ⟨A, c, hA, hc, h⟩ := count_moments D E hcross
  exact ⟨(p.factorial : ℝ) / c ^ p * A, by positivity, fun x t ht => (h x t ht p).2⟩

/-- We dominate each power by an integrable function. At scale zero
we take the constant $36^p$, and at the other scales we take the
$p$-th power of four times the component count. -/
private theorem dyadicEnergy_moments (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : AEInterface D E) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (p : ℕ) (x : Lattice) (j : ℕ),
      Integrable (fun ω => (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p) D.π ∧
      (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p ∂D.π) ≤
        A * B ^ p * (p.factorial : ℝ) := by
  obtain ⟨A, c, hA, hc, h⟩ := count_moments D E hcross
  let B := max 36 (4 / c)
  have hB : 36 ≤ B := le_max_left _ _
  have hB₁ : 1 ≤ B := le_trans (by norm_num : (1 : ℝ) ≤ 36) hB
  refine ⟨1 + A, B, add_pos one_pos hA, hB₁, fun p x j => ?_⟩
  have hfac : 1 ≤ (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  let f (ω : Environment) := (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p
  suffices ∃ g : Environment → ℝ, Integrable g D.π ∧ (∀ ω, f ω ≤ g ω) ∧
      (∫ ω, g ω ∂D.π) ≤ (1 + A) * B ^ p * (p.factorial : ℝ) by
    obtain ⟨g, hg, hle, h⟩ := this
    have hi : Integrable f D.π := by
      apply hg.mono' ((measurable_sourceDyadicEnergy x j).pow_const p).aestronglyMeasurable
      exact ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f ω from
          pow_nonneg (sourceDyadicEnergy_nonneg _ _ _) _)]
        exact hle ω
    exact ⟨hi, (integral_mono hi hg hle).trans h⟩
  cases j with
  | zero =>
    refine ⟨fun _ => (36 : ℝ) ^ p, integrable_const _, fun ω =>
      pow_le_pow_left₀ (sourceDyadicEnergy_nonneg _ _ _)
        (sourceDyadicEnergy_zero_le_thirtySix (normalizedHeight ω) x) p, ?_⟩
    calc
      _ = (36 : ℝ) ^ p := by simp
      _ ≤ B ^ p := pow_le_pow_left₀ (by norm_num) hB p
      _ ≤ B ^ p * (p.factorial : ℝ) := le_mul_of_one_le_right (by positivity) hfac
      _ ≤ (1 + A) * B ^ p * (p.factorial : ℝ) := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hA.le)
  | succ j =>
    have ht : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
    obtain ⟨hi, hcount⟩ := h x _ ht p
    let N (ω : Environment) : ℝ := sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1))
    refine ⟨fun ω => (4 : ℝ) ^ p * N ω ^ p, hi.const_mul _, fun ω => ?_, ?_⟩
    · dsimp only
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sourceDyadicEnergy_nonneg _ _ _)
        (sourceDyadicEnergy_succ_le_four_mul_sourceSameScaleCount (normalizedHeight ω) x j) p
    calc
      _ = (4 : ℝ) ^ p * (∫ ω, N ω ^ p ∂D.π) := integral_const_mul _ _
      _ ≤ (4 : ℝ) ^ p * ((p.factorial : ℝ) / c ^ p * A) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = A * (4 / c) ^ p * (p.factorial : ℝ) := by
        simp only [div_eq_mul_inv, mul_pow, inv_pow]
        ac_rfl
      _ ≤ (1 + A) * B ^ p * (p.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_left zero_le_one)
          (pow_le_pow_left₀ (by positivity) (le_max_right _ _) p)
          (by positivity) (add_nonneg zero_le_one hA.le)) (Nat.cast_nonneg _)

/-- Both constants are uniform in the root, scale, and moment order. -/
theorem exists_uniform_sourceDyadicEnergy_factorial_bound (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : AEInterface D E) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (p : ℕ) (x : Lattice) (j : ℕ),
      (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p ∂D.π) ≤
        A * B ^ p * (p.factorial : ℝ) := by
  obtain ⟨A, B, hA, hB, h⟩ := dyadicEnergy_moments D E hcross
  exact ⟨A, B, hA, hB, fun p x j => (h p x j).2⟩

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
  obtain ⟨_, _, _, _, h⟩ := dyadicEnergy_moments D E hcross
  exact (h p x j).1

end
end SquareIce.TorusLimit.O1AECount
