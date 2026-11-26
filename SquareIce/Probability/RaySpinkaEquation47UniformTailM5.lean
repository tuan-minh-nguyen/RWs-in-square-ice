import SquareIce.Probability.RaySpinkaEquation47MGFSumM5

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.Equation47M5

noncomputable section

/-- Prepend an artificial zero to a natural-valued loss process.  The real
increments at positive times are exactly the supplied process. -/
def shiftedLoss {Ω : Type*} (Δ : ℕ → Ω → ℕ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | i + 1, ω => (Δ i ω : ℝ)

/-- The corresponding cap sequence, with cap one for the artificial zero. -/
def shiftedCap (K : ℝ) : ℕ → ℝ
  | 0 => 1
  | _ + 1 => K

lemma shiftedLoss_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {Δ : ℕ → Ω → ℕ}
    (hΔ : ∀ i, StronglyMeasurable[ℱ (i + 1)] (fun ω => (Δ i ω : ℝ))) :
    StronglyAdapted ℱ (shiftedLoss Δ) := by
  intro i
  cases i with
  | zero => exact stronglyMeasurable_const
  | succ i => exact hΔ i

lemma sum_range_shiftedLoss {Ω : Type*} (Δ : ℕ → Ω → ℕ) (m : ℕ) (ω : Ω) :
    (∑ i ∈ Finset.range (m + 1), shiftedLoss Δ i ω) =
      ∑ i ∈ Finset.range m, (Δ i ω : ℝ) := by
  induction m with
  | zero => simp [shiftedLoss]
  | succ m ih =>
    calc
      (∑ i ∈ Finset.range (m + 2), shiftedLoss Δ i ω) =
          (∑ i ∈ Finset.range (m + 1), shiftedLoss Δ i ω) + shiftedLoss Δ (m + 1) ω :=
        Finset.sum_range_succ _ _
      _ = (∑ i ∈ Finset.range m, (Δ i ω : ℝ)) + (Δ m ω : ℝ) := by rw [ih]; rfl
      _ = ∑ i ∈ Finset.range (m + 1), (Δ i ω : ℝ) := (Finset.sum_range_succ _ _).symm


lemma prod_range_shiftedCap (K : ℝ) (m : ℕ) :
    (∏ i ∈ Finset.range (m + 1), shiftedCap K i) = K ^ m := by
  induction m with
  | zero => simp [shiftedCap]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    rfl

/-- The general uniform decrement estimate.  Every genuine increment is
conditioned on the preceding history; the artificial time-zero zero has cap
one.  No stationarity, independence, or bounded-state assumption is used. -/
theorem measureReal_sum_loss_le_exp_mul_pow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Δ : ℕ → Ω → ℕ} {lam K : ℝ}
    (hΔ : ∀ i, StronglyMeasurable[ℱ (i + 1)] (fun ω => (Δ i ω : ℝ)))
    (hcond : ∀ i, HasCondMGFBound (ℱ i) (ℱ.le i)
      (fun ω => (Δ i ω : ℝ)) lam K μ)
    (r : ℝ) (hlam : 0 < lam) (m : ℕ) :
    μ.real {ω | r ≤ ∑ i ∈ Finset.range m, (Δ i ω : ℝ)} ≤
      Real.exp (-lam * r) * K ^ m := by
  have hzero : HasMGFBound (shiftedLoss Δ 0) lam (shiftedCap K 0) μ := by
    change HasMGFBound (fun _ : Ω => (0 : ℝ)) lam 1 μ
    exact HasMGFBound.zero
  have h := HasMGFBound.measureReal_sum_ge_le_of_hasCondMGFBound
    (Y := shiftedLoss Δ) (b := shiftedCap K)
    (shiftedLoss_stronglyAdapted hΔ) hzero (m + 1)
    (fun i _ => by
      change HasCondMGFBound (ℱ i) (ℱ.le i) (fun ω => (Δ i ω : ℝ)) lam K μ
      exact hcond i) r hlam
  simp_rw [sum_range_shiftedLoss, prod_range_shiftedCap] at h
  exact h

/-- If at most `q * r` increments have cap `K`, the Chernoff bound has the
explicit exponent `lam - q * log K`. -/
lemma exp_neg_mul_pow_le_exp_of_nat_le
    {lam K q r : ℝ} {m : ℕ} (hK : 1 ≤ K) (hm : (m : ℝ) ≤ q * r) :
    Real.exp (-lam * r) * K ^ m ≤
      Real.exp (-(lam - q * Real.log K) * r) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hpow : K ^ m = Real.exp ((m : ℝ) * Real.log K) := by
    calc
      K ^ m = (Real.exp (Real.log K)) ^ m := by rw [Real.exp_log hK0]
      _ = Real.exp ((m : ℝ) * Real.log K) := (Real.exp_nat_mul _ _).symm
  have hmlin : (m : ℝ) * Real.log K ≤ (q * r) * Real.log K :=
    mul_le_mul_of_nonneg_right hm (Real.log_nonneg hK)
  calc
    Real.exp (-lam * r) * K ^ m =
        Real.exp (-lam * r + (m : ℝ) * Real.log K) := by
      rw [hpow, ← Real.exp_add]
    _ ≤ Real.exp (-(lam - q * Real.log K) * r) := by
      apply Real.exp_le_exp.mpr
      nlinarith

/-- Uniform-loss Chernoff estimate in explicit decrement form. -/
theorem measureReal_sum_loss_le_exp_of_nat_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Δ : ℕ → Ω → ℕ} {lam K q r : ℝ} {m : ℕ}
    (hΔ : ∀ i, StronglyMeasurable[ℱ (i + 1)] (fun ω => (Δ i ω : ℝ)))
    (hcond : ∀ i, HasCondMGFBound (ℱ i) (ℱ.le i)
      (fun ω => (Δ i ω : ℝ)) lam K μ)
    (hK : 1 ≤ K) (hlam : 0 < lam) (hm : (m : ℝ) ≤ q * r) :
    μ.real {ω | r ≤ ∑ i ∈ Finset.range m, (Δ i ω : ℝ)} ≤
      Real.exp (-(lam - q * Real.log K) * r) := by
  exact (measureReal_sum_loss_le_exp_mul_pow hΔ hcond r hlam m).trans
    (exp_neg_mul_pow_le_exp_of_nat_le hK hm)

end

end SquareIce.RaySpinka.Equation47M5
