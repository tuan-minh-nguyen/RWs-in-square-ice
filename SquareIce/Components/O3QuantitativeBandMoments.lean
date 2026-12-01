import SquareIce.Components.ActualNormalizedArbitraryBandMoments

/-!
# Quantitative moment-order dependence for the native interval field

The physical count tail controls all integer moments with one pair of
constants. Combining the factorial count moment with the exact conditional
Rademacher coefficient retains a factorial of order 2p. This is the
moment-order input for celmom and the finite-set maximum in celmax.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

namespace SquareIce.ComponentBandBridge.O3QuantitativeBandMoments

open SquareIce Components InfiniteVolume Environment
open SquareIce.TorusLimit
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open ActualNormalizedArbitraryBandMoments
open ActualNormalizedSourceEnergy ActualNormalizedHigherBandMoments
open CompatibleO1

noncomputable section

/-- One pair of constants bounds the moments at every root, dyadic level
and natural moment order. The exponent is not hidden in an existential
constant depending on p. -/
theorem exists_sourceDyadicEnergy_factorial_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (p : ℕ) (x : Lattice) (j : ℕ),
      (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p ∂D.π) ≤
        A * B ^ p * (p.factorial : ℝ) := by
  let Q := actualComponentCountData D E hcross
  let T₀ := Q.toNatExponentialTail (0 : Lattice) 1 (by norm_num)
    (measurable_sourceSameScaleCount 0 1)
  let a := T₀.exponentialMomentBound
  let b := 36 + 4 / (T₀.c / 2)
  have ha : 0 < a := T₀.exponentialMomentBound_pos
  have hc : 0 < T₀.c / 2 := by linarith [T₀.c_pos]
  have hb36 : 36 ≤ b := by
    dsimp only [b]
    exact le_add_of_nonneg_right (div_nonneg (by norm_num) hc.le)
  have hb4 : 4 / (T₀.c / 2) ≤ b := by
    dsimp only [b]
    linarith
  have hb : 1 ≤ b := by linarith
  refine ⟨1 + a, b, by linarith, hb, ?_⟩
  intro p x j
  have hfac : 1 ≤ (p.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos p
  cases j with
  | zero =>
    have hpoint (ω : Environment) :
        (sourceDyadicEnergy (normalizedHeight ω) x 0) ^ p ≤ (36 : ℝ) ^ p :=
      pow_le_pow_left₀ (sourceDyadicEnergy_nonneg _ _ _)
        (sourceDyadicEnergy_zero_le_thirtySix _ _) p
    calc
      _ ≤ ∫ _ : Environment, (36 : ℝ) ^ p ∂D.π :=
        integral_mono_of_nonneg
          (ae_of_all _ (fun ω => pow_nonneg (sourceDyadicEnergy_nonneg _ _ _) _))
          (integrable_const _) (ae_of_all _ hpoint)
      _ = (36 : ℝ) ^ p := by simp
      _ ≤ b ^ p := pow_le_pow_left₀ (by norm_num) hb36 p
      _ ≤ 1 * (b ^ p * (p.factorial : ℝ)) := by
        rw [one_mul]
        exact le_mul_of_one_le_right (by positivity) hfac
      _ ≤ (1 + a) * (b ^ p * (p.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  | succ j =>
    have ht : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
    let T := Q.toNatExponentialTail x (2 ^ (j + 1)) ht
      (measurable_sourceSameScaleCount x _)
    have hNi : Integrable (fun ω =>
        (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p) D.π :=
      T.integrable_moment p
    have hpoint (ω : Environment) :
        (sourceDyadicEnergy (normalizedHeight ω) x (j + 1)) ^ p ≤
          (4 : ℝ) ^ p *
            (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p := by
      have hh := pow_le_pow_left₀ (sourceDyadicEnergy_nonneg _ _ _)
        (sourceDyadicEnergy_succ_le_four_mul_sourceSameScaleCount
          (normalizedHeight ω) x j) p
      simpa only [mul_pow] using hh
    have hcount :
        (∫ ω, (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p
          ∂D.π) ≤ ((p.factorial : ℝ) / (T₀.c / 2) ^ p) * a := by
      have hh := T.integral_moment_le p
      change (∫ ω, (sourceSameScaleCount (normalizedHeight ω) x
        (2 ^ (j + 1)) : ℝ) ^ p ∂D.π) ≤ T₀.momentBound p at hh
      exact hh
    calc
      _ ≤ ∫ ω, (4 : ℝ) ^ p *
          (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p
          ∂D.π :=
        integral_mono_of_nonneg
          (ae_of_all _ (fun ω => pow_nonneg (sourceDyadicEnergy_nonneg _ _ _) _))
          (hNi.const_mul _) (ae_of_all _ hpoint)
      _ = (4 : ℝ) ^ p * ∫ ω,
          (sourceSameScaleCount (normalizedHeight ω) x (2 ^ (j + 1)) : ℝ) ^ p
          ∂D.π := integral_const_mul _ _
      _ ≤ (4 : ℝ) ^ p * (((p.factorial : ℝ) / (T₀.c / 2) ^ p) * a) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = a * (4 / (T₀.c / 2)) ^ p * (p.factorial : ℝ) := by
        rw [div_pow]
        ring
      _ ≤ a * b ^ p * (p.factorial : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb4 p) ha.le)
          (by positivity)
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity : 0 ≤ b ^ p))
          (by positivity)

/-- The literal arbitrary-radius interval has a single factorial envelope
for every even moment. No sign independence across the native dyadic
levels is asserted. -/
theorem exists_normalizedBandBetween_factorial_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (p : ℕ), 1 ≤ p →
      ∀ R L : ℝ, 1 ≤ R → ∀ x : Lattice,
      (∫ ω, |normalizedBandBetween R L
        (intervalCylinder D (actualOddFiniteField D E hradius) R L x) x ω| ^
          (2 * p) ∂D.π) ≤
        A * (B * (BandMoments.bandJ R L : ℝ)) ^ p *
          ((2 * p).factorial : ℝ) := by
  obtain ⟨A,B,hA,hB,hsource⟩ := exists_sourceDyadicEnergy_factorial_bound D E hcross
  refine ⟨A,B,hA,hB,?_⟩
  intro p hp R L hR x
  have hB0 : 0 ≤ B := by linarith
  have hC : 0 ≤ A * B ^ p * (p.factorial : ℝ) := by positivity
  have h := (integral_normalizedBandBetween_le_of_source_bound
    D E hcross S (actualOddFiniteField D E hradius) hR hp x
    (A * B ^ p * (p.factorial : ℝ)) hC (hsource p)).2
  rw [BandMoments.abs_pow_two_mul]
  have hf := ComponentSigns.factorial_two_mul_cast p (by omega)
  have hfactor : (p.factorial : ℝ) * (ComponentSigns.oddDF p : ℝ) ≤
      ((2 * p).factorial : ℝ) := by
    have htwo : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    calc
      _ = 1 * ((p.factorial : ℝ) * (ComponentSigns.oddDF p : ℝ)) := by ring
      _ ≤ 2 ^ p * ((p.factorial : ℝ) * (ComponentSigns.oddDF p : ℝ)) :=
        mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = _ := by rw [hf]; ring
  calc
    _ ≤ (ComponentSigns.oddDF p : ℝ) *
        (A * B ^ p * (p.factorial : ℝ)) * (BandMoments.bandJ R L : ℝ) ^ p := h
    _ = (A * (B * (BandMoments.bandJ R L : ℝ)) ^ p) *
        ((p.factorial : ℝ) * (ComponentSigns.oddDF p : ℝ)) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfactor (by positivity)

end
end SquareIce.ComponentBandBridge.O3QuantitativeBandMoments
