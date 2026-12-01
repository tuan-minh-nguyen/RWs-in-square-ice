import SquareIce.Components.ActualNormalizedArbitraryBandMoments
import SquareIce.InfiniteVolume.NativeAbsoluteBandKhintchineRate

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
open SquareIce.InfiniteVolume.NativeAbsoluteBandKhintchineRate
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

private lemma componentCountData_toNatExponentialTail_momentBound_eq
    {Ω V X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Q : ComponentCountData Ω V X μ) [IsProbabilityMeasure μ]
    (x₀ x : X) (t₀ t : ℝ) (ht₀ : 1 ≤ t₀) (ht : 1 ≤ t)
    (hmeas₀ : Measurable (fun ω => Q.N ω x₀ t₀))
    (hmeas : Measurable (fun ω => Q.N ω x t)) (p : ℕ) :
    (Q.toNatExponentialTail x t ht hmeas).momentBound p =
      (Q.toNatExponentialTail x₀ t₀ ht₀ hmeas₀).momentBound p := rfl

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
      have heq : T.momentBound p = T₀.momentBound p :=
        componentCountData_toNatExponentialTail_momentBound_eq
          Q 0 x 1 (2 ^ (j + 1)) (by norm_num) ht
          (measurable_sourceSameScaleCount 0 1)
          (measurable_sourceSameScaleCount x _) p
      rw [heq] at hh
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
        rw [div_pow (4 : ℝ) (T₀.c / 2) p]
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
    D E hcross S (actualOddFiniteField D E hradius) (R := R) (L := L) hR hp x
    (A * B ^ p * (p.factorial : ℝ)) hC (hsource p)).2
  simp only [BandMoments.abs_pow_two_mul]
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


/-- The same uniform factorial dependence for the complete cumulative height,
including its deterministic level-zero contribution. -/
theorem exists_cumulativeOriginalNormalizedValue_factorial_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (p : ℕ), 1 ≤ p →
      ∀ (N : ℕ) (x : Lattice),
      (∫ ω, cumulativeOriginalNormalizedValue D
        (actualOddFiniteField D E hradius) N x ω ^ (2 * p) ∂D.π) ≤
        A * (B * (N + 1 : ℝ)) ^ p * ((2 * p).factorial : ℝ) := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨A,B,hA,hB,hband⟩ :=
    exists_normalizedBandBetween_factorial_bound D E hradius hcross S
  refine ⟨A+1,8*B,by linarith,by linarith,?_⟩
  intro p hp N x
  let Y : Environment → ℝ := fun ω => normalizedBandBetween 1 ((2 : ℝ) ^ N)
    (intervalCylinder D hfinite 1 ((2 : ℝ) ^ N) x) x ω
  let Z : Environment → ℝ := fun ω => AEActualBandData.normalizedValue
    (AEActualBandData.dyadicBand D hfinite 0) x ω
  let F : ℝ := ((2*p).factorial : ℝ)
  let T : ℝ := 2 * B * (N+1 : ℝ)
  have hF : 1 ≤ F := by
    dsimp only [F]
    exact_mod_cast Nat.factorial_pos (2*p)
  have hN : (1 : ℝ) ≤ N+1 := by
    linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
  have hT : 1 ≤ T := by
    dsimp only [T]
    nlinarith [mul_nonneg (show 0 ≤ B-1 by linarith)
      (show 0 ≤ (N+1 : ℝ)-1 by linarith)]
  have hY : Integrable (fun ω => Y ω ^ (2*p)) D.π :=
    integrable_normalizedBandBetween_pow_two_mul D 1 ((2 : ℝ)^N)
      (intervalCylinder D hfinite 1 ((2 : ℝ)^N) x) x p
  have hZ : Integrable (fun ω => Z ω ^ (2*p)) D.π :=
    integrable_originalNormalizedValue_pow D hfinite 0 (2*p) x
  have hYb : (∫ ω, Y ω ^ (2*p) ∂D.π) ≤ A * T ^ p * F := by
    have h := hband p hp 1 ((2 : ℝ)^N) (by norm_num) x
    simp only [BandMoments.abs_pow_two_mul, bandJ_one_pow] at h
    have hb : B * (N+2 : ℝ) ≤ T := by
      dsimp only [T]
      nlinarith [mul_nonneg (show 0 ≤ B by linarith)
        (show 0 ≤ (N : ℝ) by positivity)]
    calc
      _ ≤ A * (B * (N+2 : ℝ)) ^ p * F := by
        simpa only [Y,F,hfinite,Nat.cast_add,Nat.cast_ofNat] using h
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb p) hA.le)
        (by linarith)
  have hZb : (∫ ω, Z ω ^ (2*p) ∂D.π) ≤ 1 := by
    have hpoint (ω : Environment) : Z ω ^ (2*p) ≤ 1 := by
      have ha := AEActualBandData.abs_normalizedValue_le_sameScaleValueBound
        (AEActualBandData.dyadicBand D hfinite 0) x ω
      rw [dyadicBand_sameScaleValueBound_zero] at ha
      have hh := pow_le_pow_left₀ (abs_nonneg (Z ω)) ha (2*p)
      rw [BandMoments.abs_pow_two_mul, one_pow] at hh
      exact hh
    calc
      _ ≤ ∫ _ : Environment, (1 : ℝ) ∂D.π :=
        integral_mono hZ (integrable_const 1) hpoint
      _ = 1 := by simp
  have hpoint (ω : Environment) :
      (Y ω + Z ω) ^ (2*p) ≤ (4:ℝ)^p * (Y ω ^ (2*p) + Z ω ^ (2*p)) := by
    have h := (pow_le_pow_left₀ (abs_nonneg (Y ω + Z ω))
      (abs_add_le (Y ω) (Z ω)) (2*p)).trans
        (add_pow_le (abs_nonneg (Y ω)) (abs_nonneg (Z ω)) (2*p))
    simp only [BandMoments.abs_pow_two_mul] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right
    · calc
        (2:ℝ)^(2*p-1) ≤ (2:ℝ)^(2*p) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        _ = (4:ℝ)^p := by rw [pow_mul]; norm_num
    · exact add_nonneg (Even.pow_nonneg ⟨p, by omega⟩ _)
        (Even.pow_nonneg ⟨p, by omega⟩ _)
  have hmeas : Measurable (fun ω => (Y ω + Z ω) ^ (2*p)) := by
    exact ((measurable_normalizedBandBetween 1 ((2:ℝ)^N)
      (intervalCylinder D hfinite 1 ((2:ℝ)^N) x) x).add
      (AEActualBandData.measurable_normalizedValue
        (AEActualBandData.dyadicBand D hfinite 0) x)).pow_const _
  have hsum : Integrable (fun ω => (Y ω + Z ω) ^ (2*p)) D.π := by
    apply ((hY.add hZ).const_mul ((4:ℝ)^p)).mono' hmeas.aestronglyMeasurable
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_pow, BandMoments.abs_pow_two_mul]
    exact hpoint ω
  have h1 : 1 ≤ T ^ p * F :=
    calc
      1 ≤ T ^ p := one_le_pow₀ hT
      _ ≤ T ^ p * F := le_mul_of_one_le_right (by positivity) hF
  calc
    _ = ∫ ω, (Y ω + Z ω) ^ (2*p) ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => congrArg (fun t : ℝ => t ^ (2*p))
        (cumulativeOriginalNormalizedValue_eq_interval_add_zero D hfinite N x ω))
    _ ≤ ∫ ω, (4:ℝ)^p * (Y ω ^ (2*p) + Z ω ^ (2*p)) ∂D.π :=
      integral_mono hsum ((hY.add hZ).const_mul _) hpoint
    _ = (4:ℝ)^p * ((∫ ω, Y ω ^ (2*p) ∂D.π) + (∫ ω, Z ω ^ (2*p) ∂D.π)) := by
      rw [integral_const_mul, integral_add hY hZ]
    _ ≤ (4:ℝ)^p * (A * T ^ p * F + T ^ p * F) :=
      mul_le_mul_of_nonneg_left (add_le_add hYb (hZb.trans h1)) (by positivity)
    _ = (A + 1) * ((2 : ℝ) ^ p * (4 : ℝ) ^ p) * B ^ p *
        (N + 1 : ℝ) ^ p * F := by
      dsimp only [T]
      simp only [mul_pow]
      ring
    _ = _ := by
      have hpow : (2 : ℝ) ^ p * 4 ^ p = 8 ^ p := by
        rw [← mul_pow]
        norm_num
      rw [hpow]
      dsimp only [F]
      simp only [mul_pow]
      ring

end
end SquareIce.ComponentBandBridge.O3QuantitativeBandMoments
