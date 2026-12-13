import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity

/-!
# Moments of an integer count with an exponential tail

The probabilistic tail is a hypothesis.  The geometric-layer-cake argument,
Tonelli interchange, convergence of the scalar series, integrability and every
integer moment bound are proved below.
-/

open scoped ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory

namespace SquareIce

/-- A measurable nonnegative integer count with a uniform exponential tail.
The tail event is exactly `{m ≤ N}`, matching `P(N_t(x) ≥ m)` in the paper. -/
structure NatExponentialTail (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) where
  N : Ω → ℕ
  measurable_N : Measurable N
  C : ℝ
  c : ℝ
  C_pos : 0 < C
  c_pos : 0 < c
  tail : ∀ m : ℕ, μ {ω | m ≤ N ω} ≤
    ENNReal.ofReal (C * Real.exp (-c * (m : ℝ)))

namespace NatExponentialTail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The exponential scale used below is deliberately halfway to the tail
rate: `exp (c/2) * exp (-c) = exp (-c/2) < 1`. -/
noncomputable def rho (E : NatExponentialTail Ω μ) : ℝ := Real.exp (E.c / 2)

lemma rho_pos (E : NatExponentialTail Ω μ) : 0 < rho E := Real.exp_pos _

lemma one_le_rho (E : NatExponentialTail Ω μ) : 1 ≤ rho E := by
  unfold rho
  exact Real.one_le_exp (by linarith [E.c_pos])

lemma rho_sub_one_nonneg (E : NatExponentialTail Ω μ) : 0 ≤ rho E - 1 := by
  linarith [one_le_rho E]

/-- The real scalar series produced by Tonelli's theorem. It includes the
original tail prefactor `C`. -/
noncomputable def weightedTailSum (E : NatExponentialTail Ω μ) : ℝ :=
  ∑' m : ℕ, E.C * ((rho E) ^ m * Real.exp (-E.c * ((m + 1 : ℕ) : ℝ)))

lemma summable_geometricLayer (E : NatExponentialTail Ω μ) :
    Summable (fun m : ℕ => E.C * ((rho E) ^ m * Real.exp (-E.c * ((m + 1 : ℕ) : ℝ)))) := by
  have hc : -E.c / 2 < 0 := by linarith [E.c_pos]
  have hs : Summable (fun m : ℕ => Real.exp ((m : ℝ) * (-E.c / 2))) :=
    Real.summable_exp_nat_mul_iff.mpr hc
  refine (hs.mul_left (E.C * Real.exp (-E.c))).congr ?_
  intro m
  simp only [mul_assoc]
  congr 1
  symm
  calc
    (rho E) ^ m * Real.exp (-E.c * ((m + 1 : ℕ) : ℝ)) =
        Real.exp ((m : ℝ) * (E.c / 2)) * Real.exp (-E.c * ((m + 1 : ℕ) : ℝ)) := by
      unfold rho
      rw [Real.exp_nat_mul]
    _ = Real.exp (-E.c) * Real.exp ((m : ℝ) * (-E.c / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring

lemma weightedTailSum_nonneg (E : NatExponentialTail Ω μ) : 0 ≤ weightedTailSum E := by
  unfold weightedTailSum
  exact tsum_nonneg (fun m => mul_nonneg E.C_pos.le (mul_nonneg (pow_nonneg (rho_pos E).le _) (Real.exp_pos _).le))

/-- Finite exponential-moment bound; the series is summable by
`summable_geometricLayer`, not merely an `ENNReal` supremum. -/
noncomputable def exponentialMomentBound (E : NatExponentialTail Ω μ) : ℝ :=
  (rho E - 1) * weightedTailSum E + 1

lemma exponentialMomentBound_pos (E : NatExponentialTail Ω μ) :
    0 < exponentialMomentBound E := by
  unfold exponentialMomentBound
  have hprod : 0 ≤ (rho E - 1) * weightedTailSum E :=
    mul_nonneg (rho_sub_one_nonneg E) (weightedTailSum_nonneg E)
  linarith

/-- The finite scalar coefficient coming from `(c n/2)^p / p! ≤ exp(cn/2)`. -/
noncomputable def polynomialFactor (E : NatExponentialTail Ω μ) (p : ℕ) : ℝ :=
  (p.factorial : ℝ) / (E.c / 2) ^ p

lemma polynomialFactor_nonneg (E : NatExponentialTail Ω μ) (p : ℕ) :
    0 ≤ polynomialFactor E p := by
  unfold polynomialFactor
  exact div_nonneg (by positivity) (pow_nonneg (by linarith [E.c_pos]) _)

/-- Explicit finite bound for the `p`-th integer moment. -/
noncomputable def momentBound (E : NatExponentialTail Ω μ) (p : ℕ) : ℝ :=
  polynomialFactor E p * exponentialMomentBound E

lemma momentBound_pos (E : NatExponentialTail Ω μ) (p : ℕ) : 0 < momentBound E p := by
  unfold momentBound polynomialFactor
  have hp : 0 < (p.factorial : ℝ) / (E.c / 2) ^ p :=
    div_pos (by exact_mod_cast p.factorial_pos) (pow_pos (by linarith [E.c_pos]) _)
  exact mul_pos hp (exponentialMomentBound_pos E)

end NatExponentialTail
end SquareIce


namespace SquareIce.NatExponentialTail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def rhoENN (E : NatExponentialTail Ω μ) : ℝ≥0∞ := ENNReal.ofReal (rho E)
noncomputable def incrementENN (E : NatExponentialTail Ω μ) : ℝ≥0∞ := ENNReal.ofReal (rho E - 1)

lemma increment_add_one (E : NatExponentialTail Ω μ) :
    incrementENN E + 1 = rhoENN E := by
  unfold incrementENN rhoENN
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (rho_sub_one_nonneg E) (by norm_num)]
  congr 1
  ring

/-- The disjoint layers in the finite geometric telescoping identity. -/
noncomputable def layerTerm (E : NatExponentialTail Ω μ) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if m < E.N ω then (rhoENN E) ^ m else 0

lemma measurable_layerTerm (E : NatExponentialTail Ω μ) (m : ℕ) :
    Measurable (layerTerm E m) := by
  unfold layerTerm
  exact Measurable.ite (measurableSet_lt measurable_const E.measurable_N)
    measurable_const measurable_const

lemma lintegral_layerTerm (E : NatExponentialTail Ω μ) (m : ℕ) :
    ∫⁻ ω, layerTerm E m ω ∂μ = (rhoENN E) ^ m * μ {ω | m < E.N ω} := by
  have hs : MeasurableSet {ω | m < E.N ω} :=
    measurableSet_lt measurable_const E.measurable_N
  simpa only [layerTerm, Set.indicator_apply, Set.mem_ofPred_eq] using
    (lintegral_indicator_const (μ := μ) hs ((rhoENN E) ^ m))

lemma layerTerm_lintegral_le (E : NatExponentialTail Ω μ) (m : ℕ) :
    ∫⁻ ω, layerTerm E m ω ∂μ ≤
      ENNReal.ofReal (E.C * ((rho E) ^ m * Real.exp (-E.c * ((m + 1 : ℕ) : ℝ)))) := by
  have hset : {ω | m < E.N ω} = {ω | m + 1 ≤ E.N ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    omega
  calc
    ∫⁻ ω, layerTerm E m ω ∂μ = (rhoENN E) ^ m * μ {ω | m < E.N ω} :=
      lintegral_layerTerm E m
    _ = (rhoENN E) ^ m * μ {ω | m + 1 ≤ E.N ω} := by rw [hset]
    _ ≤ (rhoENN E) ^ m * ENNReal.ofReal (E.C * Real.exp (-E.c * ((m + 1 : ℕ) : ℝ))) :=
      by
        gcongr
        exact E.tail (m + 1)
    _ = ENNReal.ofReal (E.C * ((rho E) ^ m * Real.exp (-E.c * ((m + 1 : ℕ) : ℝ)))) := by
      rw [ENNReal.ofReal_mul E.C_pos.le]
      rw [ENNReal.ofReal_mul E.C_pos.le]
      rw [ENNReal.ofReal_mul (pow_nonneg (rho_pos E).le _)]
      rw [ENNReal.ofReal_pow (rho_pos E).le]
      unfold rhoENN
      ring

/-- Finite geometric telescoping, written with a countably infinite sum whose
terms vanish outside `range N`. -/
lemma rho_pow_eq_layerSum (E : NatExponentialTail Ω μ) (ω : Ω) :
    (rhoENN E) ^ (E.N ω) = incrementENN E * (∑' m, layerTerm E m ω) + 1 := by
  have hgeom := geom_sum_mul_add (incrementENN E) (E.N ω)
  have hseries : (∑' m, layerTerm E m ω) =
      ∑ m ∈ Finset.range (E.N ω), (incrementENN E + 1) ^ m := by
    calc
      (∑' m, layerTerm E m ω) = ∑ m ∈ Finset.range (E.N ω), layerTerm E m ω := by
        apply tsum_eq_sum (f := fun m => layerTerm E m ω)
        intro b hb
        have hnot : ¬b < E.N ω := by simpa using hb
        simp [layerTerm, hnot]
      _ = ∑ m ∈ Finset.range (E.N ω), (incrementENN E + 1) ^ m := by
        apply Finset.sum_congr rfl
        intro m hm
        simp only [layerTerm, if_pos (Finset.mem_range.mp hm), increment_add_one]
  calc
    (rhoENN E) ^ (E.N ω) = (incrementENN E + 1) ^ (E.N ω) := by rw [increment_add_one]
    _ = (∑ m ∈ Finset.range (E.N ω), (incrementENN E + 1) ^ m) * incrementENN E + 1 :=
      hgeom.symm
    _ = incrementENN E * (∑' m, layerTerm E m ω) + 1 := by
      rw [hseries]
      ac_rfl

lemma exponentialMomentBound_eq_ofReal_sum (E : NatExponentialTail Ω μ) :
    ENNReal.ofReal (exponentialMomentBound E) =
      incrementENN E * (∑' m, ENNReal.ofReal
        (E.C * ((rho E) ^ m * Real.exp (-E.c * ((m + 1 : ℕ) : ℝ))))) + 1 := by
  have hnonneg : ∀ m : ℕ, 0 ≤ E.C *
      ((rho E) ^ m * Real.exp (-E.c * ((m + 1 : ℕ) : ℝ))) := fun m =>
    mul_nonneg E.C_pos.le (mul_nonneg (pow_nonneg (rho_pos E).le _) (Real.exp_pos _).le)
  have hsum := ENNReal.ofReal_tsum_of_nonneg hnonneg (summable_geometricLayer E)
  have hsum' : ENNReal.ofReal (weightedTailSum E) = ∑' m, ENNReal.ofReal
      (E.C * ((rho E) ^ m * Real.exp (-E.c * ((m + 1 : ℕ) : ℝ)))) := hsum
  unfold exponentialMomentBound incrementENN
  rw [ENNReal.ofReal_add (mul_nonneg (rho_sub_one_nonneg E) (weightedTailSum_nonneg E)) (by norm_num)]
  rw [ENNReal.ofReal_mul (rho_sub_one_nonneg E)]
  rw [hsum']
  simp only [ENNReal.ofReal_one]

/-- Tonelli's theorem and the tail hypothesis give a finite exponential
moment. No independence or domination by a fixed random variable is used. -/
theorem lintegral_rho_pow_le (E : NatExponentialTail Ω μ) [IsProbabilityMeasure μ] :
    ∫⁻ ω, (rhoENN E) ^ (E.N ω) ∂μ ≤ ENNReal.ofReal (exponentialMomentBound E) := by
  calc
    ∫⁻ ω, (rhoENN E) ^ (E.N ω) ∂μ =
        ∫⁻ ω, (incrementENN E * (∑' m, layerTerm E m ω) + 1) ∂μ := by
      apply lintegral_congr
      intro ω
      exact rho_pow_eq_layerSum E ω
    _ = (∫⁻ ω, incrementENN E * (∑' m, layerTerm E m ω) ∂μ) + ∫⁻ _ω : Ω, 1 ∂μ :=
      lintegral_add_right _ measurable_const
    _ = incrementENN E * (∫⁻ ω, ∑' m, layerTerm E m ω ∂μ) + 1 := by
      rw [lintegral_const_mul _ (Measurable.tsum (measurable_layerTerm E))]
      simp [measure_univ]
    _ = incrementENN E * (∑' m, ∫⁻ ω, layerTerm E m ω ∂μ) + 1 := by
      rw [lintegral_tsum (fun m => (measurable_layerTerm E m).aemeasurable)]
    _ ≤ incrementENN E * (∑' m, ENNReal.ofReal
        (E.C * ((rho E) ^ m * Real.exp (-E.c * ((m + 1 : ℕ) : ℝ))))) + 1 := by
      gcongr
      exact layerTerm_lintegral_le E m
    _ = ENNReal.ofReal (exponentialMomentBound E) := by
      rw [exponentialMomentBound_eq_ofReal_sum]

end SquareIce.NatExponentialTail


namespace SquareIce.NatExponentialTail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The polynomial loss is obtained from one term of the exponential series,
not from a limiting or asymptotic assertion. -/
lemma natCast_pow_le (E : NatExponentialTail Ω μ) (n : ℕ) (p : ℕ) :
    (n : ℝ) ^ p ≤ polynomialFactor E p * (rho E) ^ n := by
  let a := E.c / 2
  have ha : 0 < a := by dsimp [a]; linarith [E.c_pos]
  have hfac : 0 < (p.factorial : ℝ) := by exact_mod_cast p.factorial_pos
  have hbase := Real.pow_div_factorial_le_exp (a * (n : ℝ))
    (mul_nonneg ha.le (Nat.cast_nonneg _)) p
  have hexp : Real.exp (a * (n : ℝ)) = (rho E) ^ n := by
    calc
      Real.exp (a * (n : ℝ)) = Real.exp ((n : ℝ) * a) := by congr 1; ring
      _ = (Real.exp a) ^ n := Real.exp_nat_mul a n
      _ = (rho E) ^ n := by rfl
  rw [hexp] at hbase
  have hmul := mul_le_mul_of_nonneg_left hbase (polynomialFactor_nonneg E p)
  calc
    (n : ℝ) ^ p = polynomialFactor E p * ((a * (n : ℝ)) ^ p / (p.factorial : ℝ)) := by
      unfold polynomialFactor
      dsimp [a]
      have ha_pow : (E.c / 2) ^ p ≠ 0 := (pow_pos ha p).ne'
      have hfac_ne : (p.factorial : ℝ) ≠ 0 := hfac.ne'
      rw [mul_pow]
      field_simp
    _ ≤ polynomialFactor E p * (rho E) ^ n := hmul

/-- Every integer moment is bounded by the explicit finite constant
`momentBound E p`. The proof is a pointwise comparison followed by the already
proved exponential-moment estimate. -/
theorem lintegral_ofReal_moment_le (E : NatExponentialTail Ω μ)
    [IsProbabilityMeasure μ] (p : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((E.N ω : ℝ) ^ p) ∂μ ≤
      ENNReal.ofReal (momentBound E p) := by
  calc
    ∫⁻ ω, ENNReal.ofReal ((E.N ω : ℝ) ^ p) ∂μ ≤
        ∫⁻ ω, ENNReal.ofReal (polynomialFactor E p * (rho E) ^ (E.N ω)) ∂μ := by
      apply lintegral_mono
      intro ω
      exact ENNReal.ofReal_le_ofReal (natCast_pow_le E (E.N ω) p)
    _ = ENNReal.ofReal (polynomialFactor E p) * ∫⁻ ω, (rhoENN E) ^ (E.N ω) ∂μ := by
      simp_rw [ENNReal.ofReal_mul (polynomialFactor_nonneg E p),
        ENNReal.ofReal_pow (rho_pos E).le]
      exact lintegral_const_mul _ (measurable_const.pow E.measurable_N)
    _ ≤ ENNReal.ofReal (polynomialFactor E p) *
        ENNReal.ofReal (exponentialMomentBound E) := by
      gcongr
      exact lintegral_rho_pow_le E
    _ = ENNReal.ofReal (momentBound E p) := by
      unfold momentBound
      rw [ENNReal.ofReal_mul (polynomialFactor_nonneg E p)]

/-- The same moment bound with the natural `ℕ → ℝ≥0∞` coercion. -/
theorem lintegral_natCast_moment_le (E : NatExponentialTail Ω μ)
    [IsProbabilityMeasure μ] (p : ℕ) :
    ∫⁻ ω, (E.N ω : ℝ≥0∞) ^ p ∂μ ≤ ENNReal.ofReal (momentBound E p) := by
  convert lintegral_ofReal_moment_le E p using 1
  apply lintegral_congr
  intro ω
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

lemma measurable_real_moment (E : NatExponentialTail Ω μ) (p : ℕ) :
    Measurable (fun ω => (E.N ω : ℝ) ^ p) := by
  exact (MeasurableEmbedding.natCast.measurable.comp E.measurable_N).pow_const p

/-- In particular, every integer moment is Bochner integrable. -/
theorem integrable_moment (E : NatExponentialTail Ω μ)
    [IsProbabilityMeasure μ] (p : ℕ) : Integrable (fun ω => (E.N ω : ℝ) ^ p) μ := by
  have hnonneg : 0 ≤ᵐ[μ] (fun ω => (E.N ω : ℝ) ^ p) :=
    Filter.Eventually.of_forall (fun ω => by positivity)
  refine ⟨(measurable_real_moment E p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnonneg]
  exact lt_of_le_of_lt (lintegral_ofReal_moment_le E p) ENNReal.ofReal_lt_top

/-- The ordinary real expectation form of `eq:same.scale.moment.bound`. -/
theorem integral_moment_le (E : NatExponentialTail Ω μ)
    [IsProbabilityMeasure μ] (p : ℕ) :
    ∫ ω, (E.N ω : ℝ) ^ p ∂μ ≤ momentBound E p := by
  have hnonneg : 0 ≤ᵐ[μ] (fun ω => (E.N ω : ℝ) ^ p) :=
    Filter.Eventually.of_forall (fun ω => by positivity)
  have hlin := lintegral_ofReal_moment_le E p
  have htop : ∫⁻ ω, ENNReal.ofReal ((E.N ω : ℝ) ^ p) ∂μ < ⊤ :=
    lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg
    (measurable_real_moment E p).aestronglyMeasurable]
  have hreal := (ENNReal.toReal_le_toReal htop.ne ENNReal.ofReal_ne_top).2 hlin
  simpa [ENNReal.toReal_ofReal (momentBound_pos E p).le] using hreal

end SquareIce.NatExponentialTail
