import SquareIce.Analysis.Reversible.ReversibleHeightResolvent

/-!
# Explicit finite paths for the reversible nearest-neighbor walk

The time-`n` path space is `Fin n → Axis × Bool`.  Each path has four equally
weighted unit steps and an explicit endpoint on `Lattice`.  All operator
identities below are finite-sum calculations; no independence or spectral
measure hypothesis is introduced.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.Analysis.ReversibleHeightResolvent.SimpleWalk

open SquareIce SquareIce.InfiniteVolume
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.ReversibleHeightResolvent

noncomputable section

/-- One of the four signed nearest-neighbor steps. -/
def walkStep (d : Axis × Bool) : Lattice :=
  if d.2 then step d.1 else -step d.1

/-- Endpoint of an explicit finite nearest-neighbor path. -/
def walkEndpoint {n : ℕ} (p : Fin n → Axis × Bool) : Lattice :=
  ∑ k, walkStep (p k)

/-- Unnormalized finite-path sum in an arbitrary additive commutative group. -/
def walkSum {A : Type*} [AddCommGroup A] (F : Lattice → A) (n : ℕ) : A :=
  ∑ p : Fin n → Axis × Bool, F (walkEndpoint p)

@[simp] lemma walkEndpoint_zero (p : Fin 0 → Axis × Bool) : walkEndpoint p = 0 := by
  simp [walkEndpoint]

lemma walkEndpoint_cons {n : ℕ} (d : Axis × Bool) (p : Fin n → Axis × Bool) :
    walkEndpoint (Fin.cons d p) = walkStep d + walkEndpoint p := by
  simp [walkEndpoint, Fin.sum_univ_succ]

@[simp] lemma walkSum_zero {A : Type*} [AddCommGroup A] (F : Lattice → A) :
    walkSum F 0 = F 0 := by
  simp [walkSum]

/-- Reindexing by the first step and the remaining path gives the exact
finite-path recurrence. -/
lemma walkSum_succ {A : Type*} [AddCommGroup A] (F : Lattice → A) (n : ℕ) :
    walkSum F (n + 1) = ∑ d : Axis × Bool,
      walkSum (fun z => F (walkStep d + z)) n := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Axis × Bool)
  calc
    walkSum F (n + 1) = ∑ q : (Axis × Bool) × (Fin n → Axis × Bool),
        F (walkEndpoint (e q)) := by
      exact (e.sum_comp (fun p => F (walkEndpoint p))).symm
    _ = ∑ d : Axis × Bool, ∑ p : Fin n → Axis × Bool,
        F (walkEndpoint (e (d, p))) := Fintype.sum_prod_type _
    _ = ∑ d : Axis × Bool, walkSum (fun z => F (walkStep d + z)) n := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro p hp
      change F (walkEndpoint (Fin.cons d p)) = F (walkStep d + walkEndpoint p)
      rw [walkEndpoint_cons]

/-- Sum over the four signed steps in the same axis-then-sign order used by
`latticeAverage`. -/
lemma sum_walkDirections {A : Type*} [AddCommGroup A] (G : Axis × Bool → A) :
    (∑ d : Axis × Bool, G d) = ∑ i : Axis, (G (i, true) + G (i, false)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  exact Fintype.sum_bool _

/-- Uniform finite-path expectation of a real observable. -/
noncomputable def walkExpectation (F : Lattice → ℝ) (n : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ n * walkSum F n

@[simp] lemma walkExpectation_zero (F : Lattice → ℝ) :
    walkExpectation F 0 = F 0 := by
  simp [walkExpectation]

/-- The finite-path expectation satisfies the one-step convolution recurrence. -/
lemma walkExpectation_succ (F : Lattice → ℝ) (n : ℕ) :
    walkExpectation F (n + 1) = (1 / 4 : ℝ) * ∑ d : Axis × Bool,
      walkExpectation (fun z => F (walkStep d + z)) n := by
  simp only [walkExpectation]
  rw [walkSum_succ, pow_succ]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  ring

/-- Uniform finite-path average in a complex normed vector space. -/
noncomputable def walkVectorAverage {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (F : Lattice → E) (n : ℕ) : E :=
  (1 / 4 : ℂ) ^ n • walkSum F n

@[simp] lemma walkVectorAverage_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (F : Lattice → E) :
    walkVectorAverage F 0 = F 0 := by
  simp [walkVectorAverage]

/-- Vector-valued form of the same finite-path recurrence. -/
lemma walkVectorAverage_succ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (F : Lattice → E) (n : ℕ) :
    walkVectorAverage F (n + 1) = (1 / 4 : ℂ) • ∑ d : Axis × Bool,
      walkVectorAverage (fun z => F (walkStep d + z)) n := by
  simp only [walkVectorAverage]
  rw [walkSum_succ, pow_succ]
  simp_rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  module


/-- Translation commutes with the finite-path average of vectors in `D.H`. -/
lemma walkVectorAverage_translate (D : StationaryModel) (w : Lattice)
    (F : Lattice → D.H) (n : ℕ) :
    walkVectorAverage (fun z => D.translateL w (F z)) n =
      D.translateL w (walkVectorAverage F n) := by
  simp only [walkVectorAverage, walkSum, map_sum, map_smul]

/-- One-step operator form of the path recurrence for translated observables. -/
lemma walkVectorAverage_translation_succ (D : StationaryModel) (f : D.H) (n : ℕ) :
    walkVectorAverage (fun z => D.translateL z f) (n + 1) =
      latticeAverage D (walkVectorAverage (fun z => D.translateL z f) n) := by
  rw [walkVectorAverage_succ, latticeAverage_apply, sum_walkDirections]
  simp only [one_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hplus : walkVectorAverage
      (fun z => D.translateL (walkStep (i, true) + z) f) n =
        D.translateL (step i) (walkVectorAverage (fun z => D.translateL z f) n) := by
    rw [show walkStep (i, true) = step i by rfl]
    rw [← walkVectorAverage_translate]
    apply congrArg (fun G : Lattice → D.H => walkVectorAverage G n)
    funext z
    rw [D.translateL_apply_translateL]
  have hminus : walkVectorAverage
      (fun z => D.translateL (walkStep (i, false) + z) f) n =
        D.translateL (-step i) (walkVectorAverage (fun z => D.translateL z f) n) := by
    rw [show walkStep (i, false) = -step i by rfl]
    rw [← walkVectorAverage_translate]
    apply congrArg (fun G : Lattice → D.H => walkVectorAverage G n)
    funext z
    rw [D.translateL_apply_translateL]
  rw [hplus, hminus]

/-- The `n`-th power of the canonical lattice average is the uniform average
of translations over all explicit `n`-step nearest-neighbor paths. -/
theorem latticeAverage_pow_eq_walkVectorAverage
    (D : StationaryModel) (f : D.H) (n : ℕ) :
    (latticeAverage D ^ n) f = walkVectorAverage (fun z => D.translateL z f) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ']
      change latticeAverage D ((latticeAverage D ^ n) f) = _
      rw [ih, walkVectorAverage_translation_succ]

/-- Real inner product against a finite-path average is the corresponding
real expectation. -/
lemma re_inner_walkVectorAverage {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f : E) (F : Lattice → E) (n : ℕ) :
    re ⟪f, walkVectorAverage F n⟫_ℂ =
      walkExpectation (fun z => re ⟪f, F z⟫_ℂ) n := by
  simp only [walkVectorAverage, walkExpectation, inner_smul_right]
  change re ((1 / 4 : ℂ) ^ n * (innerSL ℂ f) (walkSum F n)) = _
  rw [walkSum]
  rw [map_sum (innerSL ℂ f) (fun p => F (walkEndpoint p)) Finset.univ]
  have hreal (z : ℂ) : re ((1 / 4 : ℂ) ^ n * z) = (1 / 4 : ℝ) ^ n * re z := by
    rw [show (1 / 4 : ℂ) = (((1 / 4 : ℝ) : ℂ)) by norm_num]
    rw [← Complex.ofReal_pow]
    exact RCLike.re_ofReal_mul _ _
  rw [hreal]
  exact congrArg ((1 / 4 : ℝ) ^ n * ·)
    (map_sum Complex.reCLM (fun p => ⟪f, F (walkEndpoint p)⟫_ℂ) Finset.univ)

/-- Real covariance of the `n`-step resolvent operator is the explicit
finite-path expectation of the one-step translated covariance. -/
theorem re_inner_latticeAverage_pow_eq_walkExpectation
    (D : StationaryModel) (f : D.H) (n : ℕ) :
    re ⟪f, (latticeAverage D ^ n) f⟫_ℂ =
      walkExpectation (fun z => re ⟪f, D.translateL z f⟫_ℂ) n := by
  rw [latticeAverage_pow_eq_walkVectorAverage, re_inner_walkVectorAverage]

/-- The path-space cardinality is exactly `4 ^ n`. -/
lemma card_walkPaths (n : ℕ) : Fintype.card (Fin n → Axis × Bool) = 4 ^ n := by
  simp [Fintype.card_prod, Axis]

/-- Constant observables have their constant value as path expectation. -/
lemma walkExpectation_const (c : ℝ) (n : ℕ) :
    walkExpectation (fun _ => c) n = c := by
  simp only [walkExpectation, walkSum, Finset.sum_const, Finset.card_univ,
    card_walkPaths, nsmul_eq_mul]
  have hcast : ((4 ^ n : ℕ) : ℝ) = (4 : ℝ) ^ n := by norm_num
  rw [hcast]
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-- Uniform averaging preserves any common absolute bound on all actual paths. -/
lemma abs_walkExpectation_le_of_forall {F : Lattice → ℝ} {C : ℝ}
    (n : ℕ) (hF : ∀ p : Fin n → Axis × Bool,
      |F (walkEndpoint p)| ≤ C) :
    |walkExpectation F n| ≤ C := by
  have hw : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
  have hsum : |walkSum F n| ≤ walkSum (fun _ => C) n := by
    calc
      |walkSum F n| ≤ ∑ p : Fin n → Axis × Bool, |F (walkEndpoint p)| := by
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Fin n → Axis × Bool, C := by
        apply Finset.sum_le_sum
        intro p hp
        exact hF p
      _ = walkSum (fun _ => C) n := rfl
  calc
    |walkExpectation F n| = (1 / 4 : ℝ) ^ n * |walkSum F n| := by
      rw [walkExpectation, abs_mul, abs_of_nonneg hw]
    _ ≤ (1 / 4 : ℝ) ^ n * walkSum (fun _ => C) n :=
      mul_le_mul_of_nonneg_left hsum hw
    _ = walkExpectation (fun _ => C) n := rfl
    _ = C := walkExpectation_const C n

/-- The exact quadratic bound used for geometric-time absolute summability,
given only a pointwise estimate on every actual finite path. -/
lemma abs_walkExpectation_le_sq_of_forall {F : Lattice → ℝ} (n : ℕ)
    (hF : ∀ p : Fin n → Axis × Bool, |F (walkEndpoint p)| ≤ (n : ℝ) ^ 2) :
    |walkExpectation F n| ≤ (n : ℝ) ^ 2 := by
  exact abs_walkExpectation_le_of_forall n hF


/-- One forward nearest-neighbor average of a scalar lattice function. -/
noncomputable def walkStepAverage (F : Lattice → ℝ) (z : Lattice) : ℝ :=
  (1 / 4 : ℝ) * ∑ d : Axis × Bool, F (walkStep d + z)

/-- The four-direction average in axis notation, matching Appendix B. -/
lemma walkStepAverage_eq_axis (F : Lattice → ℝ) (z : Lattice) :
    walkStepAverage F z = (1 / 4 : ℝ) * ∑ i : Axis,
      (F (z + step i) + F (z - step i)) := by
  rw [walkStepAverage, sum_walkDirections]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [walkStep, Bool.false_eq_true, ↓reduceIte]
  rw [show step i + z = z + step i by abel,
    show -step i + z = z - step i by abel]

/-- The path average of the one-step lattice average is the next-time
expectation. -/
lemma walkExpectation_walkStepAverage (F : Lattice → ℝ) (n : ℕ) :
    walkExpectation (walkStepAverage F) n = walkExpectation F (n + 1) := by
  rw [walkExpectation_succ]
  simp only [walkExpectation, walkStepAverage, walkSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro d hd
  ring

lemma walkExpectation_const_mul (c : ℝ) (F : Lattice → ℝ) (n : ℕ) :
    walkExpectation (fun z => c * F z) n = c * walkExpectation F n := by
  simp only [walkExpectation, walkSum]
  have hs : (∑ p : Fin n → Axis × Bool, c * F (walkEndpoint p)) =
      c * ∑ p : Fin n → Axis × Bool, F (walkEndpoint p) := by
    exact (Finset.mul_sum Finset.univ (fun p => F (walkEndpoint p)) c).symm
  rw [hs]
  ring

lemma walkExpectation_add (F G : Lattice → ℝ) (n : ℕ) :
    walkExpectation (fun z => F z + G z) n =
      walkExpectation F n + walkExpectation G n := by
  simp only [walkExpectation, walkSum, Finset.sum_add_distrib, mul_add]

lemma walkExpectation_sub (F G : Lattice → ℝ) (n : ℕ) :
    walkExpectation (fun z => F z - G z) n =
      walkExpectation F n - walkExpectation G n := by
  simp only [walkExpectation, walkSum, Finset.sum_sub_distrib, mul_sub]

lemma walkExpectation_finset_sum {ι : Type*} [Fintype ι]
    (F : ι → Lattice → ℝ) (n : ℕ) :
    walkExpectation (fun z => ∑ i, F i z) n =
      ∑ i, walkExpectation (F i) n := by
  simp only [walkExpectation, walkSum]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

lemma walkExpectation_sum_re_inner_translate
    (D : StationaryModel) (b : Axis → D.H) (n : ℕ) :
    (∑ i : Axis, re ⟪b i, (latticeAverage D ^ n) (b i)⟫_ℂ) =
      walkExpectation
        (fun z => ∑ i : Axis, re ⟪b i, D.translateL z (b i)⟫_ℂ) n := by
  simp_rw [re_inner_latticeAverage_pow_eq_walkExpectation]
  exact walkExpectation_finset_sum
    (fun i z => re ⟪b i, D.translateL z (b i)⟫_ℂ) n |>.symm

/-- The exact covariance-to-walk-increment conversion.  It is a finite-path
linearity consequence of the pointwise covariance/second-difference identity. -/
theorem sum_re_inner_latticeAverage_pow_eq_two_walkIncrement
    (D : StationaryModel) (b : Axis → D.H) (V : Lattice → ℝ) (n : ℕ)
    (hcov : ∀ z, (∑ i : Axis, re ⟪b i, D.translateL z (b i)⟫_ℂ) =
      2 * (walkStepAverage V z - V z)) :
    (∑ i : Axis, re ⟪b i, (latticeAverage D ^ n) (b i)⟫_ℂ) =
      2 * (walkExpectation V (n + 1) - walkExpectation V n) := by
  rw [walkExpectation_sum_re_inner_translate]
  simp_rw [hcov]
  rw [walkExpectation_const_mul, walkExpectation_sub,
    walkExpectation_walkStepAverage]


/-- Complete geometric-time identity for the source increments.  The only
height inputs are normalization at zero, the pointwise quadratic path bound,
and the exact covariance/second-difference identity. -/
theorem sum_hMinusEnergy_eq_geometric_walkExpectation
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (b : Axis → D.H) (V : Lattice → ℝ) (hV0 : V 0 = 0)
    (hbound : ∀ (n : ℕ) (p : Fin n → Axis × Bool),
      |V (walkEndpoint p)| ≤ (n : ℝ) ^ 2)
    (hcov : ∀ z, (∑ i : Axis, re ⟪b i, D.translateL z (b i)⟫_ℂ) =
      2 * (walkStepAverage V z - V z)) :
    (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (b i)) =
      (1 - geometricRatio lambda) *
        ∑' n : ℕ, geometricRatio lambda ^ n * walkExpectation V n := by
  apply sum_hMinusEnergy_eq_geometric_walkMoment D hlambda b (walkExpectation V)
  · intro n
    exact abs_walkExpectation_le_sq_of_forall n (hbound n)
  · simp [walkExpectation, hV0]
  · intro n
    exact sum_re_inner_latticeAverage_pow_eq_two_walkIncrement D b V n hcov

/-- Complete reversible two-component formula before substituting the canonical
height sources.  It preserves both physical signs, both correction directions,
and the full real geometric-time expectation. -/
theorem sum_phi_hMinusEnergy_eq_walkExpectation_sub_corrections
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (b : Axis → D.H) (V : Lattice → ℝ) (hV0 : V 0 = 0)
    (hbound : ∀ (n : ℕ) (p : Fin n → Axis × Bool),
      |V (walkEndpoint p)| ≤ (n : ℝ) ^ 2)
    (hcov : ∀ z, (∑ i : Axis, re ⟪b i, D.translateL z (b i)⟫_ℂ) =
      2 * (walkStepAverage V z - V z))
    (hphi0 : D.phi 0 = ((1 / 2 : ℝ) : ℂ) •
      (b 1 + D.translateL (-step 0) (b 1)))
    (hphi1 : D.phi 1 = -(((1 / 2 : ℝ) : ℂ) •
      (b 0 + D.translateL (-step 1) (b 0)))) :
    (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) =
      (1 - geometricRatio lambda) *
          ∑' n : ℕ, geometricRatio lambda ^ n * walkExpectation V n -
        (1 / 4 : ℝ) *
          (D.dissipativeSkewPair.hMinusEnergy hlambda
              (b 1 - D.translateL (-step 0) (b 1)) +
           D.dissipativeSkewPair.hMinusEnergy hlambda
              (b 0 - D.translateL (-step 1) (b 0))) := by
  rw [sum_phi_hMinusEnergy_eq_sources_sub_corrections D hlambda b hphi0 hphi1]
  have hsource := sum_hMinusEnergy_eq_geometric_walkExpectation
    D hlambda b V hV0 hbound hcov
  rw [Fin.sum_univ_two] at hsource
  rw [hsource]

end

end SquareIce.Analysis.ReversibleHeightResolvent.SimpleWalk
