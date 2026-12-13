/-
Finite-torus annealed second moments and their Tauberian inputs.

The negative-time extension is by `max t 0`; for nonnegative `t` the value is
literally the uniform-environment expectation of the squared integer
displacement constructed in `TorusWalk`.  This file proves finite-volume
statements only.
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Topology.UniformSpace.Uniformizable
import SquareIce.Probability.TorusWalk
import SquareIce.Analysis.Resolvent.Tauberian

set_option maxHeartbeats 800000

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
open Set

namespace SquareIce.TorusWalk

noncomputable section

open Environment Environment.Torus

/-- Continuous nonnegative-time cutoff used only to extend the moment domain. -/
def timeCut (t : ℝ) : ℝ := max t 0

lemma timeCut_nonneg (t : ℝ) : 0 ≤ timeCut t := le_max_right _ _

lemma timeCut_of_nonneg {t : ℝ} (ht : 0 ≤ t) : timeCut t = t := max_eq_left ht

lemma continuous_timeCut : Continuous timeCut := continuous_id.max continuous_const

/-- Skeleton second moment.  The displacement is in `ℤ × ℤ`, then mapped by
`sqNorm` to `ℝ`; no real-valued process is substituted for it. -/
noncomputable def skeletonSecondMoment (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (k : ℕ) : ℝ :=
  ∫ C, sqNorm (displacement n start C k) ∂skeletonLaw n ω start

lemma skeletonSecondMoment_nonneg (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (k : ℕ) : 0 ≤ skeletonSecondMoment n ω start k := by
  unfold skeletonSecondMoment
  exact integral_nonneg fun _ ↦ sqNorm_nonneg _

lemma measurable_skeleton_sqNorm (n : ℕ) [NeZero n] (start : Vertex n) (k : ℕ) :
    Measurable (fun C : ℕ → Choice => sqNorm (displacement n start C k)) :=
  (measurable_of_countable sqNorm).comp
    (measurable_snd.comp (measurable_walkState n start k))

lemma integrable_skeletonSecondMoment (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (k : ℕ) :
    Integrable (fun C : ℕ → Choice => sqNorm (displacement n start C k))
      (skeletonLaw n ω start) := by
  apply Integrable.of_bound (measurable_skeleton_sqNorm n start k).aestronglyMeasurable
    ((k : ℝ) ^ 2)
  filter_upwards with C
  rw [Real.norm_eq_abs, abs_of_nonneg (sqNorm_nonneg _)]
  exact sqNorm_path_le (isUnitStepPath_displacement n start C) k

lemma skeletonSecondMoment_le (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (k : ℕ) : skeletonSecondMoment n ω start k ≤ (k : ℝ) ^ 2 := by
  have h₁ := integrable_skeletonSecondMoment n ω start k
  have h₂ : Integrable (fun _ : ℕ → Choice => (k : ℝ) ^ 2) (skeletonLaw n ω start) :=
    integrable_const _
  calc
    skeletonSecondMoment n ω start k ≤
        ∫ _C : ℕ → Choice, (k : ℝ) ^ 2 ∂skeletonLaw n ω start := by
      apply integral_mono h₁ h₂
      intro C
      exact sqNorm_path_le (isUnitStepPath_displacement n start C) k
    _ = (k : ℝ) ^ 2 := by simp

/-- Quenched second moment, with `timeCut` extending it continuously to all
real time parameters. -/
noncomputable def quenchedSecondMoment (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (t : ℝ) : ℝ :=
  ∫ z, sqNorm z ∂timeDisplacementLaw n ω start (timeCut t) (timeCut_nonneg t)

lemma quenchedSecondMoment_eq_tsum (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (t : ℝ) :
    quenchedSecondMoment n ω start t = ∑' k : ℕ,
      rateTwoPoissonWeight (timeCut t) k * skeletonSecondMoment n ω start k := by
  exact integral_sqNorm_timeDisplacementLaw n ω start (timeCut t) (timeCut_nonneg t)

lemma quenchedSecondMoment_nonneg (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (t : ℝ) : 0 ≤ quenchedSecondMoment n ω start t := by
  unfold quenchedSecondMoment
  exact integral_nonneg fun _ ↦ sqNorm_nonneg _

lemma quenchedSecondMoment_le (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) (t : ℝ) :
    quenchedSecondMoment n ω start t ≤ (2 * timeCut t) ^ 2 + 2 * timeCut t := by
  exact quenched_sqNorm_le n ω start (timeCut t) (timeCut_nonneg t)

/-- The actual finite-torus annealed second moment: normalized uniform
environment weights times the quenched time-law expectation. -/
noncomputable def annealedSecondMoment (n : ℕ) [NeZero n] (start : Vertex n) (t : ℝ) : ℝ :=
  ∑ ω : IceEnvironment n, (uniformData n).mass ω * quenchedSecondMoment n ω start t

lemma annealedSecondMoment_nonneg (n : ℕ) [NeZero n] (start : Vertex n) (t : ℝ) :
    0 ≤ annealedSecondMoment n start t := by
  unfold annealedSecondMoment
  apply Finset.sum_nonneg
  intro ω _
  exact mul_nonneg (uniformData_mass_nonneg n ω) (quenchedSecondMoment_nonneg n ω start t)

lemma annealedSecondMoment_zero (n : ℕ) [NeZero n] (start : Vertex n) :
    annealedSecondMoment n start 0 = 0 := by
  have hq (ω : IceEnvironment n) : quenchedSecondMoment n ω start 0 = 0 := by
    rw [quenchedSecondMoment_eq_tsum]
    have hw : ∀ k : ℕ, rateTwoPoissonWeight (timeCut 0) k = if k = 0 then 1 else 0 := by
      intro k
      cases k with
      | zero => norm_num [rateTwoPoissonWeight, timeCut]
      | succ k => simp [rateTwoPoissonWeight, timeCut]
    rw [tsum_eq_single 0]
    · simp [skeletonSecondMoment, displacement_zero, sqNorm]
    · intro k hk
      rw [hw k, if_neg hk, zero_mul]
  simp [annealedSecondMoment, hq]

lemma annealedSecondMoment_le (n : ℕ) [NeZero n] (start : Vertex n) (t : ℝ) :
    annealedSecondMoment n start t ≤ (2 * timeCut t) ^ 2 + 2 * timeCut t := by
  classical
  calc
    annealedSecondMoment n start t ≤
        ∑ _ω : IceEnvironment n, (uniformData n).mass _ω *
          ((2 * timeCut t) ^ 2 + 2 * timeCut t) := by
      apply Finset.sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (quenchedSecondMoment_le n ω start t)
        (uniformData_mass_nonneg n ω)
    _ = (2 * timeCut t) ^ 2 + 2 * timeCut t := by
      rw [← Finset.sum_mul, uniformData_total_mass, one_mul]


/-- A Poisson weight is controlled on `0 ≤ τ ≤ U` by the weight at `U`,
with an explicit loss depending only on `U`. -/
lemma rateTwoPoissonWeight_le_of_le {τ U : ℝ} (hτ : 0 ≤ τ) (hτU : τ ≤ U)
    (k : ℕ) : rateTwoPoissonWeight τ k ≤
      Real.exp (2 * U) * rateTwoPoissonWeight U k := by
  have hU : 0 ≤ U := hτ.trans hτU
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have hexp : Real.exp (-(2 * τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hbase : 2 * τ ≤ 2 * U := by linarith
  have hpow : (2 * τ) ^ k ≤ (2 * U) ^ k :=
    pow_le_pow_left₀ (by linarith) hbase k
  have hexpU : Real.exp (2 * U) * rateTwoPoissonWeight U k =
      (2 * U) ^ k / (k.factorial : ℝ) := by
    unfold rateTwoPoissonWeight
    calc
      Real.exp (2 * U) * (Real.exp (-(2 * U)) * (2 * U) ^ k / (k.factorial : ℝ)) =
          (Real.exp (2 * U) * Real.exp (-(2 * U))) * (2 * U) ^ k /
            (k.factorial : ℝ) := by ring
      _ = (2 * U) ^ k / (k.factorial : ℝ) := by
        rw [← Real.exp_add]
        simp
  rw [hexpU]
  unfold rateTwoPoissonWeight
  apply div_le_div_of_nonneg_right _ hfac.le
  simpa using mul_le_mul hexp hpow (pow_nonneg (by linarith) k) zero_le_one

/-- Compact-uniform continuity of a Poisson mixture whose coefficients grow at
most quadratically.  The majorant is the already-proved rate-two clock second
moment at the right endpoint of the compact time interval. -/
lemma continuousOn_tsum_clock_of_bound {a : ℕ → ℝ}
    (ha : ∀ k, ‖a k‖ ≤ (k : ℝ) ^ 2) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun t : ℝ => ∑' k : ℕ,
      rateTwoPoissonWeight (timeCut t) k * a k) (Icc (-T) T) := by
  let U : ℝ := T + 1 / 2
  have hU : 0 ≤ U := by dsimp [U]; linarith
  let u : ℕ → ℝ := fun k => Real.exp (2 * U) *
    ((k : ℝ) ^ 2 * rateTwoPoissonWeight U k)
  have hu : Summable u := by
    exact (summable_nat_sq_mul_rateTwoPoissonWeight U).mul_left (Real.exp (2 * U))
  refine continuousOn_tsum (u := u) ?_ hu ?_
  · intro k
    apply Continuous.continuousOn
    have h₁ : Continuous (fun t : ℝ => Real.exp (-(2 * timeCut t))) :=
      (continuous_timeCut.const_mul 2).neg.rexp
    have h₂ : Continuous (fun t : ℝ => (2 * timeCut t) ^ k) :=
      (continuous_timeCut.const_mul 2).pow k
    change Continuous (fun t : ℝ =>
      (Real.exp (-(2 * timeCut t)) * (2 * timeCut t) ^ k /
        (k.factorial : ℝ)) * a k)
    exact ((h₁.mul h₂).div_const _).mul_const _
  · intro k t ht
    have ht0 : 0 ≤ timeCut t := timeCut_nonneg t
    have htT : timeCut t ≤ U := by
      apply (max_le ht.2 hT).trans
      dsimp [U]
      linarith
    have hw := rateTwoPoissonWeight_le_of_le ht0 htT k
    have hw0 : 0 ≤ rateTwoPoissonWeight U k := rateTwoPoissonWeight_nonneg hU k
    have hwτ0 : 0 ≤ rateTwoPoissonWeight (timeCut t) k :=
      rateTwoPoissonWeight_nonneg ht0 k
    calc
      ‖rateTwoPoissonWeight (timeCut t) k * a k‖ =
          rateTwoPoissonWeight (timeCut t) k * ‖a k‖ := by
        rw [norm_mul, Real.norm_of_nonneg hwτ0]
      _ ≤ (Real.exp (2 * U) * rateTwoPoissonWeight U k) * (k : ℝ) ^ 2 :=
        mul_le_mul hw (ha k) (norm_nonneg _)
          (mul_nonneg (Real.exp_pos _).le hw0)
      _ = u k := by dsimp [u]; ring

lemma continuous_tsum_clock_of_bound {a : ℕ → ℝ}
    (ha : ∀ k, ‖a k‖ ≤ (k : ℝ) ^ 2) :
    Continuous (fun t : ℝ => ∑' k : ℕ,
      rateTwoPoissonWeight (timeCut t) k * a k) := by
  rw [continuous_iff_continuousAt]
  intro x
  let T : ℝ := |x| + 1
  have hT : 0 ≤ T := by positivity
  apply (continuousOn_tsum_clock_of_bound ha hT).continuousAt
  apply Icc_mem_nhds <;> dsimp [T] <;> linarith [le_abs_self x, neg_abs_le x]

lemma continuous_quenchedSecondMoment (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) : Continuous (quenchedSecondMoment n ω start) := by
  rw [show quenchedSecondMoment n ω start = (fun t => ∑' k : ℕ,
      rateTwoPoissonWeight (timeCut t) k * skeletonSecondMoment n ω start k) from
    funext (quenchedSecondMoment_eq_tsum n ω start)]
  apply continuous_tsum_clock_of_bound
  intro k
  rw [Real.norm_of_nonneg (skeletonSecondMoment_nonneg n ω start k)]
  exact skeletonSecondMoment_le n ω start k

lemma continuous_annealedSecondMoment (n : ℕ) [NeZero n] (start : Vertex n) :
    Continuous (annealedSecondMoment n start) := by
  unfold annealedSecondMoment
  apply continuous_finsetSum
  intro ω _
  exact continuous_const.mul (continuous_quenchedSecondMoment n ω start)

/-- Every fixed finite time interval is integrable for the actual annealed
moment, not merely for an abstract dominating function. -/
lemma intervalIntegrable_annealedSecondMoment (n : ℕ) [NeZero n]
    (start : Vertex n) (a b : ℝ) :
    IntervalIntegrable (annealedSecondMoment n start) volume a b :=
  (continuous_annealedSecondMoment n start).intervalIntegrable a b


open Asymptotics

/-- The explicit polynomial supplied by the rate-two clock is exponentially
dominated at any strictly positive exponential rate. -/
lemma clockPolynomial_isBigO_exp {b : ℝ} (hb : 0 < b) :
    (fun t : ℝ => (2 * t) ^ 2 + 2 * t) =O[atTop] fun t => Real.exp (b * t) := by
  have h₂ : (fun t : ℝ => t ^ 2) =O[atTop] fun t => Real.exp (b * t) :=
    (isLittleO_pow_exp_pos_mul_atTop 2 hb).isBigO
  have h₁ : (fun t : ℝ => t) =O[atTop] fun t => Real.exp (b * t) := by
    simpa using (isLittleO_pow_exp_pos_mul_atTop 1 hb).isBigO
  have h₂' : (fun t : ℝ => (2 * t) ^ 2) =O[atTop] fun t => Real.exp (b * t) := by
    refine (h₂.const_mul_left (4 : ℝ)).congr (fun t => ?_) (fun _ => rfl)
    ring
  have h₁' : (fun t : ℝ => 2 * t) =O[atTop] fun t => Real.exp (b * t) :=
    h₁.const_mul_left 2
  simpa only [Pi.add_apply] using h₂'.add h₁'

/-- The actual annealed second moment has integrable Laplace weight at every
positive mass.  This uses continuity from the explicit Poisson expansion and
the rate-two polynomial bound; no displacement asymptotic is used. -/
lemma integrableOn_exp_mul_annealedSecondMoment (n : ℕ) [NeZero n]
    (start : Vertex n) {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * annealedSecondMoment n start t)
      (Ioi (0 : ℝ)) := by
  let b : ℝ := lam / 2
  have hb : 0 < b := by dsimp [b]; positivity
  let P : ℝ → ℝ := fun t => (2 * t) ^ 2 + 2 * t
  have hP : P =O[atTop] fun t => Real.exp (b * t) := clockPolynomial_isBigO_exp hb
  have hweightedP : (fun t : ℝ => Real.exp (-lam * t) * P t) =O[atTop]
      fun t => Real.exp (-b * t) := by
    have h := (isBigO_refl (fun t : ℝ => Real.exp (-lam * t)) atTop).mul hP
    apply h.congr
    · intro t; rfl
    · intro t
      rw [← Real.exp_add]
      congr 1
      dsimp [b]
      ring
  have hbound : (fun t : ℝ => Real.exp (-lam * t) * annealedSecondMoment n start t) =O[atTop]
      fun t => Real.exp (-lam * t) * P t := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hN0 := annealedSecondMoment_nonneg n start t
    have hN := annealedSecondMoment_le n start t
    rw [timeCut_of_nonneg ht] at hN
    have hP0 : 0 ≤ P t := by dsimp [P]; positivity
    simp only [one_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg hN0, Real.norm_of_nonneg hP0]
    exact mul_le_mul_of_nonneg_left hN (Real.exp_pos _).le
  apply integrable_of_isBigO_exp_neg hb
  · have hc : Continuous (fun _ : ℝ => lam) := continuous_const
    have he : Continuous (fun t : ℝ => Real.exp (-lam * t)) :=
      (hc.neg.mul continuous_id).rexp
    exact he.continuousOn.mul (continuous_annealedSecondMoment n start).continuousOn
  · exact hbound.trans hweightedP

/-- The nonnegative-time polynomial rough bound in the exact Tauberian input
shape; separately, the preceding theorem gives the stronger exponential-time
integrability needed by `secondMomentLaplace`. -/
lemma annealedSecondMoment_le_of_nonneg (n : ℕ) [NeZero n]
    (start : Vertex n) {t : ℝ} (ht : 0 ≤ t) :
    annealedSecondMoment n start t ≤ 4 * t ^ 2 + 2 * t := by
  have h := annealedSecondMoment_le n start t
  rw [timeCut_of_nonneg ht] at h
  convert h using 1
  ring


/-- Increment of a path indexed by `Fin (m+1)`: the zeroth increment is the
initial displacement from zero. -/
def incrementOfPath {m : ℕ} (X : Fin (m + 1) → ℤ × ℤ) (j : Fin (m + 1)) : ℤ × ℤ :=
  Fin.cases (X 0) (fun k => X k.succ - X k.castSucc) j

@[simp] lemma incrementOfPath_zero {m : ℕ} (X : Fin (m + 1) → ℤ × ℤ) :
    incrementOfPath X 0 = X 0 := rfl

@[simp] lemma incrementOfPath_succ {m : ℕ} (X : Fin (m + 1) → ℤ × ℤ) (k : Fin m) :
    incrementOfPath X k.succ = X k.succ - X k.castSucc := rfl

lemma incrementOfPath_castSucc {m : ℕ} (X : Fin (m + 2) → ℤ × ℤ)
    (j : Fin (m + 1)) : incrementOfPath X j.castSucc =
      incrementOfPath (fun k : Fin (m + 1) => X k.castSucc) j := by
  refine Fin.cases ?_ (fun k => ?_) j <;> rfl

@[simp] lemma incrementOfPath_last {m : ℕ} (X : Fin (m + 2) → ℤ × ℤ) :
    incrementOfPath X (Fin.last (m + 1)) =
      X (Fin.last (m + 1)) - X (Fin.last m).castSucc := rfl

/-- Exact telescoping of the lifted integer displacement. -/
theorem sum_incrementOfPath {m : ℕ} (X : Fin (m + 1) → ℤ × ℤ) :
    ∑ j, incrementOfPath X j = X (Fin.last m) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have htrunc := ih (fun j : Fin (m + 1) => X j.castSucc)
      have hfirst : (∑ j : Fin (m + 1), incrementOfPath X j.castSucc) =
          ∑ j : Fin (m + 1), incrementOfPath (fun k : Fin (m + 1) => X k.castSucc) j := by
        apply Finset.sum_congr rfl
        intro j _
        exact incrementOfPath_castSucc X j
      rw [hfirst, htrunc, incrementOfPath_last]
      abel

lemma sqNorm_add_le_two (x y : ℤ × ℤ) :
    sqNorm (x + y) ≤ 2 * sqNorm x + 2 * sqNorm y := by
  simp only [sqNorm, Prod.fst_add, Prod.snd_add, Int.cast_add]
  nlinarith [sq_nonneg ((x.1 : ℝ) - (y.1 : ℝ)),
    sq_nonneg ((x.2 : ℝ) - (y.2 : ℝ))]

lemma sqNorm_sub_le_two (x y : ℤ × ℤ) :
    sqNorm (x - y) ≤ 2 * sqNorm x + 2 * sqNorm y := by
  have h := sqNorm_add_le_two x (-y)
  simpa [sub_eq_add_neg, sqNorm] using h

/-- Coordinatewise Cauchy--Schwarz for `sqNorm`, with no identification of the
integer displacement with a real-valued process. -/
lemma sqNorm_sum_le_card {m : ℕ} (Z : Fin m → ℤ × ℤ) :
    sqNorm (∑ j, Z j) ≤ (m : ℝ) * ∑ j, sqNorm (Z j) := by
  have h₁ := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun j : Fin m => ((Z j).1 : ℝ))
  have h₂ := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun j : Fin m => ((Z j).2 : ℝ))
  rw [sqNorm, Prod.fst_sum, Prod.snd_sum]
  simp only [Int.cast_sum, Finset.card_univ, Fintype.card_fin] at *
  calc
    (∑ j : Fin m, ((Z j).1 : ℝ)) ^ 2 + (∑ j : Fin m, ((Z j).2 : ℝ)) ^ 2 ≤
        (m : ℝ) * ∑ j : Fin m, ((Z j).1 : ℝ) ^ 2 +
          (m : ℝ) * ∑ j : Fin m, ((Z j).2 : ℝ) ^ 2 := add_le_add h₁ h₂
    _ = (m : ℝ) * ∑ j : Fin m, sqNorm (Z j) := by
      simp only [sqNorm, Finset.mul_sum, Finset.sum_add_distrib, mul_add]


/-- Sum of a finite vector of natural-valued clock counts. -/
def totalCount {m : ℕ} (N : Fin m → ℕ) : ℕ := ∑ j, N j

lemma measurable_totalCount {m : ℕ} : Measurable (@totalCount m) :=
  measurable_of_countable _

lemma totalCount_last {m : ℕ} (N : Fin (m + 1) → ℕ) :
    totalCount N = countThrough N (Fin.last m) := by
  simp [totalCount, countThrough, Fin.le_last]

lemma totalTime_last {m : ℕ} (d : Fin (m + 1) → ℝ) :
    (∑ j, d j) = elapsedTime d (Fin.last m) := by
  simp [elapsedTime, Fin.le_last]

/-- The sum of all independent cylinder clocks has exactly the one-clock law
at the sum of their durations. -/
theorem incrementPoissonLaw_map_totalCount {m : ℕ} (d : Fin (m + 1) → ℝ)
    (hd : ∀ j, 0 ≤ d j) :
    (incrementPoissonLaw d hd).map totalCount =
      ProbabilityTheory.poissonMeasure
        (clockRate (∑ j, d j) (Finset.sum_nonneg fun j _ => hd j)) := by
  induction m with
  | zero =>
      let μ : Fin 1 → Measure ℕ := fun j =>
        ProbabilityTheory.poissonMeasure (clockRate (d j) (hd j))
      have hfun : (@totalCount 1) = fun N : Fin 1 → ℕ => N 0 := by
        funext N
        simp [totalCount]
      change (Measure.pi μ).map totalCount = _
      rw [hfun]
      have hp := measurePreserving_piUnique μ
      have hsum : (∑ j : Fin 1, d j) = d 0 := by simp
      simpa [μ, hsum] using hp.map_eq
  | succ m ih =>
      let μ : Fin (m + 2) → Measure ℕ := fun j =>
        ProbabilityTheory.poissonMeasure (clockRate (d j) (hd j))
      let dt : Fin (m + 1) → ℝ := fun j => d j.succ
      have hdt : ∀ j, 0 ≤ dt j := fun j => hd j.succ
      have hsplit := measurePreserving_piFinSuccAbove μ 0
      have htail := ih dt hdt
      have hfun : (@totalCount (m + 2)) =
          (fun p : ℕ × (Fin (m + 1) → ℕ) => p.1 + totalCount p.2) ∘
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℕ) 0) := by
        funext N
        simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply]
        simp [totalCount, Fin.sum_univ_succ]
        rfl
      change (Measure.pi μ).map totalCount = _
      calc
        (Measure.pi μ).map totalCount =
            (Measure.pi μ).map ((fun p : ℕ × (Fin (m + 1) → ℕ) =>
              p.1 + totalCount p.2) ∘
                (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℕ) 0)) := by
            rw [hfun]
        _ = ((Measure.pi μ).map
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℕ) 0)).map
            (fun p : ℕ × (Fin (m + 1) → ℕ) => p.1 + totalCount p.2) := by
            rw [Measure.map_map (by fun_prop) (by fun_prop)]
        _ = ((μ 0).prod (Measure.pi fun j : Fin (m + 1) => μ j.succ)).map
            (fun p : ℕ × (Fin (m + 1) → ℕ) => p.1 + totalCount p.2) := by
            rw [hsplit.map_eq]
            have h : (Measure.pi fun j : Fin (m + 1) => μ ((0 : Fin (m + 2)).succAbove j)) =
                (Measure.pi fun j : Fin (m + 1) => μ j.succ) := by congr 1
            rw [h]
        _ = ((μ 0).prod (incrementPoissonLaw dt hdt)).map
            (fun p : ℕ × (Fin (m + 1) → ℕ) => p.1 + totalCount p.2) := by
            rfl
        _ = (μ 0) ∗ ((incrementPoissonLaw dt hdt).map totalCount) := by
            rw [show (fun p : ℕ × (Fin (m + 1) → ℕ) => p.1 + totalCount p.2) =
              (fun p : ℕ × ℕ => p.1 + p.2) ∘ Prod.map id totalCount by
                funext p
                simp]
            change Measure.map
              ((fun p : ℕ × ℕ => p.1 + p.2) ∘ Prod.map id totalCount)
              ((μ 0).prod (incrementPoissonLaw dt hdt)) =
                Measure.map (fun p : ℕ × ℕ => p.1 + p.2)
                  ((μ 0).prod ((incrementPoissonLaw dt hdt).map totalCount))
            have hprod : (μ 0).prod ((incrementPoissonLaw dt hdt).map totalCount) =
                ((μ 0).map id).prod ((incrementPoissonLaw dt hdt).map totalCount) := by simp
            rw [hprod, Measure.map_prod_map (μ 0) (incrementPoissonLaw dt hdt)
              measurable_id measurable_totalCount,
              Measure.map_map (by fun_prop) (by fun_prop)]
        _ = ProbabilityTheory.poissonMeasure (clockRate (d 0) (hd 0)) ∗
            ProbabilityTheory.poissonMeasure (clockRate (∑ j, dt j)
              (Finset.sum_nonneg fun j _ => hdt j)) := by
            rw [htail]
        _ = ProbabilityTheory.poissonMeasure
            (clockRate (d 0 + ∑ j, dt j) (add_nonneg (hd 0)
              (Finset.sum_nonneg fun j _ => hdt j))) := by
            simpa only [] using clock_renewal (hd 0)
              (Finset.sum_nonneg fun j _ => hdt j)
        _ = ProbabilityTheory.poissonMeasure
            (clockRate (∑ j, d j) (Finset.sum_nonneg fun j _ => hd j)) := by
            congr 2
            simp only [Fin.sum_univ_succ]
            rfl


/-! ## Finite-dimensional cylinder moments -/

lemma integrable_incrementClock_eval_sq {m : ℕ} (d : Fin m → ℝ)
    (hd : ∀ j, 0 ≤ d j) (k : Fin m) :
    Integrable (fun N : Fin m → ℕ => ((N k : ℕ) : ℝ) ^ 2)
      (incrementPoissonLaw d hd) := by
  unfold incrementPoissonLaw
  exact integrable_comp_eval
    (μ := fun k => ProbabilityTheory.poissonMeasure (clockRate (d k) (hd k))) (i := k)
    (integrable_nat_sq_clock (d k) (hd k))

lemma integrable_countThrough_sq {m : ℕ} (d : Fin m → ℝ)
    (hd : ∀ j, 0 ≤ d j) (j : Fin m) :
    Integrable (fun N : Fin m → ℕ => (countThrough N j : ℝ) ^ 2)
      (incrementPoissonLaw d hd) := by
  let f : Fin m → (Fin m → ℕ) → ℝ := fun k N =>
    (((if k ≤ j then N k else 0 : ℕ) : ℝ) ^ 2)
  have hf (k : Fin m) : Integrable (f k) (incrementPoissonLaw d hd) := by
    by_cases h : k ≤ j
    · simpa only [f, h, if_true] using integrable_incrementClock_eval_sq d hd k
    · simp [f, h]
  have hsum : Integrable (fun N => ∑ k, f k N) (incrementPoissonLaw d hd) :=
    integrable_finsetSum Finset.univ (fun k _ => hf k)
  apply (hsum.const_mul (m : ℝ)).mono'
    (measurable_of_countable _).aestronglyMeasurable
  filter_upwards with N
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [countThrough, Nat.cast_sum, f]
  push_cast
  simpa only [Nat.cast_ite, Nat.cast_zero, Finset.card_univ, Fintype.card_fin] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun k : Fin m => (((if k ≤ j then N k else 0 : ℕ) : ℝ))))

lemma integrable_finitePath_sq (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) {m : ℕ} (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) (j : Fin m) :
    Integrable (fun q : (Fin m → ℕ) × (ℕ → Choice) =>
      sqNorm (finitePathDisplacement n start q j)) (finiteJointLaw n ω start d hd) := by
  have hdom := (integrable_countThrough_sq d hd j).comp_fst (skeletonLaw n ω start)
  apply hdom.mono'
    (((measurable_of_countable sqNorm).comp
      (measurable_finitePathDisplacement_at n start j)).aestronglyMeasurable)
  filter_upwards with q
  change ‖sqNorm (finitePathDisplacement n start q j)‖ ≤ (countThrough q.1 j : ℝ) ^ 2
  rw [Real.norm_of_nonneg (sqNorm_nonneg _)]
  exact sqNorm_path_le (isUnitStepPath_displacement n start q.2) (countThrough q.1 j)

lemma measurable_cylinderIncrement (n : ℕ) [NeZero n] (start : Vertex n)
    {m : ℕ} (j : Fin (m + 1)) :
    Measurable (fun q : (Fin (m + 1) → ℕ) × (ℕ → Choice) =>
      incrementOfPath (finitePathDisplacement n start q) j) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · exact measurable_finitePathDisplacement_at n start 0
  · exact (measurable_finitePathDisplacement_at n start k.succ).sub
      (measurable_finitePathDisplacement_at n start k.castSucc)

lemma integrable_cylinderIncrement_sq (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) {m : ℕ} (d : Fin (m + 1) → ℝ)
    (hd : ∀ j, 0 ≤ d j) (j : Fin (m + 1)) :
    Integrable (fun q : (Fin (m + 1) → ℕ) × (ℕ → Choice) =>
      sqNorm (incrementOfPath (finitePathDisplacement n start q) j))
      (finiteJointLaw n ω start d hd) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · exact integrable_finitePath_sq n ω start d hd 0
  · have h₁ := integrable_finitePath_sq n ω start d hd k.succ
    have h₂ := integrable_finitePath_sq n ω start d hd k.castSucc
    apply ((h₁.const_mul 2).add (h₂.const_mul 2)).mono'
      (((measurable_of_countable sqNorm).comp
        (measurable_cylinderIncrement n start k.succ)).aestronglyMeasurable)
    filter_upwards with q
    change ‖sqNorm (incrementOfPath (finitePathDisplacement n start q) k.succ)‖ ≤
      2 * sqNorm (finitePathDisplacement n start q k.succ) +
        2 * sqNorm (finitePathDisplacement n start q k.castSucc)
    rw [Real.norm_of_nonneg (sqNorm_nonneg _)]
    exact sqNorm_sub_le_two _ _

/-- Quenched second moment of the final coordinate of a cylinder law. -/
noncomputable def quenchedCylinderEndpointMoment (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) : ℝ :=
  ∫ q, sqNorm (finitePathDisplacement n start q (Fin.last m))
    ∂finiteJointLaw n ω start d hd

/-- Quenched second moment of one exact cylinder increment. -/
noncomputable def quenchedCylinderIncrementMoment (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) (j : Fin (m + 1)) : ℝ :=
  ∫ q, sqNorm (incrementOfPath (finitePathDisplacement n start q) j)
    ∂finiteJointLaw n ω start d hd

/-- The last cylinder displacement has exactly the original one-time law.
The proof reindexes the independent Poisson clocks before integrating. -/
theorem map_finiteJointLaw_last (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) {m : ℕ} (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j)
    (hsum : 0 ≤ ∑ j, d j) :
    (finiteJointLaw n ω start d hd).map
        (fun q => finitePathDisplacement n start q (Fin.last m)) =
      timeDisplacementLaw n ω start (∑ j, d j) hsum := by
  let ev : ℕ × (ℕ → Choice) → ℤ × ℤ := fun q => displacement n start q.2 q.1
  let pm : ((Fin (m + 1) → ℕ) × (ℕ → Choice)) → ℕ × (ℕ → Choice) :=
    Prod.map totalCount id
  have hmev : Measurable ev := measurable_subordinatedDisplacement n start
  have hmpm : Measurable pm := measurable_totalCount.prodMap measurable_id
  have hfun : (fun q => finitePathDisplacement n start q (Fin.last m)) = ev ∘ pm := by
    funext q
    change displacement n start q.2 (countThrough q.1 (Fin.last m)) =
      displacement n start q.2 (totalCount q.1)
    rw [totalCount_last]
  have hprod : ((incrementPoissonLaw d hd).map totalCount).prod (skeletonLaw n ω start) =
      (finiteJointLaw n ω start d hd).map pm := by
    simpa only [finiteJointLaw, pm, Measure.map_id] using
      Measure.map_prod_map (incrementPoissonLaw d hd) (skeletonLaw n ω start)
        measurable_totalCount measurable_id
  rw [hfun]
  calc
    (finiteJointLaw n ω start d hd).map (ev ∘ pm) =
        ((finiteJointLaw n ω start d hd).map pm).map ev := by
      rw [Measure.map_map hmev hmpm]
    _ = (((incrementPoissonLaw d hd).map totalCount).prod
        (skeletonLaw n ω start)).map ev := by rw [hprod]
    _ = ((ProbabilityTheory.poissonMeasure
        (clockRate (∑ j, d j) hsum)).prod (skeletonLaw n ω start)).map ev := by
      rw [incrementPoissonLaw_map_totalCount d hd]
    _ = timeDisplacementLaw n ω start (∑ j, d j) hsum := rfl

lemma countThrough_zero {m : ℕ} (N : Fin (m + 1) → ℕ) :
    countThrough N 0 = N 0 := by
  classical
  unfold countThrough
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    have h : ¬ b ≤ 0 := fun hle => hb (Fin.le_zero_iff.mp hle)
    simp [h]
  · simp

/-- The initial cylinder coordinate (equivalently, its zeroth increment) has
exactly the original one-time law at the first duration, with no stationarity
assumption. -/
theorem map_finiteJointLaw_zero (n : ℕ) [NeZero n] (ω : IceEnvironment n)
    (start : Vertex n) {m : ℕ} (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    (finiteJointLaw n ω start d hd).map (fun q => finitePathDisplacement n start q 0) =
      timeDisplacementLaw n ω start (d 0) (hd 0) := by
  let ev : ℕ × (ℕ → Choice) → ℤ × ℤ := fun q => displacement n start q.2 q.1
  let first : (Fin (m + 1) → ℕ) → ℕ := fun N => N 0
  let pm : ((Fin (m + 1) → ℕ) × (ℕ → Choice)) → ℕ × (ℕ → Choice) :=
    Prod.map first id
  have hmev : Measurable ev := measurable_subordinatedDisplacement n start
  have hmfirst : Measurable first := measurable_pi_apply 0
  have hmpm : Measurable pm := hmfirst.prodMap measurable_id
  have hfun : (fun q => finitePathDisplacement n start q 0) = ev ∘ pm := by
    funext q
    change displacement n start q.2 (countThrough q.1 0) =
      displacement n start q.2 (first q.1)
    rw [countThrough_zero]
  have hprod : ((incrementPoissonLaw d hd).map first).prod (skeletonLaw n ω start) =
      (finiteJointLaw n ω start d hd).map pm := by
    simpa only [finiteJointLaw, pm, Measure.map_id] using
      Measure.map_prod_map (incrementPoissonLaw d hd) (skeletonLaw n ω start)
        hmfirst measurable_id
  have hfirst : (incrementPoissonLaw d hd).map first =
      ProbabilityTheory.poissonMeasure (clockRate (d 0) (hd 0)) := by
    exact measurePreserving_eval
      (fun j => ProbabilityTheory.poissonMeasure (clockRate (d j) (hd j))) 0 |>.map_eq
  rw [hfun]
  calc
    (finiteJointLaw n ω start d hd).map (ev ∘ pm) =
        ((finiteJointLaw n ω start d hd).map pm).map ev := by
      rw [Measure.map_map hmev hmpm]
    _ = (((incrementPoissonLaw d hd).map first).prod
        (skeletonLaw n ω start)).map ev := by rw [hprod]
    _ = ((ProbabilityTheory.poissonMeasure (clockRate (d 0) (hd 0))).prod
        (skeletonLaw n ω start)).map ev := by rw [hfirst]
    _ = timeDisplacementLaw n ω start (d 0) (hd 0) := rfl

lemma quenchedCylinderIncrementMoment_zero (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    quenchedCylinderIncrementMoment n ω start d hd 0 =
      ∫ z, sqNorm z ∂timeDisplacementLaw n ω start (d 0) (hd 0) := by
  change (∫ q, sqNorm (finitePathDisplacement n start q 0)
    ∂finiteJointLaw n ω start d hd) = _
  rw [← map_finiteJointLaw_zero n ω start d hd,
    integral_map (measurable_finitePathDisplacement_at n start 0).aemeasurable
      (measurable_of_countable sqNorm).aestronglyMeasurable]

lemma quenchedCylinderEndpointMoment_eq_timeDisplacementLaw (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    quenchedCylinderEndpointMoment n ω start d hd =
      ∫ z, sqNorm z ∂timeDisplacementLaw n ω start (elapsedTime d (Fin.last m))
        (elapsedTime_nonneg hd (Fin.last m)) := by
  have hraw : quenchedCylinderEndpointMoment n ω start d hd =
      ∫ z, sqNorm z ∂timeDisplacementLaw n ω start (∑ j, d j)
        (Finset.sum_nonneg fun j _ => hd j) := by
    unfold quenchedCylinderEndpointMoment
    rw [← map_finiteJointLaw_last n ω start d hd
      (Finset.sum_nonneg fun j _ => hd j),
      integral_map (measurable_finitePathDisplacement_at n start (Fin.last m)).aemeasurable
        (measurable_of_countable sqNorm).aestronglyMeasurable]
  simpa only [totalTime_last d] using hraw

noncomputable def annealedCylinderEndpointMoment (n : ℕ) [NeZero n]
    (start : Vertex n) {m : ℕ} (d : Fin (m + 1) → ℝ)
    (hd : ∀ j, 0 ≤ d j) : ℝ :=
  ∑ ω : IceEnvironment n, (uniformData n).mass ω *
    quenchedCylinderEndpointMoment n ω start d hd

noncomputable def annealedCylinderIncrementMoment (n : ℕ) [NeZero n]
    (start : Vertex n) {m : ℕ} (d : Fin (m + 1) → ℝ)
    (hd : ∀ j, 0 ≤ d j) (j : Fin (m + 1)) : ℝ :=
  ∑ ω : IceEnvironment n, (uniformData n).mass ω *
    quenchedCylinderIncrementMoment n ω start d hd j

lemma annealedCylinderEndpointMoment_eq (n : ℕ) [NeZero n]
    (start : Vertex n) {m : ℕ} (d : Fin (m + 1) → ℝ)
    (hd : ∀ j, 0 ≤ d j) :
    annealedCylinderEndpointMoment n start d hd =
      annealedSecondMoment n start (elapsedTime d (Fin.last m)) := by
  unfold annealedCylinderEndpointMoment annealedSecondMoment quenchedSecondMoment
  simp_rw [quenchedCylinderEndpointMoment_eq_timeDisplacementLaw,
    timeCut_of_nonneg (elapsedTime_nonneg hd (Fin.last m))]


lemma annealedCylinderIncrementMoment_zero (n : ℕ) [NeZero n]
    (start : Vertex n) {m : ℕ} (d : Fin (m + 1) → ℝ)
    (hd : ∀ j, 0 ≤ d j) :
    annealedCylinderIncrementMoment n start d hd 0 = annealedSecondMoment n start (d 0) := by
  unfold annealedCylinderIncrementMoment annealedSecondMoment quenchedSecondMoment
  simp_rw [quenchedCylinderIncrementMoment_zero, timeCut_of_nonneg (hd 0)]


/-- The sole remaining probabilistic input.  Cylinder endpoint marginals are
proved above from `clock_renewal`.  What remains is the genuine
environment-process statement: after uniform-environment annealing, every
successive cylinder increment has the one-time second moment at exactly its
own duration.  This is a statement about the actual `finiteJointLaw`, not an
abstract process or a monotonicity assumption. -/
def CylinderSecondMomentCompatibility (n : ℕ) [NeZero n] (start : Vertex n) : Prop :=
  ∀ (m : ℕ) (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j)
    (j : Fin (m + 1)), annealedCylinderIncrementMoment n start d hd j =
      annealedSecondMoment n start (d j)


/-- Exact Markov/environment-process input needed only for strictly positive
increments.  Zeroth increments and all endpoint marginals are already proved
from the constructed time laws. -/
def CylinderPositiveIncrementStationarity (n : ℕ) [NeZero n] (start : Vertex n) : Prop :=
  ∀ (m : ℕ) (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j)
    (j : Fin (m + 1)), j ≠ 0 →
      annealedCylinderIncrementMoment n start d hd j = annealedSecondMoment n start (d j)

lemma cylinderCompatibility_of_positive (n : ℕ) [NeZero n]
    (start : Vertex n) (hC : CylinderPositiveIncrementStationarity n start) :
    CylinderSecondMomentCompatibility n start := by
  intro m d hd j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact annealedCylinderIncrementMoment_zero n start d hd
  · exact hC m d hd k.succ (Fin.succ_ne_zero k)

/-- Before any stationarity identification, the genuine cylinder path obeys
this exact integrated Cauchy bound. -/
lemma quenchedCylinderEndpointMoment_le (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    quenchedCylinderEndpointMoment n ω start d hd ≤
      2 * (m : ℝ) * (∑ j : Fin m,
        quenchedCylinderIncrementMoment n ω start d hd j.castSucc) +
      2 * quenchedCylinderIncrementMoment n ω start d hd (Fin.last m) := by
  let X : Fin (m + 1) → ((Fin (m + 1) → ℕ) × (ℕ → Choice)) → ℤ × ℤ :=
    fun j q => finitePathDisplacement n start q j
  let R : ((Fin (m + 1) → ℕ) × (ℕ → Choice)) → ℝ := fun q =>
    2 * (m : ℝ) * (∑ j : Fin m, sqNorm (incrementOfPath (X · q) j.castSucc)) +
      2 * sqNorm (incrementOfPath (X · q) (Fin.last m))
  have hint (j : Fin (m + 1)) : Integrable (fun q => sqNorm (incrementOfPath (X · q) j))
      (finiteJointLaw n ω start d hd) :=
    integrable_cylinderIncrement_sq n ω start d hd j
  have hsum : Integrable (fun q => ∑ j : Fin m,
      sqNorm (incrementOfPath (X · q) j.castSucc)) (finiteJointLaw n ω start d hd) :=
    integrable_finsetSum Finset.univ (fun j _ => hint j.castSucc)
  have hR : Integrable R (finiteJointLaw n ω start d hd) :=
    (hsum.const_mul (2 * (m : ℝ))).add ((hint (Fin.last m)).const_mul 2)
  have hpoint (q : (Fin (m + 1) → ℕ) × (ℕ → Choice)) :
      sqNorm (X (Fin.last m) q) ≤ R q := by
    have htel := sum_incrementOfPath (fun j => X j q)
    rw [Fin.sum_univ_castSucc] at htel
    dsimp only [R]
    calc
      sqNorm (X (Fin.last m) q) = sqNorm
          ((∑ j : Fin m, incrementOfPath (X · q) j.castSucc) +
            incrementOfPath (X · q) (Fin.last m)) := by rw [htel]
      _ ≤ 2 * sqNorm (∑ j : Fin m, incrementOfPath (X · q) j.castSucc) +
          2 * sqNorm (incrementOfPath (X · q) (Fin.last m)) :=
        sqNorm_add_le_two _ _
      _ ≤ 2 * ((m : ℝ) * ∑ j : Fin m,
          sqNorm (incrementOfPath (X · q) j.castSucc)) +
          2 * sqNorm (incrementOfPath (X · q) (Fin.last m)) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (sqNorm_sum_le_card
              (fun j : Fin m => incrementOfPath (X · q) j.castSucc)) (by norm_num))
          (le_refl _)
      _ = R q := by dsimp only [R]; ring
  change (∫ q, sqNorm (X (Fin.last m) q) ∂finiteJointLaw n ω start d hd) ≤ _
  calc
    (∫ q, sqNorm (X (Fin.last m) q) ∂finiteJointLaw n ω start d hd) ≤
        ∫ q, R q ∂finiteJointLaw n ω start d hd := by
      exact integral_mono (integrable_finitePath_sq n ω start d hd (Fin.last m)) hR hpoint
    _ = 2 * (m : ℝ) * (∑ j : Fin m,
        quenchedCylinderIncrementMoment n ω start d hd j.castSucc) +
        2 * quenchedCylinderIncrementMoment n ω start d hd (Fin.last m) := by
      dsimp only [R]
      rw [integral_add (hsum.const_mul _) ((hint (Fin.last m)).const_mul 2),
        integral_const_mul, integral_const_mul,
        integral_finsetSum Finset.univ (fun j _ => hint j.castSucc)]
      rfl

/-- Duration vector for `n` working blocks followed by a remainder block. -/
def blockDurations {m : ℕ} (t s : ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc (fun _ : Fin m => t) s

lemma blockDurations_nonneg {m : ℕ} {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∀ j, 0 ≤ blockDurations (m := m) t s j := by
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [blockDurations, hs]
  · simp [blockDurations, ht]

@[simp] lemma blockDurations_castSucc {m : ℕ} (t s : ℝ) (j : Fin m) :
    blockDurations t s j.castSucc = t := by
  simp [blockDurations]

@[simp] lemma blockDurations_last {m : ℕ} (t s : ℝ) :
    blockDurations (m := m) t s (Fin.last m) = s := by
  simp [blockDurations]

lemma elapsedTime_blockDurations {m : ℕ} (t s : ℝ) :
    elapsedTime (blockDurations (m := m) t s) (Fin.last m) = (m : ℝ) * t + s := by
  unfold elapsedTime
  simp only [Fin.le_last, if_true]
  rw [Fin.sum_univ_castSucc]
  simp only [blockDurations_castSucc, blockDurations_last, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]


lemma annealedCylinderEndpointMoment_le (n : ℕ) [NeZero n]
    (start : Vertex n) {m : ℕ} (d : Fin (m + 1) → ℝ)
    (hd : ∀ j, 0 ≤ d j) :
    annealedCylinderEndpointMoment n start d hd ≤
      2 * (m : ℝ) * (∑ j : Fin m,
        annealedCylinderIncrementMoment n start d hd j.castSucc) +
      2 * annealedCylinderIncrementMoment n start d hd (Fin.last m) := by
  classical
  unfold annealedCylinderEndpointMoment annealedCylinderIncrementMoment
  calc
    (∑ ω : IceEnvironment n, (uniformData n).mass ω *
        quenchedCylinderEndpointMoment n ω start d hd) ≤
        ∑ ω : IceEnvironment n, (uniformData n).mass ω *
          (2 * (m : ℝ) * (∑ j : Fin m,
            quenchedCylinderIncrementMoment n ω start d hd j.castSucc) +
            2 * quenchedCylinderIncrementMoment n ω start d hd (Fin.last m)) := by
      apply Finset.sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (quenchedCylinderEndpointMoment_le n ω start d hd)
        (uniformData_mass_nonneg n ω)
    _ = ∑ ω : IceEnvironment n,
        (2 * (m : ℝ) * (∑ j : Fin m, (uniformData n).mass ω *
            quenchedCylinderIncrementMoment n ω start d hd j.castSucc) +
          2 * ((uniformData n).mass ω *
            quenchedCylinderIncrementMoment n ω start d hd (Fin.last m))) := by
      apply Finset.sum_congr rfl
      intro ω _
      simp only [mul_add, mul_assoc, Finset.mul_sum]
      ring
    _ = 2 * (m : ℝ) * (∑ ω : IceEnvironment n, ∑ j : Fin m,
          (uniformData n).mass ω *
            quenchedCylinderIncrementMoment n ω start d hd j.castSucc) +
        2 * ∑ ω : IceEnvironment n, (uniformData n).mass ω *
          quenchedCylinderIncrementMoment n ω start d hd (Fin.last m) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 2 * (m : ℝ) * (∑ j : Fin m, ∑ ω : IceEnvironment n,
          (uniformData n).mass ω *
            quenchedCylinderIncrementMoment n ω start d hd j.castSucc) +
        2 * ∑ ω : IceEnvironment n, (uniformData n).mass ω *
          quenchedCylinderIncrementMoment n ω start d hd (Fin.last m) := by
      rw [Finset.sum_comm]

/-- Finite-torus block inequality, conditional only on the exact cylinder
second-moment compatibility recorded above. -/
theorem annealedSecondMoment_block_of_compatibility (n : ℕ) [NeZero n]
    (start : Vertex n) (hC : CylinderSecondMomentCompatibility n start)
    (m : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    annealedSecondMoment n start ((m : ℝ) * t + s) ≤
      2 * (m : ℝ) ^ 2 * annealedSecondMoment n start t +
        2 * annealedSecondMoment n start s := by
  classical
  let d : Fin (m + 1) → ℝ := blockDurations t s
  have hd : ∀ j, 0 ≤ d j := blockDurations_nonneg ht hs
  have h := annealedCylinderEndpointMoment_le n start d hd
  have hc := hC m d hd
  rw [annealedCylinderEndpointMoment_eq, show elapsedTime d (Fin.last m) =
    (m : ℝ) * t + s from elapsedTime_blockDurations t s] at h
  simp_rw [hc] at h
  change annealedSecondMoment n start ((m : ℝ) * t + s) ≤ _ at h
  simp only [d, blockDurations_castSucc, blockDurations_last, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  convert h using 1
  ring

/-- The two-time squared-triangle estimate with the requested scopes
`0 ≤ s ≤ t`; it is the one-block case of the actual cylinder estimate. -/
theorem annealedSecondMoment_step_of_compatibility (n : ℕ) [NeZero n]
    (start : Vertex n) (hC : CylinderSecondMomentCompatibility n start)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    annealedSecondMoment n start t ≤
      2 * annealedSecondMoment n start s +
        2 * annealedSecondMoment n start (t - s) := by
  have h := annealedSecondMoment_block_of_compatibility n start hC 1
    (sub_nonneg.mpr hst) hs
  norm_num at h
  simpa [add_comm] using h

/-- The four finite-volume inputs assembled without any asymptotic claim. -/
theorem tauberian_inputs_of_compatibility (n : ℕ) [NeZero n]
    (start : Vertex n) (hC : CylinderSecondMomentCompatibility n start) :
    (∀ t : ℝ, 0 ≤ annealedSecondMoment n start t) ∧
    (∀ a b : ℝ, IntervalIntegrable (annealedSecondMoment n start) volume a b) ∧
    (∀ lam : ℝ, 0 < lam → IntegrableOn
      (fun t : ℝ => Real.exp (-lam * t) * annealedSecondMoment n start t)
      (Ioi (0 : ℝ))) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → annealedSecondMoment n start t ≤
      2 * annealedSecondMoment n start s +
        2 * annealedSecondMoment n start (t - s)) ∧
    (∀ (m : ℕ) (t s : ℝ), 0 ≤ t → 0 ≤ s →
      annealedSecondMoment n start ((m : ℝ) * t + s) ≤
        2 * (m : ℝ) ^ 2 * annealedSecondMoment n start t +
          2 * annealedSecondMoment n start s) := by
  refine ⟨annealedSecondMoment_nonneg n start,
    intervalIntegrable_annealedSecondMoment n start,
    (fun lam hlam => integrableOn_exp_mul_annealedSecondMoment n start hlam), ?_, ?_⟩
  · intro s t hs hst
    exact annealedSecondMoment_step_of_compatibility n start hC hs hst
  · intro m t s ht hs
    exact annealedSecondMoment_block_of_compatibility n start hC m ht hs


/-- Final form with the smallest remaining premise: only strictly positive
cylinder increments are assumed stationary.  All conclusions are finite-torus
statements and say nothing about an infinite-volume Gibbs limit. -/
theorem annealedSecondMoment_block_of_positive_increment_stationarity
    (n : ℕ) [NeZero n] (start : Vertex n)
    (hC : CylinderPositiveIncrementStationarity n start)
    (m : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    annealedSecondMoment n start ((m : ℝ) * t + s) ≤
      2 * (m : ℝ) ^ 2 * annealedSecondMoment n start t +
        2 * annealedSecondMoment n start s :=
  annealedSecondMoment_block_of_compatibility n start
    (cylinderCompatibility_of_positive n start hC) m ht hs

theorem annealedSecondMoment_step_of_positive_increment_stationarity
    (n : ℕ) [NeZero n] (start : Vertex n)
    (hC : CylinderPositiveIncrementStationarity n start)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    annealedSecondMoment n start t ≤
      2 * annealedSecondMoment n start s +
        2 * annealedSecondMoment n start (t - s) :=
  annealedSecondMoment_step_of_compatibility n start
    (cylinderCompatibility_of_positive n start hC) hs hst

theorem tauberian_inputs_of_positive_increment_stationarity
    (n : ℕ) [NeZero n] (start : Vertex n)
    (hC : CylinderPositiveIncrementStationarity n start) :
    (∀ t : ℝ, 0 ≤ annealedSecondMoment n start t) ∧
    (∀ a b : ℝ, IntervalIntegrable (annealedSecondMoment n start) volume a b) ∧
    (∀ lam : ℝ, 0 < lam → IntegrableOn
      (fun t : ℝ => Real.exp (-lam * t) * annealedSecondMoment n start t)
      (Ioi (0 : ℝ))) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → annealedSecondMoment n start t ≤
      2 * annealedSecondMoment n start s +
        2 * annealedSecondMoment n start (t - s)) ∧
    (∀ (m : ℕ) (t s : ℝ), 0 ≤ t → 0 ≤ s →
      annealedSecondMoment n start ((m : ℝ) * t + s) ≤
        2 * (m : ℝ) ^ 2 * annealedSecondMoment n start t +
          2 * annealedSecondMoment n start s) :=
  tauberian_inputs_of_compatibility n start (cylinderCompatibility_of_positive n start hC)

end

end SquareIce.TorusWalk
