import Mathlib.Analysis.SpecificLimits.Basic
import SquareIce.TorusLimit.AbsoluteProfileCouplingInduction

/-!
# Reachability and convergence of scheduled finite heat-bath chains

This file supplies the finite-Markov-chain component deliberately left open by
`AbsoluteProfileCouplingInduction`.  On a finite state space with a strictly
positive stationary law, the support of an iterated one-site heat-bath law is
characterized by paths in the scheduled update graph.  Self-loops make every
path extensible.  Consequently an irreducible periodic schedule has a common
positive periodic block.  A Doeblin contraction argument then proves genuine
convergence from every point mass to the stationary expectations.

No ordered coupling, global comparison, or adapted-profile irreducibility is
assumed.  Those geometric inputs remain separate.
-/

open scoped BigOperators Topology
open Filter

namespace SquareIce.TorusLimit.PositiveFiniteLaw

noncomputable section

local instance heatBathConvergencePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1200000

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

lemma fiberKernel_nonneg (μ : PositiveFiniteLaw Ω) {outside : Ω → Ω → Prop}
    (hrefl : ∀ x, outside x x) (x y : Ω) :
    0 ≤ fiberKernel μ.weight outside x y := by
  by_cases hxy : outside x y
  · exact div_nonneg (by
      simp only [fiberWeight, hxy, if_true]
      exact (μ.weight_pos y).le) (fiberNorm_pos μ hrefl x).le
  · simp [fiberKernel, fiberWeight, hxy]

lemma fiberKernel_pos (μ : PositiveFiniteLaw Ω) {outside : Ω → Ω → Prop}
    (hrefl : ∀ x, outside x x) {x y : Ω} (hxy : outside x y) :
    0 < fiberKernel μ.weight outside x y := by
  exact div_pos (by simp [fiberWeight, hxy, μ.weight_pos]) (fiberNorm_pos μ hrefl x)

lemma fiberKernel_eq_zero_iff (μ : PositiveFiniteLaw Ω) {outside : Ω → Ω → Prop}
    (hrefl : ∀ x, outside x x) (x y : Ω) :
    fiberKernel μ.weight outside x y = 0 ↔ ¬ outside x y := by
  constructor
  · intro hz hxy
    have hp := fiberKernel_pos μ hrefl hxy
    rw [hz] at hp
    exact (lt_irrefl 0 hp)
  · intro hxy
    simp [fiberKernel, fiberWeight, hxy]

lemma heatBathStep_nonneg (μ : PositiveFiniteLaw Ω) {outside : Ω → Ω → Prop}
    (hrefl : ∀ x, outside x x) {source : Ω → ℝ}
    (hsource : ∀ x, 0 ≤ source x) (y : Ω) :
    0 ≤ heatBathStep μ.weight outside source y := by
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (hsource x) (fiberKernel_nonneg μ hrefl x y)

lemma iterateUpdates_nonneg {ι Ω : Type*} [Fintype ι] [Fintype Ω] (μ : PositiveFiniteLaw Ω)
    {outside : ι → Ω → Ω → Prop} (hrefl : ∀ v x, outside v x x)
    (schedule : ℕ → ι) {source : Ω → ℝ} (hsource : ∀ x, 0 ≤ source x) :
    ∀ n y, 0 ≤ iterateUpdates μ.weight outside schedule source n y := by
  intro n
  induction n with
  | zero => exact hsource
  | succ n ih => exact heatBathStep_nonneg μ (hrefl _) ih

/-- Total mass is preserved by every exact heat-bath step. -/
lemma sum_heatBathStep (μ : PositiveFiniteLaw Ω) {outside : Ω → Ω → Prop}
    (hrefl : ∀ x, outside x x) (source : Ω → ℝ) :
    (∑ y, heatBathStep μ.weight outside source y) = ∑ x, source x := by
  unfold heatBathStep
  rw [Finset.sum_comm]
  calc
    (∑ x, ∑ y, source x * fiberKernel μ.weight outside x y) =
        ∑ x, source x * ∑ y, fiberKernel μ.weight outside x y := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
    _ = ∑ x, source x := by simp [sum_fiberKernel μ hrefl]

lemma sum_iterateUpdates {ι Ω : Type*} [Fintype ι] [Fintype Ω] (μ : PositiveFiniteLaw Ω)
    {outside : ι → Ω → Ω → Prop} (hrefl : ∀ v x, outside v x x)
    (schedule : ℕ → ι) (source : Ω → ℝ) (n : ℕ) :
    (∑ y, iterateUpdates μ.weight outside schedule source n y) = ∑ x, source x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (sum_heatBathStep μ (hrefl _) _).trans ih

lemma sum_pointMass (x : Ω) :
    (∑ z, pointMass x z) = 1 := by
  classical
  simp [pointMass]

/-- The exact finite-time reachability relation of the scheduled update graph.
The final step is taken at time `n`; no geometric classification of the fibres
is built into this definition. -/
inductive UpdateReachable (schedule : ℕ → ι) (outside : ι → Ω → Ω → Prop) :
    ℕ → Ω → Ω → Prop where
  | zero (x : Ω) : UpdateReachable schedule outside 0 x x
  | step {n : ℕ} {x y z : Ω}
      (h : UpdateReachable schedule outside n x y)
      (hyz : outside (schedule n) y z) :
      UpdateReachable schedule outside (n + 1) x z

/-- Positive finite-time mass from a point mass is exactly reachability in the
scheduled graph.  In particular irreducibility cannot be hidden in a positivity
assumption about an unrelated kernel. -/
theorem iterateUpdates_pointMass_pos_iff_reachable
    (μ : PositiveFiniteLaw Ω) {outside : ι → Ω → Ω → Prop}
    (hrefl : ∀ v x, outside v x x) (schedule : ℕ → ι) (n : ℕ) (x y : Ω) :
    0 < iterateUpdates μ.weight outside schedule (pointMass x) n y ↔
      UpdateReachable schedule outside n x y := by
  constructor
  · intro hpos
    induction n generalizing y with
    | zero =>
      by_cases hy : y = x
      · subst y
        exact UpdateReachable.zero x
      · simp [pointMass, hy] at hpos
    | succ n ih =>
      rw [iterateUpdates_succ] at hpos
      have hsum : (∑ a, iterateUpdates μ.weight outside schedule (pointMass x) n a *
          fiberKernel μ.weight (outside (schedule n)) a y) ≠ 0 := ne_of_gt hpos
      obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
      have hdist0 : iterateUpdates μ.weight outside schedule (pointMass x) n a ≠ 0 := by
        intro hz
        apply ha
        rw [hz, zero_mul]
      have hdist : 0 < iterateUpdates μ.weight outside schedule (pointMass x) n a :=
        lt_of_le_of_ne (iterateUpdates_nonneg μ hrefl schedule (by
          intro z
          unfold pointMass
          split_ifs <;> norm_num) n a) (Ne.symm hdist0)
      have hk : fiberKernel μ.weight (outside (schedule n)) a y ≠ 0 := by
        intro hz
        apply ha
        rw [hz, mul_zero]
      have hay : outside (schedule n) a y := by
        by_contra hn
        exact hk ((fiberKernel_eq_zero_iff μ (hrefl _) a y).2 hn)
      exact UpdateReachable.step (ih a hdist) hay
  · intro h
    induction h with
    | zero x => simp [pointMass]
    | @step n x y z h hyz ih =>
      rw [iterateUpdates_succ]
      apply Finset.sum_pos'
      · intro a _
        exact mul_nonneg (iterateUpdates_nonneg μ hrefl schedule (by
          intro t
          unfold pointMass
          split_ifs <;> norm_num) n a) (fiberKernel_nonneg μ (hrefl _) a z)
      · exact ⟨y, Finset.mem_univ y,
          mul_pos ih (fiberKernel_pos μ (hrefl _) hyz)⟩

/-- A reachable state remains reachable at every later time, by taking a
one-site heat-bath self-loop. -/
lemma UpdateReachable.of_le {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    {outside : ι → Ω → Ω → Prop} (hrefl : ∀ v x, outside v x x)
    {schedule : ℕ → ι} {n m : ℕ} {x y : Ω}
    (h : UpdateReachable schedule outside n x y) (hnm : n ≤ m) :
    UpdateReachable schedule outside m x y := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m hnm ih => exact UpdateReachable.step ih (hrefl _ _)

/-- A schedule is irreducible when every ordered pair has some finite directed
update path. -/
def UpdateIrreducible (schedule : ℕ → ι) (outside : ι → Ω → Ω → Prop) : Prop :=
  ∀ x y, ∃ n, UpdateReachable schedule outside n x y

/-- Row action of a finite real kernel. -/
def pushForward (K : Ω → Ω → ℝ) (source : Ω → ℝ) (y : Ω) : ℝ :=
  ∑ x, source x * K x y

/-- The stochasticity needed for the finite total-variation estimates. -/
structure FiniteStochasticKernel (K : Ω → Ω → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  sum : ∀ x, ∑ y, K x y = 1

/-- Unnormalized `ℓ¹` distance on the finite state space. -/
def l1Dist (p q : Ω → ℝ) : ℝ := ∑ x, |p x - q x|

lemma l1Dist_nonneg (p q : Ω → ℝ) : 0 ≤ l1Dist p q := by
  apply Finset.sum_nonneg
  intro x _
  exact abs_nonneg _

lemma pushForward_sub (K : Ω → Ω → ℝ) (p q : Ω → ℝ) (y : Ω) :
    pushForward K p y - pushForward K q y =
      pushForward K (fun x => p x - q x) y := by
  unfold pushForward
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Every stochastic finite kernel is `ℓ¹`-nonexpansive. -/
lemma pushForward_l1Dist_le {K : Ω → Ω → ℝ}
    (hK : FiniteStochasticKernel K) (p q : Ω → ℝ) :
    l1Dist (pushForward K p) (pushForward K q) ≤ l1Dist p q := by
  unfold l1Dist
  calc
    (∑ y, |pushForward K p y - pushForward K q y|) =
        ∑ y, |∑ x, (p x - q x) * K x y| := by
      apply Finset.sum_congr rfl
      intro y _
      rw [pushForward_sub]
      rfl
    _ ≤ ∑ y, ∑ x, |(p x - q x) * K x y| := by
      apply Finset.sum_le_sum
      intro y _
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, ∑ x, |p x - q x| * K x y := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      rw [abs_mul, abs_of_nonneg (hK.nonneg x y)]
    _ = ∑ x, ∑ y, |p x - q x| * K x y := Finset.sum_comm
    _ = ∑ x, |p x - q x| := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, hK.sum, mul_one]

/-- Doeblin contraction when every row dominates the same measure.
The common mass cancels in the difference of two probability laws. -/
lemma pushForward_l1Dist_le_of_common_lower_bound {K : Ω → Ω → ℝ}
    (hK : FiniteStochasticKernel K) {ν : Ω → ℝ} (hν : ∀ x y, ν y ≤ K x y)
    {p q : Ω → ℝ} (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    l1Dist (pushForward K p) (pushForward K q) ≤
      (1 - ∑ y, ν y) * l1Dist p q := by
  have hzero : ∑ x, (p x - q x) = 0 := by
    rw [Finset.sum_sub_distrib, hp, hq, sub_self]
  have hrow (x : Ω) : (∑ y, (K x y - ν y)) = 1 - ∑ y, ν y := by
    rw [Finset.sum_sub_distrib, hK.sum]
  have hdiff (y : Ω) : pushForward K p y - pushForward K q y =
      ∑ x, (p x - q x) * (K x y - ν y) := by
    rw [pushForward_sub]
    unfold pushForward
    symm
    calc
      (∑ x, (p x - q x) * (K x y - ν y)) =
          (∑ x, (p x - q x) * K x y) - ν y * ∑ x, (p x - q x) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = ∑ x, (p x - q x) * K x y := by rw [hzero, mul_zero, sub_zero]
  unfold l1Dist
  calc
    (∑ y, |pushForward K p y - pushForward K q y|) =
        ∑ y, |∑ x, (p x - q x) * (K x y - ν y)| := by
      apply Finset.sum_congr rfl
      intro y _
      rw [hdiff]
    _ ≤ ∑ y, ∑ x, |(p x - q x) * (K x y - ν y)| := by
      apply Finset.sum_le_sum
      intro y _
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, ∑ x, |p x - q x| * (K x y - ν y) := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hν x y))]
    _ = ∑ x, ∑ y, |p x - q x| * (K x y - ν y) := Finset.sum_comm
    _ = ∑ x, |p x - q x| * (1 - ∑ y, ν y) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, hrow]
    _ = (1 - ∑ y, ν y) * ∑ x, |p x - q x| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

/-- Doeblin contraction for a uniform lower bound on every entry. -/
lemma pushForward_l1Dist_le_of_minorization {K : Ω → Ω → ℝ}
    (hK : FiniteStochasticKernel K) {δ : ℝ} (hδ : ∀ x y, δ ≤ K x y)
    {p q : Ω → ℝ} (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    l1Dist (pushForward K p) (pushForward K q) ≤
      (1 - (Fintype.card Ω : ℝ) * δ) * l1Dist p q := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (pushForward_l1Dist_le_of_common_lower_bound hK (ν := fun _ => δ) hδ hp hq)

/-- A lower bound at a single common state gives the contraction used
when two strip laws can realize the same reference column. -/
lemma pushForward_l1Dist_le_of_common_atom {K : Ω → Ω → ℝ}
    (hK : FiniteStochasticKernel K) (a : Ω) {δ : ℝ} (hδ : ∀ x, δ ≤ K x a)
    {p q : Ω → ℝ} (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    l1Dist (pushForward K p) (pushForward K q) ≤ (1 - δ) * l1Dist p q := by
  have hbound (x y : Ω) : (if y = a then δ else 0) ≤ K x y := by
    by_cases h : y = a
    · simpa [h] using hδ x
    · simpa [h] using hK.nonneg x y
  simpa using pushForward_l1Dist_le_of_common_lower_bound hK hbound hp hq

lemma one_sub_card_mul_nonneg {K : Ω → Ω → ℝ} [Nonempty Ω]
    (hK : FiniteStochasticKernel K) {δ : ℝ} (hδ : ∀ x y, δ ≤ K x y) :
    0 ≤ 1 - (Fintype.card Ω : ℝ) * δ := by
  let x : Ω := Classical.choice inferInstance
  have hrow : (∑ y, (K x y - δ)) = 1 - (Fintype.card Ω : ℝ) * δ := by
    simp [Finset.sum_sub_distrib, hK.sum, nsmul_eq_mul]
  rw [← hrow]
  exact Finset.sum_nonneg (fun y _ => sub_nonneg.mpr (hδ x y))

/-- The exact one-site kernels are stochastic in the present finite positive
setting. -/
lemma finiteStochasticKernel_fiberKernel (μ : PositiveFiniteLaw Ω)
    {outside : Ω → Ω → Prop} (hrefl : ∀ x, outside x x) :
    FiniteStochasticKernel (fiberKernel μ.weight outside) where
  nonneg := fiberKernel_nonneg μ hrefl
  sum := sum_fiberKernel μ hrefl

lemma heatBathStep_l1Dist_le (μ : PositiveFiniteLaw Ω)
    {outside : Ω → Ω → Prop} (hrefl : ∀ x, outside x x) (p q : Ω → ℝ) :
    l1Dist (heatBathStep μ.weight outside p) (heatBathStep μ.weight outside q) ≤
      l1Dist p q := by
  exact pushForward_l1Dist_le (finiteStochasticKernel_fiberKernel μ hrefl) p q

/-- Distance to the stationary law is nonincreasing in actual time, so it
suffices to prove convergence along a cofinal sequence of blocks. -/
lemma iterateUpdates_l1Dist_antitone {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (μ : PositiveFiniteLaw Ω)
    {outside : ι → Ω → Ω → Prop}
    (hrefl : ∀ v x, outside v x x)
    (hsymm : ∀ v {x y}, outside v x y → outside v y x)
    (htrans : ∀ v {x y z}, outside v x y → outside v y z → outside v x z)
    (schedule : ℕ → ι) (source : Ω → ℝ) :
    Antitone (fun n => l1Dist
      (iterateUpdates μ.weight outside schedule source n) μ.weight) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have h := heatBathStep_l1Dist_le μ (hrefl (schedule b))
      (iterateUpdates μ.weight outside schedule source b) μ.weight
    have hμ : heatBathStep μ.weight (outside (schedule b)) μ.weight = μ.weight := by
      funext y
      exact heatBathStep_self μ (hrefl _) (hsymm _) (htrans _) y
    rw [hμ] at h
    exact h.trans ih

/-- Linearity of the finite-time law in its source.  The row for coordinate
`x` is precisely the chain started at `pointMass x`. -/
lemma iterateUpdates_eq_sum_pointMass (μ : PositiveFiniteLaw Ω)
    {outside : ι → Ω → Ω → Prop} (_hrefl : ∀ v x, outside v x x)
    (schedule : ℕ → ι) (source : Ω → ℝ) (n : ℕ) (y : Ω) :
    iterateUpdates μ.weight outside schedule source n y =
      ∑ x, source x * iterateUpdates μ.weight outside schedule (pointMass x) n y := by
  induction n generalizing source y with
  | zero => classical simp [pointMass]
  | succ n ih =>
    rw [iterateUpdates_succ]
    unfold heatBathStep
    calc
      (∑ a, iterateUpdates μ.weight outside schedule source n a *
          fiberKernel μ.weight (outside (schedule n)) a y) =
          ∑ a, (∑ x, source x *
            iterateUpdates μ.weight outside schedule (pointMass x) n a) *
            fiberKernel μ.weight (outside (schedule n)) a y := by
        apply Finset.sum_congr rfl
        intro a _
        rw [ih]
      _ = ∑ x, source x * ∑ a,
          iterateUpdates μ.weight outside schedule (pointMass x) n a *
            fiberKernel μ.weight (outside (schedule n)) a y := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = ∑ x, source x * iterateUpdates μ.weight outside schedule
          (pointMass x) (n + 1) y := by
        apply Finset.sum_congr rfl
        intro x _
        rw [iterateUpdates_succ]
        rfl

/-- Prefix decomposition of scheduled iteration. -/
lemma iterateUpdates_add (μ : PositiveFiniteLaw Ω)
    {outside : ι → Ω → Ω → Prop} (schedule : ℕ → ι) (source : Ω → ℝ)
    (m n : ℕ) :
    iterateUpdates μ.weight outside schedule source (m + n) =
      iterateUpdates μ.weight outside (fun k => schedule (m + k))
        (iterateUpdates μ.weight outside schedule source m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega, iterateUpdates_succ, ih]
    rfl

/-- A period also holds at every multiple of that period, with an arbitrary
offset. -/
lemma schedule_mul_add_of_period {ι : Type*} [Fintype ι] {schedule : ℕ → ι} {T : ℕ}
    (hperiod : ∀ k, schedule (k + T) = schedule k) :
    ∀ m k, schedule (m * T + k) = schedule k := by
  intro m
  induction m with
  | zero => intro k; simp
  | succ m ih =>
    intro k
    calc
      schedule ((m + 1) * T + k) = schedule ((m * T + k) + T) := by
        rw [Nat.succ_mul]
        congr 1
        omega
      _ = schedule (m * T + k) := hperiod _
      _ = schedule k := ih k

/-- The rows of an arbitrary finite-time block form a stochastic matrix. -/
lemma finiteStochasticKernel_iterateUpdates_pointMass (μ : PositiveFiniteLaw Ω)
    {outside : ι → Ω → Ω → Prop} (hrefl : ∀ v x, outside v x x)
    (schedule : ℕ → ι) (L : ℕ) :
    FiniteStochasticKernel (fun x y =>
      iterateUpdates μ.weight outside schedule (pointMass x) L y) where
  nonneg x y := iterateUpdates_nonneg μ hrefl schedule (by
    intro z
    unfold pointMass
    split_ifs <;> norm_num) L y
  sum x := by
    rw [sum_iterateUpdates μ hrefl, sum_pointMass]

/-- Finite positivity gives one explicit uniform minorant for a matrix. -/
lemma exists_uniform_lowerBound {K : Ω → Ω → ℝ} [Nonempty Ω]
    (hK : ∀ x y, 0 < K x y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y, δ ≤ K x y := by
  classical
  let S : Finset ℝ := Finset.univ.image (fun p : Ω × Ω => K p.1 p.2)
  have hS : S.Nonempty := by
    apply Finset.image_nonempty.mpr
    exact Finset.univ_nonempty
  let δ : ℝ := S.min' hS
  have hδmem : δ ∈ S := Finset.min'_mem S hS
  have hδpos : 0 < δ := by
    rcases Finset.mem_image.mp hδmem with ⟨p, _, hp⟩
    rw [← hp]
    exact hK p.1 p.2
  refine ⟨δ, hδpos, fun x y => ?_⟩
  apply Finset.min'_le
  apply Finset.mem_image.mpr
  exact ⟨(x, y), Finset.mem_univ _, rfl⟩

lemma one_sub_card_mul_lt_one [Nonempty Ω] {δ : ℝ} (hδ : 0 < δ) :
    1 - (Fintype.card Ω : ℝ) * δ < 1 := by
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : 0 < (Fintype.card Ω : ℝ) * δ := mul_pos hc hδ
  linarith

/-- When `L` is a period, every successive block is the same explicit finite
matrix action. -/
lemma iterateUpdates_succ_mul_of_period (μ : PositiveFiniteLaw Ω)
    {outside : ι → Ω → Ω → Prop} (hrefl : ∀ v x, outside v x x)
    {schedule : ℕ → ι} {L : ℕ} (hperiod : ∀ j, schedule (j + L) = schedule j)
    (source : Ω → ℝ) (k : ℕ) (y : Ω) :
    iterateUpdates μ.weight outside schedule source ((k + 1) * L) y =
      ∑ a, iterateUpdates μ.weight outside schedule source (k * L) a *
        iterateUpdates μ.weight outside schedule (pointMass a) L y := by
  rw [Nat.succ_mul, iterateUpdates_add]
  have hs : (fun j => schedule (k * L + j)) = schedule := by
    funext j
    exact schedule_mul_add_of_period hperiod k j
  rw [hs]
  exact iterateUpdates_eq_sum_pointMass μ hrefl schedule _ L y

/-- Explicit geometric error estimate at multiples of a minorized periodic
block. -/
lemma l1Dist_pointMass_mul_period_le (μ : PositiveFiniteLaw Ω)
    {outside : ι → Ω → Ω → Prop}
    (hrefl : ∀ v x, outside v x x)
    (hsymm : ∀ v {x y}, outside v x y → outside v y x)
    (htrans : ∀ v {x y z}, outside v x y → outside v y z → outside v x z)
    {schedule : ℕ → ι} {L : ℕ} (hperiod : ∀ j, schedule (j + L) = schedule j)
    (x : Ω) {δ : ℝ} (hδ : ∀ a b, δ ≤
      iterateUpdates μ.weight outside schedule (pointMass a) L b) (k : ℕ) :
    l1Dist (iterateUpdates μ.weight outside schedule (pointMass x) (k * L))
      μ.weight ≤ (1 - (Fintype.card Ω : ℝ) * δ) ^ k *
        l1Dist (pointMass x) μ.weight := by
  let : Nonempty Ω := ⟨x⟩
  let c : ℝ := 1 - (Fintype.card Ω : ℝ) * δ
  have hc : 0 ≤ c := one_sub_card_mul_nonneg
    (finiteStochasticKernel_iterateUpdates_pointMass μ hrefl schedule L) hδ
  induction k with
  | zero => simp
  | succ k ih =>
    let K : Ω → Ω → ℝ := fun a b =>
      iterateUpdates μ.weight outside schedule (pointMass a) L b
    have hK : FiniteStochasticKernel K :=
      finiteStochasticKernel_iterateUpdates_pointMass μ hrefl schedule L
    have hp : ∑ a, iterateUpdates μ.weight outside schedule
        (pointMass x) (k * L) a = 1 := by
      rw [sum_iterateUpdates μ hrefl, sum_pointMass]
    have hcontract := pushForward_l1Dist_le_of_minorization hK hδ hp μ.sum_weight
    have hfirst : pushForward K
        (iterateUpdates μ.weight outside schedule (pointMass x) (k * L)) =
        iterateUpdates μ.weight outside schedule (pointMass x) ((k + 1) * L) := by
      funext y
      exact (iterateUpdates_succ_mul_of_period μ hrefl hperiod (pointMass x) k y).symm
    have hsecond : pushForward K μ.weight = μ.weight := by
      funext y
      change (∑ a, μ.weight a *
        iterateUpdates μ.weight outside schedule (pointMass a) L y) = μ.weight y
      rw [← iterateUpdates_eq_sum_pointMass μ hrefl,
        iterateUpdates_self μ hrefl hsymm htrans]
    rw [hfirst, hsecond] at hcontract
    change l1Dist (iterateUpdates μ.weight outside schedule (pointMass x) ((k + 1) * L))
      μ.weight ≤ c * l1Dist (iterateUpdates μ.weight outside schedule
        (pointMass x) (k * L)) μ.weight at hcontract
    calc
      l1Dist (iterateUpdates μ.weight outside schedule (pointMass x) ((k + 1) * L))
          μ.weight ≤ c * l1Dist (iterateUpdates μ.weight outside schedule
            (pointMass x) (k * L)) μ.weight := hcontract
      _ ≤ c * (c ^ k * l1Dist (pointMass x) μ.weight) :=
        mul_le_mul_of_nonneg_left ih hc
      _ = c ^ (k + 1) * l1Dist (pointMass x) μ.weight := by ring

/-- **Doeblin convergence in total variation.** A strictly minorized periodic
block gives genuine convergence to the stationary law from a point mass. -/
theorem tendsto_l1Dist_pointMass_of_period_of_minorization
    (μ : PositiveFiniteLaw Ω) {outside : ι → Ω → Ω → Prop}
    (hrefl : ∀ v x, outside v x x)
    (hsymm : ∀ v {x y}, outside v x y → outside v y x)
    (htrans : ∀ v {x y z}, outside v x y → outside v y z → outside v x z)
    {schedule : ℕ → ι} {L : ℕ} (hL : 0 < L)
    (hperiod : ∀ j, schedule (j + L) = schedule j) (x : Ω)
    {δ : ℝ} (hδpos : 0 < δ) (hδ : ∀ a b, δ ≤
      iterateUpdates μ.weight outside schedule (pointMass a) L b) :
    Tendsto (fun n => l1Dist
      (iterateUpdates μ.weight outside schedule (pointMass x) n) μ.weight)
      atTop (𝓝 0) := by
  let : Nonempty Ω := ⟨x⟩
  let c : ℝ := 1 - (Fintype.card Ω : ℝ) * δ
  have hc : 0 ≤ c := one_sub_card_mul_nonneg
    (finiteStochasticKernel_iterateUpdates_pointMass μ hrefl schedule L) hδ
  have hc1 : c < 1 := one_sub_card_mul_lt_one hδpos
  have hblocks : Tendsto (fun k => l1Dist
      (iterateUpdates μ.weight outside schedule (pointMass x) (k * L)) μ.weight)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun k => l1Dist_nonneg _ _) (fun k =>
      l1Dist_pointMass_mul_period_le μ hrefl hsymm htrans hperiod x hδ k)
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc1).mul_const
      (l1Dist (pointMass x) μ.weight)
    simpa [c] using hpow
  have hanti := iterateUpdates_l1Dist_antitone μ hrefl hsymm htrans schedule
    (pointMass x)
  have hstrict : StrictMono (fun k : ℕ => k * L) := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) hL
  apply (tendsto_iff_tendsto_subseq_of_antitone hanti hstrict.tendsto_atTop).2
  simpa [Function.comp_def] using hblocks

/-- Positive entries in one periodic block suffice; the uniform minorant is
extracted from finiteness rather than assumed numerically. -/
theorem tendsto_l1Dist_pointMass_of_period_of_blockPos
    (μ : PositiveFiniteLaw Ω) {outside : ι → Ω → Ω → Prop}
    (hrefl : ∀ v x, outside v x x)
    (hsymm : ∀ v {x y}, outside v x y → outside v y x)
    (htrans : ∀ v {x y z}, outside v x y → outside v y z → outside v x z)
    {schedule : ℕ → ι} {L : ℕ} (hL : 0 < L)
    (hperiod : ∀ j, schedule (j + L) = schedule j) (x : Ω)
    (hblock : ∀ a b, 0 <
      iterateUpdates μ.weight outside schedule (pointMass a) L b) :
    Tendsto (fun n => l1Dist
      (iterateUpdates μ.weight outside schedule (pointMass x) n) μ.weight)
      atTop (𝓝 0) := by
  let : Nonempty Ω := ⟨x⟩
  obtain ⟨δ, hδpos, hδ⟩ := exists_uniform_lowerBound hblock
  exact tendsto_l1Dist_pointMass_of_period_of_minorization
    μ hrefl hsymm htrans hL hperiod x hδpos hδ

/-- Finite total-variation convergence implies convergence of every real
finite expectation, with an explicit finite-sum bound. -/
theorem tendsto_sum_mul_of_l1Dist {p : ℕ → Ω → ℝ} (q : Ω → ℝ)
    (hlim : Tendsto (fun n => l1Dist (p n) q) atTop (𝓝 0)) (F : Ω → ℝ) :
    Tendsto (fun n => ∑ x, p n x * F x) atTop (𝓝 (∑ x, q x * F x)) := by
  have hbound (n : ℕ) :
      |(∑ x, p n x * F x) - ∑ x, q x * F x| ≤
        l1Dist (p n) q * ∑ x, |F x| := by
    calc
      |(∑ x, p n x * F x) - ∑ x, q x * F x| =
          |∑ x, (p n x - q x) * F x| := by
        rw [← Finset.sum_sub_distrib]
        apply congrArg abs
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ ≤ ∑ x, |(p n x - q x) * F x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, |p n x - q x| * |F x| := by
        apply Finset.sum_congr rfl
        intro x _
        rw [abs_mul]
      _ ≤ ∑ x, |p n x - q x| * (∑ y, |F y|) := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact Finset.single_le_sum (fun y _ => abs_nonneg (F y)) (Finset.mem_univ x)
      _ = l1Dist (p n) q * ∑ x, |F x| := by
        rw [l1Dist, Finset.sum_mul]
  have hupper : Tendsto (fun n => l1Dist (p n) q * ∑ x, |F x|) atTop (𝓝 0) := by
    simpa using hlim.mul_const (∑ x, |F x|)
  have habs : Tendsto (fun n =>
      |(∑ x, p n x * F x) - ∑ x, q x * F x|) atTop (𝓝 0) :=
    squeeze_zero (fun n => abs_nonneg _) hbound hupper
  have hdiff : Tendsto (fun n =>
      (∑ x, p n x * F x) - ∑ x, q x * F x) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero (fun n =>
      (∑ x, p n x * F x) - ∑ x, q x * F x)).2
    simpa [Function.comp_def] using habs
  have hadd := hdiff.add_const (∑ x, q x * F x)
  simpa using hadd

/-- This is exactly the scalar convergence gate consumed by
`stationary_sum_mul_le_of_orderedPoints_of_tendsto`, proved from a positive
periodic block rather than postulated. -/
theorem tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_blockPos
    (μ : PositiveFiniteLaw Ω) {outside : ι → Ω → Ω → Prop}
    (hrefl : ∀ v x, outside v x x)
    (hsymm : ∀ v {x y}, outside v x y → outside v y x)
    (htrans : ∀ v {x y z}, outside v x y → outside v y z → outside v x z)
    {schedule : ℕ → ι} {L : ℕ} (hL : 0 < L)
    (hperiod : ∀ j, schedule (j + L) = schedule j) (x : Ω)
    (hblock : ∀ a b, 0 <
      iterateUpdates μ.weight outside schedule (pointMass a) L b) (F : Ω → ℝ) :
    Tendsto (fun n => ∑ z,
      iterateUpdates μ.weight outside schedule (pointMass x) n z * F z)
      atTop (𝓝 (∑ z, μ.weight z * F z)) := by
  exact tendsto_sum_mul_of_l1Dist μ.weight
    (tendsto_l1Dist_pointMass_of_period_of_blockPos
      μ hrefl hsymm htrans hL hperiod x hblock) F

/-- Irreducibility of a periodic scheduled graph produces one common positive
block whose length is itself a period.  Self-loops pad all finitely many paths;
no primitivity or stationary initialization is assumed separately. -/
theorem exists_periodic_positive_block_of_irreducible
    (μ : PositiveFiniteLaw Ω) {outside : ι → Ω → Ω → Prop}
    (hrefl : ∀ v x, outside v x x) {schedule : ℕ → ι} {T : ℕ}
    (hT : 0 < T) (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hirr : UpdateIrreducible schedule outside) :
    ∃ L : ℕ, 0 < L ∧ (∀ j, schedule (j + L) = schedule j) ∧
      ∀ x y, 0 < iterateUpdates μ.weight outside schedule (pointMass x) L y := by
  choose N hN using fun p : Ω × Ω => hirr p.1 p.2
  let B : ℕ := Finset.univ.sup N
  let L : ℕ := (B + 1) * T
  have hNB (p : Ω × Ω) : N p ≤ B := by
    exact Finset.le_sup (f := N) (Finset.mem_univ p)
  have hT1 : 1 ≤ T := hT
  have hL : 0 < L := Nat.mul_pos (Nat.succ_pos B) hT
  refine ⟨L, hL, ?_, ?_⟩
  · intro j
    have h := schedule_mul_add_of_period hperiod (B + 1) j
    simpa only [L, Nat.add_comm] using h
  · intro x y
    let p : Ω × Ω := (x, y)
    have hle : N p ≤ L := calc
      N p ≤ B := hNB p
      _ ≤ B + 1 := Nat.le_succ B
      _ = (B + 1) * 1 := by simp
      _ ≤ (B + 1) * T := Nat.mul_le_mul_left (B + 1) hT1
      _ = L := rfl
    have hp : UpdateReachable schedule outside L x y := by
      exact UpdateReachable.of_le hrefl (hN p) hle
    exact (iterateUpdates_pointMass_pos_iff_reachable μ hrefl schedule L x y).2 hp

/-- **Convergence from irreducibility of the actual scheduled update graph.**
The resulting theorem supplies both point-mass convergence hypotheses required
by the ordered global CBC induction, once the same schedule is shown to be
irreducible for the two finite positive laws in question. -/
theorem tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_irreducible
    (μ : PositiveFiniteLaw Ω) {outside : ι → Ω → Ω → Prop}
    (hrefl : ∀ v x, outside v x x)
    (hsymm : ∀ v {x y}, outside v x y → outside v y x)
    (htrans : ∀ v {x y z}, outside v x y → outside v y z → outside v x z)
    {schedule : ℕ → ι} {T : ℕ} (hT : 0 < T)
    (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hirr : UpdateIrreducible schedule outside) (x : Ω) (F : Ω → ℝ) :
    Tendsto (fun n => ∑ z,
      iterateUpdates μ.weight outside schedule (pointMass x) n z * F z)
      atTop (𝓝 (∑ z, μ.weight z * F z)) := by
  obtain ⟨L, hL, hperiodL, hblock⟩ :=
    exists_periodic_positive_block_of_irreducible μ hrefl hT hperiod hirr
  exact tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_blockPos
    μ hrefl hsymm htrans hL hperiodL x hblock F

/-- Static edges of the scheduled state graph, forgetting the time at which a
coordinate is updated. -/
def UpdateEdge (outside : ι → Ω → Ω → Prop) (x y : Ω) : Prop :=
  ∃ v, outside v x y

/-- Connectedness of the static update graph. -/
def UpdateConnected (outside : ι → Ω → Ω → Prop) : Prop :=
  ∀ x y, Relation.ReflTransGen (UpdateEdge outside) x y

/-- Every coordinate occurs at arbitrarily late times. -/
def CofinalSchedule (schedule : ℕ → ι) : Prop :=
  ∀ v n, ∃ m, n ≤ m ∧ schedule m = v

/-- Connectedness and cofinal coordinate visits imply irreducibility of the
actual timed relation.  The waiting steps are literal heat-bath self-loops. -/
theorem updateIrreducible_of_cofinalSchedule_of_updateConnected
    {outside : ι → Ω → Ω → Prop} (hrefl : ∀ v x, outside v x x)
    {schedule : ℕ → ι} (hfair : CofinalSchedule schedule)
    (hconn : UpdateConnected outside) : UpdateIrreducible schedule outside := by
  intro x y
  have hpath : Relation.ReflTransGen (UpdateEdge outside) x y := hconn x y
  induction hpath with
  | refl => exact ⟨0, UpdateReachable.zero x⟩
  | @tail y z hxy hyz ih =>
    rcases ih with ⟨n, hn⟩
    rcases hyz with ⟨v, hv⟩
    obtain ⟨m, hnm, hm⟩ := hfair v n
    refine ⟨m + 1, ?_⟩
    apply UpdateReachable.step (UpdateReachable.of_le hrefl hn hnm)
    rw [hm]
    exact hv

/-- Scalar convergence with irreducibility reduced to the static graph and a
cofinal schedule. -/
theorem tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_updateConnected
    (μ : PositiveFiniteLaw Ω) {outside : ι → Ω → Ω → Prop}
    (hrefl : ∀ v x, outside v x x)
    (hsymm : ∀ v {x y}, outside v x y → outside v y x)
    (htrans : ∀ v {x y z}, outside v x y → outside v y z → outside v x z)
    {schedule : ℕ → ι} {T : ℕ} (hT : 0 < T)
    (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hfair : CofinalSchedule schedule) (hconn : UpdateConnected outside)
    (x : Ω) (F : Ω → ℝ) :
    Tendsto (fun n => ∑ z,
      iterateUpdates μ.weight outside schedule (pointMass x) n z * F z)
      atTop (𝓝 (∑ z, μ.weight z * F z)) :=
  tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_irreducible
    μ hrefl hsymm htrans hT hperiod
      (updateIrreducible_of_cofinalSchedule_of_updateConnected hrefl hfair hconn) x F

/-- **Ordered-induction assembly with proved convergence.** This replaces both
Tendsto premises of `stationary_sum_mul_le_of_orderedPoints_of_tendsto` by the
same explicit graph and periodic-schedule inputs.  It remains conditional on
the genuinely ordered local updates `C`; no stationary initial coupling or
independent-sign premise is used. -/
theorem stationary_sum_mul_le_of_orderedPoints_of_period_of_updateConnected
    {μ ν : PositiveFiniteLaw Ω} {outsideSchedule : ι → Ω → Ω → Prop}
    [LE Ω] (C : ∀ v, OrderedCoupledUpdate μ ν (outsideSchedule v))
    (hrefl : ∀ v x, outsideSchedule v x x)
    (hsymm : ∀ v {x y}, outsideSchedule v x y → outsideSchedule v y x)
    (htrans : ∀ v {x y z}, outsideSchedule v x y → outsideSchedule v y z →
      outsideSchedule v x z)
    {schedule : ℕ → ι} {T : ℕ} (hT : 0 < T)
    (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hfair : CofinalSchedule schedule) (hconn : UpdateConnected outsideSchedule)
    (x y : Ω) (hxy : x ≤ y) {F : Ω → ℝ}
    (hF : ∀ {a b}, a ≤ b → F a ≤ F b) :
    (∑ z, μ.weight z * F z) ≤ ∑ z, ν.weight z * F z := by
  apply stationary_sum_mul_le_of_orderedPoints_of_tendsto C schedule x y hxy hF
  · exact tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_updateConnected
      μ hrefl hsymm htrans hT hperiod hfair hconn x F
  · exact tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_updateConnected
      ν hrefl hsymm htrans hT hperiod hfair hconn y F

end
end SquareIce.TorusLimit.PositiveFiniteLaw
