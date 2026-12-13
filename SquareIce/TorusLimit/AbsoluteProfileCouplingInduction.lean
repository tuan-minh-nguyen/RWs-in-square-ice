import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Conditional-weight induction for absolute-profile outer laws

This file isolates the non-trivial finite-time part of the conditional form of
Holley's criterion. The laws are genuine finite positive weight functions,
not a fixed independent-sign mixture. A heat-bath step uses the fiber obtained
by changing one coordinate and leaving every other coordinate fixed. Its
stationarity follows from detailed balance. A synchronized ordered coupling
of the one-coordinate fibers then gives ordered marginals after any finite
number of updates, and hence comparison of every increasing observable.

The final stationary comparison deliberately keeps convergence of the scalar
expectations as a hypothesis. This file proves neither convergence of a
Glauber chain nor the one-dimensional monotone coupling from tail domination.
Those are interfaces to further work, not hidden probabilistic assumptions
about square ice. In particular, no `B_pos`/`B_sym` boundary model is defined
here and no global square-ice FKG/CBC theorem is claimed.
-/

open scoped BigOperators
open Filter

namespace SquareIce.TorusLimit

open scoped Topology

noncomputable section

local instance absoluteProfileCouplingInductionPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Two configurations have the same exterior at `v`. -/
def SameOutside {ι α : Type*} (v : ι) (x y : ι → α) : Prop :=
  ∀ u, u ≠ v → x u = y u

lemma SameOutside.refl {ι α : Type*} (v : ι) (x : ι → α) : SameOutside v x x :=
  fun _ _ => rfl

lemma SameOutside.symm {ι α : Type*} {v : ι} {x y : ι → α}
    (h : SameOutside v x y) : SameOutside v y x :=
  fun u hu => (h u hu).symm

lemma SameOutside.trans {ι α : Type*} {v : ι} {x y z : ι → α}
    (hxy : SameOutside v x y) (hyz : SameOutside v y z) : SameOutside v x z :=
  fun u hu => (hxy u hu).trans (hyz u hu)

/-- A strictly positive probability mass function on a finite type. The
ambient type is allowed to be just the admissible configurations for a
particular boundary condition. -/
structure PositiveFiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  weight_pos : ∀ x, 0 < weight x
  sum_weight : ∑ x, weight x = 1

namespace PositiveFiniteLaw

variable {ι Ω α : Type*} [Fintype ι] [Fintype Ω]

/-- The weight of `y` in the one-site fiber over `x`. -/
def fiberWeight (w : Ω → ℝ) (outside : Ω → Ω → Prop) (x y : Ω) : ℝ :=
  if outside x y then w y else 0

/-- Normalizing mass of a one-site fiber. -/
def fiberNorm (w : Ω → ℝ) (outside : Ω → Ω → Prop) (x : Ω) : ℝ :=
  ∑ y, fiberWeight w outside x y

/-- The exact normalized heat-bath kernel on a one-site fiber. With zero
fiber normalization it is zero; this case does not occur for a positive law
with a reflexive exterior relation. -/
def fiberKernel (w : Ω → ℝ) (outside : Ω → Ω → Prop) (x y : Ω) : ℝ :=
  fiberWeight w outside x y / fiberNorm w outside x

lemma fiberNorm_congr {w : Ω → ℝ} {outside : Ω → Ω → Prop}
    (hsymm : ∀ {x y}, outside x y → outside y x)
    (htrans : ∀ {x y z}, outside x y → outside y z → outside x z)
    {x y : Ω} (hxy : outside x y) :
    fiberNorm w outside x = fiberNorm w outside y := by
  unfold fiberNorm fiberWeight
  apply Finset.sum_congr rfl
  intro z _
  by_cases hxz : outside x z
  · have hyz : outside y z := htrans (hsymm hxy) hxz
    simp [hxz, hyz]
  · have hyz : ¬ outside y z := fun hyz => hxz (htrans hxy hyz)
    simp [hxz, hyz]

lemma fiberNorm_pos (μ : PositiveFiniteLaw Ω) {outside : Ω → Ω → Prop}
    (hrefl : ∀ x, outside x x) (x : Ω) :
    0 < fiberNorm μ.weight outside x := by
  apply Finset.sum_pos'
  · intro y _
    unfold fiberWeight
    split_ifs
    · exact (μ.weight_pos y).le
    · exact le_rfl
  · refine ⟨x, Finset.mem_univ x, ?_⟩
    simp [fiberWeight, hrefl, μ.weight_pos]

/-- Normalization of every positive one-site fiber. -/
lemma sum_fiberKernel (μ : PositiveFiniteLaw Ω) {outside : Ω → Ω → Prop}
    (hrefl : ∀ x, outside x x) (x : Ω) :
    ∑ y, fiberKernel μ.weight outside x y = 1 := by
  have hnorm := ne_of_gt (fiberNorm_pos μ hrefl x)
  unfold fiberKernel
  rw [← Finset.sum_div]
  exact div_self hnorm

/-- Detailed balance for the exact fiber kernel. No irreducibility or
normalization of the ambient weight is needed for this algebraic identity. -/
lemma mul_fiberKernel_detailedBalance (w : Ω → ℝ) {outside : Ω → Ω → Prop}
    (hsymm : ∀ {x y}, outside x y → outside y x)
    (htrans : ∀ {x y z}, outside x y → outside y z → outside x z)
    (x y : Ω) :
    w x * fiberKernel w outside x y = w y * fiberKernel w outside y x := by
  by_cases hxy : outside x y
  · have hnorm := fiberNorm_congr (w := w) (outside := outside) hsymm htrans hxy
    simp only [fiberKernel, fiberWeight, hxy, hsymm hxy, if_true]
    rw [hnorm]
    ring
  · have hyx : ¬ outside y x := fun hyx => hxy (hsymm hyx)
    simp [fiberKernel, fiberWeight, hxy, hyx]

/-- The exact one-site heat-bath update of arbitrary weights. -/
def heatBathStep (w : Ω → ℝ) (outside : Ω → Ω → Prop)
    (source : Ω → ℝ) (y : Ω) : ℝ :=
  ∑ x, source x * fiberKernel w outside x y

/-- The weighted outer law is stationary under its own one-site update. This
is a fiber-sum identity, not conservation under an arbitrary surrogate sign
kernel. -/
lemma heatBathStep_self (μ : PositiveFiniteLaw Ω) {outside : Ω → Ω → Prop}
    (hrefl : ∀ x, outside x x)
    (hsymm : ∀ {x y}, outside x y → outside y x)
    (htrans : ∀ {x y z}, outside x y → outside y z → outside x z)
    (y : Ω) :
    heatBathStep μ.weight outside μ.weight y = μ.weight y := by
  unfold heatBathStep
  calc
    (∑ x, μ.weight x * fiberKernel μ.weight outside x y) =
        ∑ x, μ.weight y * fiberKernel μ.weight outside y x := by
      apply Finset.sum_congr rfl
      intro x _
      exact mul_fiberKernel_detailedBalance μ.weight (outside := outside) hsymm htrans x y
    _ = μ.weight y * ∑ x, fiberKernel μ.weight outside y x := by
      rw [Finset.mul_sum]
    _ = μ.weight y := by rw [sum_fiberKernel μ hrefl, mul_one]

/-- Actual scheduled iteration of possibly different one-site fibers. -/
def iterateUpdates (w : Ω → ℝ) (outside : ι → Ω → Ω → Prop)
    (schedule : ℕ → ι) (source : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => source
  | n + 1 => heatBathStep w (outside (schedule n))
      (iterateUpdates w outside schedule source n)

@[simp] lemma iterateUpdates_zero {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (w : Ω → ℝ) (outside : ι → Ω → Ω → Prop)
    (schedule : ℕ → ι) (source : Ω → ℝ) :
    iterateUpdates w outside schedule source 0 = source := rfl

@[simp] lemma iterateUpdates_succ {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (w : Ω → ℝ) (outside : ι → Ω → Ω → Prop)
    (schedule : ℕ → ι) (source : Ω → ℝ) (n : ℕ) :
    iterateUpdates w outside schedule source (n + 1) =
      heatBathStep w (outside (schedule n))
        (iterateUpdates w outside schedule source n) := rfl

lemma iterateUpdates_self {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (μ : PositiveFiniteLaw Ω) {outside : ι → Ω → Ω → Prop}
    (hrefl : ∀ v x, outside v x x)
    (hsymm : ∀ v {x y}, outside v x y → outside v y x)
    (htrans : ∀ v {x y z}, outside v x y → outside v y z → outside v x z)
    (schedule : ℕ → ι) (n : ℕ) :
    iterateUpdates μ.weight outside schedule μ.weight n = μ.weight := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext y
    change heatBathStep μ.weight (outside (schedule n))
      (iterateUpdates μ.weight outside schedule μ.weight n) y = μ.weight y
    rw [ih]
    exact heatBathStep_self μ (hrefl _) (hsymm _) (htrans _) y

/-- Specialization to the exterior relation used in DCHLRR (2.2). -/
abbrev profileKernel (w : (ι → α) → ℝ) [Fintype α] (v : ι) :
    (ι → α) → (ι → α) → ℝ :=
  fiberKernel w (SameOutside v)

/-- Detailed balance for literal coordinate profiles. -/
lemma profile_detailedBalance (w : (ι → α) → ℝ) [Fintype α]
    (v : ι) (x y : ι → α) :
    w x * profileKernel w v x y = w y * profileKernel w v y x :=
  mul_fiberKernel_detailedBalance w (outside := SameOutside v) SameOutside.symm SameOutside.trans x y

variable [LE Ω]

/-- A synchronized coupling of a one-coordinate update. Its two marginal
conditions are equalities with the exact heat-bath kernels. `ordered` only
constrains the support: outside that support the real weights are zero. -/
structure OrderedCoupledUpdate (μ ν : PositiveFiniteLaw Ω)
    (outside : Ω → Ω → Prop) where
  weight : (Ω × Ω) → (Ω × Ω) → ℝ
  nonneg : ∀ p q, 0 ≤ weight p q
  sum_weight : ∀ p, ∑ q, weight p q = 1
  fst_margin : ∀ p x, ∑ y, weight p (x, y) =
    fiberKernel μ.weight outside p.1 x
  snd_margin : ∀ p y, ∑ x, weight p (x, y) =
    fiberKernel ν.weight outside p.2 y
  ordered : ∀ p q, p.1 ≤ p.2 → weight p q ≠ 0 → q.1 ≤ q.2

variable {μ ν : PositiveFiniteLaw Ω} {outside : Ω → Ω → Prop}

/-- One step of the joint weight. -/
def coupledStep (C : OrderedCoupledUpdate μ ν outside)
    (ρ : (Ω × Ω) → ℝ) (q : Ω × Ω) : ℝ :=
  ∑ p, ρ p * C.weight p q

lemma coupledStep_nonneg (C : OrderedCoupledUpdate μ ν outside)
    {ρ : (Ω × Ω) → ℝ} (hρ : ∀ p, 0 ≤ ρ p) (q : Ω × Ω) :
    0 ≤ coupledStep C ρ q := by
  apply Finset.sum_nonneg
  intro p _
  exact mul_nonneg (hρ p) (C.nonneg p q)

/-- The first marginal of a synchronized step is the actual heat-bath step. -/
lemma fst_coupledStep (C : OrderedCoupledUpdate μ ν outside)
    (ρ : (Ω × Ω) → ℝ) (x : Ω) :
    (∑ y, coupledStep C ρ (x, y)) =
      heatBathStep μ.weight outside (fun a => ∑ b, ρ (a, b)) x := by
  simp only [coupledStep, heatBathStep, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum, C.fst_margin]

/-- The second marginal of a synchronized step is the actual heat-bath step. -/
lemma snd_coupledStep (C : OrderedCoupledUpdate μ ν outside)
    (ρ : (Ω × Ω) → ℝ) (y : Ω) :
    (∑ x, coupledStep C ρ (x, y)) =
      heatBathStep ν.weight outside (fun b => ∑ a, ρ (a, b)) y := by
  unfold coupledStep heatBathStep
  calc
    (∑ x, ∑ p, ρ p * C.weight p (x, y)) =
        ∑ p, ∑ x, ρ p * C.weight p (x, y) := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ x, ρ (a, b) * C.weight (a, b) (x, y) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ b, ∑ a, ∑ x, ρ (a, b) * C.weight (a, b) (x, y) :=
      Finset.sum_comm
    _ = ∑ b, ∑ a, ρ (a, b) * fiberKernel ν.weight outside b y := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_sum, C.snd_margin]
    _ = ∑ b, (∑ a, ρ (a, b)) * fiberKernel ν.weight outside b y := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]

variable {outsideSchedule : ι → Ω → Ω → Prop}

/-- Finite scheduled iteration of the synchronized kernels. -/
def coupledRun (C : ∀ v, OrderedCoupledUpdate μ ν (outsideSchedule v))
    (schedule : ℕ → ι) (ρ : (Ω × Ω) → ℝ) : ℕ → (Ω × Ω) → ℝ
  | 0 => ρ
  | n + 1 => coupledStep (C (schedule n)) (coupledRun C schedule ρ n)

/-- Support orderedness: every pair of nonzero joint weight is pointwise
ordered. -/
def OrderedSupport (ρ : (Ω × Ω) → ℝ) : Prop :=
  ∀ p, ρ p ≠ 0 → p.1 ≤ p.2

lemma coupledStep_orderedSupport
    (C : OrderedCoupledUpdate μ ν outside)
    {ρ : (Ω × Ω) → ℝ} (hρ : OrderedSupport ρ) :
    OrderedSupport (coupledStep C ρ) := by
  intro q hq
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  have hp' := mul_ne_zero_iff.mp hp
  exact C.ordered p q (hρ p hp'.1) hp'.2

lemma coupledRun_nonneg {ι Ω : Type*} [Fintype ι] [Fintype Ω] [LE Ω]
    {μ ν : PositiveFiniteLaw Ω} {outsideSchedule : ι → Ω → Ω → Prop}
    (C : ∀ v, OrderedCoupledUpdate μ ν (outsideSchedule v))
    (schedule : ℕ → ι) {ρ : (Ω × Ω) → ℝ} (hρ : ∀ p, 0 ≤ ρ p) :
    ∀ n p, 0 ≤ coupledRun C schedule ρ n p := by
  intro n
  induction n with
  | zero => exact hρ
  | succ n ih => exact coupledStep_nonneg (C (schedule n)) ih

lemma coupledRun_orderedSupport {ι Ω : Type*} [Fintype ι] [Fintype Ω] [LE Ω]
    {μ ν : PositiveFiniteLaw Ω} {outsideSchedule : ι → Ω → Ω → Prop}
    (C : ∀ v, OrderedCoupledUpdate μ ν (outsideSchedule v))
    (schedule : ℕ → ι) {ρ : (Ω × Ω) → ℝ} (hρ : OrderedSupport ρ) :
    ∀ n, OrderedSupport (coupledRun C schedule ρ n) := by
  intro n
  induction n with
  | zero => exact hρ
  | succ n ih => exact coupledStep_orderedSupport (C (schedule n)) ih

/-- Exact first-marginal identity for the whole finite run. -/
lemma fst_coupledRun {ι Ω : Type*} [Fintype ι] [Fintype Ω] [LE Ω]
    {μ ν : PositiveFiniteLaw Ω} {outsideSchedule : ι → Ω → Ω → Prop}
    (C : ∀ v, OrderedCoupledUpdate μ ν (outsideSchedule v))
    (schedule : ℕ → ι) {ρ : (Ω × Ω) → ℝ} {source : Ω → ℝ}
    (hfst : ∀ x, (∑ y, ρ (x, y)) = source x) (n : ℕ) (x : Ω) :
    (∑ y, coupledRun C schedule ρ n (x, y)) =
      iterateUpdates μ.weight outsideSchedule schedule source n x := by
  induction n generalizing x with
  | zero => exact hfst x
  | succ n ih =>
    change (∑ y, coupledStep (C (schedule n)) (coupledRun C schedule ρ n) (x, y)) = _
    rw [fst_coupledStep]
    unfold heatBathStep
    apply Finset.sum_congr rfl
    intro a _
    change (∑ b, coupledRun C schedule ρ n (a, b)) * _ = _
    rw [ih]

/-- Exact second-marginal identity for the whole finite run. -/
lemma snd_coupledRun {ι Ω : Type*} [Fintype ι] [Fintype Ω] [LE Ω]
    {μ ν : PositiveFiniteLaw Ω} {outsideSchedule : ι → Ω → Ω → Prop}
    (C : ∀ v, OrderedCoupledUpdate μ ν (outsideSchedule v))
    (schedule : ℕ → ι) {ρ : (Ω × Ω) → ℝ} {source : Ω → ℝ}
    (hsnd : ∀ y, (∑ x, ρ (x, y)) = source y) (n : ℕ) (y : Ω) :
    (∑ x, coupledRun C schedule ρ n (x, y)) =
      iterateUpdates ν.weight outsideSchedule schedule source n y := by
  induction n generalizing y with
  | zero => exact hsnd y
  | succ n ih =>
    change (∑ x, coupledStep (C (schedule n)) (coupledRun C schedule ρ n) (x, y)) = _
    rw [snd_coupledStep]
    unfold heatBathStep
    apply Finset.sum_congr rfl
    intro b _
    change (∑ a, coupledRun C schedule ρ n (a, b)) * _ = _
    rw [ih]

/-- An ordered joint weight compares every increasing observable pointwise on
its support. -/
lemma sum_mul_fst_le_sum_mul_snd
    {F : Ω → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b) {ρ : (Ω × Ω) → ℝ}
    (hρnonneg : ∀ p, 0 ≤ ρ p) (hρ : OrderedSupport ρ) :
    (∑ p, ρ p * F p.1) ≤ ∑ p, ρ p * F p.2 := by
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : ρ p = 0
  · simp [hp]
  · exact mul_le_mul_of_nonneg_left (hF (hρ p hp)) (hρnonneg p)

/-- Expand a first-coordinate expectation as an expectation on the joint
space. -/
lemma sum_joint_fst {Ω : Type*} [Fintype Ω] [LE Ω] {ρ : (Ω × Ω) → ℝ} (F : Ω → ℝ) :
    (∑ p, ρ p * F p.1) = ∑ x, (∑ y, ρ (x, y)) * F x := by
  simp only [Fintype.sum_prod_type, Finset.sum_mul]

/-- Expand a second-coordinate expectation as an expectation on the joint
space. -/
lemma sum_joint_snd {Ω : Type*} [Fintype Ω] [LE Ω] {ρ : (Ω × Ω) → ℝ} (F : Ω → ℝ) :
    (∑ p, ρ p * F p.2) = ∑ y, (∑ x, ρ (x, y)) * F y := by
  calc
    (∑ p, ρ p * F p.2) = ∑ x, ∑ y, ρ (x, y) * F y :=
      Fintype.sum_prod_type _
    _ = ∑ y, ∑ x, ρ (x, y) * F y := Finset.sum_comm
    _ = ∑ y, (∑ x, ρ (x, y)) * F y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul]

/-- **Finite-time ordered comparison.** After any fixed number of synchronized
updates, the two exact heat-bath marginals compare on every increasing
observable. -/
theorem iterateUpdates_sum_mul_le
    (C : ∀ v, OrderedCoupledUpdate μ ν (outsideSchedule v))
    (schedule : ℕ → ι) {ρ : (Ω × Ω) → ℝ} {sourceμ sourceν : Ω → ℝ}
    (hρnonneg : ∀ p, 0 ≤ ρ p) (hρordered : OrderedSupport ρ)
    (hfst : ∀ x, (∑ y, ρ (x, y)) = sourceμ x)
    (hsnd : ∀ y, (∑ x, ρ (x, y)) = sourceν y)
    {F : Ω → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b) (n : ℕ) :
    (∑ x, iterateUpdates μ.weight outsideSchedule schedule sourceμ n x * F x) ≤
      ∑ y, iterateUpdates ν.weight outsideSchedule schedule sourceν n y * F y := by
  have hf := fst_coupledRun C schedule hfst n
  have hs := snd_coupledRun C schedule hsnd n
  simp only [← hf, ← hs]
  rw [← sum_joint_fst (ρ := coupledRun C schedule ρ n) F,
    ← sum_joint_snd (ρ := coupledRun C schedule ρ n) F]
  exact sum_mul_fst_le_sum_mul_snd hF
    (coupledRun_nonneg C schedule hρnonneg n)
    (coupledRun_orderedSupport C schedule hρordered n)

/-- The stationary comparison follows as soon as the two scalar expectation
sequences are known to converge to the stationary expectations. No
coupling-game or limiting assertion is hidden in this implication. -/
theorem stationary_sum_mul_le_of_tendsto {ι Ω : Type*} [Fintype ι] [Fintype Ω] [LE Ω]
    {μ ν : PositiveFiniteLaw Ω}
    {F : Ω → ℝ}
    {outsideSchedule : ι → Ω → Ω → Prop} (schedule : ℕ → ι)
    (sourceμ sourceν : Ω → ℝ)
    (hμlim : Tendsto (fun n =>
      ∑ x, iterateUpdates μ.weight outsideSchedule schedule sourceμ n x * F x)
      atTop (𝓝 (∑ x, μ.weight x * F x)))
    (hνlim : Tendsto (fun n =>
      ∑ y, iterateUpdates ν.weight outsideSchedule schedule sourceν n y * F y)
      atTop (𝓝 (∑ y, ν.weight y * F y)))
    (hrun : ∀ n,
      (∑ x, iterateUpdates μ.weight outsideSchedule schedule sourceμ n x * F x) ≤
        ∑ y, iterateUpdates ν.weight outsideSchedule schedule sourceν n y * F y) :
    (∑ x, μ.weight x * F x) ≤ ∑ y, ν.weight y * F y :=
  le_of_tendsto_of_tendsto hμlim hνlim (Eventually.of_forall hrun)

/-- Combined reduction: local ordered couplings and scalar convergence imply
comparison of the two stationary outer laws. -/
theorem stationary_sum_mul_le_of_coupling_of_tendsto
    (C : ∀ v, OrderedCoupledUpdate μ ν (outsideSchedule v))
    (schedule : ℕ → ι) {ρ : (Ω × Ω) → ℝ} {sourceμ sourceν : Ω → ℝ}
    (hρnonneg : ∀ p, 0 ≤ ρ p) (hρordered : OrderedSupport ρ)
    (hfst : ∀ x, (∑ y, ρ (x, y)) = sourceμ x)
    (hsnd : ∀ y, (∑ x, ρ (x, y)) = sourceν y)
    {F : Ω → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b)
    (hμlim : Tendsto (fun n =>
      ∑ x, iterateUpdates μ.weight outsideSchedule schedule sourceμ n x * F x)
      atTop (𝓝 (∑ x, μ.weight x * F x)))
    (hνlim : Tendsto (fun n =>
      ∑ y, iterateUpdates ν.weight outsideSchedule schedule sourceν n y * F y)
      atTop (𝓝 (∑ y, ν.weight y * F y))) :
    (∑ x, μ.weight x * F x) ≤ ∑ y, ν.weight y * F y :=
  stationary_sum_mul_le_of_tendsto schedule sourceμ sourceν hμlim hνlim
    (iterateUpdates_sum_mul_le C schedule hρnonneg hρordered hfst hsnd hF)

/-- A point mass, used to give a non-circular ordered initialization. -/
def pointMass (x : Ω) (z : Ω) : ℝ := if z = x then 1 else 0

/-- The joint point mass at an ordered pair. -/
def pointJoint (x y : Ω) (p : Ω × Ω) : ℝ :=
  pointMass x p.1 * pointMass y p.2

lemma pointJoint_nonneg {Ω : Type*} [Fintype Ω] [LE Ω]
    (x y : Ω) (p : Ω × Ω) : 0 ≤ pointJoint x y p := by
  unfold pointJoint pointMass
  split_ifs <;> norm_num

lemma pointJoint_orderedSupport {Ω : Type*} [Fintype Ω] [LE Ω] {x y : Ω} (hxy : x ≤ y) :
    OrderedSupport (pointJoint x y) := by
  intro p hp
  have hx : p.1 = x := by
    by_contra hx
    simp [pointJoint, pointMass, hx] at hp
  have hy : p.2 = y := by
    by_contra hy
    simp [pointJoint, pointMass, hy] at hp
  have hp' : p = (x, y) := Prod.ext hx hy
  rw [hp']
  exact hxy

lemma fst_pointJoint {Ω : Type*} [Fintype Ω] [LE Ω] (x y a : Ω) :
    (∑ b, pointJoint x y (a, b)) = pointMass x a := by
  classical
  simp [pointJoint, pointMass, mul_ite]

lemma snd_pointJoint {Ω : Type*} [Fintype Ω] [LE Ω] (x y b : Ω) :
    (∑ a, pointJoint x y (a, b)) = pointMass y b := by
  classical
  simp [pointJoint, pointMass]

/-- Comparison from one ordered pair of initial configurations. The initial
joint law is a point mass, not an ordered coupling of the two stationary laws.
The two convergence hypotheses are consequently substantive and cannot be
discharged merely by stationarity. -/
theorem stationary_sum_mul_le_of_orderedPoints_of_tendsto
    (C : ∀ v, OrderedCoupledUpdate μ ν (outsideSchedule v))
    (schedule : ℕ → ι) (x y : Ω) (hxy : x ≤ y)
    {F : Ω → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b)
    (hμlim : Tendsto (fun n =>
      ∑ z, iterateUpdates μ.weight outsideSchedule schedule (pointMass x) n z * F z)
      atTop (𝓝 (∑ z, μ.weight z * F z)))
    (hνlim : Tendsto (fun n =>
      ∑ z, iterateUpdates ν.weight outsideSchedule schedule (pointMass y) n z * F z)
      atTop (𝓝 (∑ z, ν.weight z * F z))) :
    (∑ z, μ.weight z * F z) ≤ ∑ z, ν.weight z * F z :=
  stationary_sum_mul_le_of_coupling_of_tendsto C schedule
    (ρ := pointJoint x y) (sourceμ := pointMass x) (sourceν := pointMass y)
    (pointJoint_nonneg x y) (pointJoint_orderedSupport hxy)
    (fst_pointJoint x y) (snd_pointJoint x y) hF hμlim hνlim

end PositiveFiniteLaw

end
end SquareIce.TorusLimit
