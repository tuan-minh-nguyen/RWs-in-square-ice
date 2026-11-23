import SquareIce.TorusLimit.SupportedCrossDHeatBath

/-!
# Ordered induction for two zero-off-support finite laws

The finite-time coupling algebra does not require strict positivity on the
whole common ambient type.  It requires exact raw fibre marginals at supported
source pairs, and ordered couplings at supported ordered source pairs.
This file makes that distinction explicit and derives comparison of normalized
expectations once the two supported chains converge.
-/

open scoped BigOperators Topology
open Filter

namespace SquareIce.TorusLimit

open PositiveFiniteLaw

noncomputable section

local instance supportedCrossDOrderedPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

namespace SupportedFiniteLaw

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω] [LE Ω]

/-- A fibre based at a supported state has positive normalization, by its own
positive diagonal weight. -/
lemma fiberNorm_pos_of_support (μ : SupportedFiniteLaw Ω)
    {outside : Ω → Ω → Prop} (hrefl : ∀ x, outside x x)
    (x : Ω) (hx : μ.support x) : 0 < fiberNorm μ.weight outside x := by
  apply Finset.sum_pos'
  · intro y _
    unfold fiberWeight
    split_ifs
    · exact μ.weight_nonneg y
    · exact le_rfl
  · exact ⟨x, Finset.mem_univ x, by simp [fiberWeight, hrefl, μ.weight_pos x hx]⟩

lemma sum_fiberKernel_of_support (μ : SupportedFiniteLaw Ω)
    {outside : Ω → Ω → Prop} (hrefl : ∀ x, outside x x)
    (x : Ω) (hx : μ.support x) : ∑ y, fiberKernel μ.weight outside x y = 1 := by
  unfold fiberKernel
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (fiberNorm_pos_of_support μ hrefl x hx))

/-- Both coordinates of a source pair are actual supported states. -/
def SupportedPair (μ ν : SupportedFiniteLaw Ω) (p : Ω × Ω) : Prop :=
  μ.support p.1 ∧ ν.support p.2

/-- A synchronized update of two possibly zero-off-support laws.  The product
completion need not be stochastic at a forbidden source, so `sum_weight` and
`ordered` are asserted precisely at supported ordered pairs. -/
structure RawOrderedCoupledUpdate (μ ν : SupportedFiniteLaw Ω)
    (outside : Ω → Ω → Prop) where
  weight : (Ω × Ω) → (Ω × Ω) → ℝ
  nonneg : ∀ p q, 0 ≤ weight p q
  sum_weight : ∀ p, SupportedPair μ ν p → ∑ q, weight p q = 1
  fst_margin : ∀ p, SupportedPair μ ν p → ∀ x, ∑ y, weight p (x, y) =
    fiberKernel μ.weight outside p.1 x
  snd_margin : ∀ p, SupportedPair μ ν p → ∀ y, ∑ x, weight p (x, y) =
    fiberKernel ν.weight outside p.2 y
  ordered : ∀ p q, SupportedPair μ ν p → p.1 ≤ p.2 → weight p q ≠ 0 → q.1 ≤ q.2

/-- Complete supplied local couplings by the exact product kernel away from
supported ordered pairs.  On such pairs the supplied coupling is used without
modification. -/
def RawOrderedCoupledUpdate.of_local (μ ν : SupportedFiniteLaw Ω)
    (outside : Ω → Ω → Prop) (hrefl : ∀ x, outside x x)
    (C : ∀ p : Ω × Ω, SupportedPair μ ν p → p.1 ≤ p.2 →
      LocalOrderedFiberCoupling μ.weight ν.weight outside outside p.1 p.2) :
    RawOrderedCoupledUpdate μ ν outside where
  weight p q := if h : SupportedPair μ ν p ∧ p.1 ≤ p.2 then
    (C p h.1 h.2).weight q else
    fiberKernel μ.weight outside p.1 q.1 * fiberKernel ν.weight outside p.2 q.2
  nonneg p q := by
    by_cases hp : SupportedPair μ ν p ∧ p.1 ≤ p.2
    · rw [dif_pos hp]
      exact (C p hp.1 hp.2).nonneg q
    · rw [dif_neg hp]
      exact mul_nonneg
        (fiberKernel_nonneg_of_weight_nonneg μ.weight_nonneg _ _)
        (fiberKernel_nonneg_of_weight_nonneg ν.weight_nonneg _ _)
  sum_weight p hp := by
    by_cases ho : p.1 ≤ p.2
    · have h : SupportedPair μ ν p ∧ p.1 ≤ p.2 := ⟨hp, ho⟩
      simp only [dif_pos h]
      exact (C p hp ho).sum_weight
    · have h : ¬ (SupportedPair μ ν p ∧ p.1 ≤ p.2) := fun h => ho h.2
      simp only [dif_neg h, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [sum_fiberKernel_of_support ν hrefl p.2 hp.2]
      simpa only [mul_one] using sum_fiberKernel_of_support μ hrefl p.1 hp.1
  fst_margin p hp x := by
    by_cases ho : p.1 ≤ p.2
    · have h : SupportedPair μ ν p ∧ p.1 ≤ p.2 := ⟨hp, ho⟩
      simp only [dif_pos h]
      exact (C p hp ho).fst_margin x
    · have h : ¬ (SupportedPair μ ν p ∧ p.1 ≤ p.2) := fun h => ho h.2
      simp only [dif_neg h]
      simp_rw [← Finset.mul_sum]
      rw [sum_fiberKernel_of_support ν hrefl p.2 hp.2, mul_one]
  snd_margin p hp y := by
    by_cases ho : p.1 ≤ p.2
    · have h : SupportedPair μ ν p ∧ p.1 ≤ p.2 := ⟨hp, ho⟩
      simp only [dif_pos h]
      exact (C p hp ho).snd_margin y
    · have h : ¬ (SupportedPair μ ν p ∧ p.1 ≤ p.2) := fun h => ho h.2
      simp only [dif_neg h]
      rw [← Finset.sum_mul]
      rw [sum_fiberKernel_of_support μ hrefl p.1 hp.1, one_mul]
  ordered p q hp ho hq := by
    have h : SupportedPair μ ν p ∧ p.1 ≤ p.2 := ⟨hp, ho⟩
    rw [dif_pos h] at hq
    exact (C p hp ho).ordered q hq

/-- One joint update. -/
def coupledStep {μ ν : SupportedFiniteLaw Ω} {outside : Ω → Ω → Prop}
    (C : RawOrderedCoupledUpdate μ ν outside)
    (ρ : (Ω × Ω) → ℝ) (q : Ω × Ω) : ℝ := ∑ p, ρ p * C.weight p q

lemma coupledStep_nonneg {μ ν : SupportedFiniteLaw Ω} {outside : Ω → Ω → Prop}
    (C : RawOrderedCoupledUpdate μ ν outside)
    {ρ : (Ω × Ω) → ℝ} (hρ : ∀ p, 0 ≤ ρ p) (q : Ω × Ω) :
    0 ≤ coupledStep C ρ q := by
  apply Finset.sum_nonneg
  intro p _
  exact mul_nonneg (hρ p) (C.nonneg p q)

lemma fst_coupledStep {μ ν : SupportedFiniteLaw Ω} {outside : Ω → Ω → Prop}
    (C : RawOrderedCoupledUpdate μ ν outside) (ρ : (Ω × Ω) → ℝ)
    (hρ : ∀ p, ρ p ≠ 0 → SupportedPair μ ν p) (x : Ω) :
    (∑ y, coupledStep C ρ (x, y)) =
      heatBathStep μ.weight outside (fun a => ∑ b, ρ (a, b)) x := by
  simp only [coupledStep, heatBathStep, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum]
  by_cases hp : SupportedPair μ ν (a, b)
  · rw [C.fst_margin _ hp]
  · have hz : ρ (a, b) = 0 := by
      by_contra hz
      exact hp (hρ (a, b) hz)
    simp [hz]

lemma snd_coupledStep {μ ν : SupportedFiniteLaw Ω} {outside : Ω → Ω → Prop}
    (C : RawOrderedCoupledUpdate μ ν outside) (ρ : (Ω × Ω) → ℝ)
    (hρ : ∀ p, ρ p ≠ 0 → SupportedPair μ ν p) (y : Ω) :
    (∑ x, coupledStep C ρ (x, y)) =
      heatBathStep ν.weight outside (fun b => ∑ a, ρ (a, b)) y := by
  unfold coupledStep heatBathStep
  calc
    (∑ x, ∑ p, ρ p * C.weight p (x, y)) =
        ∑ p, ∑ x, ρ p * C.weight p (x, y) := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ x, ρ (a, b) * C.weight (a, b) (x, y) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ b, ∑ a, ∑ x, ρ (a, b) * C.weight (a, b) (x, y) := Finset.sum_comm
    _ = ∑ b, ∑ a, ρ (a, b) * fiberKernel ν.weight outside b y := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_sum]
      by_cases hp : SupportedPair μ ν (a, b)
      · rw [C.snd_margin _ hp]
      · have hz : ρ (a, b) = 0 := by
          by_contra hz
          exact hp (hρ (a, b) hz)
        simp [hz]
    _ = ∑ b, (∑ a, ρ (a, b)) * fiberKernel ν.weight outside b y := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]

variable {μ ν : SupportedFiniteLaw Ω} {outsideSchedule : ι → Ω → Ω → Prop}

/-- Scheduled coupled iteration of two raw laws. -/
def coupledRun (C : ∀ v, RawOrderedCoupledUpdate μ ν (outsideSchedule v))
    (schedule : ℕ → ι) (ρ : (Ω × Ω) → ℝ) : ℕ → (Ω × Ω) → ℝ
  | 0 => ρ
  | n + 1 => coupledStep (C (schedule n)) (coupledRun C schedule ρ n)

/-- Nonzero joint mass is supported in both coordinates and ordered. -/
def SupportedOrderedSupport (μ ν : SupportedFiniteLaw Ω) (ρ : (Ω × Ω) → ℝ) : Prop :=
  ∀ p, ρ p ≠ 0 → SupportedPair μ ν p ∧ p.1 ≤ p.2

lemma coupledStep_orderedSupport {v : ι}
    (C : RawOrderedCoupledUpdate μ ν (outsideSchedule v))
    {ρ : (Ω × Ω) → ℝ} (hρ : SupportedOrderedSupport μ ν ρ) :
    SupportedOrderedSupport μ ν (coupledStep C ρ) := by
  intro q hq
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  have hp' := mul_ne_zero_iff.mp hp
  have hs := hρ p hp'.1
  have ho := C.ordered p q hs.1 hs.2 hp'.2
  -- Both target coordinates are supported because the exact raw fibre
  -- kernels have zero weight at every forbidden target.
  constructor
  · constructor
    · by_contra hq1
      have hk := fiberKernel_eq_zero_offSupport μ (outsideSchedule v) p.1 q.1 hq1
      have hrow : (∑ y, C.weight p (q.1, y)) = 0 := (C.fst_margin p hs.1 q.1).trans hk
      have hle : C.weight p q ≤ ∑ y, C.weight p (q.1, y) :=
        Finset.single_le_sum (fun y _ => C.nonneg p (q.1, y)) (Finset.mem_univ q.2)
      rw [hrow] at hle
      exact hp'.2 (le_antisymm hle (C.nonneg p q))
    · by_contra hq2
      have hk := fiberKernel_eq_zero_offSupport ν (outsideSchedule v) p.2 q.2 hq2
      have hcol : (∑ x, C.weight p (x, q.2)) = 0 := (C.snd_margin p hs.1 q.2).trans hk
      have hle : C.weight p q ≤ ∑ x, C.weight p (x, q.2) :=
        Finset.single_le_sum (fun x _ => C.nonneg p (x, q.2)) (Finset.mem_univ q.1)
      rw [hcol] at hle
      exact hp'.2 (le_antisymm hle (C.nonneg p q))
  · exact ho

lemma coupledRun_nonneg
    (C : ∀ v, RawOrderedCoupledUpdate μ ν (outsideSchedule v))
    (schedule : ℕ → ι) {ρ : (Ω × Ω) → ℝ} (hρ : ∀ p, 0 ≤ ρ p) :
    ∀ n p, 0 ≤ coupledRun C schedule ρ n p := by
  intro n
  induction n with
  | zero => exact hρ
  | succ n ih => exact coupledStep_nonneg (C (schedule n)) ih

lemma coupledRun_orderedSupport
    (C : ∀ v, RawOrderedCoupledUpdate μ ν (outsideSchedule v))
    (schedule : ℕ → ι) {ρ : (Ω × Ω) → ℝ} (hρ : SupportedOrderedSupport μ ν ρ) :
    ∀ n, SupportedOrderedSupport μ ν (coupledRun C schedule ρ n) := by
  intro n
  induction n with
  | zero => exact hρ
  | succ n ih => exact coupledStep_orderedSupport (C (schedule n)) ih

lemma fst_coupledRun
    (C : ∀ v, RawOrderedCoupledUpdate μ ν (outsideSchedule v))
    (schedule : ℕ → ι) {ρ : (Ω × Ω) → ℝ} {source : Ω → ℝ}
    (hρordered : SupportedOrderedSupport μ ν ρ)
    (hfst : ∀ x, (∑ y, ρ (x, y)) = source x) (n : ℕ) (x : Ω) :
    (∑ y, coupledRun C schedule ρ n (x, y)) =
      iterateUpdates μ.weight outsideSchedule schedule source n x := by
  induction n generalizing x with
  | zero => exact hfst x
  | succ n ih =>
    change (∑ y, coupledStep (C (schedule n)) (coupledRun C schedule ρ n) (x, y)) = _
    have hpair : ∀ p, coupledRun C schedule ρ n p ≠ 0 → SupportedPair μ ν p :=
      fun p hp => (coupledRun_orderedSupport C schedule hρordered n p hp).1
    rw [fst_coupledStep _ _ hpair]
    unfold heatBathStep
    apply Finset.sum_congr rfl
    intro a _
    change (∑ b, coupledRun C schedule ρ n (a, b)) * _ = _
    rw [ih]

lemma snd_coupledRun
    (C : ∀ v, RawOrderedCoupledUpdate μ ν (outsideSchedule v))
    (schedule : ℕ → ι) {ρ : (Ω × Ω) → ℝ} {source : Ω → ℝ}
    (hρordered : SupportedOrderedSupport μ ν ρ)
    (hsnd : ∀ y, (∑ x, ρ (x, y)) = source y) (n : ℕ) (y : Ω) :
    (∑ x, coupledRun C schedule ρ n (x, y)) =
      iterateUpdates ν.weight outsideSchedule schedule source n y := by
  induction n generalizing y with
  | zero => exact hsnd y
  | succ n ih =>
    change (∑ x, coupledStep (C (schedule n)) (coupledRun C schedule ρ n) (x, y)) = _
    have hpair : ∀ p, coupledRun C schedule ρ n p ≠ 0 → SupportedPair μ ν p :=
      fun p hp => (coupledRun_orderedSupport C schedule hρordered n p hp).1
    rw [snd_coupledStep _ _ hpair]
    unfold heatBathStep
    apply Finset.sum_congr rfl
    intro b _
    change (∑ a, coupledRun C schedule ρ n (a, b)) * _ = _
    rw [ih]

/-- Finite-time comparison for any supported ordered initialization. -/
theorem iterateUpdates_sum_mul_le
    (C : ∀ v, RawOrderedCoupledUpdate μ ν (outsideSchedule v))
    (schedule : ℕ → ι) {ρ : (Ω × Ω) → ℝ} {sourceμ sourceν : Ω → ℝ}
    (hρnonneg : ∀ p, 0 ≤ ρ p) (hρordered : SupportedOrderedSupport μ ν ρ)
    (hfst : ∀ x, (∑ y, ρ (x, y)) = sourceμ x)
    (hsnd : ∀ y, (∑ x, ρ (x, y)) = sourceν y)
    {F : Ω → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b) (n : ℕ) :
    (∑ x, iterateUpdates μ.weight outsideSchedule schedule sourceμ n x * F x) ≤
      ∑ y, iterateUpdates ν.weight outsideSchedule schedule sourceν n y * F y := by
  have hf := fst_coupledRun C schedule hρordered hfst n
  have hs := snd_coupledRun C schedule hρordered hsnd n
  simp only [← hf, ← hs]
  rw [← sum_joint_fst (ρ := coupledRun C schedule ρ n) F,
    ← sum_joint_snd (ρ := coupledRun C schedule ρ n) F]
  exact sum_mul_fst_le_sum_mul_snd hF
    (coupledRun_nonneg C schedule hρnonneg n)
    (fun p hp => (coupledRun_orderedSupport C schedule hρordered n p hp).2)

lemma pointJoint_supportedOrderedSupport (x : State μ) (y : State ν)
    (hxy : x.1 ≤ y.1) : SupportedOrderedSupport μ ν (pointJoint x.1 y.1) := by
  intro p hp
  have hx : p.1 = x.1 := by
    by_contra hx
    simp [pointJoint, pointMass, hx] at hp
  have hy : p.2 = y.1 := by
    by_contra hy
    simp [pointJoint, pointMass, hy] at hp
  have hp' : p = (x.1, y.1) := Prod.ext hx hy
  subst p
  exact ⟨⟨x.2, y.2⟩, hxy⟩

/-- Point-mass finite-time comparison from the supplied local raw couplings. -/
theorem iterateUpdates_sum_mul_le_of_orderedPoints
    (hrefl : ∀ v x, outsideSchedule v x x)
    (C : ∀ v, ∀ p : Ω × Ω, SupportedPair μ ν p → p.1 ≤ p.2 →
      LocalOrderedFiberCoupling μ.weight ν.weight
        (outsideSchedule v) (outsideSchedule v) p.1 p.2)
    (schedule : ℕ → ι) (x : State μ) (y : State ν) (hxy : x.1 ≤ y.1)
    {F : Ω → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b) (n : ℕ) :
    (∑ z, iterateUpdates μ.weight outsideSchedule schedule (pointMass x.1) n z * F z) ≤
      ∑ z, iterateUpdates ν.weight outsideSchedule schedule (pointMass y.1) n z * F z := by
  let U : ∀ v, RawOrderedCoupledUpdate μ ν (outsideSchedule v) := fun v =>
    RawOrderedCoupledUpdate.of_local μ ν (outsideSchedule v) (hrefl v) (C v)
  exact iterateUpdates_sum_mul_le U schedule (pointJoint_nonneg x.1 y.1)
    (pointJoint_supportedOrderedSupport x y hxy) (fst_pointJoint x.1 y.1)
    (snd_pointJoint x.1 y.1) hF n

/-- Comparison of the two normalized limits, with convergence kept explicit. -/
theorem normalized_sum_mul_le_of_tendsto
    (hrefl : ∀ v x, outsideSchedule v x x)
    (C : ∀ v, ∀ p : Ω × Ω, SupportedPair μ ν p → p.1 ≤ p.2 →
      LocalOrderedFiberCoupling μ.weight ν.weight
        (outsideSchedule v) (outsideSchedule v) p.1 p.2)
    (schedule : ℕ → ι) (x : State μ) (y : State ν) (hxy : x.1 ≤ y.1)
    {F : Ω → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b)
    (hμlim : Tendsto (fun n =>
      ∑ z, iterateUpdates μ.weight outsideSchedule schedule (pointMass x.1) n z * F z)
      atTop (𝓝 ((∑ z, μ.weight z * F z) / ∑ z, μ.weight z)))
    (hνlim : Tendsto (fun n =>
      ∑ z, iterateUpdates ν.weight outsideSchedule schedule (pointMass y.1) n z * F z)
      atTop (𝓝 ((∑ z, ν.weight z * F z) / ∑ z, ν.weight z))) :
    (∑ z, μ.weight z * F z) / ∑ z, μ.weight z ≤
      (∑ z, ν.weight z * F z) / ∑ z, ν.weight z :=
  le_of_tendsto_of_tendsto hμlim hνlim (Eventually.of_forall
    (iterateUpdates_sum_mul_le_of_orderedPoints hrefl C schedule x y hxy hF))

/-- Full conditional cross-law theorem: supplied local ordered couplings and
supported irreducibility of a common periodic schedule imply comparison of
the two normalized increasing expectations. -/
theorem normalized_sum_mul_le_of_period_of_irreducible
    (μ ν : SupportedFiniteLaw Ω) [Nonempty (State μ)] [Nonempty (State ν)]
    (outside : ι → Ω → Ω → Prop)
    (hrefl : ∀ v x, outside v x x)
    (hsymm : ∀ v {x y}, outside v x y → outside v y x)
    (htrans : ∀ v {x y z}, outside v x y → outside v y z → outside v x z)
    (C : ∀ v, ∀ p : Ω × Ω, SupportedPair μ ν p → p.1 ≤ p.2 →
      LocalOrderedFiberCoupling μ.weight ν.weight (outside v) (outside v) p.1 p.2)
    {schedule : ℕ → ι} {T : ℕ} (hT : 0 < T)
    (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hirrμ : UpdateIrreducible schedule
      (fun v (a b : State μ) => outside v a.1 b.1))
    (hirrν : UpdateIrreducible schedule
      (fun v (a b : State ν) => outside v a.1 b.1))
    (x : State μ) (y : State ν) (hxy : x.1 ≤ y.1)
    {F : Ω → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b) :
    (∑ z, μ.weight z * F z) / ∑ z, μ.weight z ≤
      (∑ z, ν.weight z * F z) / ∑ z, ν.weight z := by
  apply normalized_sum_mul_le_of_tendsto hrefl C schedule x y hxy hF
  · exact tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_irreducible
      μ outside hrefl hsymm htrans hT hperiod hirrμ x F
  · exact tendsto_sum_iterateUpdates_pointMass_mul_of_period_of_irreducible
      ν outside hrefl hsymm htrans hT hperiod hirrν y F

/-- Connectivity version for two possibly different supported state spaces.
The cofinal schedule is common, while each law has its own static update
graph on its actual support. -/
theorem normalized_sum_mul_le_of_period_of_updateConnected
    (μ ν : SupportedFiniteLaw Ω) [Nonempty (State μ)] [Nonempty (State ν)]
    (outside : ι → Ω → Ω → Prop)
    (hrefl : ∀ v x, outside v x x)
    (hsymm : ∀ v {x y}, outside v x y → outside v y x)
    (htrans : ∀ v {x y z}, outside v x y → outside v y z → outside v x z)
    (C : ∀ v, ∀ p : Ω × Ω, SupportedPair μ ν p → p.1 ≤ p.2 →
      LocalOrderedFiberCoupling μ.weight ν.weight (outside v) (outside v) p.1 p.2)
    {schedule : ℕ → ι} {T : ℕ} (hT : 0 < T)
    (hperiod : ∀ j, schedule (j + T) = schedule j)
    (hfair : CofinalSchedule schedule)
    (hconnμ : UpdateConnected (fun v (a b : State μ) => outside v a.1 b.1))
    (hconnν : UpdateConnected (fun v (a b : State ν) => outside v a.1 b.1))
    (x : State μ) (y : State ν) (hxy : x.1 ≤ y.1)
    {F : Ω → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b) :
    (∑ z, μ.weight z * F z) / ∑ z, μ.weight z ≤
      (∑ z, ν.weight z * F z) / ∑ z, ν.weight z := by
  exact normalized_sum_mul_le_of_period_of_irreducible μ ν outside hrefl hsymm htrans
    C hT hperiod
    (updateIrreducible_of_cofinalSchedule_of_updateConnected
      (fun v a => hrefl v a.1) hfair hconnμ)
    (updateIrreducible_of_cofinalSchedule_of_updateConnected
      (fun v a => hrefl v a.1) hfair hconnν)
    x y hxy hF

end SupportedFiniteLaw

end
end SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.SupportedFiniteLaw.iterateUpdates_sum_mul_le_of_orderedPoints
#print axioms SquareIce.TorusLimit.SupportedFiniteLaw.normalized_sum_mul_le_of_period_of_irreducible
#print axioms SquareIce.TorusLimit.SupportedFiniteLaw.normalized_sum_mul_le_of_period_of_updateConnected
