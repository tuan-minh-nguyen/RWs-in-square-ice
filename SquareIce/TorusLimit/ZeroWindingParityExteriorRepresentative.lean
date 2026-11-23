import SquareIce.TorusLimit.ZeroWindingExteriorIntegralLimit

/-!
# An exact common representative on a period-stable exterior domain

The frozen domain is the odd/even parity class.  It is nonempty, proper, and
invariant under every even period.  On this domain, changing the sign of every
height whose four neighbours vanish is an involution of each actual
zero-winding exterior fibre.  This computes the fibre expectation of one
nonconstant height cylinder by one common full-plane bounded continuous
function.  No infinite-volume DLR equation or Gibbs uniqueness is asserted.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

private lemma adjacent_swap {x y : Lattice} (hxy : Adjacent x y) : Adjacent y x := by
  rcases hxy with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

/-- The odd-first-coordinate/even-second-coordinate parity class. -/
def parityExteriorDomain : Set Lattice :=
  {z | ∃ a b : ℤ, z = (2 * a + 1, 2 * b)}

/-- A non-anchor point of the frozen domain. -/
def parityPoint : Lattice := (1, 0)

lemma parityPoint_mem : parityPoint ∈ parityExteriorDomain := by
  exact ⟨0, 0, by norm_num [parityPoint]⟩

lemma origin_not_mem_parityExteriorDomain : (0 : Lattice) ∉ parityExteriorDomain := by
  rintro ⟨a, b, h⟩
  have ha := congrArg Prod.fst h
  norm_num at ha
  omega

lemma parityExteriorDomain_nonempty : parityExteriorDomain.Nonempty :=
  ⟨parityPoint, parityPoint_mem⟩

lemma parityExteriorDomain_ne_univ : parityExteriorDomain ≠ Set.univ := by
  intro h
  exact origin_not_mem_parityExteriorDomain (h.symm ▸ Set.mem_univ 0)

/-- Membership cannot be shared by the two endpoints of a height edge. -/
lemma not_mem_parityExteriorDomain_right {x y : Lattice}
    (hx : x ∈ parityExteriorDomain) (hxy : Adjacent x y) :
    y ∉ parityExteriorDomain := by
  rcases hx with ⟨a, b, rfl⟩
  rintro ⟨c, d, hcd⟩
  rcases hxy with h | h | h | h
  · rw [h] at hcd
    norm_num [Prod.ext_iff] at hcd
    omega
  · rw [hcd] at h
    norm_num [Prod.ext_iff] at h
    omega
  · rw [h] at hcd
    norm_num [Prod.ext_iff] at hcd
    omega
  · rw [hcd] at h
    norm_num [Prod.ext_iff] at h
    omega

lemma not_mem_parityExteriorDomain_left {x y : Lattice}
    (hy : y ∈ parityExteriorDomain) (hxy : Adjacent x y) :
    x ∉ parityExteriorDomain := by
  intro hx
  exact not_mem_parityExteriorDomain_right hy (adjacent_swap hxy) hx

/-- Centres whose complete exterior neighbourhood has height zero. -/
def ParityFlipAdmissible (h : Lattice → ℤ) (x : Lattice) : Prop :=
  x ∈ parityExteriorDomain ∧
    h (x + (1, 0)) = 0 ∧ h (x - (1, 0)) = 0 ∧
      h (x + (0, 1)) = 0 ∧ h (x - (0, 1)) = 0

lemma ParityFlipAdmissible.height_eq_zero {h : Lattice → ℤ} {x y : Lattice}
    (hx : ParityFlipAdmissible h x) (hxy : Adjacent x y) : h y = 0 := by
  rcases hx with ⟨-, hp, hm, hq, hr⟩
  rcases hxy with h | h | h | h
  · rw [h]; exact hp
  · have : y = x - (1, 0) := by rw [h]; abel
    rw [this]; exact hm
  · rw [h]; exact hq
  · have : y = x - (0, 1) := by rw [h]; abel
    rw [this]; exact hr

/-- Simultaneous sign reversal at all admissible parity centres. -/
noncomputable def parityHeightFlip (h : Lattice → ℤ) (x : Lattice) : ℤ := by
  classical
  exact if ParityFlipAdmissible h x then -h x else h x

lemma parityHeightFlip_of_not_mem {h : Lattice → ℤ} {x : Lattice}
    (hx : x ∉ parityExteriorDomain) : parityHeightFlip h x = h x := by
  simp [parityHeightFlip, ParityFlipAdmissible, hx]

/-- The exterior data are frozen pointwise by the simultaneous flip. -/
lemma parityHeightFlip_exterior (h : Lattice → ℤ) {x : Lattice}
    (hx : x ∉ parityExteriorDomain) : parityHeightFlip h x = h x :=
  parityHeightFlip_of_not_mem hx

/-- The flip relation at a centre depends only on adjacent, opposite-parity
coordinates, so simultaneous flips do not change that relation. -/
lemma parityFlipAdmissible_flip_iff (h : Lattice → ℤ) (x : Lattice) :
    ParityFlipAdmissible (parityHeightFlip h) x ↔ ParityFlipAdmissible h x := by
  unfold ParityFlipAdmissible
  have hp : x + (1, 0) ∉ parityExteriorDomain →
      parityHeightFlip h (x + (1, 0)) = h (x + (1, 0)) :=
    parityHeightFlip_of_not_mem
  by_cases hx : x ∈ parityExteriorDomain
  · have hp0 := not_mem_parityExteriorDomain_right hx (show Adjacent x (x + (1, 0)) from
      Or.inl rfl)
    have hm0 := not_mem_parityExteriorDomain_right hx (show Adjacent x (x - (1, 0)) from
      Or.inr (Or.inl (by abel)))
    have hq0 := not_mem_parityExteriorDomain_right hx (show Adjacent x (x + (0, 1)) from
      Or.inr (Or.inr (Or.inl rfl)))
    have hr0 := not_mem_parityExteriorDomain_right hx (show Adjacent x (x - (0, 1)) from
      Or.inr (Or.inr (Or.inr (by abel))))
    simp only [hx, true_and, parityHeightFlip_of_not_mem hp0,
      parityHeightFlip_of_not_mem hm0, parityHeightFlip_of_not_mem hq0,
      parityHeightFlip_of_not_mem hr0]
  · simp [hx]

lemma parityHeightFlip_involutive (h : Lattice → ℤ) (x : Lattice) :
    parityHeightFlip (parityHeightFlip h) x = h x := by
  by_cases hx : ParityFlipAdmissible h x
  · have hx' : ParityFlipAdmissible (parityHeightFlip h) x :=
      (parityFlipAdmissible_flip_iff h x).2 hx
    simp [parityHeightFlip, hx, hx']
  · have hx' : ¬ ParityFlipAdmissible (parityHeightFlip h) x := by
      simpa only [parityFlipAdmissible_flip_iff] using hx
    simp [parityHeightFlip, hx, hx']

lemma parityHeightFlip_zero {h : Lattice → ℤ} (h0 : h 0 = 0) :
    parityHeightFlip h 0 = 0 := by
  rw [parityHeightFlip_of_not_mem origin_not_mem_parityExteriorDomain, h0]

/-- The simultaneous flip preserves exact unit edge increments. -/
lemma parityHeightFlip_oneLipschitz {h : Lattice → ℤ} (hh : OneLipschitz h) :
    OneLipschitz (parityHeightFlip h) := by
  intro x y hxy
  by_cases hxD : x ∈ parityExteriorDomain
  · have hyD : y ∉ parityExteriorDomain :=
      not_mem_parityExteriorDomain_right hxD hxy
    rw [parityHeightFlip_of_not_mem hyD]
    by_cases hx : ParityFlipAdmissible h x
    · have hy0 := hx.height_eq_zero hxy
      rw [parityHeightFlip, if_pos hx, hy0, sub_zero, abs_neg]
      simpa only [hy0, sub_zero] using hh x y hxy
    · rw [parityHeightFlip, if_neg hx]
      exact hh x y hxy
  · by_cases hyD : y ∈ parityExteriorDomain
    · rw [parityHeightFlip_of_not_mem hxD]
      by_cases hy : ParityFlipAdmissible h y
      · have hx0 : h x = 0 := hy.height_eq_zero (adjacent_swap hxy)
        rw [parityHeightFlip, if_pos hy, hx0, zero_sub, abs_neg]
        simpa only [hx0, zero_sub, abs_neg] using hh x y hxy
      · rw [parityHeightFlip, if_neg hy]
        exact hh x y hxy
    · rw [parityHeightFlip_of_not_mem hxD, parityHeightFlip_of_not_mem hyD]
      exact hh x y hxy

lemma parityExteriorDomain_add_horizontal_iff {n : ℕ} (hn : Even n) (z : Lattice) :
    z + ((n : ℤ), 0) ∈ parityExteriorDomain ↔ z ∈ parityExteriorDomain := by
  rcases hn with ⟨m, rfl⟩
  constructor
  · rintro ⟨a, b, hab⟩
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    refine ⟨a - (m : ℤ), b, ?_⟩
    apply Prod.ext <;> dsimp at h1 h2 ⊢ <;> omega
  · rintro ⟨a, b, rfl⟩
    refine ⟨a + (m : ℤ), b, ?_⟩
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring

lemma parityExteriorDomain_add_vertical_iff {n : ℕ} (hn : Even n) (z : Lattice) :
    z + (0, (n : ℤ)) ∈ parityExteriorDomain ↔ z ∈ parityExteriorDomain := by
  rcases hn with ⟨m, rfl⟩
  constructor
  · rintro ⟨a, b, hab⟩
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    refine ⟨a, b - (m : ℤ), ?_⟩
    apply Prod.ext <;> dsimp at h1 h2 ⊢ <;> omega
  · rintro ⟨a, b, rfl⟩
    refine ⟨a, b + (m : ℤ), ?_⟩
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring

lemma parityFlipAdmissible_add_horizontal_iff {n : ℕ} (hn : Even n)
    (h : Lattice → ℤ) (hper : ∀ z, h (z + ((n : ℤ), 0)) = h z) (x : Lattice) :
    ParityFlipAdmissible h (x + ((n : ℤ), 0)) ↔ ParityFlipAdmissible h x := by
  simp only [ParityFlipAdmissible, parityExteriorDomain_add_horizontal_iff hn,
    show x + ((n : ℤ), 0) + (1, 0) = x + (1, 0) + ((n : ℤ), 0) by abel,
    show x + ((n : ℤ), 0) - (1, 0) = x - (1, 0) + ((n : ℤ), 0) by abel,
    show x + ((n : ℤ), 0) + (0, 1) = x + (0, 1) + ((n : ℤ), 0) by abel,
    show x + ((n : ℤ), 0) - (0, 1) = x - (0, 1) + ((n : ℤ), 0) by abel, hper]

lemma parityFlipAdmissible_add_vertical_iff {n : ℕ} (hn : Even n)
    (h : Lattice → ℤ) (hper : ∀ z, h (z + (0, (n : ℤ))) = h z) (x : Lattice) :
    ParityFlipAdmissible h (x + (0, (n : ℤ))) ↔ ParityFlipAdmissible h x := by
  simp only [ParityFlipAdmissible, parityExteriorDomain_add_vertical_iff hn,
    show x + (0, (n : ℤ)) + (1, 0) = x + (1, 0) + (0, (n : ℤ)) by abel,
    show x + (0, (n : ℤ)) - (1, 0) = x - (1, 0) + (0, (n : ℤ)) by abel,
    show x + (0, (n : ℤ)) + (0, 1) = x + (0, 1) + (0, (n : ℤ)) by abel,
    show x + (0, (n : ℤ)) - (0, 1) = x - (0, 1) + (0, (n : ℤ)) by abel, hper]

lemma parityHeightFlip_periodic {n : ℕ} (hn : Even n) (h : NormalizedHeight)
    (hp : PeriodicHeight n h) : PeriodicHeight n
      ⟨parityHeightFlip h.1, parityHeightFlip_zero h.2.1,
        parityHeightFlip_oneLipschitz h.2.2⟩ := by
  intro x
  constructor
  · change parityHeightFlip h.1 (x + ((n : ℤ), 0)) = parityHeightFlip h.1 x
    have hA := parityFlipAdmissible_add_horizontal_iff hn h.1 (fun z => (hp z).1) x
    by_cases hx : ParityFlipAdmissible h.1 (x + ((n : ℤ), 0))
    · have hx' : ParityFlipAdmissible h.1 x := hA.1 hx
      simp only [parityHeightFlip, if_pos hx, if_pos hx', (hp x).1]
    · have hx' : ¬ ParityFlipAdmissible h.1 x := fun h => hx (hA.2 h)
      simp only [parityHeightFlip, if_neg hx, if_neg hx', (hp x).1]
  · change parityHeightFlip h.1 (x + (0, (n : ℤ))) = parityHeightFlip h.1 x
    have hA := parityFlipAdmissible_add_vertical_iff hn h.1 (fun z => (hp z).2) x
    by_cases hx : ParityFlipAdmissible h.1 (x + (0, (n : ℤ)))
    · have hx' : ParityFlipAdmissible h.1 x := hA.1 hx
      simp only [parityHeightFlip, if_pos hx, if_pos hx', (hp x).2]
    · have hx' : ¬ ParityFlipAdmissible h.1 x := fun h => hx (hA.2 h)
      simp only [parityHeightFlip, if_neg hx, if_neg hx', (hp x).2]

/-- The simultaneous flip on an actual periodic normalized height. -/
noncomputable def parityTorusFlip {n : ℕ} (hn : Even n) (h : TorusHeight n) :
    TorusHeight n :=
  ⟨⟨parityHeightFlip h.1.1, parityHeightFlip_zero h.1.2.1,
      parityHeightFlip_oneLipschitz h.1.2.2⟩,
    parityHeightFlip_periodic hn h.1 h.2⟩

@[simp] lemma parityTorusFlip_apply {n : ℕ} (hn : Even n) (h : TorusHeight n)
    (x : Lattice) : (parityTorusFlip hn h).1.1 x = parityHeightFlip h.1.1 x := rfl

lemma parityTorusFlip_involutive {n : ℕ} (hn : Even n) (h : TorusHeight n) :
    parityTorusFlip hn (parityTorusFlip hn h) = h := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact parityHeightFlip_involutive h.1.1 x

/-- The flip transported through the exact original zero-winding environment /
periodic-height equivalence. -/
noncomputable def parityExteriorEnvironmentFlip (n : ℕ) [NeZero n]
    (hn : Even n) (ω : ZeroWindingEnvironment n) : ZeroWindingEnvironment n :=
  zeroWindingEnvironmentOfHeight n (parityTorusFlip hn (zeroWindingHeight ω))

lemma parityExteriorEnvironmentFlip_height (n : ℕ) [NeZero n]
    (hn : Even n) (ω : ZeroWindingEnvironment n) :
    zeroWindingHeight (parityExteriorEnvironmentFlip n hn ω) =
      parityTorusFlip hn (zeroWindingHeight ω) := by
  exact zeroWindingHeight_environmentOfHeight n _

@[simp] lemma normalizedHeight_parityExteriorEnvironmentFlip (n : ℕ) [NeZero n]
    (hn : Even n) (ω : ZeroWindingEnvironment n) (x : Lattice) :
    normalizedHeight (periodicLift (parityExteriorEnvironmentFlip n hn ω).1) x =
      parityHeightFlip (normalizedHeight (periodicLift ω.1)) x := by
  change (zeroWindingHeight (parityExteriorEnvironmentFlip n hn ω)).1.1 x = _
  rw [parityExteriorEnvironmentFlip_height]
  rfl

lemma parityExteriorEnvironmentFlip_involutive (n : ℕ) [NeZero n]
    (hn : Even n) : Function.Involutive (parityExteriorEnvironmentFlip n hn) := by
  intro ω
  apply (zeroWindingHeightEquiv n).injective
  change zeroWindingHeight (parityExteriorEnvironmentFlip n hn
    (parityExteriorEnvironmentFlip n hn ω)) = zeroWindingHeight ω
  rw [parityExteriorEnvironmentFlip_height, parityExteriorEnvironmentFlip_height,
    parityTorusFlip_involutive]

lemma sameZeroWindingExterior_parityExteriorEnvironmentFlip (n : ℕ) [NeZero n]
    (hn : Even n) (ω : ZeroWindingEnvironment n) :
    SameZeroWindingExterior parityExteriorDomain ω
      (parityExteriorEnvironmentFlip n hn ω) := by
  intro x hx
  change normalizedHeight (periodicLift (parityExteriorEnvironmentFlip n hn ω).1) x =
    normalizedHeight (periodicLift ω.1) x
  rw [normalizedHeight_parityExteriorEnvironmentFlip]
  exact parityHeightFlip_of_not_mem hx

/-- A nonempty fibre does not need any representative hypothesis: invariance
of the uniform fibre under an involution transports expectations exactly. -/
lemma relationFiberExpectation_comp_involutive {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {r : α → α → Prop} (hrefl : ∀ x, r x x)
    (T : α → α) (hT : Function.Involutive T) (x : α)
    (hrel : ∀ {y}, r x y → r x (T y)) (f : α → ℝ) :
    relationFiberExpectation r hrefl (fun y => f (T y)) x =
      relationFiberExpectation r hrefl f x := by
  classical
  have hrel_iff (y : α) : r x (T y) ↔ r x y := by
    constructor
    · intro h
      simpa only [hT y] using hrel h
    · exact hrel
  have hpoint (y : α) : uniformRelationFiberLaw r hrefl x (T y) =
      uniformRelationFiberLaw r hrefl x y := by
    by_cases hy : r x y
    · rw [uniformRelationFiberLaw_apply_of_related hrefl hy,
        uniformRelationFiberLaw_apply_of_related hrefl ((hrel_iff y).2 hy)]
    · have hy' : ¬ r x (T y) := fun h => hy ((hrel_iff y).1 h)
      rw [uniformRelationFiberLaw_apply_of_not_related hrefl hy,
        uniformRelationFiberLaw_apply_of_not_related hrefl hy']
  unfold relationFiberExpectation
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp only [smul_eq_mul]
  let e : α ≃ α :=
    { toFun := T
      invFun := T
      left_inv := hT
      right_inv := hT }
  calc
    (∑ y, (uniformRelationFiberLaw r hrefl x y).toReal * f (T y)) =
        ∑ y, (uniformRelationFiberLaw r hrefl x (T y)).toReal * f (T y) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [hpoint]
    _ = ∑ y, (uniformRelationFiberLaw r hrefl x y).toReal * f y := by
      exact Equiv.sum_comp e (fun y =>
        (uniformRelationFiberLaw r hrefl x y).toReal * f y)

lemma relationFiberExpectation_congr_of_related {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {r : α → α → Prop} (hrefl : ∀ x, r x x) (x : α) {f g : α → ℝ}
    (hfg : ∀ {y}, r x y → f y = g y) :
    relationFiberExpectation r hrefl f x = relationFiberExpectation r hrefl g x := by
  classical
  unfold relationFiberExpectation
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hxy : r x y
  · rw [hfg hxy]
  · rw [uniformRelationFiberLaw_apply_of_not_related hrefl hxy]
    simp

lemma relationFiberExpectation_neg {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {r : α → α → Prop} (hrefl : ∀ x, r x x) (f : α → ℝ) (x : α) :
    relationFiberExpectation r hrefl (fun y => -f y) x =
      -relationFiberExpectation r hrefl f x := by
  unfold relationFiberExpectation
  exact integral_neg _

/-- The flip predicate is itself exterior data at every centre. -/
lemma parityFlipAdmissible_sameExterior_iff {n : ℕ} [NeZero n]
    {ω η : ZeroWindingEnvironment n}
    (hωη : SameZeroWindingExterior parityExteriorDomain ω η) (x : Lattice) :
    ParityFlipAdmissible (normalizedHeight (periodicLift η.1)) x ↔
      ParityFlipAdmissible (normalizedHeight (periodicLift ω.1)) x := by
  by_cases hxD : x ∈ parityExteriorDomain
  · have hpD : x + (1, 0) ∉ parityExteriorDomain :=
      not_mem_parityExteriorDomain_right hxD (Or.inl rfl)
    have hmD : x - (1, 0) ∉ parityExteriorDomain :=
      not_mem_parityExteriorDomain_right hxD (Or.inr (Or.inl (by abel)))
    have hqD : x + (0, 1) ∉ parityExteriorDomain :=
      not_mem_parityExteriorDomain_right hxD (Or.inr (Or.inr (Or.inl rfl)))
    have hrD : x - (0, 1) ∉ parityExteriorDomain :=
      not_mem_parityExteriorDomain_right hxD (Or.inr (Or.inr (Or.inr (by abel))))
    have hp := hωη _ hpD
    have hm := hωη _ hmD
    have hq := hωη _ hqD
    have hr := hωη _ hrD
    change normalizedHeight (periodicLift η.1) (x + (1, 0)) =
      normalizedHeight (periodicLift ω.1) (x + (1, 0)) at hp
    change normalizedHeight (periodicLift η.1) (x - (1, 0)) =
      normalizedHeight (periodicLift ω.1) (x - (1, 0)) at hm
    change normalizedHeight (periodicLift η.1) (x + (0, 1)) =
      normalizedHeight (periodicLift ω.1) (x + (0, 1)) at hq
    change normalizedHeight (periodicLift η.1) (x - (0, 1)) =
      normalizedHeight (periodicLift ω.1) (x - (0, 1)) at hr
    simp only [ParityFlipAdmissible, hxD, true_and, hp, hm, hq, hr]
  · simp [ParityFlipAdmissible, hxD]

private lemma abs_normalizedHeight_parityPoint (ω : Environment) :
    |normalizedHeight ω parityPoint| = 1 := by
  have h := normalizedHeight_oneLipschitz ω 0 parityPoint
    (show Adjacent 0 parityPoint from Or.inl (by simp [parityPoint]))
  simpa only [normalizedHeight_zero, zero_sub, abs_neg] using h

private lemma int_eq_of_two_abs_one {a b c : ℤ}
    (ha : |a| = 1) (hb : |b| = 1)
    (hac : |a - c| = 1) (hbc : |b - c| = 1) (hc : c ≠ 0) : a = b := by
  have ha' := (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp ha
  have hb' := (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hb
  have hac' := (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hac
  have hbc' := (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hbc
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;>
    rcases hac' with hac' | hac' <;> rcases hbc' with hbc' | hbc' <;> omega

private lemma exists_adjacent_ne_zero_of_not_admissible (ω : Environment)
    (hfree : ¬ ParityFlipAdmissible (normalizedHeight ω) parityPoint) :
    ∃ y, Adjacent parityPoint y ∧ normalizedHeight ω y ≠ 0 := by
  by_contra hn
  push Not at hn
  apply hfree
  refine ⟨parityPoint_mem, ?_, ?_, ?_, ?_⟩
  · exact hn _ (Or.inl (by simp [parityPoint]))
  · exact hn _ (Or.inr (Or.inl (by simp [parityPoint])))
  · exact hn _ (Or.inr (Or.inr (Or.inl (by simp [parityPoint]))))
  · exact hn _ (Or.inr (Or.inr (Or.inr (by simp [parityPoint]))))

/-- At a nonadmissible marked centre, a nonzero frozen neighbour prevents the
other sign throughout the actual exterior fibre. -/
lemma normalizedHeight_parityPoint_eq_of_sameExterior_of_not_admissible
    {n : ℕ} [NeZero n] {ω η : ZeroWindingEnvironment n}
    (hωη : SameZeroWindingExterior parityExteriorDomain ω η)
    (hfree : ¬ ParityFlipAdmissible (normalizedHeight (periodicLift ω.1)) parityPoint) :
    normalizedHeight (periodicLift η.1) parityPoint =
      normalizedHeight (periodicLift ω.1) parityPoint := by
  obtain ⟨y, hxy, hy0⟩ := exists_adjacent_ne_zero_of_not_admissible
    (periodicLift ω.1) hfree
  have hyD := not_mem_parityExteriorDomain_right parityPoint_mem hxy
  have hy := hωη _ hyD
  change normalizedHeight (periodicLift η.1) y =
    normalizedHeight (periodicLift ω.1) y at hy
  have hωedge := normalizedHeight_oneLipschitz (periodicLift ω.1) parityPoint y hxy
  have hηedge := normalizedHeight_oneLipschitz (periodicLift η.1) parityPoint y hxy
  rw [hy] at hηedge
  exact int_eq_of_two_abs_one (abs_normalizedHeight_parityPoint (periodicLift η.1))
    (abs_normalizedHeight_parityPoint (periodicLift ω.1)) hηedge hωedge hy0

/-- Exact zero fibre mean at every admissible marked centre, on every even
original zero-winding torus. -/
theorem zeroWindingExteriorExpectation_parityPoint_of_admissible
    (n : ℕ) [NeZero n] (hn : Even n) (ω : ZeroWindingEnvironment n)
    (hfree : ParityFlipAdmissible (normalizedHeight (periodicLift ω.1)) parityPoint) :
    zeroWindingExteriorExpectation n parityExteriorDomain
      (fun η => (normalizedHeight (periodicLift η.1) parityPoint : ℝ)) ω = 0 := by
  let T := parityExteriorEnvironmentFlip n hn
  let g : ZeroWindingEnvironment n → ℝ :=
    fun η => (normalizedHeight (periodicLift η.1) parityPoint : ℝ)
  have hrel : ∀ {η}, SameZeroWindingExterior parityExteriorDomain ω η →
      SameZeroWindingExterior parityExteriorDomain ω (T η) := by
    intro η hωη
    exact sameZeroWindingExterior_trans hωη
      (sameZeroWindingExterior_parityExteriorEnvironmentFlip n hn η)
  have hcomp := relationFiberExpectation_comp_involutive
    (sameZeroWindingExterior_refl parityExteriorDomain) T
    (parityExteriorEnvironmentFlip_involutive n hn) ω hrel g
  have hflip : ∀ {η}, SameZeroWindingExterior parityExteriorDomain ω η →
      g (T η) = -g η := by
    intro η hωη
    have hηfree := (parityFlipAdmissible_sameExterior_iff hωη parityPoint).2 hfree
    change (normalizedHeight (periodicLift (T η).1) parityPoint : ℝ) =
      -(normalizedHeight (periodicLift η.1) parityPoint : ℝ)
    rw [show normalizedHeight (periodicLift (T η).1) parityPoint =
      parityHeightFlip (normalizedHeight (periodicLift η.1)) parityPoint from
        normalizedHeight_parityExteriorEnvironmentFlip n hn η parityPoint]
    simp [parityHeightFlip, hηfree]
  have heq : relationFiberExpectation (SameZeroWindingExterior parityExteriorDomain)
      (sameZeroWindingExterior_refl parityExteriorDomain) (fun η => g (T η)) ω =
      relationFiberExpectation (SameZeroWindingExterior parityExteriorDomain)
        (sameZeroWindingExterior_refl parityExteriorDomain) (fun η => -g η) ω :=
    relationFiberExpectation_congr_of_related
      (sameZeroWindingExterior_refl parityExteriorDomain) ω hflip
  have hneg := relationFiberExpectation_neg
    (sameZeroWindingExterior_refl parityExteriorDomain) g ω
  change relationFiberExpectation (SameZeroWindingExterior parityExteriorDomain)
    (sameZeroWindingExterior_refl parityExteriorDomain) g ω = 0
  rw [heq, hneg] at hcomp
  linarith

/-- Exact constancy at every nonadmissible marked centre. -/
theorem zeroWindingExteriorExpectation_parityPoint_of_not_admissible
    (n : ℕ) [NeZero n] (ω : ZeroWindingEnvironment n)
    (hfree : ¬ ParityFlipAdmissible (normalizedHeight (periodicLift ω.1)) parityPoint) :
    zeroWindingExteriorExpectation n parityExteriorDomain
      (fun η => (normalizedHeight (periodicLift η.1) parityPoint : ℝ)) ω =
        (normalizedHeight (periodicLift ω.1) parityPoint : ℝ) := by
  exact relationFiberExpectation_of_constOnFiber
    (sameZeroWindingExterior_refl parityExteriorDomain) _ ω
    (fun hωη => congrArg (fun z : ℤ => (z : ℝ))
      (normalizedHeight_parityPoint_eq_of_sameExterior_of_not_admissible hωη hfree))

/-- The clopen cylinder on which the marked height has four zero neighbours. -/
def parityFreeSet : Set Environment :=
  {ω | ParityFlipAdmissible (normalizedHeight ω) parityPoint}

lemma isClopen_parityFreeSet : IsClopen parityFreeSet := by
  have h (y : Lattice) : IsClopen {ω : Environment | normalizedHeight ω y = 0} := by
    change IsClopen ((fun ω : Environment => normalizedHeight ω y) ⁻¹' {0})
    exact (isClopen_discrete {0}).preimage (continuous_normalizedHeight_int y)
  have heq : parityFreeSet =
      ({ω : Environment | normalizedHeight ω (parityPoint + (1, 0)) = 0} ∩
        {ω : Environment | normalizedHeight ω (parityPoint - (1, 0)) = 0}) ∩
      ({ω : Environment | normalizedHeight ω (parityPoint + (0, 1)) = 0} ∩
        {ω : Environment | normalizedHeight ω (parityPoint - (0, 1)) = 0}) := by
    ext ω
    simp only [parityFreeSet, ParityFlipAdmissible, parityPoint_mem, true_and,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact (h _ |>.inter (h _)).inter ((h _).inter (h _))

/-- One formula on the whole compact full-plane environment space, rather
than a separately chosen representative at each torus size. -/
noncomputable def parityExteriorRepresentativeFunction (ω : Environment) : ℝ := by
  classical
  exact if ParityFlipAdmissible (normalizedHeight ω) parityPoint then 0
    else (normalizedHeight ω parityPoint : ℝ)

lemma continuous_parityExteriorRepresentativeFunction :
    Continuous parityExteriorRepresentativeFunction := by
  classical
  unfold parityExteriorRepresentativeFunction
  apply Continuous.if ?_ continuous_const (continuous_normalizedHeight_real parityPoint)
  intro ω hω
  have hf : frontier {ω : Environment |
      ParityFlipAdmissible (normalizedHeight ω) parityPoint} = ∅ := by
    exact isClopen_iff_frontier_eq_empty.mp isClopen_parityFreeSet
  rw [hf] at hω
  exact hω.elim

/-- The common bounded continuous full-plane representative. -/
noncomputable def parityExteriorRepresentative : Environment →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    { toFun := parityExteriorRepresentativeFunction
      continuous_toFun := continuous_parityExteriorRepresentativeFunction }

@[simp] lemma parityExteriorRepresentative_apply (ω : Environment) :
    parityExteriorRepresentative ω = parityExteriorRepresentativeFunction ω := rfl

/-- **Common full-plane representative on an actual nonempty proper frozen
domain.**  The observable is the fixed normalized-height cylinder at
`(1,0)`.  The same bounded continuous function represents every original
positive-even-torus exterior expectation.  This is a finite-fibre computation,
not an assertion of infinite-volume DLR or Gibbs uniqueness. -/
theorem exists_commonRepresentative_parityExterior_heightDifference :
    ∃ F : Environment →ᵇ ℝ, ∀ (k : ℕ)
      (ω : ZeroWindingEnvironment (2 * (k + 1))),
      F (periodicLift ω.1) =
        zeroWindingExteriorExpectation (2 * (k + 1)) parityExteriorDomain
          (fun η => zeroWindingHeightDifferenceObservable parityPoint 0
            (periodicLift η.1)) ω := by
  refine ⟨parityExteriorRepresentative, fun k ω => ?_⟩
  have hn : Even (2 * (k + 1)) := ⟨k + 1, by omega⟩
  change parityExteriorRepresentativeFunction (periodicLift ω.1) = _
  unfold parityExteriorRepresentativeFunction
  simp only [zeroWindingHeightDifferenceObservable_apply, heightDifferenceFunction,
    normalizedHeight_zero, Int.cast_zero, sub_zero]
  by_cases hfree : ParityFlipAdmissible (normalizedHeight (periodicLift ω.1)) parityPoint
  · rw [if_pos hfree,
      zeroWindingExteriorExpectation_parityPoint_of_admissible _ hn ω hfree]
  · rw [if_neg hfree,
      zeroWindingExteriorExpectation_parityPoint_of_not_admissible _ ω hfree]

/-- An explicit alternating full-plane normalized height used only to certify
that the zero-mean branch is inhabited. -/
def zeroOneParityHeight (z : Lattice) : ℤ := (z.1 + z.2) % 2

lemma zeroOneParityHeight_zero : zeroOneParityHeight 0 = 0 := by
  norm_num [zeroOneParityHeight]

private lemma emod_two_add_one (s : ℤ) : (s + 1) % 2 = 1 - s % 2 := by
  rw [Int.add_emod]
  have h0 := Int.emod_nonneg s (by norm_num : (2 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos s (by norm_num : (0 : ℤ) < 2)
  norm_num
  omega

lemma zeroOneParityHeight_oneLipschitz : OneLipschitz zeroOneParityHeight := by
  intro x y hxy
  have hb (s : ℤ) : 0 ≤ s % 2 ∧ s % 2 < 2 :=
    ⟨Int.emod_nonneg s (by norm_num), Int.emod_lt_of_pos s (by norm_num)⟩
  rcases hxy with h | h | h | h <;> unfold zeroOneParityHeight <;> rw [h] <;>
    simp only [Prod.fst_add, Prod.snd_add, add_zero]
  · rw [show x.1 + 1 + x.2 = (x.1 + x.2) + 1 by ring, emod_two_add_one]
    have h0 := (hb (x.1 + x.2)).1
    have h1 := (hb (x.1 + x.2)).2
    have hv : (x.1 + x.2) % 2 = 0 ∨ (x.1 + x.2) % 2 = 1 := by omega
    rcases hv with hv | hv <;> simp [hv]
  · rw [show y.1 + 1 + y.2 = (y.1 + y.2) + 1 by ring, emod_two_add_one]
    have h0 := (hb (y.1 + y.2)).1
    have h1 := (hb (y.1 + y.2)).2
    have hv : (y.1 + y.2) % 2 = 0 ∨ (y.1 + y.2) % 2 = 1 := by omega
    rcases hv with hv | hv <;> simp [hv]
  · rw [show x.1 + (x.2 + 1) = (x.1 + x.2) + 1 by ring, emod_two_add_one]
    have h0 := (hb (x.1 + x.2)).1
    have h1 := (hb (x.1 + x.2)).2
    have hv : (x.1 + x.2) % 2 = 0 ∨ (x.1 + x.2) % 2 = 1 := by omega
    rcases hv with hv | hv <;> simp [hv]
  · rw [show y.1 + (y.2 + 1) = (y.1 + y.2) + 1 by ring, emod_two_add_one]
    have h0 := (hb (y.1 + y.2)).1
    have h1 := (hb (y.1 + y.2)).2
    have hv : (y.1 + y.2) % 2 = 0 ∨ (y.1 + y.2) % 2 = 1 := by omega
    rcases hv with hv | hv <;> simp [hv]

/-- The actual full-plane square-ice environment of the alternating height. -/
def zeroOneParityEnvironment : Environment :=
  arrowOfHeight zeroOneParityHeight zeroOneParityHeight_oneLipschitz

lemma normalizedHeight_zeroOneParityEnvironment (x : Lattice) :
    normalizedHeight zeroOneParityEnvironment x = zeroOneParityHeight x := by
  have h := environmentHeightEquiv.right_inv
    ⟨zeroOneParityHeight, zeroOneParityHeight_zero, zeroOneParityHeight_oneLipschitz⟩
  exact congrFun (congrArg Subtype.val h) x

/-- The zero-mean case is nonvacuous: this actual environment has four zero
neighbours and marked height one. -/
theorem zeroOneParityEnvironment_admissible :
    ParityFlipAdmissible (normalizedHeight zeroOneParityEnvironment) parityPoint := by
  rw [show normalizedHeight zeroOneParityEnvironment = zeroOneParityHeight from
    funext normalizedHeight_zeroOneParityEnvironment]
  refine ⟨parityPoint_mem, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [zeroOneParityHeight, parityPoint]

lemma normalizedHeight_zeroOneParityEnvironment_parityPoint :
    normalizedHeight zeroOneParityEnvironment parityPoint = 1 := by
  rw [normalizedHeight_zeroOneParityEnvironment]
  norm_num [zeroOneParityHeight, parityPoint]

/-- The source cylinder is genuinely nonzero at every full-plane environment. -/
lemma zeroWindingHeightDifferenceObservable_parityPoint_ne_zero (ω : Environment) :
    zeroWindingHeightDifferenceObservable parityPoint 0 ω ≠ 0 := by
  have h := abs_normalizedHeight_parityPoint ω
  simp only [zeroWindingHeightDifferenceObservable_apply, heightDifferenceFunction,
    normalizedHeight_zero, Int.cast_zero, sub_zero]
  intro hz
  have hz' : normalizedHeight ω parityPoint = 0 := by exact_mod_cast hz
  rw [hz'] at h
  norm_num at h

end
end SquareIce.TorusLimit
