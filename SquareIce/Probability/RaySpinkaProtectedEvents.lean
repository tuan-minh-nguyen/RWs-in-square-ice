import SquareIce.Probability.RaySpinkaCor43SourceGeometry
import SquareIce.Probability.RaySpinkaProtectedConditionalProbability
import Mathlib.Tactic.Linarith

set_option warningAsError true

/-! # Protected stopping events on nested lattice domains -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.RaySpinka.ProtectedIteration

open SquareIce.RaySpinka SquareIce.RaySpinka.Cor43SourceGeometry

noncomputable section

section ScaleGate

variable {v : ℤ × ℤ}

/-- A genuine domain encloses a dyadic box whose radius meets the protected
threshold. -/
def EnclosesDyadicAtLeast (v : ℤ × ℤ) (C₀ r : ℕ)
    (D : Finset (ℤ × ℤ)) : Prop :=
  ∃ q, C₀ * r ≤ 2 ^ q ∧ vertexBox v (2 ^ q) ⊆ D

/-- The scale gate on an optional current domain. `none` is actual scale
exit, not a vacuously true universal statement. -/
def DyadicScaleGate (v : ℤ × ℤ) (C₀ r : ℕ) :
    Option (Finset (ℤ × ℤ)) → Prop
  | none => False
  | some D => EnclosesDyadicAtLeast v C₀ r D

lemma dyadicScaleGate_some {D : Finset (ℤ × ℤ)} {C₀ r : ℕ} :
    DyadicScaleGate v C₀ r (some D) ↔ EnclosesDyadicAtLeast v C₀ r D := Iff.rfl

@[simp] lemma not_dyadicScaleGate_none {C₀ r : ℕ} :
    ¬ DyadicScaleGate v C₀ r (none (α := Finset (ℤ × ℤ))) := by
  simp [DyadicScaleGate]

lemma enclosesDyadicAtLeast_mono {D E : Finset (ℤ × ℤ)} {C₀ r : ℕ}
    (h : EnclosesDyadicAtLeast v C₀ r D) (hDE : D ⊆ E) :
    EnclosesDyadicAtLeast v C₀ r E := by
  obtain ⟨q, hq, hbox⟩ := h
  exact ⟨q, hq, hbox.trans hDE⟩

lemma dyadicScaleGate_mono {D E : Finset (ℤ × ℤ)} {C₀ r : ℕ}
    (h : DyadicScaleGate v C₀ r (some D)) (hDE : D ⊆ E) :
    DyadicScaleGate v C₀ r (some E) :=
  enclosesDyadicAtLeast_mono h hDE

/-- At an existing return-index domain, the optional protected gate is exactly
the existential scale supplied by `ReturnDyadicGate`. -/
lemma dyadicScaleGate_returnDyadicGate {C₀ r : ℕ}
    {B : Finset (ℤ × ℤ)} {j : ℕ} {hist : EssentialHistory B}
    {D : Finset (ℤ × ℤ)}
    (hD : hist.domains[zeroHeightWalkLength j - 1]? = some D)
    (hgate : ReturnDyadicGate v C₀ r j hist) :
    DyadicScaleGate v C₀ r (hist.domains[zeroHeightWalkLength j - 1]?) := by
  rw [hD]
  exact hgate D hD

lemma returnDyadicGate_of_dyadicScaleGate {C₀ r : ℕ}
    {B : Finset (ℤ × ℤ)} {j : ℕ} {hist : EssentialHistory B}
    (hgate : DyadicScaleGate v C₀ r (hist.domains[zeroHeightWalkLength j - 1]?)) :
    ReturnDyadicGate v C₀ r j hist := by
  intro D hD
  rw [hD] at hgate
  exact hgate

end ScaleGate

section StoppingTimes

local instance protectedStopPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {Ω : Type*}

/-- `i` is the first success, not an arbitrary later successful state. -/
def FirstSuccessAt (success : ℕ → Ω → Prop) (i : ℕ) (ω : Ω) : Prop :=
  success i ω ∧ ∀ j < i, ¬ success j ω

/-- First occurrence by the horizon, with the honest failure value `m + 1`. -/
noncomputable def firstWithin (p : ℕ → Ω → Prop) (m : ℕ) (ω : Ω) : ℕ :=
  if h : ∃ i, i ≤ m ∧ p i ω then Nat.find h else m + 1

lemma firstWithin_eq_of_first {p : ℕ → Ω → Prop} {m i : ℕ} {ω : Ω}
    (him : i ≤ m) (hi : p i ω) (hmin : ∀ j < i, ¬ p j ω) :
    firstWithin p m ω = i := by
  classical
  let hex : ∃ j, j ≤ m ∧ p j ω := ⟨i, him, hi⟩
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ i := Nat.find_le ⟨him, hi⟩
  have hge : i ≤ Nat.find hex := by
    by_contra h
    have hlt : Nat.find hex < i := by omega
    exact hmin _ hlt hspec.2
  have heq : Nat.find hex = i := Nat.le_antisymm hle hge
  simp only [firstWithin, dif_pos hex]
  exact heq

lemma firstWithin_spec_of_le {p : ℕ → Ω → Prop} {m : ℕ} {ω : Ω}
    (h : firstWithin p m ω ≤ m) :
    firstWithin p m ω ≤ m ∧ p (firstWithin p m ω) ω := by
  classical
  by_cases hex : ∃ i, i ≤ m ∧ p i ω
  · simp only [firstWithin, dif_pos hex]
    exact Nat.find_spec hex
  · simp [firstWithin, hex] at h

lemma not_of_lt_firstWithin {p : ℕ → Ω → Prop} {m j : ℕ} {ω : Ω}
    (hj : j < firstWithin p m ω) : ¬ p j ω := by
  classical
  by_cases hex : ∃ i, i ≤ m ∧ p i ω
  · simp only [firstWithin, dif_pos hex] at hj
    have hm := (Nat.find_spec hex).1
    intro hp
    exact Nat.find_min hex hj ⟨by omega, hp⟩
  · simp only [firstWithin, dif_neg hex] at hj
    intro hp
    exact hex ⟨j, by omega, hp⟩

lemma firstWithin_le_of_witness {p : ℕ → Ω → Prop} {m j : ℕ} {ω : Ω}
    (hjm : j ≤ m) (hp : p j ω) : firstWithin p m ω ≤ j := by
  classical
  let hex : ∃ i, i ≤ m ∧ p i ω := ⟨j, hjm, hp⟩
  simp only [firstWithin, dif_pos hex]
  exact Nat.find_le ⟨hjm, hp⟩

/-- First successful common-circuit stop. -/
noncomputable def protectedTau
    (success : ℕ → Ω → Prop) (m : ℕ) (ω : Ω) : ℕ :=
  firstWithin success m ω

/-- First protected-scale exit at the same horizon. -/
noncomputable def protectedZeta (v : ℤ × ℤ)
    (prime : ℕ → Ω → Option (Finset (ℤ × ℤ))) (C₀ r m : ℕ) (ω : Ω) : ℕ :=
  firstWithin (fun j ω => ¬ DyadicScaleGate v C₀ r (prime j ω)) m ω

/-- Literal fixed-horizon protected stop `tau ≤ m` and `tau < zeta`. -/
def protectedStopEvent (v : ℤ × ℤ)
    (prime : ℕ → Ω → Option (Finset (ℤ × ℤ)))
    (success : ℕ → Ω → Prop) (C₀ r m : ℕ) : Set Ω :=
  {ω | protectedTau success m ω ≤ m ∧
    protectedTau success m ω < protectedZeta v prime C₀ r m ω}

/-- The prefix of the scale process which has not exited by `i`. -/
def ProtectedScalePrefix (v : ℤ × ℤ)
    (prime : ℕ → Ω → Option (Finset (ℤ × ℤ))) (C₀ r i : ℕ) (ω : Ω) : Prop :=
  ∀ j ≤ i, DyadicScaleGate v C₀ r (prime j ω)

/-- The stopping-time event is extensionally a first protected success. -/
lemma mem_protectedStopEvent_iff {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r m : ℕ} {ω : Ω} :
    ω ∈ protectedStopEvent v prime success C₀ r m ↔
      ∃ i ≤ m, FirstSuccessAt success i ω ∧
        ProtectedScalePrefix v prime C₀ r i ω := by
  constructor
  · rintro ⟨htm, htz⟩
    let i := protectedTau success m ω
    have hspec : i ≤ m ∧ success i ω := firstWithin_spec_of_le htm
    refine ⟨i, hspec.1, ⟨hspec.2, fun j hj => not_of_lt_firstWithin hj⟩, ?_⟩
    intro j hji
    by_contra hgate
    have hzle : protectedZeta v prime C₀ r m ω ≤ j := by
      apply firstWithin_le_of_witness (m := m) (j := j) (by omega)
      exact hgate
    omega
  · rintro ⟨i, him, ⟨hi, hmin⟩, hscale⟩
    have ht : protectedTau success m ω = i :=
      firstWithin_eq_of_first him hi hmin
    constructor
    · omega
    · rw [ht]
      by_contra hn
      have hzle : protectedZeta v prime C₀ r m ω ≤ i := by omega
      have hzspec : protectedZeta v prime C₀ r m ω ≤ m ∧
          ¬ DyadicScaleGate v C₀ r
            (prime (protectedZeta v prime C₀ r m ω) ω) :=
        firstWithin_spec_of_le (hzle.trans him)
      exact hzspec.2 (hscale _ hzle)

end StoppingTimes

section ProtectedEvents

variable {Ω : Type*}

lemma lt_firstWithin_of_no_witness {p : ℕ → Ω → Prop} {m : ℕ} {ω : Ω}
    (h : ∀ j ≤ m, ¬ p j ω) : m < firstWithin p m ω := by
  by_contra hn
  have hle : firstWithin p m ω ≤ m := by omega
  exact h _ hle (firstWithin_spec_of_le hle).2

/-- The event of no successful stop and no protected scale exit by `n`. -/
def protectedNonSuccessEvent (v : ℤ × ℤ)
    (prime : ℕ → Ω → Option (Finset (ℤ × ℤ)))
    (success : ℕ → Ω → Prop) (C₀ r n : ℕ) : Set Ω :=
  {ω | n < protectedTau success n ω ∧ n < protectedZeta v prime C₀ r n ω}

/-- Failure events decrease when the horizon increases. This supplies the odd
horizon case as well as the nesting between successive two-attempt histories. -/
lemma protectedNonSuccessEvent_antitone (v : ℤ × ℤ)
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r : ℕ} :
    Antitone (protectedNonSuccessEvent v prime success C₀ r) := by
  intro n m hnm ω hω
  have hnoSuccess : ∀ j ≤ m, ¬ success j ω := by
    intro j hjm hs
    have hm : m < protectedTau success m ω := hω.1
    have hlt : j < protectedTau success m ω := by omega
    exact (not_of_lt_firstWithin (p := success) (m := m) (j := j) (ω := ω) hlt) hs
  have hnoExit : ∀ j ≤ m, ¬ (¬ DyadicScaleGate v C₀ r (prime j ω)) := by
    intro j hjm hg
    have hm : m < protectedZeta v prime C₀ r m ω := hω.2
    have hlt : j < protectedZeta v prime C₀ r m ω := by omega
    exact (not_of_lt_firstWithin (p := fun j ω => ¬ DyadicScaleGate v C₀ r (prime j ω))
      (m := m) (j := j) (ω := ω) hlt) hg
  constructor
  · apply lt_firstWithin_of_no_witness
    intro j hjn
    exact hnoSuccess j (hjn.trans hnm)
  · apply lt_firstWithin_of_no_witness
    intro j hjn hg
    exact hnoExit j (hjn.trans hnm) hg

/-- Exact geometric tail for the protected two-attempt non-success event at
an even horizon. -/
theorem measureReal_protectedNonSuccess_two_mul_le_pow
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r : ℕ} {q : ℝ}
    (hB : ∀ j, MeasurableSet[ℱ (2 * j)]
      (protectedNonSuccessEvent v prime success C₀ r (2 * j)))
    (hcond : ∀ j, ∀ᵐ ω ∂(μ.restrict
        (protectedNonSuccessEvent v prime success C₀ r (2 * j))),
      (condExpKernel (mΩ := mΩ) μ (ℱ (2 * j)) ω).real
        (protectedNonSuccessEvent v prime success C₀ r (2 * (j + 1))) ≤ q)
    (hq : 0 ≤ q) (j : ℕ) :
    μ.real (protectedNonSuccessEvent v prime success C₀ r (2 * j)) ≤
      q ^ j * μ.real (protectedNonSuccessEvent v prime success C₀ r 0) := by
  apply measureReal_le_pow_of_nested_condExpKernel
    (ℱ := ℱ) (fun j => protectedNonSuccessEvent v prime success C₀ r (2 * j))
    hB _ hcond hq j
  intro j
  exact protectedNonSuccessEvent_antitone v (by omega : 2 * j ≤ 2 * (j + 1))

/-- The same estimate with the initial probability bounded by one. -/
theorem measureReal_protectedNonSuccess_two_mul_le_pow_of_prob
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r : ℕ} {q : ℝ}
    (hB : ∀ j, MeasurableSet[ℱ (2 * j)]
      (protectedNonSuccessEvent v prime success C₀ r (2 * j)))
    (hcond : ∀ j, ∀ᵐ ω ∂(μ.restrict
        (protectedNonSuccessEvent v prime success C₀ r (2 * j))),
      (condExpKernel (mΩ := mΩ) μ (ℱ (2 * j)) ω).real
        (protectedNonSuccessEvent v prime success C₀ r (2 * (j + 1))) ≤ q)
    (hq : 0 ≤ q) (j : ℕ) :
    μ.real (protectedNonSuccessEvent v prime success C₀ r (2 * j)) ≤ q ^ j := by
  calc
    _ ≤ q ^ j * μ.real (protectedNonSuccessEvent v prime success C₀ r 0) :=
      measureReal_protectedNonSuccess_two_mul_le_pow hB hcond hq j
    _ ≤ q ^ j * 1 := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq j)
      exact measureReal_le_one
    _ = q ^ j := mul_one _

/-- Arbitrary-horizon form with the exact exponent `floor (m / 2)`. -/
theorem measureReal_protectedNonSuccess_le_pow_floor_div_two
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r : ℕ} {q : ℝ}
    (hB : ∀ j, MeasurableSet[ℱ (2 * j)]
      (protectedNonSuccessEvent v prime success C₀ r (2 * j)))
    (hcond : ∀ j, ∀ᵐ ω ∂(μ.restrict
        (protectedNonSuccessEvent v prime success C₀ r (2 * j))),
      (condExpKernel (mΩ := mΩ) μ (ℱ (2 * j)) ω).real
        (protectedNonSuccessEvent v prime success C₀ r (2 * (j + 1))) ≤ q)
    (hq : 0 ≤ q) (m : ℕ) :
    μ.real (protectedNonSuccessEvent v prime success C₀ r m) ≤ q ^ (m / 2) := by
  have hle : protectedNonSuccessEvent v prime success C₀ r m ⊆
      protectedNonSuccessEvent v prime success C₀ r (2 * (m / 2)) :=
    protectedNonSuccessEvent_antitone v (by omega)
  calc
    _ ≤ μ.real (protectedNonSuccessEvent v prime success C₀ r (2 * (m / 2))) :=
      measureReal_mono hle (measure_ne_top _ _)
    _ ≤ q ^ (m / 2) :=
      measureReal_protectedNonSuccess_two_mul_le_pow_of_prob hB hcond hq (m / 2)

end ProtectedEvents

section ExitEvents

variable {Ω : Type*}

/-- Scale exit before, or at, either the horizon or the common-circuit stop. -/
def protectedScaleExitEvent (v : ℤ × ℤ)
    (prime : ℕ → Ω → Option (Finset (ℤ × ℤ)))
    (success : ℕ → Ω → Prop) (C₀ r m : ℕ) : Set Ω :=
  {ω | protectedZeta v prime C₀ r m ω ≤ m ∧
    protectedZeta v prime C₀ r m ω ≤ protectedTau success m ω}

/-- The three alternatives in the manuscript: protected success, scale exit,
or non-success with no scale exit. -/
lemma mem_scaleExit_union_nonSuccess_of_not_protectedStop {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r m : ℕ} {ω : Ω}
    (hstop : ω ∉ protectedStopEvent v prime success C₀ r m) :
    ω ∈ protectedScaleExitEvent v prime success C₀ r m ∪
      protectedNonSuccessEvent v prime success C₀ r m := by
  by_cases htau : protectedTau success m ω ≤ m
  · by_cases htz : protectedTau success m ω < protectedZeta v prime C₀ r m ω
    · exact (hstop ⟨htau, htz⟩).elim
    · left
      exact ⟨by omega, by omega⟩
  · by_cases hzeta : protectedZeta v prime C₀ r m ω ≤ m
    · left
      exact ⟨hzeta, by omega⟩
    · right
      exact ⟨by omega, by omega⟩

end ExitEvents

namespace ProcessInputs

variable {Ω : Type*}

/-- The explicit finite-prefix form of protected non-success. In particular,
there is no measurability condition on a `Nat.find` in the proof below. -/
lemma mem_protectedNonSuccessEvent_iff {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r n : ℕ} {ω : Ω} :
    ω ∈ protectedNonSuccessEvent v prime success C₀ r n ↔
      (∀ j ≤ n, ¬ success j ω) ∧
        ∀ j ≤ n, DyadicScaleGate v C₀ r (prime j ω) := by
  constructor
  · intro hω
    have hmτ := hω.1
    have hmζ := hω.2
    constructor
    · intro j hjn hs
      have hlt : j < protectedTau success n ω := by omega
      exact (not_of_lt_firstWithin (p := success) (m := n) (j := j) (ω := ω) hlt) hs
    · intro j hjn
      have hlt : j < protectedZeta v prime C₀ r n ω := by omega
      have hn := not_of_lt_firstWithin
        (p := fun j ω => ¬ DyadicScaleGate v C₀ r (prime j ω))
        (m := n) (j := j) (ω := ω) hlt
      exact of_not_not hn
  · rintro ⟨hns, hg⟩
    constructor
    · apply lt_firstWithin_of_no_witness
      exact hns
    · apply lt_firstWithin_of_no_witness
      intro j hjn hnongate
      exact hnongate (hg j hjn)

/-- Protected non-success is measurable from the actual individual success and
scale-gate events at the same finite history time. -/
lemma measurableSet_protectedNonSuccessEvent {m : MeasurableSpace Ω}
    {v : ℤ × ℤ} {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r n : ℕ}
    (hsuccess : ∀ j ≤ n, MeasurableSet[m] {ω | success j ω})
    (hgate : ∀ j ≤ n, MeasurableSet[m] {ω | DyadicScaleGate v C₀ r (prime j ω)}) :
    MeasurableSet[m] (protectedNonSuccessEvent v prime success C₀ r n) := by
  rw [show protectedNonSuccessEvent v prime success C₀ r n =
      ⋂ j : ℕ, ⋂ (_ : j ≤ n),
        ({ω | success j ω}ᶜ ∩ {ω | DyadicScaleGate v C₀ r (prime j ω)}) by
    ext ω
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq, mem_protectedNonSuccessEvent_iff]
    constructor
    · rintro ⟨hns, hg⟩ j hjn
      exact ⟨hns j hjn, hg j hjn⟩
    · intro h
      exact ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hjn =>
    (hsuccess j hjn).compl.inter (hgate j hjn)

/-- A lower bound on the literal event `tau ≤ n` is exactly the conditional
upper bound on non-success at time `n` required by the two-attempt recursion.
No strengthened `tau < zeta` success event is imposed on the source. -/
theorem protectedNonSuccess_condExpKernel_le_one_sub_of_tau_le
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} {v : ℤ × ℤ}
    {prime : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {C₀ r n : ℕ} {hist : Set Ω} {b : ℝ}
    (hnext : @MeasurableSet Ω mΩ (protectedNonSuccessEvent v prime success C₀ r n))
    (hstop : ∀ᵐ ω ∂(μ.restrict hist),
      b ≤ (condExpKernel (mΩ := mΩ) μ m ω).real
        {ω' | protectedTau success n ω' ≤ n}) :
    ∀ᵐ ω ∂(μ.restrict hist),
      (condExpKernel (mΩ := mΩ) μ m ω).real
        (protectedNonSuccessEvent v prime success C₀ r n) ≤ 1 - b := by
  filter_upwards [hstop] with ω hω
  have hsub : {ω' | protectedTau success n ω' ≤ n} ⊆
      (protectedNonSuccessEvent v prime success C₀ r n)ᶜ := by
    intro ω' hτ hnon
    exact (Nat.not_lt_of_ge hτ) hnon.1
  have hmono := measureReal_mono hsub
    (measure_ne_top ((condExpKernel (mΩ := mΩ) μ m ω))
      (protectedNonSuccessEvent v prime success C₀ r n)ᶜ)
  have hb : b ≤ (condExpKernel (mΩ := mΩ) μ m ω).real
      (protectedNonSuccessEvent v prime success C₀ r n)ᶜ := hω.trans hmono
  rw [measureReal_compl hnext, probReal_univ] at hb
  linarith

end ProcessInputs

end
end SquareIce.RaySpinka.ProtectedIteration
