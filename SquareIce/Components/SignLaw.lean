import SquareIce.Components.Flip
import SquareIce.Components.FiniteSignAction

/-!
# Conditional independent signs for finite actual component ensembles

The finite ensembles below contain genuine normalized square-ice heights and
are closed only under the deterministic flips constructed in
`ComponentFlip.lean`.  Their uniform conditional sign law is a theorem, not a
field of the ensemble.
-/

open scoped BigOperators
open Classical
namespace SquareIce

/-- A normalized-height version of the actual component flip. -/
noncomputable def normalizedComponentFlip (h : NormalizedHeight) {seed : ℤ × ℤ}
    (hseed : OddFace seed) (hC : (complementComponent h.1 seed).Finite) :
    NormalizedHeight :=
  ⟨componentFlip h.1 seed hC, componentFlip_zero h.1 seed hC h.2.1,
    componentFlip_oneLipschitz h.2.1 h.2.2 hseed hC⟩

/-- A finite family of actual square-ice heights with marked, separated,
bounded complementary components and closed under their local reversals. -/
structure HeightEnsemble {ι : Type*} (seeds : ι → ℤ × ℤ) where
  heights : Finset NormalizedHeight
  oddSeeds : ∀ i, OddFace (seeds i)
  finiteComponents : ∀ h : NormalizedHeight, h ∈ heights →
    ∀ i, (complementComponent h.1 (seeds i)).Finite
  separated : ∀ h : NormalizedHeight, h ∈ heights →
    ∀ i j, i ≠ j → seeds j ∉ complementComponent h.1 (seeds i)
  flipClosed : ∀ h : NormalizedHeight, ∀ hh : h ∈ heights, ∀ i,
    normalizedComponentFlip h (oddSeeds i) (finiteComponents h hh i) ∈ heights

namespace HeightEnsemble

variable {ι : Type*} {seeds : ι → ℤ × ℤ} (E : HeightEnsemble seeds)

/-- The finite configuration space of the ensemble. -/
def Config := {h : NormalizedHeight // h ∈ E.heights}

noncomputable instance : Fintype E.Config := by
  exact FinsetCoe.fintype E.heights

/-- The Boolean representative of the actual opposite spin. -/
def spinBool (s : ℤ) : Bool := decide (s = 1)

lemma spinBool_neg {s : ℤ} (hs : s = 1 ∨ s = -1) :
    spinBool (-s) = !spinBool s := by
  rcases hs with rfl | rfl <;> decide

/-- Each actual flip is an involution of the finite configuration space. -/
noncomputable def flipPerm [DecidableEq ι] (i : ι) : Equiv.Perm E.Config where
  toFun h := ⟨normalizedComponentFlip h.1 (E.oddSeeds i)
      (E.finiteComponents h.1 h.2 i), E.flipClosed h.1 h.2 i⟩
  invFun h := ⟨normalizedComponentFlip h.1 (E.oddSeeds i)
      (E.finiteComponents h.1 h.2 i), E.flipClosed h.1 h.2 i⟩
  left_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    exact componentFlip_componentFlip h.1.2.1 h.1.2.2 (E.oddSeeds i)
      (E.finiteComponents h.1 h.2 i)
      (E.finiteComponents (normalizedComponentFlip h.1 (E.oddSeeds i)
        (E.finiteComponents h.1 h.2 i)) (E.flipClosed h.1 h.2 i) i) z
  right_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    exact componentFlip_componentFlip h.1.2.1 h.1.2.2 (E.oddSeeds i)
      (E.finiteComponents h.1 h.2 i)
      (E.finiteComponents (normalizedComponentFlip h.1 (E.oddSeeds i)
        (E.finiteComponents h.1 h.2 i)) (E.flipClosed h.1 h.2 i) i) z

/-- Opposite spins at the marked faces. -/
def sign (h : E.Config) (i : ι) : ℤ := oddSpin h.1.1 (seeds i)

lemma flip_sign_same [DecidableEq ι] (i : ι) (h : E.Config) :
    spinBool (sign E (E.flipPerm i h) i) = !spinBool (sign E h i) := by
  change spinBool (oddSpin (componentFlip h.1.1 (seeds i)
    (E.finiteComponents h.1 h.2 i)) (seeds i)) = !spinBool (oddSpin h.1.1 (seeds i))
  rw [oddSpin_componentFlip_seed h.1.2.1 h.1.2.2 (E.oddSeeds i)
    (E.finiteComponents h.1 h.2 i)]
  exact spinBool_neg (oddSpin_eq_or h.1.1 (seeds i))

lemma flip_sign_other [DecidableEq ι] (i j : ι) (hij : i ≠ j) (h : E.Config) :
    sign E (E.flipPerm i h) j = sign E h j := by
  change oddSpin (componentFlip h.1.1 (seeds i)
    (E.finiteComponents h.1 h.2 i)) (seeds j) = oddSpin h.1.1 (seeds j)
  exact oddSpin_componentFlip_of_not_mem h.1.2.1 h.1.2.2 (E.oddSeeds i)
    (E.finiteComponents h.1 h.2 i) (E.separated h.1 h.2 i j hij)

/-- The actual flip action on opposite-spin vectors. -/
noncomputable def signData [DecidableEq ι] : FiniteSignAction.Data ι E.Config where
  sign h i := spinBool (sign E h i)
  flip := E.flipPerm
  flip_sign i j h := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      exact E.flip_sign_same i h
    · rw [if_neg hij]
      exact congrArg spinBool (E.flip_sign_other i j hij h)

/-- Restrict an ensemble to one complete selected-spin geometry. -/
noncomputable def condition (g : ℤ × ℤ → ℤ) : HeightEnsemble seeds where
  heights := E.heights.filter (fun h => ∀ u, EvenFace u → evenSpin h.1 u = g u)
  oddSeeds := E.oddSeeds
  finiteComponents h hh := E.finiteComponents h (Finset.mem_filter.mp hh).1
  separated h hh := E.separated h (Finset.mem_filter.mp hh).1
  flipClosed h hh i := by
    apply Finset.mem_filter.mpr
    refine ⟨E.flipClosed h (Finset.mem_filter.mp hh).1 i, ?_⟩
    intro u hu
    change evenSpin (componentFlip h.1 (seeds i)
      (E.finiteComponents h (Finset.mem_filter.mp hh).1 i)) u = g u
    rw [evenSpin_componentFlip h.2.1 h.2.2 (E.oddSeeds i)
      (E.finiteComponents h (Finset.mem_filter.mp hh).1 i) hu]
    exact (Finset.mem_filter.mp hh).2 u hu

end HeightEnsemble

/-- Conditional on the complete selected-spin field, every finite marked
component has bounded geometry. -/
lemma finite_conditioned_component {ι : Type*} {seeds : ι → ℤ × ℤ}
    (E : HeightEnsemble seeds) (g : ℤ × ℤ → ℤ)
    (h : (E.condition g).Config) (i : ι) :
    (complementComponent h.1.1 (seeds i)).Finite :=
  (E.condition g).finiteComponents h.1 h.2 i

/-- Exact conditional independent Rademacher law in cardinality form.  The
normalization `2^|ι|` is derived, not built into the ensemble. -/
theorem conditional_sign_fiber_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {seeds : ι → ℤ × ℤ} (E : HeightEnsemble seeds) (g : ℤ × ℤ → ℤ)
    (s : ι → Bool) :
    Fintype.card (E.condition g).Config =
      2 ^ Fintype.card ι * Fintype.card
        {h : (E.condition g).Config //
          (E.condition g).signData.sign h = s} := by
  exact FiniteSignAction.card_eq_two_pow_mul_sign_fiber
    (E.condition g).signData s

/-- Every prescribed conditional sign vector is reached by an actual sequence
of component reversals. -/
theorem conditional_sign_realization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {seeds : ι → ℤ × ℤ} (E : HeightEnsemble seeds) (g : ℤ × ℤ → ℤ)
    [Nonempty (E.condition g).Config] (s : ι → Bool) :
    ∃ h : (E.condition g).Config, (E.condition g).signData.sign h = s := by
  exact FiniteSignAction.exists_sign (E.condition g).signData s

/-- Uniform probability form of conditional independence and symmetry. -/
theorem conditional_expect_sign_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    {seeds : ι → ℤ × ℤ} (E : HeightEnsemble seeds) (g : ℤ × ℤ → ℤ)
    [Nonempty (E.condition g).Config] (s : ι → Bool) :
    (𝔼 h : (E.condition g).Config,
      (if (E.condition g).signData.sign h = s then (1 : ℝ) else 0)) =
      (2 ^ Fintype.card ι : ℝ)⁻¹ := by
  exact FiniteSignAction.expect_sign_fiber (E.condition g).signData s

end SquareIce
