import SquareIce.TorusLimit.AbsoluteHeightWiredFKG
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Sign fibers of absolute heights on a zero-winding torus

Original Lean formalization by Open Math OS swarm member `m4`; released under
Apache-2.0, consistently with the surrounding `SquareIce` development.  No
third-party code is copied.  The mathematical statement is the finite-torus
form of DCHLRR, arXiv:1911.00092v2, Proposition 2.2 and equation
`simple_obs`: an absolute height is reconstructed by independently choosing
one sign for every ordinary-nearest-neighbour component of its positive
support.  The graph is on the finite torus quotient, so wrapping components
are included.

This file does not assert an FKG inequality, CBC, or a logarithmic moment
estimate.  Those require the additional weighted-lattice arguments in DCHLRR.
-/

open scoped BigOperators
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A step between two torus vertices, witnessed by an ordinary planar edge
between arbitrary periodic representatives. -/
def TorusStep (n : ℕ) (u v : Vertex n) : Prop :=
  ∃ x y : Lattice, Adjacent x y ∧ vertexMod n x = u ∧ vertexMod n y = v

lemma adjacent_swap {x y : Lattice} (hxy : Adjacent x y) : Adjacent y x := by
  rcases hxy with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

lemma torusStep_symm {n : ℕ} {u v : Vertex n} :
    TorusStep n u v → TorusStep n v u := by
  rintro ⟨x, y, hxy, hx, hy⟩
  exact ⟨y, x, adjacent_swap hxy, hy, hx⟩

/-- The simple nearest-neighbour graph on the finite torus.  The explicit
irreflexivity conjunct matters only for degenerate moduli, where a planar edge
can project to a loop. -/
def torusGraph (n : ℕ) : SimpleGraph (Vertex n) where
  Adj u v := u ≠ v ∧ TorusStep n u v
  symm := ⟨by
    intro u v huv
    exact ⟨Ne.symm huv.1, torusStep_symm huv.2⟩⟩
  loopless := ⟨by
    intro u h
    exact h.1 rfl⟩

/-- A periodic height descended to a torus vertex. -/
def torusHeightAt {n : ℕ} (h : TorusHeight n) (u : Vertex n) : ℤ :=
  h.1.1 (planeRepresentative u)

@[simp] lemma torusHeightAt_vertexMod {n : ℕ} [NeZero n]
    (h : TorusHeight n) (x : Lattice) :
    torusHeightAt h (vertexMod n x) = h.1.1 x := by
  exact torusHeight_apply_of_vertexMod_eq n (vertexMod_planeRepresentative _)

/-- The positive support of a nonnegative absolute height on the torus. -/
abbrev positiveSupport {n : ℕ} (ξ : NonnegativeTorusHeight n) : Set (Vertex n) :=
  {u | 0 < torusHeightAt ξ.1 u}

/-- The induced graph whose connected components are DCHLRR's sign clusters. -/
abbrev positiveSupportGraph {n : ℕ} (ξ : NonnegativeTorusHeight n) :
    SimpleGraph (positiveSupport ξ) :=
  (torusGraph n).induce (positiveSupport ξ)

/-- The finite type of positive-support components. -/
abbrev PositiveComponent {n : ℕ} (ξ : NonnegativeTorusHeight n) :=
  (positiveSupportGraph ξ).ConnectedComponent

/-- Convert a Boolean component sign to the multiplicative integer sign. -/
def componentSign {n : ℕ} {ξ : NonnegativeTorusHeight n}
    (σ : PositiveComponent ξ → Bool) (c : PositiveComponent ξ) : ℤ :=
  if σ c then 1 else -1

@[simp] lemma abs_componentSign {n : ℕ} {ξ : NonnegativeTorusHeight n}
    (σ : PositiveComponent ξ → Bool) (c : PositiveComponent ξ) :
    |componentSign σ c| = 1 := by
  simp [componentSign]
  split <;> norm_num

@[simp] lemma abs_componentSign_mul {n : ℕ} {ξ : NonnegativeTorusHeight n}
    (σ : PositiveComponent ξ → Bool) (c : PositiveComponent ξ) (a : ℤ) :
    |componentSign σ c * a| = |a| := by
  rw [abs_mul, abs_componentSign, one_mul]

/-- Arithmetic underlying reconstruction of a unit-jump height from its absolute
value and component signs. -/
lemma abs_signed_sub_of_abs_sub_eq_one {a b sa sb : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsa : |sa| = 1) (hsb : |sb| = 1)
    (hs : 0 < a → 0 < b → sa = sb) (hab : |a - b| = 1) :
    |(if 0 < a then sa * a else 0) - (if 0 < b then sb * b else 0)| = 1 := by
  by_cases ha0 : 0 < a
  · by_cases hb0 : 0 < b
    · rw [if_pos ha0, if_pos hb0, hs ha0 hb0, ← mul_sub, abs_mul, hsb, one_mul]
      exact hab
    · have hbz : b = 0 := le_antisymm (le_of_not_gt hb0) hb
      subst b
      simp only [if_pos ha0, if_neg (by omega : ¬ 0 < (0 : ℤ)), sub_zero,
        abs_mul, hsa, one_mul]
      simpa using hab
  · have haz : a = 0 := le_antisymm (le_of_not_gt ha0) ha
    subst a
    by_cases hb0 : 0 < b
    · simp only [if_neg (by omega : ¬ 0 < (0 : ℤ)), if_pos hb0, zero_sub,
        abs_neg, abs_mul, hsb, one_mul]
      simpa using hab
    · have hbz : b = 0 := le_antisymm (le_of_not_gt hb0) hb
      subst b
      simp at hab

/-- The signed value associated with a choice of one Boolean sign per positive
component. -/
noncomputable def signedHeightValue {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (σ : PositiveComponent ξ → Bool)
    (x : Lattice) : ℤ :=
  if hx : 0 < torusHeightAt ξ.1 (vertexMod n x) then
    componentSign σ ((positiveSupportGraph ξ).connectedComponentMk
      ⟨vertexMod n x, hx⟩) * torusHeightAt ξ.1 (vertexMod n x)
  else 0

lemma signedHeightValue_period {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (σ : PositiveComponent ξ → Bool)
    (x : Lattice) (z : Lattice) (hz : vertexMod n z = 0) :
    signedHeightValue ξ σ (x + z) = signedHeightValue ξ σ x := by
  unfold signedHeightValue
  rw [vertexMod_add, hz, add_zero]

/-- Reconstruction is again a periodic normalized height. -/
noncomputable def signedTorusHeight {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (σ : PositiveComponent ξ → Bool) :
    TorusHeight n where
  val :=
    { val := signedHeightValue ξ σ
      property := by
        constructor
        · have hz : torusHeightAt ξ.1 (vertexMod n (0 : Lattice)) = 0 := by
            rw [torusHeightAt_vertexMod]
            exact ξ.1.1.2.1
          simp [signedHeightValue, hz]
        · intro x y hxy
          have hab : |torusHeightAt ξ.1 (vertexMod n x) -
              torusHeightAt ξ.1 (vertexMod n y)| = 1 := by
            rw [torusHeightAt_vertexMod, torusHeightAt_vertexMod]
            exact ξ.1.1.2.2 x y hxy
          have hne : vertexMod n x ≠ vertexMod n y := by
            intro heq
            rw [heq, sub_self, abs_zero] at hab
            norm_num at hab
          unfold signedHeightValue
          by_cases hx : 0 < torusHeightAt ξ.1 (vertexMod n x)
          · by_cases hy : 0 < torusHeightAt ξ.1 (vertexMod n y)
            · have hadj : (positiveSupportGraph ξ).Adj
                  ⟨vertexMod n x, hx⟩ ⟨vertexMod n y, hy⟩ := by
                change vertexMod n x ≠ vertexMod n y ∧
                  TorusStep n (vertexMod n x) (vertexMod n y)
                exact ⟨hne, x, y, hxy, rfl, rfl⟩
              have hc := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
              have hs : 0 < torusHeightAt ξ.1 (vertexMod n x) →
                  0 < torusHeightAt ξ.1 (vertexMod n y) →
                  componentSign σ ((positiveSupportGraph ξ).connectedComponentMk
                    ⟨vertexMod n x, hx⟩) =
                  componentSign σ ((positiveSupportGraph ξ).connectedComponentMk
                    ⟨vertexMod n y, hy⟩) := by
                intro _ _
                rw [hc]
              have hrec := abs_signed_sub_of_abs_sub_eq_one
                (a := torusHeightAt ξ.1 (vertexMod n x))
                (b := torusHeightAt ξ.1 (vertexMod n y))
                (ξ.2 (planeRepresentative (vertexMod n x)))
                (ξ.2 (planeRepresentative (vertexMod n y)))
                (abs_componentSign σ ((positiveSupportGraph ξ).connectedComponentMk
                  ⟨vertexMod n x, hx⟩))
                (abs_componentSign σ ((positiveSupportGraph ξ).connectedComponentMk
                  ⟨vertexMod n y, hy⟩)) hs hab
              rw [dif_pos hx, dif_pos hy]
              rw [if_pos hx, if_pos hy] at hrec
              simpa only [torusHeightAt] using hrec
            · have hs : 0 < torusHeightAt ξ.1 (vertexMod n x) →
                  0 < torusHeightAt ξ.1 (vertexMod n y) →
                  componentSign σ ((positiveSupportGraph ξ).connectedComponentMk
                    ⟨vertexMod n x, hx⟩) =
                  componentSign σ ((positiveSupportGraph ξ).connectedComponentMk
                    ⟨vertexMod n x, hx⟩) := by
                intro _ hy'
                exact (hy hy').elim
              have hrec := abs_signed_sub_of_abs_sub_eq_one
                (a := torusHeightAt ξ.1 (vertexMod n x))
                (b := torusHeightAt ξ.1 (vertexMod n y))
                (ξ.2 (planeRepresentative (vertexMod n x)))
                (ξ.2 (planeRepresentative (vertexMod n y)))
                (abs_componentSign σ ((positiveSupportGraph ξ).connectedComponentMk
                  ⟨vertexMod n x, hx⟩))
                (abs_componentSign σ ((positiveSupportGraph ξ).connectedComponentMk
                  ⟨vertexMod n x, hx⟩)) hs hab
              rw [dif_pos hx, dif_neg hy]
              rw [if_pos hx, if_neg hy] at hrec
              simpa only [torusHeightAt] using hrec
          · by_cases hy : 0 < torusHeightAt ξ.1 (vertexMod n y)
            · have hs : 0 < torusHeightAt ξ.1 (vertexMod n x) →
                  0 < torusHeightAt ξ.1 (vertexMod n y) →
                  componentSign σ ((positiveSupportGraph ξ).connectedComponentMk
                    ⟨vertexMod n y, hy⟩) =
                  componentSign σ ((positiveSupportGraph ξ).connectedComponentMk
                    ⟨vertexMod n y, hy⟩) := by
                intro hx' _
                exact (hx hx').elim
              have hrec := abs_signed_sub_of_abs_sub_eq_one
                (a := torusHeightAt ξ.1 (vertexMod n x))
                (b := torusHeightAt ξ.1 (vertexMod n y))
                (ξ.2 (planeRepresentative (vertexMod n x)))
                (ξ.2 (planeRepresentative (vertexMod n y)))
                (abs_componentSign σ ((positiveSupportGraph ξ).connectedComponentMk
                  ⟨vertexMod n y, hy⟩))
                (abs_componentSign σ ((positiveSupportGraph ξ).connectedComponentMk
                  ⟨vertexMod n y, hy⟩)) hs hab
              rw [dif_neg hx, dif_pos hy]
              rw [if_neg hx, if_pos hy] at hrec
              simpa only [torusHeightAt] using hrec
            · exfalso
              have hx0 : torusHeightAt ξ.1 (vertexMod n x) = 0 :=
                le_antisymm (le_of_not_gt hx) (ξ.2 _)
              have hy0 : torusHeightAt ξ.1 (vertexMod n y) = 0 :=
                le_antisymm (le_of_not_gt hy) (ξ.2 _)
              rw [hx0, hy0, sub_self, abs_zero] at hab
              norm_num at hab }
  property x := by
    constructor
    · apply signedHeightValue_period
      simp [vertexMod]
    · apply signedHeightValue_period
      simp [vertexMod]

@[simp] lemma signedTorusHeight_apply {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (σ : PositiveComponent ξ → Bool)
    (x : Lattice) :
    (signedTorusHeight ξ σ).1.1 x = signedHeightValue ξ σ x := rfl

end
end SquareIce.TorusLimit
