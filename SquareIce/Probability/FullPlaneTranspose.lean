import SquareIce.Probability.FullPlaneWalk
import SquareIce.TorusLimit.Symmetry

/-! # Axis interchange for jumps and paths of the full-plane walk

We transpose both the environment and the sequence of directed choices.
The jump rates agree and the two components of the displacement interchange.
-/

set_option autoImplicit false
set_option warningAsError true

open Finset MeasureTheory

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open SquareIce Environment TorusLimit

/-- Transpose the axis and preserve the sign of an outgoing directed edge. -/
def transposeChoice (c : Choice) : Choice := (axisSwap c.1, c.2)

@[simp] lemma transposeChoice_transposeChoice (c : Choice) :
    transposeChoice (transposeChoice c) = c := by
  rcases c with ⟨i, b⟩
  simp [transposeChoice]

/-- Transposition as an involutive measurable equivalence of directed choices. -/
def transposeChoiceEquiv : Choice ≃ Choice where
  toFun := transposeChoice
  invFun := transposeChoice
  left_inv := transposeChoice_transposeChoice
  right_inv := transposeChoice_transposeChoice

lemma measurable_transposeChoice : Measurable transposeChoice :=
  measurable_of_countable _

/-- Apply transposition independently to every choice of a path. -/
def transposePath (C : ℕ → Choice) : ℕ → Choice := fun k => transposeChoice (C k)

@[simp] lemma transposePath_transposePath (C : ℕ → Choice) :
    transposePath (transposePath C) = C := by
  funext k
  exact transposeChoice_transposeChoice (C k)

/-- Path transposition as a measurable equivalence. -/
def transposePathEquiv : (ℕ → Choice) ≃ (ℕ → Choice) where
  toFun := transposePath
  invFun := transposePath
  left_inv := transposePath_transposePath
  right_inv := transposePath_transposePath

lemma measurable_transposePath : Measurable transposePath :=
  measurable_pi_lambda _ (fun k => measurable_transposeChoice.comp (measurable_pi_apply k))

/-- Transpose a finite prefix of directed choices. -/
def transposePrefix {k : ℕ} (h : (i : Iic k) → Choice) : (i : Iic k) → Choice :=
  fun i => transposeChoice (h i)

@[simp] lemma transposePrefix_transposePrefix {k : ℕ} (h : (i : Iic k) → Choice) :
    transposePrefix (transposePrefix h) = h := by
  funext i
  exact transposeChoice_transposeChoice (h i)

lemma measurable_transposePrefix (k : ℕ) : Measurable (@transposePrefix k) :=
  measurable_of_countable _

@[simp] lemma arrow_transposeEnvironment (i : Axis) (ω : Environment) (x : Lattice) :
    arrow i (transposeEnvironment ω) x = arrow (axisSwap i) ω (swapPoint x) := by
  fin_cases i <;> rfl

@[simp] lemma swapPoint_step (i : Axis) : swapPoint (step i) = step (axisSwap i) := by
  fin_cases i <;> rfl

@[simp] lemma swapPoint_add (x y : Lattice) :
    swapPoint (x + y) = swapPoint x + swapPoint y := rfl

@[simp] lemma swapPoint_sub (x y : Lattice) :
    swapPoint (x - y) = swapPoint x - swapPoint y := rfl

@[simp] lemma swapPoint_neg (x : Lattice) : swapPoint (-x) = -swapPoint x := rfl

@[simp] lemma swapPoint_zero : swapPoint (0 : Lattice) = 0 := rfl

@[simp] lemma spatialJump_transposeChoice (c : Choice) :
    spatialJump (transposeChoice c) = swapPoint (spatialJump c) := by
  rcases c with ⟨i, b⟩
  cases b <;> fin_cases i <;> rfl

/-- The outgoing rate at the transposed vertex is exactly the original rate.
The backward shift is transformed as well as the forward arrow. -/
theorem currentRate_transpose (ω : Environment) (x : Lattice) (c : Choice) :
    currentRate (transposeEnvironment ω) (swapPoint x) (transposeChoice c) =
      currentRate ω x c := by
  rcases c with ⟨i, b⟩
  cases b <;> fin_cases i <;> rfl

/-- Transposition of choices transposes every position of the deterministic fold. -/
@[simp] theorem walkState_transposePath (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    walkState (swapPoint start) (transposePath C) k =
      swapPoint (walkState start C k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [walkState_succ, walkState_succ, ih, swapPoint_add,
        show transposePath C k = transposeChoice (C k) from rfl,
        spatialJump_transposeChoice]

@[simp] theorem displacement_transposePath (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    displacement (swapPoint start) (transposePath C) k =
      swapPoint (displacement start C k) := by
  unfold displacement
  rw [walkState_transposePath, swapPoint_sub]

/-- Axis interchange for the position after a finite prefix of choices. -/
@[simp] theorem prefixState_transpose (start : Lattice) {k : ℕ}
    (h : (i : Iic k) → Choice) :
    prefixState (swapPoint start) (transposePrefix h) =
      swapPoint (prefixState start h) := by
  unfold prefixState
  rw [← walkState_transposePath start (prefixChoices h) (k + 1)]
  apply walkState_congr_of_choice_prefix
  intro j hj
  have hjk : j ≤ k := by omega
  simp [prefixChoices, transposePrefix, transposePath, hjk]

lemma measurable_swapPoint : Measurable (swapPoint : Lattice → Lattice) :=
  measurable_of_countable _

lemma swapPoint_swapPoint (x : Lattice) : swapPoint (swapPoint x) = x := rfl

end
end SquareIce.FullPlaneWalk
