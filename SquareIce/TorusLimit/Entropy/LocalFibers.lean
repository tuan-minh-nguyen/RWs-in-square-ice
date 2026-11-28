import SquareIce.TorusLimit.Entropy.TorusCounting
import SquareIce.TorusLimit.FullPlaneColoringIdentificationM7

open SquareIce Environment Environment.Torus
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaFiniteRectangles

namespace SquareIce.TorusLimit.Entropy

open SquareIce.TorusLimit SquareIce.TorusLimit.M7

noncomputable section

/-- Restriction of an actual shifted square-ice colouring to the native finite
rectangle. -/
def shiftedBoxColoring (n : ℕ) (p : Environment × ZMod 3) : BoxColoring n where
  val v := (shiftedIceColoring p).1 v
  property := by
    intro v w hvw
    exact (isProperColoring_iff_adjacent (shiftedIceColoring p).1).mp
      (shiftedIceColoring p).2 v w hvw

/-- The fibre over one finite shifted-colouring cylinder, with no sector
restriction yet imposed. -/
def ShiftedBoxFiber (n : ℕ) [NeZero (n + 1)] (c : BoxColoring n) :=
  {p : IceEnvironment (n + 1) × ZMod 3 //
    shiftedBoxColoring n (periodicLift p.1, p.2) = c}

noncomputable instance shiftedBoxFiberFintype (n : ℕ) [NeZero (n + 1)]
    (c : BoxColoring n) : Fintype (ShiftedBoxFiber n c) := by
  classical
  exact Subtype.fintype _

/-- The independent shift in a nonempty shifted cylinder is exactly the colour
observed at the origin. -/
theorem shiftedBoxFiber_shift (n : ℕ) [NeZero (n + 1)] (c : BoxColoring n)
    (p : ShiftedBoxFiber n c) : p.1.2 = c.1 (boxOrigin n) := by
  have h := congrArg (fun d : BoxColoring n => d.1 (boxOrigin n)) p.2
  have hz : normalizedHeight (periodicLift p.1.1) (0, 0) = 0 := normalizedHeight_zero _
  simpa [shiftedBoxColoring, shiftedIceColoring, shiftProperColoring, iceColoring,
    normalizedHeightField, hz, boxOrigin] using h

/-- On the rectangle, a shifted cylinder determines the integer normalized
height modulo three after subtracting the origin colour. -/
theorem shiftedBoxFiber_color_mod (n : ℕ) [NeZero (n + 1)] (c : BoxColoring n)
    (p : ShiftedBoxFiber n c) (v : Rectangle (n : ℤ) (n : ℤ)) :
    ((iceBoxHeight n p.1.1).1 v : ZMod 3) = c.1 v - c.1 (boxOrigin n) := by
  have h := congrArg (fun d : BoxColoring n => d.1 v) p.2
  have hshift := shiftedBoxFiber_shift n c p
  change ((normalizedHeight (periodicLift p.1.1) (v : ℤ × ℤ) : ℤ) : ZMod 3) =
    c.1 v - c.1 (boxOrigin n)
  change ((normalizedHeight (periodicLift p.1.1) (v : ℤ × ℤ) : ℤ) : ZMod 3) + p.1.2 = c.1 v at h
  rw [← h, ← hshift]
  simp

/-- The height prescribed by the finite height/colouring dictionary is exactly
the height in every configuration of a shifted cylinder. -/
theorem shiftedBoxFiber_height (n : ℕ) [NeZero (n + 1)] (c : BoxColoring n)
    (p : ShiftedBoxFiber n c) :
    iceBoxHeight n p.1.1 = (boxColoringHeightEquiv n c).2 := by
  let e := anchoredHeightColoringEquiv_of_isFiniteSimplyConnected
    (rectangle_isFiniteSimplyConnected (by positivity) (by positivity)) (boxOrigin n) 0
  have htarget : e ((boxColoringHeightEquiv n c).2) = (boxColoringDecompose n c).2 := by
    exact e.apply_symm_apply (boxColoringDecompose n c).2
  apply e.injective
  rw [htarget]
  apply Subtype.ext
  funext v
  exact shiftedBoxFiber_color_mod n c p v

/-- Box data with a prescribed normalized height. -/
def FixedHeightBoxData (n : ℕ) [NeZero (n + 1)] (h : BoxHeight n) :=
  {d : IceBoxData n // d.1 = h}

noncomputable instance fixedHeightBoxDataFintype (n : ℕ) [NeZero (n + 1)]
    (h : BoxHeight n) : Fintype (FixedHeightBoxData n h) := by
  classical
  exact Subtype.fintype _

/-- Once height is fixed, box data is just the two boundary-arrow rows. -/
def fixedHeightBoxDataEquiv (n : ℕ) [NeZero (n + 1)] (h : BoxHeight n) :
    FixedHeightBoxData n h ≃ ((ZMod (n + 1) → Arrow) × (ZMod (n + 1) → Arrow)) where
  toFun d := d.1.2
  invFun b := ⟨(h, b), rfl⟩
  left_inv d := by
    rcases d with ⟨⟨h', b⟩, rfl⟩
    rfl
  right_inv b := rfl

/-- The obvious boundary-arrow-data map on the fibre. -/
def shiftedBoxFiberData (n : ℕ) [NeZero (n + 1)] (c : BoxColoring n)
    (p : ShiftedBoxFiber n c) : FixedHeightBoxData n (boxColoringHeightEquiv n c).2 :=
  ⟨iceBoxData n p.1.1, shiftedBoxFiber_height n c p⟩

/-- Fixed box colouring and two boundary rows recover both torus arrows and the
independent colour shift. -/
theorem shiftedBoxFiberData_injective (n : ℕ) [NeZero (n + 1)] (c : BoxColoring n) :
    Function.Injective (shiftedBoxFiberData n c) := by
  intro p q hpq
  apply Subtype.ext
  apply Prod.ext
  · apply iceBoxData_injective n
    exact congrArg (fun d : FixedHeightBoxData n (boxColoringHeightEquiv n c).2 => d.1) hpq
  · have hp := shiftedBoxFiber_shift n c p
    have hq := shiftedBoxFiber_shift n c q
    exact hp.trans hq.symm

/-- Cardinality of the residual boundary-arrow data after fixing the height. -/
@[simp] theorem card_fixedHeightBoxData (n : ℕ) [NeZero (n + 1)] (h : BoxHeight n) :
    Fintype.card (FixedHeightBoxData n h) = 2 ^ (2 * (n + 1)) := by
  classical
  have hArrow : Fintype.card Arrow = 2 := by decide
  rw [Fintype.card_congr (fixedHeightBoxDataEquiv n h), Fintype.card_prod]
  simp only [Fintype.card_fun, ZMod.card, hArrow]
  rw [← pow_add]
  congr 1
  omega

/-- Every actual shifted-colouring cylinder contains at most `2^(2*N)` torus
configurations, including the independent colour coordinate. -/
theorem card_shiftedBoxFiber_le (n : ℕ) [NeZero (n + 1)] (c : BoxColoring n) :
    Fintype.card (ShiftedBoxFiber n c) ≤ 2 ^ (2 * (n + 1)) := by
  rw [← card_fixedHeightBoxData n (boxColoringHeightEquiv n c).2]
  exact Fintype.card_le_of_injective _ (shiftedBoxFiberData_injective n c)

noncomputable instance balancedShiftedBoxFiberFintype (n : ℕ) [NeZero (n + 1)]
    (c : BoxColoring n) : Fintype {p : ShiftedBoxFiber n c // Balanced p.1.1} := by
  classical
  exact Subtype.fintype _

noncomputable instance zeroWindingShiftedBoxFiberFintype (n : ℕ) [NeZero (n + 1)]
    (c : BoxColoring n) : Fintype {p : ShiftedBoxFiber n c // ZeroWinding p.1.1} := by
  classical
  exact Subtype.fintype _

/-- The same local fibre bound after imposing actual balancedness. -/
theorem card_balanced_shiftedBoxFiber_le (n : ℕ) [NeZero (n + 1)] (c : BoxColoring n) :
    Fintype.card {p : ShiftedBoxFiber n c // Balanced p.1.1} ≤ 2 ^ (2 * (n + 1)) :=
  (Fintype.card_subtype_le _).trans (card_shiftedBoxFiber_le n c)

/-- The same local fibre bound after imposing both actual zero-winding laws. -/
theorem card_zeroWinding_shiftedBoxFiber_le (n : ℕ) [NeZero (n + 1)] (c : BoxColoring n) :
    Fintype.card {p : ShiftedBoxFiber n c // ZeroWinding p.1.1} ≤ 2 ^ (2 * (n + 1)) :=
  (Fintype.card_subtype_le _).trans (card_shiftedBoxFiber_le n c)

end

end SquareIce.TorusLimit.Entropy
