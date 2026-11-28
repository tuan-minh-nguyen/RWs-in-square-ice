import SquareIce.TorusLimit.ReflectedHeightCounting
import SquareIce.Probability.RaySpinkaFinitePlanarDictionary
import SquareIce.Probability.RaySpinkaFiniteRectangles

open SquareIce Environment Environment.Torus
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaFiniteRectangles

namespace SquareIce.TorusLimit.Entropy

/-- The origin in the closed coordinate rectangle with side length `m + 1`. -/
def boxOrigin (m : ℕ) : Rectangle (m : ℤ) (m : ℤ) :=
  ⟨(0, 0), by simp [Rectangle, Prod.le_def]⟩

/-- Proper three-colourings of `B_{m+1} = {0, ..., m}^2`. -/
def BoxColoring (m : ℕ) :=
  {c : Rectangle (m : ℤ) (m : ℤ) → ZMod 3 //
    IsProperColoringOn (Rectangle (m : ℤ) (m : ℤ)) c}

/-- Unit-step heights on `B_{m+1}`, normalized to zero at the origin. -/
def BoxHeight (m : ℕ) :=
  AnchoredHeight (Rectangle (m : ℤ) (m : ℤ)) (boxOrigin m) 0

noncomputable instance boxColoringFintype (m : ℕ) : Fintype (BoxColoring m) := by
  classical
  letI : Fintype (Rectangle (m : ℤ) (m : ℤ)) :=
    (rectangle_isFiniteSimplyConnected (by positivity) (by positivity)).1.fintype
  exact Subtype.fintype _

noncomputable instance boxHeightFintype (m : ℕ) : Fintype (BoxHeight m) := by
  classical
  letI : Fintype (Rectangle (m : ℤ) (m : ℤ)) :=
    (rectangle_isFiniteSimplyConnected (by positivity) (by positivity)).1.fintype
  letI : Fintype (AnchoredColoringAtCast (Rectangle (m : ℤ) (m : ℤ))
      (boxOrigin m) 0) := Subtype.fintype _
  exact Fintype.ofEquiv _
    (anchoredHeightColoringEquiv_of_isFiniteSimplyConnected
      (rectangle_isFiniteSimplyConnected (by positivity) (by positivity))
      (boxOrigin m) 0).symm

/-- Forget the colour at the origin by subtracting it everywhere. -/
def boxColoringDecompose (m : ℕ) (c : BoxColoring m) :
    ZMod 3 × AnchoredColoringAtCast (Rectangle (m : ℤ) (m : ℤ)) (boxOrigin m) 0 :=
  (c.1 (boxOrigin m), ⟨fun v => c.1 v - c.1 (boxOrigin m), by
    refine ⟨?_, by simp⟩
    intro v w hvw heq
    apply c.2 hvw
    have h := congrArg (fun z => z + c.1 (boxOrigin m)) heq
    simpa only [sub_add_cancel] using h⟩)

/-- Add an independent colour to an anchored colouring. -/
def boxColoringAssemble (m : ℕ)
    (p : ZMod 3 × AnchoredColoringAtCast (Rectangle (m : ℤ) (m : ℤ))
      (boxOrigin m) 0) : BoxColoring m :=
  ⟨fun v => p.1 + p.2.1 v, by
    intro v w hvw heq
    apply p.2.2.1 hvw
    exact add_left_cancel heq⟩

/-- A proper colouring is an independent colour and a zero-colour-at-origin
 colouring. -/
def boxColoringOriginEquiv (m : ℕ) :
    BoxColoring m ≃ ZMod 3 × AnchoredColoringAtCast
      (Rectangle (m : ℤ) (m : ℤ)) (boxOrigin m) 0 where
  toFun := boxColoringDecompose m
  invFun := boxColoringAssemble m
  left_inv c := by
    apply Subtype.ext
    funext v
    change c.1 (boxOrigin m) + (c.1 v - c.1 (boxOrigin m)) = c.1 v
    abel
  right_inv p := by
    rcases p with ⟨t, c⟩
    apply Prod.ext
    · change t + c.1 (boxOrigin m) = t
      rw [c.2.2]
      simp
    · apply Subtype.ext
      funext v
      change (t + c.1 v) - (t + c.1 (boxOrigin m)) = c.1 v
      rw [c.2.2]
      simp

/-- The exact dictionary `C_{m+1} = 3 × #(zero-anchored heights)`. -/
noncomputable def boxColoringHeightEquiv (m : ℕ) : BoxColoring m ≃ ZMod 3 × BoxHeight m :=
  (boxColoringOriginEquiv m).trans
    (Equiv.prodCongr (Equiv.refl (ZMod 3))
      (anchoredHeightColoringEquiv_of_isFiniteSimplyConnected
        (rectangle_isFiniteSimplyConnected (by positivity) (by positivity))
        (boxOrigin m) 0).symm)

@[simp] theorem card_boxColoring (m : ℕ) :
    Fintype.card (BoxColoring m) = 3 * Fintype.card (BoxHeight m) := by
  rw [Fintype.card_congr (boxColoringHeightEquiv m), Fintype.card_prod, ZMod.card]

/-- The explicit coordinate height `h(x,y)=x+y` on a rectangle. -/
def coordinateBoxHeight (m : ℕ) : BoxHeight m :=
  ⟨fun v => (v : ℤ × ℤ).1 + (v : ℤ × ℤ).2, by
    constructor
    · intro v w hvw
      exact (isHeight_iff_adjacent (fun z : ℤ × ℤ => z.1 + z.2)).mp (by
        intro z
        constructor <;> simp [east, north]) (v : ℤ × ℤ) (w : ℤ × ℤ) hvw
    · rfl⟩

instance boxHeightNonempty (m : ℕ) : Nonempty (BoxHeight m) := ⟨coordinateBoxHeight m⟩

instance boxColoringNonempty (m : ℕ) : Nonempty (BoxColoring m) :=
  ⟨(boxColoringHeightEquiv m).symm (0, coordinateBoxHeight m)⟩

/-- Extend a finite height by zero outside its rectangle.  Only values at
points known to be in the rectangle are used by the gluing theorem. -/
noncomputable def boxHeightExtension (m : ℕ) (h : BoxHeight m) (a b : ℤ) : ℤ := by
  classical
  exact if hab : (a, b) ∈ Rectangle (m : ℤ) (m : ℤ) then h.1 ⟨(a, b), hab⟩ else 0

@[simp] theorem boxHeightExtension_apply (m : ℕ) (h : BoxHeight m) {a b : ℤ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ (m : ℤ)) (hb₀ : 0 ≤ b) (hb₁ : b ≤ (m : ℤ)) :
    boxHeightExtension m h a b = h.1 ⟨(a, b), by
      simp only [Rectangle, Set.mem_Icc, Prod.le_def]
      exact ⟨⟨ha₀, hb₀⟩, ha₁, hb₁⟩⟩ := by
  classical
  have hab : (a, b) ∈ Rectangle (m : ℤ) (m : ℤ) := by
    simp only [Rectangle, Set.mem_Icc, Prod.le_def]
    exact ⟨⟨ha₀, hb₀⟩, ha₁, hb₁⟩
  simp only [boxHeightExtension, dif_pos hab]

theorem boxHeightExtension_horizontal (m : ℕ) (h : BoxHeight m) (a b : ℤ)
    (ha₀ : 0 ≤ a) (ha₁ : a < (m : ℤ)) (hb₀ : 0 ≤ b) (hb₁ : b ≤ (m : ℤ)) :
    |boxHeightExtension m h (a + 1) b - boxHeightExtension m h a b| = 1 := by
  rw [boxHeightExtension_apply m h ha₀ ha₁.le hb₀ hb₁,
    boxHeightExtension_apply m h (by omega) (by omega) hb₀ hb₁]
  rw [abs_sub_comm]
  exact h.2.1
    (v := ⟨(a, b), by
      simp only [Rectangle, Set.mem_Icc, Prod.le_def]
      exact ⟨⟨ha₀, hb₀⟩, ha₁.le, hb₁⟩⟩)
    (w := ⟨(a + 1, b), by
      simp only [Rectangle, Set.mem_Icc, Prod.le_def]
      exact ⟨⟨by omega, hb₀⟩, by omega, hb₁⟩⟩)
    (Or.inl rfl)

theorem boxHeightExtension_vertical (m : ℕ) (h : BoxHeight m) (a b : ℤ)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ (m : ℤ)) (hb₀ : 0 ≤ b) (hb₁ : b < (m : ℤ)) :
    |boxHeightExtension m h a (b + 1) - boxHeightExtension m h a b| = 1 := by
  rw [boxHeightExtension_apply m h ha₀ ha₁ hb₀ hb₁.le,
    boxHeightExtension_apply m h ha₀ ha₁ (by omega) (by omega)]
  rw [abs_sub_comm]
  exact h.2.1
    (v := ⟨(a, b), by
      simp only [Rectangle, Set.mem_Icc, Prod.le_def]
      exact ⟨⟨ha₀, hb₀⟩, ha₁, hb₁.le⟩⟩)
    (w := ⟨(a, b + 1), by
      simp only [Rectangle, Set.mem_Icc, Prod.le_def]
      exact ⟨⟨ha₀, by omega⟩, ha₁, by omega⟩⟩)
    (Or.inr (Or.inr (Or.inl rfl)))

@[simp] theorem boxHeightExtension_origin (m : ℕ) (h : BoxHeight m) :
    boxHeightExtension m h 0 0 = 0 := by
  rw [boxHeightExtension_apply m h (by rfl) (by positivity) (by rfl) (by positivity)]
  exact h.2.2

open SquareIce.TorusLimit

/-- Reflect one anchored finite height in both axes, using the same box in
 every elementary cell. -/
noncomputable def singleBoxReflectedHeight (m : ℕ) (h : BoxHeight m) : ℤ × ℤ → ℤ :=
  reflectedBoxHeight (m : ℤ) (fun _ _ a b => boxHeightExtension m h a b)

/-- The single-box reflection is a unit-step height on the whole plane. -/
theorem singleBoxReflectedHeight_oneLipschitz (m : ℕ) (hm : 0 < m) (h : BoxHeight m) :
    OneLipschitz (singleBoxReflectedHeight m h) := by
  apply reflectedBoxHeight_oneLipschitz (by exact_mod_cast hm)
  · intro i j a b ha₀ ha₁ hb₀ hb₁
    exact boxHeightExtension_horizontal m h a b ha₀ ha₁ hb₀ hb₁
  · intro i j a b ha₀ ha₁ hb₀ hb₁
    exact boxHeightExtension_vertical m h a b ha₀ ha₁ hb₀ hb₁
  · intro i j a b ha₀ ha₁ hb₀ hb₁ hb
    rfl

/-- The reflected single-box height retains its zero anchor. -/
@[simp] theorem singleBoxReflectedHeight_zero (m : ℕ) (h : BoxHeight m) :
    singleBoxReflectedHeight m h 0 = 0 := by
  simpa [singleBoxReflectedHeight, reflectedBoxHeight, reflectedIndex, boxOrigin] using h.2.2

/-- Horizontal period `2*m` of the single-box reflection. -/
theorem singleBoxReflectedHeight_horizontal_period (m : ℕ) (hm : 0 < m)
    (h : BoxHeight m) (x y : ℤ) :
    singleBoxReflectedHeight m h (x + 2 * (m : ℤ), y) =
      singleBoxReflectedHeight m h (x, y) := by
  simpa [singleBoxReflectedHeight] using
    (reflectedBoxHeight_horizontal_period (m := (m : ℤ)) (by exact_mod_cast hm)
      (fun _ _ a b => boxHeightExtension m h a b) 1 (by intros; rfl) x y)

/-- Vertical period `2*m` of the single-box reflection. -/
theorem singleBoxReflectedHeight_vertical_period (m : ℕ) (hm : 0 < m)
    (h : BoxHeight m) (x y : ℤ) :
    singleBoxReflectedHeight m h (x, y + 2 * (m : ℤ)) =
      singleBoxReflectedHeight m h (x, y) := by
  simpa [singleBoxReflectedHeight] using
    (reflectedBoxHeight_vertical_period (m := (m : ℤ)) (by exact_mod_cast hm)
      (fun _ _ a b => boxHeightExtension m h a b) 1 (by intros; rfl) x y)

/-- Every finite anchored box height has an actual period-`2*m` normalized
full-plane extension. -/
noncomputable def singleBoxReflectedTorusHeight (m : ℕ) (hm : 0 < m)
    (h : BoxHeight m) : TorusHeight (2 * m) :=
  ⟨⟨singleBoxReflectedHeight m h, singleBoxReflectedHeight_zero m h,
      singleBoxReflectedHeight_oneLipschitz m hm h⟩, by
    rintro ⟨x, y⟩
    constructor
    · simpa only [Nat.cast_mul, Nat.cast_ofNat, Prod.mk_add_mk, add_zero] using
        singleBoxReflectedHeight_horizontal_period m hm h x y
    · simpa only [Nat.cast_mul, Nat.cast_ofNat, Prod.mk_add_mk, add_zero] using
        singleBoxReflectedHeight_vertical_period m hm h x y⟩

end SquareIce.TorusLimit.Entropy
