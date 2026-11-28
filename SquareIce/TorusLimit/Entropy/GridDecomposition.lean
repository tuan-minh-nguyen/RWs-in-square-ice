import SquareIce.TorusLimit.Entropy.TorusCounting

open scoped BigOperators
open SquareIce Environment Environment.Torus
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaFiniteRectangles

namespace SquareIce.TorusLimit.Entropy

/-- `B_{n+1}` indexed by naturals rather than bounded integers. -/
def GridBox (n : ℕ) := Fin (n + 1) × Fin (n + 1)

noncomputable instance gridBoxFintype (n : ℕ) : Fintype (GridBox n) := by
  classical
  unfold GridBox
  infer_instance

/-- Inclusion of the natural grid into the existing integer rectangle. -/
def gridToBox (n : ℕ) (z : GridBox n) : Rectangle (n : ℤ) (n : ℤ) :=
  ⟨(((z.1 : ℕ) : ℤ), ((z.2 : ℕ) : ℤ)), by
    have hx := z.1.isLt
    have hy := z.2.isLt
    simp only [Rectangle, Set.mem_Icc, Prod.le_def]
    exact ⟨⟨by positivity, by positivity⟩, by omega, by omega⟩⟩

/-- Bounded-integer coordinates as a grid element. -/
def boxToGrid (n : ℕ) (z : Rectangle (n : ℤ) (n : ℤ)) : GridBox n :=
  (⟨(z : ℤ × ℤ).1.toNat, by
      have hz := z.2
      simp only [Rectangle, Set.mem_Icc, Prod.le_def] at hz
      have hcast : (((z : ℤ × ℤ).1.toNat : ℕ) : ℤ) = (z : ℤ × ℤ).1 :=
        Int.toNat_of_nonneg hz.1.1
      have hz' : (((z : ℤ × ℤ).1.toNat : ℕ) : ℤ) < (n : ℤ) + 1 := by omega
      exact_mod_cast hz'⟩,
    ⟨(z : ℤ × ℤ).2.toNat, by
      have hz := z.2
      simp only [Rectangle, Set.mem_Icc, Prod.le_def] at hz
      have hcast : (((z : ℤ × ℤ).2.toNat : ℕ) : ℤ) = (z : ℤ × ℤ).2 :=
        Int.toNat_of_nonneg hz.1.2
      have hz' : (((z : ℤ × ℤ).2.toNat : ℕ) : ℤ) < (n : ℤ) + 1 := by omega
      exact_mod_cast hz'⟩)

/-- The two coordinate presentations of `B_{n+1}` are equivalent. -/
def gridBoxEquiv (n : ℕ) : GridBox n ≃ Rectangle (n : ℤ) (n : ℤ) where
  toFun := gridToBox n
  invFun := boxToGrid n
  left_inv z := by
    rcases z with ⟨x, y⟩
    apply Prod.ext
    · apply Fin.ext
      simp [boxToGrid, gridToBox]
    · apply Fin.ext
      simp [boxToGrid, gridToBox]
  right_inv z := by
    apply Subtype.ext
    rcases z with ⟨⟨x, y⟩, hz⟩
    simp only [Rectangle, Set.mem_Icc, Prod.le_def] at hz
    apply Prod.ext
    · change (((x.toNat : ℕ) : ℤ)) = x
      exact Int.toNat_of_nonneg hz.1.1
    · change (((y.toNat : ℕ) : ℤ)) = y
      exact Int.toNat_of_nonneg hz.1.2

/-- Proper colourings on the natural grid, with adjacency inherited through
its rectangle inclusion. -/
def GridColoring (n : ℕ) :=
  {c : GridBox n → ZMod 3 // ∀ z w,
    ColoringAdjacent (gridToBox n z) (gridToBox n w) → c z ≠ c w}

noncomputable instance gridColoringFintype (n : ℕ) : Fintype (GridColoring n) := by
  classical
  exact Subtype.fintype _

/-- Pull back a rectangle colouring to the natural grid. -/
def boxColoringToGrid (n : ℕ) (c : BoxColoring n) : GridColoring n :=
  ⟨fun z => c.1 (gridToBox n z), fun _ _ hzw => c.2 hzw⟩

/-- Pull back along the inverse coordinate map. -/
def gridColoringToBox (n : ℕ) (c : GridColoring n) : BoxColoring n :=
  ⟨fun z => c.1 (boxToGrid n z), by
    intro z w hzw
    apply c.2 (boxToGrid n z) (boxToGrid n w)
    change ColoringAdjacent ((gridBoxEquiv n) ((gridBoxEquiv n).symm z))
      ((gridBoxEquiv n) ((gridBoxEquiv n).symm w))
    simpa only [(gridBoxEquiv n).apply_symm_apply] using hzw⟩

/-- Exact equivalence of rectangle and grid colouring spaces. -/
def boxColoringGridEquiv (n : ℕ) : BoxColoring n ≃ GridColoring n where
  toFun := boxColoringToGrid n
  invFun := gridColoringToBox n
  left_inv c := by
    apply Subtype.ext
    funext z
    exact congrArg c.1 ((gridBoxEquiv n).apply_symm_apply z)
  right_inv c := by
    apply Subtype.ext
    funext z
    exact congrArg c.1 ((gridBoxEquiv n).symm_apply_apply z)

@[simp] theorem card_gridColoring (n : ℕ) :
    Fintype.card (GridColoring n) = Fintype.card (BoxColoring n) :=
  Fintype.card_congr (boxColoringGridEquiv n).symm

/-- Number of complete `m+1` blocks along one axis of an `n+1` box. -/
def gridQuotient (n m : ℕ) := (n + 1) / (m + 1)

/-- A complete block interior is contained in the ambient grid. -/
theorem gridBlockCoordinate_lt (n m : ℕ) (i : Fin (gridQuotient n m))
    (x : Fin (m + 1)) : i.1 * (m + 1) + x.1 < n + 1 := by
  have hi : i.1 + 1 ≤ gridQuotient n m := i.isLt
  have hmul := Nat.mul_le_mul_right (m + 1) hi
  have hdistrib : (i.1 + 1) * (m + 1) = i.1 * (m + 1) + (m + 1) := by ring
  have hq : gridQuotient n m * (m + 1) ≤ n + 1 := Nat.div_mul_le_self _ _
  have hx := x.isLt
  omega

/-- Point of a translated complete block. -/
def gridBlockPoint (n m : ℕ) (ij : Fin (gridQuotient n m) × Fin (gridQuotient n m))
    (z : GridBox m) : GridBox n :=
  (⟨ij.1.1 * (m + 1) + z.1.1, gridBlockCoordinate_lt n m ij.1 z.1⟩,
    ⟨ij.2.1 * (m + 1) + z.2.1, gridBlockCoordinate_lt n m ij.2 z.2⟩)

/-- Translation preserves grid adjacency. -/
theorem gridBlockPoint_adjacent (n m : ℕ)
    (ij : Fin (gridQuotient n m) × Fin (gridQuotient n m)) (z w : GridBox m)
    (hzw : ColoringAdjacent (gridToBox m z) (gridToBox m w)) :
    ColoringAdjacent (gridToBox n (gridBlockPoint n m ij z))
      (gridToBox n (gridBlockPoint n m ij w)) := by
  rcases z with ⟨zx, zy⟩
  rcases w with ⟨wx, wy⟩
  rcases ij with ⟨ix, iy⟩
  simp [gridToBox, gridBlockPoint, ColoringAdjacent, east, north,
    Prod.ext_iff, Nat.cast_mul] at hzw ⊢
  omega

/-- Restrict a grid colouring to one complete subbox. -/
def gridColoringRestrict (n m : ℕ)
    (ij : Fin (gridQuotient n m) × Fin (gridQuotient n m)) (c : GridColoring n) :
    GridColoring m :=
  ⟨fun z => c.1 (gridBlockPoint n m ij z), fun z w hzw =>
    c.2 _ _ (gridBlockPoint_adjacent n m ij z w hzw)⟩

/-- Grid sites outside all complete subboxes. -/
def GridRemainder (n m : ℕ) :=
  {z : GridBox n // ∀ ij x, gridBlockPoint n m ij x ≠ z}

noncomputable instance gridRemainderFintype (n m : ℕ) : Fintype (GridRemainder n m) := by
  classical
  exact Subtype.fintype _

/-- Data obtained by restricting to complete blocks and retaining every other
colour independently. -/
def GridDecompositionData (n m : ℕ) :=
  ((Fin (gridQuotient n m) × Fin (gridQuotient n m)) → GridColoring m) ×
    (GridRemainder n m → ZMod 3)

noncomputable instance gridDecompositionDataFintype (n m : ℕ) :
    Fintype (GridDecompositionData n m) := by
  classical
  unfold GridDecompositionData
  infer_instance

/-- The direct-box decomposition map. -/
def gridDecompose (n m : ℕ) (c : GridColoring n) : GridDecompositionData n m :=
  (fun ij => gridColoringRestrict n m ij c, fun z => c.1 z.1)

/-- Complete-block restrictions plus remainder colours recover the original
colouring everywhere. -/
theorem gridDecompose_injective (n m : ℕ) : Function.Injective (gridDecompose n m) := by
  intro c d he
  apply Subtype.ext
  funext z
  by_cases hz : ∃ ij x, gridBlockPoint n m ij x = z
  · obtain ⟨ij, x, rfl⟩ := hz
    have h := congrArg (fun p : GridDecompositionData n m => p.1 ij) he
    exact congrArg (fun e : GridColoring m => e.1 x) h
  · exact congrArg (fun p : GridDecompositionData n m => p.2 ⟨z, by
      intro ij x hx
      exact hz ⟨ij, x, hx⟩⟩) he

/-- Every point below `q*M` in both coordinates has an explicit block witness. -/
theorem exists_gridBlockPoint_of_lt (n m : ℕ) (z : GridBox n)
    (hx : z.1.1 < gridQuotient n m * (m + 1))
    (hy : z.2.1 < gridQuotient n m * (m + 1)) :
    ∃ ij w, gridBlockPoint n m ij w = z := by
  have hix : z.1.1 / (m + 1) < gridQuotient n m := by
    apply Nat.div_lt_of_lt_mul
    simpa only [Nat.mul_comm] using hx
  have hiy : z.2.1 / (m + 1) < gridQuotient n m := by
    apply Nat.div_lt_of_lt_mul
    simpa only [Nat.mul_comm] using hy
  let ix : Fin (gridQuotient n m) := ⟨z.1.1 / (m + 1), hix⟩
  let iy : Fin (gridQuotient n m) := ⟨z.2.1 / (m + 1), hiy⟩
  let lx : Fin (m + 1) := ⟨z.1.1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  let ly : Fin (m + 1) := ⟨z.2.1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  refine ⟨(ix, iy), (lx, ly), ?_⟩
  apply Prod.ext
  · apply Fin.ext
    change (z.1.1 / (m + 1)) * (m + 1) + z.1.1 % (m + 1) = z.1.1
    calc
      (z.1.1 / (m + 1)) * (m + 1) + z.1.1 % (m + 1) =
          (m + 1) * (z.1.1 / (m + 1)) + z.1.1 % (m + 1) := by rw [Nat.mul_comm]
      _ = z.1.1 := Nat.div_add_mod _ _
  · apply Fin.ext
    change (z.2.1 / (m + 1)) * (m + 1) + z.2.1 % (m + 1) = z.2.1
    calc
      (z.2.1 / (m + 1)) * (m + 1) + z.2.1 % (m + 1) =
          (m + 1) * (z.2.1 / (m + 1)) + z.2.1 % (m + 1) := by rw [Nat.mul_comm]
      _ = z.2.1 := Nat.div_add_mod _ _

/-- No remainder point lies in the covered central rectangle. -/
theorem gridRemainder_not_covered (n m : ℕ) (z : GridRemainder n m) :
    ¬(z.1.1.1 < gridQuotient n m * (m + 1) ∧
      z.1.2.1 < gridQuotient n m * (m + 1)) := by
  intro hz
  obtain ⟨ij, w, he⟩ := exists_gridBlockPoint_of_lt n m z.1 hz.1 hz.2
  exact z.2 ij w he

/-- At least one coordinate of a remainder point is outside the central
rectangle. -/
theorem gridRemainder_strip_side (n m : ℕ) (z : GridRemainder n m) :
    gridQuotient n m * (m + 1) ≤ z.1.1.1 ∨
      gridQuotient n m * (m + 1) ≤ z.1.2.1 := by
  by_cases hx : gridQuotient n m * (m + 1) ≤ z.1.1.1
  · exact Or.inl hx
  · right
    by_contra hy
    exact gridRemainder_not_covered n m z ⟨by omega, by omega⟩

/-- The part of a coordinate beyond the full blocks has width less than one
block side. -/
theorem gridRemainder_sub_width (n m : ℕ) (x : Fin (n + 1))
    (hx : gridQuotient n m * (m + 1) ≤ x.1) : x.1 - gridQuotient n m * (m + 1) < m + 1 := by
  have hdecomp := Nat.div_add_mod (n + 1) (m + 1)
  have hmod := Nat.mod_lt (n + 1) (Nat.succ_pos m)
  have hcomm : (m + 1) * gridQuotient n m = gridQuotient n m * (m + 1) :=
    Nat.mul_comm _ _
  have hxlt := x.isLt
  simp only [gridQuotient] at hx hcomm ⊢
  simp only [Nat.succ_eq_add_one] at hmod
  omega

/-- Two strips, each of area `(m+1)*(n+1)`, receiving the uncovered sites. -/
def GridRemainderStrip (n m : ℕ) :=
  (Fin (m + 1) × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin (n + 1))

noncomputable instance gridRemainderStripFintype (n m : ℕ) :
    Fintype (GridRemainderStrip n m) := by
  classical
  unfold GridRemainderStrip
  infer_instance

/-- Send a remainder point to the right strip if possible, otherwise to the
upper strip. -/
def gridRemainderToStrip (n m : ℕ) (z : GridRemainder n m) : GridRemainderStrip n m :=
  if hx : gridQuotient n m * (m + 1) ≤ z.1.1.1 then
    Sum.inl (⟨z.1.1.1 - gridQuotient n m * (m + 1),
      gridRemainder_sub_width n m z.1.1 hx⟩, z.1.2)
  else
    Sum.inr (⟨z.1.2.1 - gridQuotient n m * (m + 1),
      gridRemainder_sub_width n m z.1.2 (by
        have hside := gridRemainder_strip_side n m z
        omega)⟩, z.1.1)

/-- The two-strip representation is injective on uncovered grid sites. -/
theorem gridRemainderToStrip_injective (n m : ℕ) :
    Function.Injective (gridRemainderToStrip n m) := by
  intro z w he
  by_cases hz : gridQuotient n m * (m + 1) ≤ z.1.1.1 <;>
    by_cases hw : gridQuotient n m * (m + 1) ≤ w.1.1.1
  · simp [gridRemainderToStrip, hz, hw] at he
    have hp := Sum.inl.inj he
    have hfirst := congrArg (fun p : Fin (m + 1) × Fin (n + 1) => p.1.1) hp
    have hsecond := congrArg (fun p : Fin (m + 1) × Fin (n + 1) => p.2.1) hp
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      dsimp only at hfirst
      omega
    · exact Fin.ext hsecond
  · simp [gridRemainderToStrip, hz, hw] at he
  · simp [gridRemainderToStrip, hz, hw] at he
  · simp [gridRemainderToStrip, hz, hw] at he
    have hzside : gridQuotient n m * (m + 1) ≤ z.1.2.1 :=
      (gridRemainder_strip_side n m z).resolve_left hz
    have hwside : gridQuotient n m * (m + 1) ≤ w.1.2.1 :=
      (gridRemainder_strip_side n m w).resolve_left hw
    have hp := Sum.inr.inj he
    have hfirst := congrArg (fun p : Fin (m + 1) × Fin (n + 1) => p.1.1) hp
    have hsecond := congrArg (fun p : Fin (m + 1) × Fin (n + 1) => p.2.1) hp
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext hsecond
    · apply Fin.ext
      dsimp only at hfirst
      omega

@[simp] theorem card_gridRemainderStrip (n m : ℕ) :
    Fintype.card (GridRemainderStrip n m) = 2 * (m + 1) * (n + 1) := by
  classical
  change Fintype.card ((Fin (m + 1) × Fin (n + 1)) ⊕
    (Fin (m + 1) × Fin (n + 1))) = _
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- At most `2*M*N` colours lie outside the complete `M`-blocks. -/
theorem card_gridRemainder_le (n m : ℕ) :
    Fintype.card (GridRemainder n m) ≤ 2 * (m + 1) * (n + 1) := by
  rw [← card_gridRemainderStrip n m]
  exact Fintype.card_le_of_injective _ (gridRemainderToStrip_injective n m)

@[simp] theorem card_gridDecompositionData (n m : ℕ) :
    Fintype.card (GridDecompositionData n m) =
      Fintype.card (BoxColoring m) ^ (gridQuotient n m) ^ 2 *
        3 ^ Fintype.card (GridRemainder n m) := by
  classical
  simp [GridDecompositionData, Fintype.card_prod, card_gridColoring,
    ZMod.card, pow_two]

/-- Exact finite subbox/remainder entropy-growth inequality on the native
rectangle colouring counts. -/
theorem card_boxColoring_le_pow_mul_three_pow (n m : ℕ) :
    Fintype.card (BoxColoring n) ≤
      Fintype.card (BoxColoring m) ^ ((n + 1) / (m + 1)) ^ 2 *
        3 ^ (2 * (m + 1) * (n + 1)) := by
  have hcard := Fintype.card_le_of_injective (gridDecompose n m)
    (gridDecompose_injective n m)
  rw [card_gridDecompositionData] at hcard
  have hrem := Nat.pow_le_pow_right (by omega : 0 < 3) (card_gridRemainder_le n m)
  have hfactor := Nat.mul_le_mul_left
    (Fintype.card (BoxColoring m) ^ (gridQuotient n m) ^ 2) hrem
  have hgrid := hcard.trans hfactor
  simpa only [card_gridColoring, gridQuotient] using hgrid

end SquareIce.TorusLimit.Entropy
