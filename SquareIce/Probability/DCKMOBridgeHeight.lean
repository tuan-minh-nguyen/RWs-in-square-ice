import SquareIce.Probability.DCKMOStripBoundary
import SquareIce.Probability.RaySpinkaPlanarFKG

/-!
# The least nonnegative heights prescribed by two high paths

The lower cones based at the forced high faces determine the least
nonnegative extension. Its values are flat away from those faces.
After the two path signs are fixed positive, the signed exterior
dominates this extension shifted down by two.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOStripBoundary
open SquareIce.RaySpinkaPlanarFKG

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- The flat height of a lattice face, with the prescribed parity. -/
def flatFaceHeight (x : Lattice) : ℤ := (x.1 + x.2) % 2

theorem flatFaceHeight_bounds (x : Lattice) : 0 ≤ flatFaceHeight x ∧ flatFaceHeight x ≤ 1 := by
  unfold flatFaceHeight
  omega

theorem flatFaceHeight_modEq (x : Lattice) : flatFaceHeight x ≡ x.1 + x.2 [ZMOD 2] := by
  change ((x.1 + x.2) % 2) % 2 = (x.1 + x.2) % 2
  omega

theorem flatFaceHeight_isHeight : IsHeight flatFaceHeight := by
  apply (isHeight_iff_adjacent _).mpr
  intro x y h
  simp only [ColoringAdjacent, east, north, Prod.ext_iff] at h
  unfold flatFaceHeight
  rcases h with h | h | h | h <;> rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] <;> omega

theorem flatFaceHeight_abs_sub_le (x y : Lattice) :
    |flatFaceHeight x - flatFaceHeight y| ≤ |x.1 - y.1| + |x.2 - y.2| := by
  by_cases h : x = y
  · subst y
    simp
  have hne : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
    by_contra! hh
    exact h (Prod.ext hh.1 hh.2)
  have hx := flatFaceHeight_bounds x
  have hy := flatFaceHeight_bounds y
  have hn₁ := abs_nonneg (x.1 - y.1)
  have hn₂ := abs_nonneg (x.2 - y.2)
  rw [abs_le]
  rcases hne with h₁ | h₂
  · have hn : |x.1 - y.1| ≠ 0 := fun h => h₁ (sub_eq_zero.mp (abs_eq_zero.mp h))
    omega
  · have hn : |x.2 - y.2| ≠ 0 := fun h => h₂ (sub_eq_zero.mp (abs_eq_zero.mp h))
    omega

private theorem isHeight_max {f g : Lattice → ℤ} (hf : IsHeight f) (hg : IsHeight g)
    (hfp : ∀ x, f x ≡ x.1 + x.2 [ZMOD 2])
    (hgp : ∀ x, g x ≡ x.1 + x.2 [ZMOD 2]) :
    IsHeight (fun x => max (f x) (g x)) := by
  apply (isHeight_iff_adjacent _).mpr
  intro x y h
  have hfx : f x % 2 = (x.1 + x.2) % 2 := hfp x
  have hfy : f y % 2 = (y.1 + y.2) % 2 := hfp y
  have hgx : g x % 2 = (x.1 + x.2) % 2 := hgp x
  have hgy : g y % 2 = (y.1 + y.2) % 2 := hgp y
  have hf' := (isHeight_iff_adjacent _).mp hf x y h
  have hg' := (isHeight_iff_adjacent _).mp hg x y h
  simp only [abs_eq (by norm_num : (0 : ℤ) ≤ 1), max_def] at hf' hg' ⊢
  split_ifs <;> omega

/-- The least nonnegative height with the top two allowed values on
the given nonempty set. The lower cone with highest value at each
face is attained, even when the set is infinite. -/
theorem exists_bridgeHeight {A : Set Lattice} (hA : A.Nonempty) {K : ℤ} (hK : 2 ≤ K)
    (hKe : Even K) :
    ∃ z : Lattice → ℤ, IsHeight z ∧ (∀ x, z x ≡ x.1 + x.2 [ZMOD 2]) ∧
      (∀ x, 0 ≤ z x ∧ z x ≤ K) ∧ (∀ a ∈ A, z a = K - flatFaceHeight a) ∧
      (∀ x a, a ∈ A → K - z x ≤ flatFaceHeight a + (|x.1 - a.1| + |x.2 - a.2|)) ∧
      ∀ x, ∃ a ∈ A,
        z x = max (flatFaceHeight x) (K - flatFaceHeight a - (|x.1 - a.1| + |x.2 - a.2|)) := by
  obtain ⟨g, ⟨hg, hgpar, hgA, hmin⟩, _⟩ := existsUnique_maximal_height_extension A hA
    (fun a => flatFaceHeight a.1) (fun a => flatFaceHeight_modEq a.1)
    (fun a b => flatFaceHeight_abs_sub_le a.1 b.1)
  let f (x : Lattice) := K - g x
  have hfp (x : Lattice) : f x ≡ x.1 + x.2 [ZMOD 2] := by
    have he := Int.even_iff.mp hKe
    have hx : g x % 2 = (x.1 + x.2) % 2 := hgpar x
    change (K - g x) % 2 = (x.1 + x.2) % 2
    omega
  have hf : IsHeight f := by
    apply (isHeight_iff_adjacent _).mpr
    intro x y h
    change |K - g x - (K - g y)| = 1
    rw [show K - g x - (K - g y) = g y - g x by omega, abs_sub_comm]
    exact (isHeight_iff_adjacent _).mp hg x y h
  let z (x : Lattice) := max (flatFaceHeight x) (f x)
  have hz (x : Lattice) : ∃ a ∈ A,
      z x = max (flatFaceHeight x) (K - flatFaceHeight a - (|x.1 - a.1| + |x.2 - a.2|)) := by
    obtain ⟨a, ha⟩ := (hmin x).1
    change flatFaceHeight a.1 + (|x.1 - a.1.1| + |x.2 - a.1.2|) = g x at ha
    exact ⟨a.1, a.2, congrArg (max (flatFaceHeight x)) (by dsimp only [f]; omega)⟩
  refine ⟨z, isHeight_max flatFaceHeight_isHeight hf flatFaceHeight_modEq hfp, ?_, ?_, ?_, ?_, hz⟩
  · intro x
    change max (flatFaceHeight x) (f x) ≡ x.1 + x.2 [ZMOD 2]
    rcases le_total (flatFaceHeight x) (f x) with h | h
    · rw [max_eq_right h]; exact hfp x
    · rw [max_eq_left h]; exact flatFaceHeight_modEq x
  · intro x
    obtain ⟨a, _, ha⟩ := hz x
    have hx := flatFaceHeight_bounds x
    have hb := flatFaceHeight_bounds a
    rw [ha]
    exact ⟨hx.1.trans (le_max_left _ _), max_le (by omega) (sub_le_self _ (add_nonneg (abs_nonneg _) (abs_nonneg _)) |>.trans (sub_le_self _ hb.1))⟩
  · intro a ha
    have h : g a = flatFaceHeight a := hgA ⟨a, ha⟩
    have hb := flatFaceHeight_bounds a
    change max (flatFaceHeight a) (K - g a) = K - flatFaceHeight a
    rw [h, max_eq_right (by omega)]
  · intro x a ha
    have h := (hmin x).2 ⟨⟨a, ha⟩, rfl⟩
    change g x ≤ flatFaceHeight a + (|x.1 - a.1| + |x.2 - a.2|) at h
    change K - max (flatFaceHeight x) (K - g x) ≤ _
    exact (sub_le_sub_left (le_max_right _ _) _).trans (by rw [sub_sub_cancel]; exact h)

/-- Away from every forced face by at least the cap, the lower cones
lie below the flat height. -/
theorem bridgeHeight_eq_flat_of_far {A : Set Lattice} {K : ℤ} {z : Lattice → ℤ} {x : Lattice}
    (hz : ∃ a ∈ A,
      z x = max (flatFaceHeight x) (K - flatFaceHeight a - (|x.1 - a.1| + |x.2 - a.2|)))
    (hfar : ∀ a ∈ A, K ≤ |x.1 - a.1| + |x.2 - a.2|) :
    z x = flatFaceHeight x := by
  obtain ⟨a, ha, he⟩ := hz
  have hd := hfar a ha
  have hx := flatFaceHeight_bounds x
  have hb := flatFaceHeight_bounds a
  rw [he, max_eq_left (by omega)]

/-- A height above the forced values on the given set lies above the
lower cones. The estimate holds over any rectangle containing the
forced faces, including rectangles with infinite sides. -/
theorem bridgeHeight_le_max_flat {X Y : Set ℤ} [X.OrdConnected] [Y.OrdConnected]
    {A : Set Lattice} (hA : A ⊆ X ×ˢ Y) {K : ℤ} {g : (X ×ˢ Y) → ℤ}
    (hg : IsHeightOn (X ×ˢ Y) g)
    (hhigh : ∀ a (ha : a ∈ A), K - flatFaceHeight a ≤ g ⟨a, hA ha⟩)
    {z : Lattice → ℤ} (x : X ×ˢ Y)
    (hz : ∃ a ∈ A,
      z x.1 = max (flatFaceHeight x.1) (K - flatFaceHeight a - (|x.1.1 - a.1| + |x.1.2 - a.2|))) :
    z x.1 ≤ max (flatFaceHeight x.1) (g x) := by
  obtain ⟨a, ha, h⟩ := hz
  have hh := (abs_le.mp (abs_height_sub_le_latticeDistance hg ⟨a, hA ha⟩ x)).2
  change g ⟨a, hA ha⟩ - g x ≤ |a.1 - x.1.1| + |a.2 - x.1.2| at hh
  rw [abs_sub_comm a.1 x.1.1, abs_sub_comm a.2 x.1.2] at hh
  have ha' := hhigh a ha
  rw [h]
  exact max_le_max le_rfl (by omega)

/-- If the observed absolute height is the least high-path extension
and the forced faces have positive signs, the signed height on each
observed face dominates the extension shifted down by two. -/
theorem bridgeHeight_sub_two_le_of_abs_eq {X Y : Set ℤ} [X.OrdConnected] [Y.OrdConnected]
    {A : Set Lattice} (hA : A ⊆ X ×ˢ Y) {K : ℤ} {g : (X ×ˢ Y) → ℤ}
    (hg : IsHeightOn (X ×ˢ Y) g)
    (hhigh : ∀ a (ha : a ∈ A), K - flatFaceHeight a ≤ g ⟨a, hA ha⟩)
    {z : Lattice → ℤ} (x : X ×ˢ Y)
    (hz : ∃ a ∈ A,
      z x.1 = max (flatFaceHeight x.1) (K - flatFaceHeight a - (|x.1.1 - a.1| + |x.1.2 - a.2|)))
    (hobs : |g x| = z x.1) :
    z x.1 - 2 ≤ g x := by
  have h := bridgeHeight_le_max_flat hA hg hhigh x hz
  by_cases hgx : 0 ≤ g x
  · rw [abs_of_nonneg hgx] at hobs
    omega
  · have hflat := flatFaceHeight_bounds x.1
    rw [max_eq_left (by omega), ← hobs, abs_of_nonpos (by omega)] at h
    rw [← hobs, abs_of_nonpos (by omega)]
    omega

/-- On a row between the two prescribed endpoints, the reflected
height is below every upper cone starting outside the slit on that row. -/
theorem bridgeHeight_reflected_le_cone_of_same_row {a b x y : Lattice} {l r K : ℤ}
    {z : Lattice → ℤ}
    (ha : a.2 = x.2) (hb : b.2 = x.2) (hy : y.2 = x.2)
    (hx : x.1 ∈ Set.Icc a.1 b.1) (hl : l ≤ a.1) (hr : b.1 ≤ r) (hyout : y.1 ∉ Set.Icc l r)
    (hA : K - z x ≤ flatFaceHeight a + (|x.1 - a.1| + |x.2 - a.2|))
    (hB : K - z x ≤ flatFaceHeight b + (|x.1 - b.1| + |x.2 - b.2|)) :
    K - z x ≤ flatFaceHeight y + (|x.1 - y.1| + |x.2 - y.2|) := by
  have hx₁ := hx.1
  have hx₂ := hx.2
  change ¬ (l ≤ y.1 ∧ y.1 ≤ r) at hyout
  by_cases h : y.1 < l
  · have hd := (abs_le.mp (flatFaceHeight_abs_sub_le a y)).2
    rw [ha, hy, sub_self, abs_zero, add_zero, abs_of_nonneg (by omega : 0 ≤ a.1 - y.1)] at hd
    rw [ha, sub_self, abs_zero, add_zero, abs_of_nonneg (by omega : 0 ≤ x.1 - a.1)] at hA
    rw [hy, sub_self, abs_zero, add_zero, abs_of_nonneg (by omega : 0 ≤ x.1 - y.1)]
    omega
  · have hd := (abs_le.mp (flatFaceHeight_abs_sub_le b y)).2
    rw [hb, hy, sub_self, abs_zero, add_zero, abs_of_nonpos (by omega : b.1 - y.1 ≤ 0)] at hd
    rw [hb, sub_self, abs_zero, add_zero, abs_of_nonpos (by omega : x.1 - b.1 ≤ 0)] at hB
    rw [hy, sub_self, abs_zero, add_zero, abs_of_nonpos (by omega : x.1 - y.1 ≤ 0)]
    omega

end SquareIce.RaySpinka.DCKMOBoundaryPushing
