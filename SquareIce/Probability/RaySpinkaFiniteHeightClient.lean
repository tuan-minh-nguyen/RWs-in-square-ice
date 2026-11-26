import SquareIce.Probability.RaySpinkaFiniteHeight

/-!
# Boundary normalization for finite height/coloring transport

This client checks the exact `0` on even and `1` on odd convention at the
internal boundary, rather than merely assuming that some proper coloring is
produced. A single-vertex example tests the alternating parity dictionary.
-/

open MeasureTheory ProbabilityTheory
open SquareIce SquareIce.RaySpinka FiniteColoringModel

namespace SquareIce.RaySpinka.FiniteHeight

/-- A boundary-conforming height has the prescribed parity value at every
internal boundary point. Both colors are checked; the odd coordinate is used
because odd-vertex finite domains often share their origin by translation. -/
theorem boundary_height_eq_height01 (D : Finset (ℤ × ℤ)) (h : Height01 D)
    (z : D) (hz : z ∈ internalBoundary D) : h.1 z = height01 z :=
  h.2.2 z hz

/-- A color produced by reduction has the specified alternating color at the
same internal boundary point. -/
theorem boundary_heightToColor_eq_alternating (D : Finset (ℤ × ℤ))
    (h : Height01 D) (z : D) (hz : z ∈ internalBoundary D) :
    (heightToColor D h).1 z = alternatingColor 0 1 z := by
  change (h.1 z : ZMod 3) = alternatingColor 0 1 z
  rw [boundary_height_eq_height01 D h z hz, height01_color]

/-- On the singleton domain, every boundary-compatible height is zero at the
origin. Uniform-normalization and empty-domain decisions do not enter this
test. -/
theorem singleton_origin_height_eq_zero (h : Height01 ({(0, 0)} : Finset (ℤ × ℤ))) :
    h.1 ⟨(0, 0), by simp⟩ = 0 := by
  have hb := boundary_height_eq_height01 _ h ⟨(0, 0), by simp⟩ (by
    exact boundary_of_adjacent_outside (by simp) (by simp [east]) (Or.inl rfl))
  simpa [height01, EvenVertex] using hb

/-- The corresponding singleton coloring has the intended zero color. -/
theorem singleton_origin_color_eq_zero
    (c : Coloring (squareLatticeModel ({(0, 0)} : Finset (ℤ × ℤ)) 0 1)) :
    c.1 ⟨(0, 0), by simp⟩ = 0 := by
  have hb := c.2.2 ⟨(0, 0), by simp⟩ (show
      (⟨(0, 0), by trivial⟩ : ({(0, 0)} : Finset (ℤ × ℤ))) ∈ internalBoundary {(0, 0)} from
    boundary_of_adjacent_outside (by simp) (by simp [east]) (Or.inl rfl))
  simp only [squareLatticeModel] at hb
  simpa [alternatingColor, EvenVertex] using hb

end SquareIce.RaySpinka.FiniteHeight
