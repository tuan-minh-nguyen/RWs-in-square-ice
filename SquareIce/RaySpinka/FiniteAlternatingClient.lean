import SquareIce.RaySpinka.FiniteAlternating

open scoped ENNReal
open SquareIce SquareIce.RaySpinka

namespace SquareIce.RaySpinka.FiniteAlternating.Client

/-- The forward map of the packaged equivalence is exactly reduction modulo
three, not a separately chosen colouring map. -/
example (D : Finset (ℤ × ℤ)) (hD : FiniteSimplyConnected D)
    (h : Height01 D) : heightColorEquiv D hD h = heightToColor D h := rfl

/-- Both inverse identities are usable by downstream finite-domain arguments. -/
example (D : Finset (ℤ × ℤ)) (hD : FiniteSimplyConnected D)
    (h : Height01 D) :
    colorToHeight D hD (heightToColor D h) = h :=
  (heightColorEquiv D hD).left_inv h

example (D : Finset (ℤ × ℤ)) (hD : FiniteSimplyConnected D)
    (c : Coloring (squareLatticeModel D 0 1)) :
    heightToColor D (colorToHeight D hD c) = c :=
  (heightColorEquiv D hD).right_inv c

/-- A pointwise consequence of the exact finite uniform pushforward.  This
uses the same target PMF as the existing finite Ray--Spinka implementation. -/
example (D : Finset (ℤ × ℤ)) (hD : FiniteSimplyConnected D)
    (c : Coloring (squareLatticeModel D 0 1)) :
    ((uniformHeight01Law D hD).map (heightToColor D)) c =
      squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1) c := by
  exact congrArg (fun p : PMF (Coloring (squareLatticeModel D 0 1)) => p c)
    (uniformHeight01Law_map_mod_three D hD)

/-- The source point masses retain their explicit finite cardinality formula. -/
example (D : Finset (ℤ × ℤ)) (hD : FiniteSimplyConnected D)
    (h : Height01 D) :
    uniformHeight01Law D hD h = (height01Card D hD : ℝ≥0∞)⁻¹ :=
  uniformHeight01Law_apply D hD h

/-- Parity normalization is available directly on the finite height subtype. -/
example (D : Finset (ℤ × ℤ)) (h : Height01 D) (v : D) :
    Even (h.1 v) ↔ EvenVertex v.1 := height01_even_iff D h v

end SquareIce.RaySpinka.FiniteAlternating.Client
