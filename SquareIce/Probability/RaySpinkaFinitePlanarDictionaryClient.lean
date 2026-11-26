import SquareIce.Probability.RaySpinkaFinitePlanarDictionary
import SquareIce.Probability.RaySpinkaFiniteRectangles

namespace SquareIce.RaySpinkaFiniteDictionary

open SquareIce.RaySpinkaGeneralHeight

/-- The origin in the two-by-two vertex rectangle. -/
def squareOrigin : RaySpinkaFiniteRectangles.Rectangle 1 1 :=
  ⟨(0, 0), by norm_num [RaySpinkaFiniteRectangles.Rectangle, Prod.le_def]⟩

/-- A nontrivial four-vertex client of the finite anchored dictionary. -/
theorem square_anchored_height_exists_unique :
    ∃! h : RaySpinkaFiniteRectangles.Rectangle 1 1 → ℤ,
      IsHeightOn (RaySpinkaFiniteRectangles.Rectangle 1 1) h ∧
        h squareOrigin = 0 ∧
        ∀ v, ((h v : ℤ) : ZMod 3) = RaySpinkaFiniteRectangles.coordinateColoring v := by
  apply existsUnique_heightOn_of_isFiniteSimplyConnected
    (RaySpinkaFiniteRectangles.rectangle_isFiniteSimplyConnected
      (by norm_num) (by norm_num))
    RaySpinkaFiniteRectangles.coordinateColoring_isProper squareOrigin 0
  decide

end SquareIce.RaySpinkaFiniteDictionary
