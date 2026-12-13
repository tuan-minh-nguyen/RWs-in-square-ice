import SquareIce.Analysis.Martingale.CommonOccupation
import SquareIce.Analysis.Occupation.OccupationParameters

/-! # Occupation events on the common probability space -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Filter MeasureTheory Set
open scoped ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarTransverseScale
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- The sequence of triadic cells at physical times `2^n`. -/
abbrev occupationCells (D : StationaryModel) (A : ℝ) (n : ℕ) : Rect :=
  smallSquare (occupationSide D A n) (occupationSide_pos D A n)

/-- The least dyadic radius from Proposition 6.9 at the triadic side of Proposition 6.13. -/
def occupationCutoff (D : StationaryModel) (x : ℕ) (C₀ A : ℝ) (n : ℕ) : ℝ :=
  sInf {v : ℝ | (∃ j : ℕ, v = 2 ^ j) ∧
    C₀ * occupationSide D A n * occupationScale D A n ^ x ≤ v}

def occupationEvent (D : StationaryModel) (x : ℕ) (C₀ A δ m : ℝ) (n : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) (e : Bool) :
    Set (CommonEnvironment (occupationCells D A) × QuenchedSpace) :=
  let U := occupationCells D A
  let s := occupationScale D A n
  let T := (2 : ℝ) ^ n
  let F := commonDensity U n (occupationCutoff D x C₀ A n) (pair p (s • p)) s e
  {q | ∃ v ∈ Icc 0 m, |commonOccupation U F q.1 0 (T*v) q.2 -
    T*v*(∫ a, F a ∂commonLaw D U)| > T * s ^ (-δ)}

/-- Proposition 6.13 and the two bounds off the exceptional event.
The difference density corresponds to `true` and the energy density to `false`. -/
def PlanarOccupationEstimate (D : StationaryModel) (x : ℕ) (C₀ a γ : ℝ) : Prop :=
  ∀ {A δ m : ℝ}, 100 < γ * (A - x) → 0 < δ → δ < a → δ < 1 / 8 → 0 < m →
    ∃ B G : ℝ, 0 < B ∧ 0 < G ∧ ∀ᶠ n : ℕ in atTop,
      ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ≤ 2 → ∀ e : Bool,
        let U := occupationCells D A
        let s := occupationScale D A n
        let T := (2 : ℝ) ^ n
        let F := commonDensity U n (occupationCutoff D x C₀ A n) (pair p (s • p)) s e
        let E := occupationEvent D x C₀ A δ m n p e
        (commonQuenchedLaw D U 0).real E ≤ B * s ^ (-12 : ℝ) ∧
        ∀ q ∉ E, commonOccupation U F q.1 0 (T*m) q.2 ≤ G*T*(if e then s ^ (-δ) else s)


end
end SquareIce.FiniteCell.ShortInterval
