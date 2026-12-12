import SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
import SquareIce.TorusLimit.DKKLMPlaneSpinLaw

/-! # Opposite signed circuits on the unpinned spin law -/

set_option autoImplicit false
set_option warningAsError true

open scoped ENNReal
open MeasureTheory Set
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- We require a positive lower bound for the union of the two orders
of opposite signs, uniformly in the centre and scale. -/
structure OppositeCircuitBound (D : StationaryModel) where
  mass : ℝ≥0∞
  mass_pos : 0 < mass
  mass_sq_le : ∀ (seed : Lattice) (A : ℕ), 4 ≤ 2 * A →
    mass ^ 2 ≤ D.π (actualFixedRatioTwoOrientationCircuitEvent seed A)

namespace OppositeCircuitBound

variable {D : StationaryModel}

/-- Compatibility with the ordered circuit hypothesis. -/
def of_actual (P : ActualUniformDKKLMCircuitInput D) : OppositeCircuitBound D where
  mass := P.mass
  mass_pos := P.mass_pos
  mass_sq_le seed A hA := by
    rw [pow_two]
    exact P.mass_sq_le_twoOrientation seed A hA

instance : Coe (ActualUniformDKKLMCircuitInput D) (OppositeCircuitBound D) := ⟨of_actual⟩

theorem mass_toReal_pos (P : OppositeCircuitBound D) : 0 < P.mass.toReal := by
  have hb : P.mass ^ 2 ≤ 1 := (P.mass_sq_le 0 2 (by norm_num)).trans prob_le_one
  refine ENNReal.toReal_pos P.mass_pos.ne' ?_
  intro ht
  rw [ht, ENNReal.top_pow (by decide : 2 ≠ 0)] at hb
  exact ENNReal.one_ne_top (top_le_iff.mp hb)

end OppositeCircuitBound

end
end SquareIce.FiniteCell.ShortInterval
