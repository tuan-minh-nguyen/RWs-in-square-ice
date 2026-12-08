import SquareIce.Probability.DeepCellPhaseAveraging

set_option warningAsError true
set_option autoImplicit false

/-!
# A scalable general-family client

This is deliberately not the old `M=12` two-phase example.  It uses 676
explicit phases, a general odd-cell member, and the averaged ordered-pair
error with separation `6-3=3`.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.Client

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.AlternatingBoundaryCount
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.RaySpinka.QuadReflectedAlternating
open SquareIce.RaySpinka.QuadMaxEntropy
open SquareIce.RaySpinka.TranslatedLocalMixing
open SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase

noncomputable section

/-- The `M=26,n=6` family has `4*13²=676` distinct phases. -/
theorem family_26_6_card :
    (deepPhaseFamily 26 6).card = 676 := by
  have h := card_deepPhaseFamily (M := 26) (n := 6) (by norm_num)
  norm_num at h ⊢
  exact h

/-- Its uniform phase density is exactly one quarter. -/
theorem density_26_6 : deepPhaseDensity 26 6 = 1 / 4 := by
  rw [deepPhaseDensity_eq (by norm_num)]
  norm_num

/-- Each fixed-cell ordered-pair average uses density `1/16`. -/
theorem fixedCell_density_26_6 : fixedCellDeepPhaseDensity 26 6 = 1 / 16 := by
  norm_num [fixedCellDeepPhaseDensity]

/-- A general construction client on the genuinely doubly reflected cell
`(1,1)`, not a phase selected by a separate numeric containment proof. -/
theorem odd_cell_deep_26_6 :
    DeepCellGood 26 6 1 1 (deepPhaseCandidate 26 6 ((1, 1), (0, 0))) := by
  exact deepPhaseCandidate_deepCellGood (by norm_num) 1 1 0 0

/-- At `M=2n+1` the residual interval is empty, even before choosing a
cell or orientation. -/
theorem boundary_13_6_has_no_deep_phase (i j : ℤ) (p : Vertex 26) :
    ¬ DeepCellGood 13 6 i j p := by
  exact not_deepCellGood_of_eq_two_mul_add_one (M := 13) (n := 6) (by norm_num) i j p

/-- Ordered-pair phase averaging at density one quarter, with nonzero
separation `3` and exact M7 coefficient `9`. -/
theorem average_26_6 {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ)
    (i j : Fin 2)
    (E : Set (signedBox 2 (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    deepPhasePairErrorMean 26 2 6 i j E ≤ 9 * ρ 3 := by
  have h := deepPhasePairErrorMean_two_mul S (M := 26) (N := 2) (k := 3)
    (by norm_num) (by norm_num) (by norm_num) i j E hE
  norm_num at h
  exact h.2

/-- Combined density and average-error client. -/
theorem density_and_average_26_6 {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ)
    (i j : Fin 2)
    (E : Set (signedBox 2 (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    deepPhaseDensity 26 6 = 1 / 4 ∧
      deepPhasePairErrorMean 26 2 6 i j E ≤ 9 * ρ 3 :=
  ⟨density_26_6, average_26_6 S i j E hE⟩

end

end SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.Client
