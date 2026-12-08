import SquareIce.Probability.TranslatedLocalMixing

set_option warningAsError true
set_option autoImplicit false

/-!
# Concrete odd-cell clients of translated local-mixing reindexing
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.TranslatedLocalMixing.Client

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

noncomputable section

/-- Two distinct translation phases on the same odd `(1,1)` cell. -/
def phase17 : Vertex (2 * 12) := (17, 17)

def phase18 : Vertex (2 * 12) := (18, 18)

theorem phase17_ne_phase18 : phase17 ≠ phase18 := by decide

/-- The chosen cell really reflects both coordinates. -/
theorem cellSign_one : cellSign (1 : ℤ) = true := by decide

/-- The radius-four centred box is strictly inside the first odd cell after
undoing its two sign reversals. -/
theorem phase17_deepCellGood : DeepCellGood 12 4 1 1 phase17 := by
  intro v
  have hv := v.2
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
    Prod.snd_zero, zero_sub, zero_add, Nat.cast_ofNat] at hv
  have hpx : (phasePoint phase17).1 = (17 : ℤ) := by decide
  have hpy : (phasePoint phase17).2 = (17 : ℤ) := by decide
  norm_num [cellSign, axisSignPoint, reflectedIndex, hpx, hpy]
  omega

/-- A different phase on the same reflected cell satisfies the same deep
strict-containment estimate. -/
theorem phase18_deepCellGood : DeepCellGood 12 4 1 1 phase18 := by
  intro v
  have hv := v.2
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
    Prod.snd_zero, zero_sub, zero_add, Nat.cast_ofNat] at hv
  have hpx : (phasePoint phase18).1 = (18 : ℤ) := by decide
  have hpy : (phasePoint phase18).2 = (18 : ℤ) := by decide
  norm_num [cellSign, axisSignPoint, reflectedIndex, hpx, hpy]
  omega

/-- The literal radius-four finite-source domain gate at the first phase. -/
theorem phase17_domain_client :
    (vertexBox (0 : Lattice) 4 : Set Lattice) ⊆
      (cellFieldLaw 12 1 1 phase17).domain :=
  vertexBox_subset_cellDomain_of_deepCellGood 1 1 phase17 phase17_deepCellGood

/-- Actual normalized-source client: two distinct signed translations on a
strict doubly-reflected cell, with observation cardinality four and nonzero
separation `4 - 2 = 2`. -/
theorem odd_reflected_cell_marginal_client {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ)
    (E : Set (signedBox 1 (cellSign (1 : ℤ)) (cellSign (1 : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    dist ((sourceSignedProbability 12 1 1 1 phase17 :
        Measure (signedBox 1 (cellSign (1 : ℤ)) (cellSign (1 : ℤ)) → ZMod 3)).real E)
      ((sourceSignedProbability 12 1 1 1 phase18 :
        Measure (signedBox 1 (cellSign (1 : ℤ)) (cellSign (1 : ℤ)) → ZMod 3)).real E) ≤
      4 * ρ 2 := by
  have h := sourceSignedProbability_dist_real S
    (M := 12) (N := 1) (n := 4) (k := 2) (by norm_num) (by norm_num) (by norm_num)
    1 1 phase17 phase18 phase17_deepCellGood phase18_deepCellGood E hE
  norm_num [cellSign] at h ⊢
  exact h

end

end SquareIce.RaySpinka.TranslatedLocalMixing.Client
