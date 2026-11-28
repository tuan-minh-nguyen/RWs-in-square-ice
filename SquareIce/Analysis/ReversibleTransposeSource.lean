import SquareIce.Analysis.ReversibleGeometricBridge
import SquareIce.Components.ActualCelisoSymmetry

/-!
# Signed height/source transport under square-axis transposition

This file keeps three different actions separate: raw arrows and drift swap
axes without a sign, normalized-height increments swap axes with a minus sign,
and squared height differences lose that sign.  The finite reversible path is
reindexed by the same axis swap, giving its stopped-law expectation transport.
No `L²` transpose operator or energy interchange is asserted here.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.Analysis.ReversibleTransposeSource

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.CelisoSymmetry
open SquareIce.Analysis.ReversibleGeometricLog
open SquareIce.Analysis.ReversibleGeometricBridge
open SquareIce.Analysis.ReversibleHeightResolvent
open SquareIce.Analysis.ReversibleHeightResolvent.SimpleWalk
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.ReversibleHeight

noncomputable section

/-- Transposition is an involution on lattice points. -/
@[simp] theorem swapPoint_swapPoint (x : Lattice) : swapPoint (swapPoint x) = x := by
  apply Prod.ext <;> rfl

/-- The positive unit steps intertwine axis and spatial transposition. -/
@[simp] theorem step_axisSwap (i : Axis) : step (axisSwap i) = swapPoint (step i) := by
  fin_cases i <;> rfl

/-- Literal oriented arrows swap axes, with no extra height-orientation sign. -/
@[simp] theorem arrow_transposeSource (i : Axis) (ω : Environment) (x : Lattice) :
    arrow i (transposeEnvironment ω) x = arrow (axisSwap i) ω (swapPoint x) := by
  fin_cases i <;> rfl

/-- Environment transposition conjugates a spatial translation to the
translated point, in the stated order. -/
theorem transposeEnvironment_translate (z : Lattice) (ω : Environment) :
    transposeEnvironment (translate z ω) =
      translate (swapPoint z) (transposeEnvironment ω) := by
  apply Environment.ext
  · funext x
    change arrow 1 (translate z ω) (swapPoint x) =
      arrow 0 (translate (swapPoint z) (transposeEnvironment ω)) x
    simp only [arrow_translate, arrow_transposeSource]
    congr 1
  · funext x
    change arrow 0 (translate z ω) (swapPoint x) =
      arrow 1 (translate (swapPoint z) (transposeEnvironment ω)) x
    simp only [arrow_translate, arrow_transposeSource]
    congr 1

/-- The original physical drift simply exchanges its two components. -/
theorem drift_transposeSource (i : Axis) (ω : Environment) :
    drift i (transposeEnvironment ω) = drift (axisSwap i) ω := by
  fin_cases i <;> rfl

/-- A real height difference changes both its spatial arguments and its sign. -/
theorem heightDifferenceFunction_transposeSource (x y : Lattice) (ω : Environment) :
    heightDifferenceFunction x y (transposeEnvironment ω) =
      -heightDifferenceFunction (swapPoint x) (swapPoint y) ω := by
  simp only [heightDifferenceFunction, normalizedHeight_transpose]
  push_cast
  ring

/-- The squared height difference is invariant after swapping both endpoints. -/
theorem heightSecondFunction_transposeSource (x y : Lattice) (ω : Environment) :
    heightSecondFunction x y (transposeEnvironment ω) =
      heightSecondFunction (swapPoint x) (swapPoint y) ω := by
  rw [heightSecondFunction, heightDifferenceFunction_transposeSource]
  simp [heightSecondFunction]

/-- Backward height increments exchange axes with the mandatory minus sign. -/
theorem backwardHeightIncrement_transposeSource (j : Axis) (ω : Environment) :
    backwardHeightIncrement j (transposeEnvironment ω) =
      -backwardHeightIncrement (axisSwap j) ω := by
  have hj : swapPoint (-step j) = -step (axisSwap j) := by
    fin_cases j <;> rfl
  simp only [backwardHeightIncrement, normalizedHeight_transpose,
    hj, normalizedHeight_zero, Int.cast_zero]
  push_cast
  ring

/-- The inverse-oriented form of the signed backward-increment covariance. -/
theorem backwardHeightIncrement_axisSwap_transposeSource (j : Axis) (ω : Environment) :
    backwardHeightIncrement (axisSwap j) (transposeEnvironment ω) =
      -backwardHeightIncrement j ω := by
  simpa using backwardHeightIncrement_transposeSource (axisSwap j) ω

/-- Measure-preserving transposition transports every height-difference second
moment; integrability is not needed for this equality of integrals. -/
theorem heightSecondMoment_transposeSource {μ : Measure Environment}
    (htrans : MeasurePreserving transposeEnvironment μ μ) (x y : Lattice) :
    heightSecondMoment μ x y =
      heightSecondMoment μ (swapPoint x) (swapPoint y) := by
  unfold heightSecondMoment
  have hcomp : (∫ ω, heightSecondFunction x y (transposeEnvironment ω) ∂μ) =
      ∫ ω, heightSecondFunction x y ω ∂μ := by
    exact MeasurePreserving.integral_comp' (f := transposeMeasurableEquiv) htrans
      (heightSecondFunction x y)
  rw [← hcomp]
  apply integral_congr_ae
  filter_upwards [] with ω
  exact heightSecondFunction_transposeSource x y ω

/-- The canonical normalized-height second moment is invariant under the
spatial square-axis swap whenever the environment law is transpose-invariant. -/
theorem V_transposeSource (D : StationaryModel)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π) (z : Lattice) :
    V D z = V D (swapPoint z) := by
  simpa only [V, swapPoint_zero_height] using
    heightSecondMoment_transposeSource htrans z 0

/-- Swap one signed nearest-neighbor direction, retaining its sign bit. -/
def directionSwap (d : Axis × Bool) : Axis × Bool := (axisSwap d.1, d.2)

/-- Direction swap is an involution. -/
@[simp] theorem directionSwap_directionSwap (d : Axis × Bool) :
    directionSwap (directionSwap d) = d := by
  rcases d with ⟨i, b⟩
  simp [directionSwap]

/-- The direction swap as an explicit finite equivalence. -/
def directionSwapEquiv : (Axis × Bool) ≃ (Axis × Bool) where
  toFun := directionSwap
  invFun := directionSwap
  left_inv := directionSwap_directionSwap
  right_inv := directionSwap_directionSwap

/-- Apply the direction swap independently at every time of a finite path. -/
def pathSwap {n : ℕ} (p : Fin n → Axis × Bool) : Fin n → Axis × Bool :=
  fun k => directionSwap (p k)

/-- Path swap is an involution. -/
@[simp] theorem pathSwap_pathSwap {n : ℕ} (p : Fin n → Axis × Bool) :
    pathSwap (pathSwap p) = p := by
  funext k
  exact directionSwap_directionSwap (p k)

/-- The explicit path equivalence used to reindex finite-path sums. -/
def pathSwapEquiv (n : ℕ) : (Fin n → Axis × Bool) ≃ (Fin n → Axis × Bool) where
  toFun := pathSwap
  invFun := pathSwap
  left_inv := pathSwap_pathSwap
  right_inv := pathSwap_pathSwap

/-- One swapped signed step is the spatial swap of the original step. -/
@[simp] theorem walkStep_directionSwap (d : Axis × Bool) :
    walkStep (directionSwap d) = swapPoint (walkStep d) := by
  rcases d with ⟨i, b⟩
  fin_cases i <;> cases b <;> rfl

/-- Spatial transposition is an additive equivalence on the square lattice. -/
def swapPointAddEquiv : Lattice ≃+ Lattice where
  toFun := swapPoint
  invFun := swapPoint
  left_inv := swapPoint_swapPoint
  right_inv := swapPoint_swapPoint
  map_add' x y := swapPoint_add_height x y

/-- The endpoint of the axis-swapped path is the swapped original endpoint. -/
@[simp] theorem walkEndpoint_pathSwap {n : ℕ} (p : Fin n → Axis × Bool) :
    walkEndpoint (pathSwap p) = swapPoint (walkEndpoint p) := by
  simp only [walkEndpoint, pathSwap, walkStep_directionSwap]
  exact (map_sum swapPointAddEquiv (fun k => walkStep (p k)) Finset.univ).symm

/-- Reindexing by path swap transports an observable precomposed with the
spatial swap.  This is a finite identity with no integrability hypothesis. -/
theorem walkSum_transposeSource {A : Type*} [AddCommGroup A]
    (F : Lattice → A) (n : ℕ) :
    walkSum (fun z => F (swapPoint z)) n = walkSum F n := by
  unfold walkSum
  calc
    (∑ p : Fin n → Axis × Bool, F (swapPoint (walkEndpoint p))) =
        ∑ p : Fin n → Axis × Bool, F (walkEndpoint (pathSwap p)) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [walkEndpoint_pathSwap]
    _ = ∑ p : Fin n → Axis × Bool, F (walkEndpoint p) := by
      exact (pathSwapEquiv n).sum_comp
        (fun p : Fin n → Axis × Bool => F (walkEndpoint p))

/-- Every fixed-time finite-path expectation is invariant under square-axis
transposition of the lattice observable. -/
theorem walkExpectation_transposeSource (F : Lattice → ℝ) (n : ℕ) :
    walkExpectation (fun z => F (swapPoint z)) n = walkExpectation F n := by
  rw [walkExpectation, walkExpectation, walkSum_transposeSource]

/-- Squared Euclidean radius is invariant under spatial transposition. -/
@[simp] theorem sqNorm_swapPoint (z : Lattice) : sqNorm (swapPoint z) = sqNorm z := by
  simp [sqNorm, swapPoint, add_comm]

/-- The canonical height majorant is stable under spatial transposition. -/
theorem norm_V_swapPoint_le_two_one_add_sqNorm (D : StationaryModel) (z : Lattice) :
    ‖V D (swapPoint z)‖ ≤ 2 * (1 + sqNorm z) := by
  calc
    ‖V D (swapPoint z)‖ ≤ 2 * (1 + sqNorm (swapPoint z)) :=
      norm_V_le_two_one_add_sqNorm D (swapPoint z)
    _ = 2 * (1 + sqNorm z) := by rw [sqNorm_swapPoint]

/-- The actual finite-time PMF expectation of the transposed height moment is
the original finite-time expectation. -/
theorem integral_simpleWalkLaw_V_swapPoint (D : StationaryModel) (n : ℕ) :
    (∫ z, V D (swapPoint z) ∂(simpleWalkLaw n).toMeasure) =
      ∫ z, V D z ∂(simpleWalkLaw n).toMeasure := by
  rw [integral_simpleWalkLaw_eq_walkExpectation_of_growth
      (V := fun z => V D (swapPoint z)) (C := 2) (by norm_num)
      (norm_V_swapPoint_le_two_one_add_sqNorm D) n,
    integral_simpleWalkLaw_eq_walkExpectation_of_growth
      (V := V D) (C := 2) (by norm_num) (norm_V_le_two_one_add_sqNorm D) n]
  exact walkExpectation_transposeSource (V D) n

/-- The normalized geometric-time height series is termwise invariant under
spatial transposition. -/
theorem geometric_walkExpectation_V_swapPoint (D : StationaryModel) (lambda : ℝ) :
    (∑' n : ℕ, geometricRatio lambda ^ n *
        walkExpectation (fun z => V D (swapPoint z)) n) =
      ∑' n : ℕ, geometricRatio lambda ^ n * walkExpectation (V D) n := by
  apply tsum_congr
  intro n
  rw [walkExpectation_transposeSource]

/-- The stopped-walk expectation of the transposed actual height second
moment equals the original stopped expectation, at every positive mass. -/
theorem integral_geometricStoppedWalkMeasure_V_swapPoint
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) :
    (∫ z, V D (swapPoint z) ∂geometricStoppedWalkMeasure lambda) =
      ∫ z, V D z ∂geometricStoppedWalkMeasure lambda := by
  rw [integral_geometricStoppedWalkMeasure_eq_walkExpectation_of_growth
      (V := fun z => V D (swapPoint z)) hlambda (C := 2) (by norm_num)
      (norm_V_swapPoint_le_two_one_add_sqNorm D),
    integral_geometricStoppedWalkMeasure_eq_walkExpectation_of_growth
      (V := V D) hlambda (C := 2) (by norm_num) (norm_V_le_two_one_add_sqNorm D)]
  rw [geometric_walkExpectation_V_swapPoint]

end

end SquareIce.Analysis.ReversibleTransposeSource
