/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the campaign repository.
-/
import SquareIce.WalkSymmetry.Law

/-!
# Annealed second moments under lattice transposition

The path-level transposition theorem is evaluated on the actual continuous-time
`timeDisplacementLaw`.  Integrating the resulting quenched entry identity over
a transpose-invariant stationary law gives exact matrix-entry transport.  At
the origin this identifies the two axis moments and removes the redundant
second-axis limit from the normalized covariance criterion.

No reversal symmetry or off-diagonal vanishing is assumed here.  The
`e₀ + e₁` energy limit remains an explicit independent premise.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel
open SquareIce Environment TorusLimit
open SquareIce.Environment.Torus

/-- Transposition interchanges the two integer displacement coordinates. -/
@[simp] lemma displacementCoordinate_axisSwap_swapPoint (i : Axis) (z : Lattice) :
    displacementCoordinate (axisSwap i) (swapPoint z) = displacementCoordinate i z := by
  fin_cases i <;> rfl

/-- The actual second-moment matrix-entry kernel transports by transposition. -/
lemma displacementSecondMomentEntry_transpose (i j : Axis) (z : Lattice) :
    displacementSecondMomentEntry i j z =
      displacementSecondMomentEntry (axisSwap i) (axisSwap j) (swapPoint z) := by
  unfold displacementSecondMomentEntry
  rw [displacementCoordinate_axisSwap_swapPoint, displacementCoordinate_axisSwap_swapPoint]

/-- Exact entrywise transport of the genuine Poisson-subordinated quenched
walk.  This is not a finite-clock truncation: `timeCut` is only the real-time
extension already used in the definition of the entry. -/
theorem fullPlaneQuenchedSecondMomentEntry_transpose
    (ω : Environment) (start : Lattice) (t : ℝ) (i j : Axis) :
    fullPlaneQuenchedSecondMomentEntry ω start t i j =
      fullPlaneQuenchedSecondMomentEntry (transposeEnvironment ω) (swapPoint start) t
        (axisSwap i) (axisSwap j) := by
  unfold fullPlaneQuenchedSecondMomentEntry
  rw [← timeDisplacementLaw_transpose ω start (TorusWalk.timeCut t)
      (TorusWalk.timeCut_nonneg t),
    integral_map measurable_swapPoint.aemeasurable
      (measurable_displacementSecondMomentEntry (axisSwap i) (axisSwap j)).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with z
  exact displacementSecondMomentEntry_transpose i j z

/-- Environment-integrated entry transport for a genuinely transpose-invariant
stationary law.  Both occurrences of the walk use the same environment sample;
there is no doubling or symmetrization of the law. -/
theorem fullPlaneAnnealedSecondMomentEntry_transpose
    (D : StationaryModel) (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (start : Lattice) (t : ℝ) (i j : Axis) :
    fullPlaneAnnealedSecondMomentEntry D start t i j =
      fullPlaneAnnealedSecondMomentEntry D (swapPoint start) t
        (axisSwap i) (axisSwap j) := by
  unfold fullPlaneAnnealedSecondMomentEntry
  have hcomp := MeasurePreserving.integral_comp'
    (f := CelisoSymmetry.transposeMeasurableEquiv) htrans
    (fun ω => fullPlaneQuenchedSecondMomentEntry ω (swapPoint start) t
      (axisSwap i) (axisSwap j))
  dsimp only [CelisoSymmetry.transposeMeasurableEquiv] at hcomp
  rw [← hcomp]
  apply integral_congr_ae
  filter_upwards with ω
  exact fullPlaneQuenchedSecondMomentEntry_transpose ω start t i j

/-- At the origin, transposition preserves the start and swaps precisely the
matrix indices of the annealed uncentred second moment. -/
theorem fullPlaneAnnealedSecondMomentEntry_zero_transpose
    (D : StationaryModel) (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (t : ℝ) (i j : Axis) :
    fullPlaneAnnealedSecondMomentEntry D 0 t i j =
      fullPlaneAnnealedSecondMomentEntry D 0 t (axisSwap i) (axisSwap j) := by
  convert fullPlaneAnnealedSecondMomentEntry_transpose D htrans (0 : Lattice) t i j using 1 <;>
    rfl

/-- The two literal axis second moments are equal at every real time. -/
theorem fullPlaneAnnealedSecondMomentEntry_zero_axis_eq
    (D : StationaryModel) (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (t : ℝ) :
    fullPlaneAnnealedSecondMomentEntry D 0 t 0 0 =
      fullPlaneAnnealedSecondMomentEntry D 0 t 1 1 := by
  simpa [axisSwap] using fullPlaneAnnealedSecondMomentEntry_zero_transpose D htrans t 0 0

/-- The same exact axis equality after the literal `a⁻¹ ^ 2` normalization. -/
lemma normalizedFullPlaneAnnealedSecondMomentEntry_zero_axis_eq
    (D : StationaryModel) (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (a t : ℝ) :
    normalizedFullPlaneAnnealedSecondMomentEntry D 0 a t 0 0 =
      normalizedFullPlaneAnnealedSecondMomentEntry D 0 a t 1 1 := by
  unfold normalizedFullPlaneAnnealedSecondMomentEntry
  rw [fullPlaneAnnealedSecondMomentEntry_zero_axis_eq D htrans t]

/-- Normalized identity-covariance convergence from one axis limit and the
independent diagonal-sum limit.  Transposition discharges exactly the former
`11` premise; it does not discharge the energy/diagonal limit, and reversal is
not invoked for the off-diagonal entry. -/
theorem tendsto_normalizedSecondMomentEntry_identity_of_transpose_and_diagonalSum
    {ι : Type*} {l : Filter ι} (D : StationaryModel) (a T : ι → ℝ)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (h0 : Tendsto (fun n => normalizedFullPlaneAnnealedSecondMomentEntry
      D 0 (a n) (T n) 0 0) l (𝓝 1))
    (hdiag : Tendsto (fun n => (a n)⁻¹ ^ 2 *
      fullPlaneAnnealedDiagonalSumSecondMoment D 0 (T n)) l (𝓝 2))
    (i j : Axis) :
    Tendsto (fun n => normalizedFullPlaneAnnealedSecondMomentEntry
      D 0 (a n) (T n) i j) l (𝓝 (if i = j then 1 else 0)) := by
  have h1 : Tendsto (fun n => normalizedFullPlaneAnnealedSecondMomentEntry
      D 0 (a n) (T n) 1 1) l (𝓝 1) := by
    have hfun : (fun n => normalizedFullPlaneAnnealedSecondMomentEntry
        D 0 (a n) (T n) 1 1) = (fun n =>
        normalizedFullPlaneAnnealedSecondMomentEntry D 0 (a n) (T n) 0 0) := by
      funext n
      exact (normalizedFullPlaneAnnealedSecondMomentEntry_zero_axis_eq
        D htrans (a n) (T n)).symm
    rw [hfun]
    exact h0
  exact tendsto_normalizedSecondMomentEntry_identity_of_axis_and_diagonalSum
    D 0 a T h0 h1 hdiag i j

/-- Concrete infinite-volume instantiation at any weak cluster point of the
actual positive-even zero-winding torus laws. -/
theorem fullPlaneAnnealedSecondMomentEntry_zeroWinding_cluster_zero_axis_eq
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π)) (t : ℝ) :
    fullPlaneAnnealedSecondMomentEntry
        (stationaryModelOfZeroWindingCluster π φ hlim) 0 t 0 0 =
      fullPlaneAnnealedSecondMomentEntry
        (stationaryModelOfZeroWindingCluster π φ hlim) 0 t 1 1 :=
  fullPlaneAnnealedSecondMomentEntry_zero_axis_eq _
    (measurePreserving_transpose_of_zeroWinding_cluster hlim) t

/-- The one-axis normalized covariance criterion, specialized to the actual
stationary model realizing a zero-winding weak cluster point. -/
theorem tendsto_normalizedSecondMomentEntry_identity_of_zeroWinding_cluster_and_diagonalSum
    {ι : Type*} {l : Filter ι} {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π)) (a T : ι → ℝ)
    (h0 : Tendsto (fun n => normalizedFullPlaneAnnealedSecondMomentEntry
      (stationaryModelOfZeroWindingCluster π φ hlim) 0 (a n) (T n) 0 0) l (𝓝 1))
    (hdiag : Tendsto (fun n => (a n)⁻¹ ^ 2 *
      fullPlaneAnnealedDiagonalSumSecondMoment
        (stationaryModelOfZeroWindingCluster π φ hlim) 0 (T n)) l (𝓝 2))
    (i j : Axis) :
    Tendsto (fun n => normalizedFullPlaneAnnealedSecondMomentEntry
      (stationaryModelOfZeroWindingCluster π φ hlim) 0 (a n) (T n) i j)
        l (𝓝 (if i = j then 1 else 0)) :=
  tendsto_normalizedSecondMomentEntry_identity_of_transpose_and_diagonalSum _
    a T (measurePreserving_transpose_of_zeroWinding_cluster hlim) h0 hdiag i j

end
end SquareIce.FullPlaneWalk
