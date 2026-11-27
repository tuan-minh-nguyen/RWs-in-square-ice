/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Components.HermitianComponentCovariance
import SquareIce.Components.CoherentE3ConsumerNestedClient
import SquareIce.Components.FullPlaneCoherentSignLawClient

set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# Real clients for conditional Hermitian component covariance

The first client uses the actual nested tent with two disjoint non-singleton
components and its four-element complete-selected-field flip fibre.  Complex
linear statistics of the two actual odd spins have nonzero diagonal energies
`4` and `9`, while their mixed covariance vanishes.  A second client gives
integrable zero covariance between distinct native dyadic bands on that same
fibre.

The last client uses the four-point defect component with two distinct odd-
face marks.  It checks at two arbitrary bands and two arbitrary faces that
the marks add coherently before the Hermitian product.  No independent-mark
law, full-plane sign law, bracket limit, or QIP statement is introduced.
-/

open scoped BigOperators ENNReal ProbabilityTheory ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Classical
open SquareIce

namespace SquareIce.ComponentBandBridge.CompatibleO1.HermitianComponentCovariance.Client

open Components InfiniteVolume ComponentNormalized
open ComponentConditionalOrthogonality UnsignedCovariance
open PhysicalComponentConditionalMoments
open CoherentE3 CoherentConsumer HermitianComponentCovariance
open HeightEnsembleBridge

noncomputable section

namespace Nested

open CoherentE3.NestedClient CoherentConsumer.NestedClient
open NestedTent

/-- The complex coefficient of the inner physical component. -/
def innerCoefficient : Bool → ℂ := fun b => if b then 2 else 0

/-- The complex coefficient of the child physical component. -/
def childCoefficient : Bool → ℂ := fun b => if b then 0 else 3 * Complex.I

local instance nestedConditionMeasurableSpace :
    MeasurableSpace (nestedEnsemble.condition nestedSelectedGeometry).Config := ⊤

/-- On the genuine four-flip selected-field fibre, the inner/child mixed
Hermitian covariance cancels even though both component amplitudes are
nonzero and one is imaginary. -/
theorem nested_inner_child_hermitian_covariance_zero :
    (𝔼 h : (nestedEnsemble.condition nestedSelectedGeometry).Config,
      complexActualSpinBand (nestedEnsemble.condition nestedSelectedGeometry)
          Finset.univ innerCoefficient h *
        conj (complexActualSpinBand (nestedEnsemble.condition nestedSelectedGeometry)
          Finset.univ childCoefficient h)) = 0 := by
  rw [conditional_complexActualSpinBand_mul_conj]
  norm_num [innerCoefficient, childCoefficient]

/-- The inner diagonal is genuinely nonzero: its exact coefficient energy is
`4`, not a vacuous zero-band calculation. -/
theorem nested_inner_hermitian_self_eq_four :
    (𝔼 h : (nestedEnsemble.condition nestedSelectedGeometry).Config,
      complexActualSpinBand (nestedEnsemble.condition nestedSelectedGeometry)
          Finset.univ innerCoefficient h *
        conj (complexActualSpinBand (nestedEnsemble.condition nestedSelectedGeometry)
          Finset.univ innerCoefficient h)) = 4 := by
  rw [conditional_complexActualSpinBand_self]
  norm_num [innerCoefficient, Complex.normSq_apply]

/-- The child diagonal likewise has exact nonzero coefficient energy `9`. -/
theorem nested_child_hermitian_self_eq_nine :
    (𝔼 h : (nestedEnsemble.condition nestedSelectedGeometry).Config,
      complexActualSpinBand (nestedEnsemble.condition nestedSelectedGeometry)
          Finset.univ childCoefficient h *
        conj (complexActualSpinBand (nestedEnsemble.condition nestedSelectedGeometry)
          Finset.univ childCoefficient h)) = 9 := by
  rw [conditional_complexActualSpinBand_self]
  norm_num [childCoefficient, Complex.normSq_apply]

/-- A native-band client with explicit integrability.  On the same nonempty
selected-field fibre, the actual signed normalized bands at dyadic levels
zero and one have zero Hermitian covariance. -/
theorem nested_native_dyadic_hermitian_covariance_zero
    (x y : Lattice) :
    let μ := (PMF.uniformOfFintype
      (nestedEnsemble.condition nestedSelectedGeometry).Config).toMeasure
    Integrable
        (fun h : (nestedEnsemble.condition nestedSelectedGeometry).Config =>
          (normalizedRadiusCylinder (dyadicScale 0)
              (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry)) x
              (environment h.1) : ℂ) *
            conj (normalizedRadiusCylinder (dyadicScale 1)
              (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry)) y
              (environment h.1) : ℂ)) μ ∧
      (∫ h : (nestedEnsemble.condition nestedSelectedGeometry).Config,
        (normalizedRadiusCylinder (dyadicScale 0)
            (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry)) x
            (environment h.1) : ℂ) *
          conj (normalizedRadiusCylinder (dyadicScale 1)
            (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry)) y
            (environment h.1) : ℂ) ∂μ) = 0 := by
  let μ := (PMF.uniformOfFintype
    (nestedEnsemble.condition nestedSelectedGeometry).Config).toMeasure
  have h := integral_conditioned_native_hermitianBand
    nestedEnsemble nestedSelectedGeometry (dyadicScale 0) (dyadicScale 1) x y
  exact ⟨h.1,
    integral_conditioned_native_hermitianBand_of_ne
      nestedEnsemble nestedSelectedGeometry (by decide : (0 : ℕ) ≠ 1) x y⟩

end Nested

namespace DuplicateMarks

open SquareIce.FiniteOrbitExample FullPlaneSignLaw FullPlaneSignLaw.Client

private lemma defectSeedMark_ne_defectOuterMark : defectSeedMark ≠ defectOuterMark := by
  intro h
  have hc := congrArg (fun i : OddFaceIndex => i.1) h
  norm_num [defectSeedMark, defectOuterMark, seed] at hc

/-- On the positive-mass non-singleton defect sector, two distinct marked
representatives of one physical component add before their arbitrary-face,
arbitrary-band Hermitian covariance is formed. -/
theorem defectTwoMarks_hermitian_covariance
    {ω : Environment} (hω : ω ∈ defectCylinder) (t u : ℝ) (x y : Lattice) :
    (𝔼 ε : physicalComponents defectTwoMarks (goodSeeds_defectTwoMarks hω) → Bool,
      (conditionalNormalizedBand t defectTwoMarks (goodSeeds_defectTwoMarks hω)
          x ε : ℂ) *
        conj (conditionalNormalizedBand u defectTwoMarks (goodSeeds_defectTwoMarks hω)
          y ε : ℂ)) =
      (((markedTerm t defectSeedMark x ω + markedTerm t defectOuterMark x ω) *
        (markedTerm u defectSeedMark y ω + markedTerm u defectOuterMark y ω) : ℝ) : ℂ) := by
  let hg := goodSeeds_defectTwoMarks hω
  have hsame : ∀ i : defectTwoMarks,
      physicalComponent hg i = physicalComponent hg seedInMarks := by
    intro i
    exact congrArg Subtype.val (componentIndex_eq_seed hω i)
  rw [expect_conditionalNormalizedBand_mul_conj_of_sameComponent
    t u defectTwoMarks hg seedInMarks hsame x y]
  have hnot : defectSeedMark ∉ ({defectOuterMark} : Finset OddFaceIndex) := by
    simp [defectSeedMark_ne_defectOuterMark]
  have ht : (∑ i : defectTwoMarks, markedTerm t i.1 x ω) =
      markedTerm t defectSeedMark x ω + markedTerm t defectOuterMark x ω := by
    calc
      _ = ∑ i ∈ defectTwoMarks, markedTerm t i x ω :=
        Finset.sum_coe_sort defectTwoMarks (fun i => markedTerm t i x ω)
      _ = _ := by
        change (∑ i ∈ ({defectSeedMark, defectOuterMark} : Finset OddFaceIndex),
          markedTerm t i x ω) = _
        rw [Finset.sum_insert hnot, Finset.sum_singleton]
  have hu : (∑ i : defectTwoMarks, markedTerm u i.1 y ω) =
      markedTerm u defectSeedMark y ω + markedTerm u defectOuterMark y ω := by
    calc
      _ = ∑ i ∈ defectTwoMarks, markedTerm u i y ω :=
        Finset.sum_coe_sort defectTwoMarks (fun i => markedTerm u i y ω)
      _ = _ := by
        change (∑ i ∈ ({defectSeedMark, defectOuterMark} : Finset OddFaceIndex),
          markedTerm u i y ω) = _
        rw [Finset.sum_insert hnot, Finset.sum_singleton]
  rw [ht, hu]

end DuplicateMarks

end

end SquareIce.ComponentBandBridge.CompatibleO1.HermitianComponentCovariance.Client
