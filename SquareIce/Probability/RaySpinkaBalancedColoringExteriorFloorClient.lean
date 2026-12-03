/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaBalancedColoringExteriorFloor
import SquareIce.TorusLimit.NativeRectangularCoherentRealization

/-!
# Coherent-plane client of the balanced-colouring exterior floor

The client uses the exact `coherentPlane` balanced limit. It supplies canonical
`hμ`, an exact independent-product value, a real native exterior coupling, and
the zero-rate/empty-centre obstruction on that same model. No finite surrogate,
alternate colour law or positive power is introduced.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology Classical
open scoped BigOperators ENNReal ProbabilityTheory
open SquareIce Environment Environment.Torus InfiniteVolume
open SquareIce.TorusLimit SquareIce.TorusLimit.M7

namespace SquareIce.RaySpinka.BalancedColoringExterior.Client

open InfiniteVolume EnvironmentCompact TorusLimit FlatStar OrderedBalancedSliceEstimate
open SquareIce.RaySpinka.LimitCoupling
open SquareIce.RaySpinka.NativeCellCovariance
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.BalancedColoringExterior
open SquareIce.TorusLimit.NativeRectangularCoherentRealization

noncomputable section
set_option warningAsError true

/-- Native coherent-plane instantiation of the canonical law, exact independent
baseline and sharp retained-coordinate obstruction. -/
theorem coherentPlane_balancedColoringExterior_client
    (H : RectangularTorusLimitInput)
    (S : (m l : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) (l + 1)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsub : ∀ m l n, S m l n ⊆ {ω | RectBalanced ω})
    (hcond : ∀ m l j, j < m + 1 → ε ≤
      ((rectUniformMeasure (m + 1) (l + 1))[|
        (sliceUnion (S m l) j)ᶜ]).real (S m l j)) :
    let E := coherentPlane H S hε0 hε1 hsub hcond
    (Measure.map environmentOfColoring
      (balancedColoringLaw E : Measure ProperColoring) = E.model.π) ∧
    ((((rawBalancedColoringLaw E).prod (rawBalancedColoringLaw E) :
      ProbabilityMeasure ((Lattice → ZMod 3) × (Lattice → ZMod 3))) : Measure _).real
      (disagreementAt (A := ZMod 3) (0 : Lattice)) = (2 : ℝ) / 3) ∧
    Nonempty (NativeExteriorCoupling E.model Set.univ ∅ (fun _ => (1 : ℝ) / 2)) ∧
    ((tightIndependentNativeBalancedExteriorCoupling E).law :
      Measure (Environment × Environment)).real
      (arrowDisagreementAt ((0 : Axis), (0 : Lattice))) = (1 : ℝ) / 2 ∧
    IsEmpty (ExteriorCoupling (rawBalancedColoringLaw E) (rawBalancedColoringLaw E)
      Set.univ ∅ (fun _ => 0)) ∧
    IsEmpty (NativeExteriorCoupling E.model Set.univ ∅ (fun _ => 0)) := by
  dsimp only
  let E := coherentPlane H S hε0 hε1 hsub hcond
  exact ⟨map_environment_balancedColoringLaw E,
    rawBalancedProduct_disagreementReal E 0,
    ⟨tightIndependentNativeBalancedExteriorCoupling E⟩,
    arrowDisagreementReal_eq_one_half_of_mem_retained E
      (tightIndependentNativeBalancedExteriorCoupling E) (by simp),
    no_zeroRate_emptyCenter E,
    no_zeroRate_emptyNativeCenter E⟩

end

end SquareIce.RaySpinka.BalancedColoringExterior.Client
