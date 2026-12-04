import SquareIce.Analysis.O2AbelSingularSheet
import SquareIce.Analysis.AugmentedCutoffSpectralClient
import SquareIce.TorusLimit.BalancedPlaneE1

set_option warningAsError true
set_option maxHeartbeats 800000

/-!
# Balanced-plane client of the Abel singular-sheet limit

The canonical Abel sequence `1 - 1/(n+1)` is admissible and tends to one.
The global nonperiodic singular-sheet operator is evaluated on the existing
balanced full-plane model and its nonconstant checkerboard observable.  No
additional model, raw operator-norm approximation, or full-plane E1 realization
is asserted.
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier.AbelSingularSheet.Client

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open SquareIce SquareIce.InfiniteVolume MassiveMultiplier
open SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.TorusLimit
open SquareIce.MassiveMultiplier.AbelSingularSheet

noncomputable section

/-- The canonical Abel parameter `1 - 1/(n+1)`; zero is allowed at the first stage. -/
def abelMass (n : ℕ) : ℝ := 1 - (1 / ((n : ℝ) + 1))

lemma abelMass_nonneg (n : ℕ) : 0 ≤ abelMass n := by
  unfold abelMass
  have h : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    norm_num
  exact sub_nonneg.mpr h

lemma abelMass_lt_one (n : ℕ) : abelMass n < 1 := by
  unfold abelMass
  have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

lemma tendsto_abelMass : Tendsto abelMass atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => 1 - (1 / ((n : ℝ) + 1))) atTop (𝓝 1)
  simpa using
    (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) :
      Tendsto (fun n : ℕ => 1 - (1 / ((n : ℝ) + 1))) atTop (𝓝 (1 - 0)))

@[simp] lemma abelMass_zero : abelMass 0 = 0 := by norm_num [abelMass]

@[simp] lemma abelMass_one : abelMass 1 = 1 / 2 := by norm_num [abelMass]

/-- The canonical Abel kernel recovers the sharp cutoff only in its mass limit,
not by a periodic or summable-kernel substitution. -/
lemma abelSheetKernel_abelMass_limit (D : StationaryModel) (V : phaseH D) :
    Tendsto (fun n => convolutionOperator D 2 (abelSheetLatticeKernel (abelMass n)) V)
      atTop (𝓝 (abelSingularSheetGlobal D abelMass abelMass_nonneg abelMass_lt_one
        tendsto_abelMass V)) :=
  tendsto_abelSingularSheetGlobal_apply D abelMass abelMass_nonneg abelMass_lt_one
    tendsto_abelMass V

/-- The existing balanced full-plane observable has the genuine strong Abel
limit on the native phase series, with the uniform physical operator bound. -/
theorem balancedPlane_strong_abelSingularSheet
    (E : TorusLimit.E1.BalancedPlaneLimit) :
    Tendsto (fun n => RowTransferenceL2.phaseSeries E.model
      (abelSheetKernel (abelMass n)) (phaseObservable E.model)) atTop
      (𝓝 (abelSingularSheetGlobal E.model abelMass abelMass_nonneg abelMass_lt_one
        tendsto_abelMass (phaseObservable E.model))) ∧
    ‖abelSingularSheetGlobal E.model abelMass abelMass_nonneg abelMass_lt_one
      tendsto_abelMass‖ ≤ 2 * Real.pi ∧
    phaseObservable E.model ≠ 0 := by
  exact ⟨tendsto_abelSingularSheetGlobal_phaseSeries E.model abelMass
      abelMass_nonneg abelMass_lt_one tendsto_abelMass (phaseObservable E.model),
    norm_abelSingularSheetGlobal_le E.model abelMass abelMass_nonneg abelMass_lt_one
      tendsto_abelMass,
    phaseObservable_ne_zero E.model⟩

/-- Covariance is checked on the same nonzero balanced-plane observable. -/
theorem balancedPlane_abelSingularSheet_translate
    (E : TorusLimit.E1.BalancedPlaneLimit) (z : Lattice) :
    abelSingularSheetGlobal E.model abelMass abelMass_nonneg abelMass_lt_one
      tendsto_abelMass (translateLp E.model 2 z (phaseObservable E.model)) =
    translateLp E.model 2 z
      (abelSingularSheetGlobal E.model abelMass abelMass_nonneg abelMass_lt_one
        tendsto_abelMass (phaseObservable E.model)) :=
  abelSingularSheetGlobal_translate E.model abelMass abelMass_nonneg abelMass_lt_one
    tendsto_abelMass z (phaseObservable E.model)

/-- The balanced-plane limit retains its vector-level `2π` estimate. -/
theorem balancedPlane_abelSingularSheet_vector_norm_le
    (E : TorusLimit.E1.BalancedPlaneLimit) :
    ‖abelSingularSheetGlobal E.model abelMass abelMass_nonneg abelMass_lt_one
      tendsto_abelMass (phaseObservable E.model)‖ ≤
      2 * Real.pi * ‖phaseObservable E.model‖ :=
  norm_abelSheetStrongLimit_le E.model abelMass abelMass_nonneg abelMass_lt_one
    tendsto_abelMass (phaseObservable E.model)

end

end SquareIce.MassiveMultiplier.AbelSingularSheet.Client
