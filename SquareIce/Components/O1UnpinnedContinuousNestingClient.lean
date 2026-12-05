import SquareIce.Components.O1UnpinnedContinuousNesting
import SquareIce.Components.O1SmallExponentIncrementTail

set_option autoImplicit false
set_option warningAsError true

/-!
# Statistical clients of the unpinned continuous nesting dictionary

These clients discharge only the two-orientation first-defect premise by the
new source theorem.  The AE crossing comparison and coherent E3 input remain
named hypotheses of the L2/L4 results.  No O1, `qip`, balanced-law, maximal
entropy, or native DKKLM proof is claimed here.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory Set Classical

namespace SquareIce.UnpinnedDKKLM

open SquareIce Components InfiniteVolume TorusLimit ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
variable {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}

/-- The common unpinned source supplies the exact geometric protection tail
on its own finite-component field. -/
theorem exists_geometric_dyadicProtection_tail_of_source
    (S : SourceInput D μ arrows height) (x : Lattice) :
    ∃ J : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      D.π.real {ω | ShellConstantAt
        (AEActualBandData.dyadicBand D
          (actualOddFiniteField D (toCrossingArmTails S)
            (actualRadiusCircuitInterface_of_source S)) (n + J)) x ω}ᶜ ≤
        C * ((2⁻¹ : ℝ) ^ S.beta) ^ n := by
  apply exists_geometric_dyadicProtection_tail_of_firstDefect
    D (actualOddFiniteField D (toCrossingArmTails S)
      (actualRadiusCircuitInterface_of_source S)) x S.beta_pos
  intro a r R hr hrR
  exact measure_twoOrientationNestedCircuit_compl_le_of_source S a hr hrR

/-- The new first-defect theorem plugs into the existing L2 client without
changing its AE crossing or coherent-E3 hypotheses. -/
theorem summable_integral_dyadicIncrement_sq_of_source
    (S : SourceInput D μ arrows height)
    (hcross : O1AECount.AEInterface D (toCrossingArmTails S))
    (E3 : CoherentE3Input D) (x : Lattice) :
    Summable (fun j => ∫ ω, dyadicIncrement D
      (actualOddFiniteField D (toCrossingArmTails S)
        (actualRadiusCircuitInterface_of_source S)) j x ω ^ 2 ∂D.π) := by
  exact summable_integral_dyadicIncrement_sq_of_small_arm_exponent
    D (toCrossingArmTails S) (actualRadiusCircuitInterface_of_source S)
    hcross E3 x S.beta_pos
    (fun a _r _R hr hrR =>
      measure_twoOrientationNestedCircuit_compl_le_of_source S a hr hrR)

/-- The same source theorem discharges first-defect probability in the existing
absolute-L4 client. -/
theorem summable_norm_dyadicIncrementLp4_of_source
    (S : SourceInput D μ arrows height)
    (hcross : O1AECount.AEInterface D (toCrossingArmTails S))
    (E3 : CoherentE3Input D) (x : Lattice) :
    Summable (fun j => ‖dyadicIncrementLp4 D
      (actualOddFiniteField D (toCrossingArmTails S)
        (actualRadiusCircuitInterface_of_source S)) j x‖) := by
  exact summable_norm_dyadicIncrementLp4_of_small_arm_exponent
    D (toCrossingArmTails S) (actualRadiusCircuitInterface_of_source S)
    hcross E3 x S.beta_pos
    (fun a _r _R hr hrR =>
      measure_twoOrientationNestedCircuit_compl_le_of_source S a hr hrR)

end

end SquareIce.UnpinnedDKKLM
