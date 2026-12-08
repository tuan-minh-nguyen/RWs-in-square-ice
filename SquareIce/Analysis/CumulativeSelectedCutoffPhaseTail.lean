import SquareIce.Analysis.CumulativePhaseTailEstimates
import SquareIce.Components.O1UnpinnedFirstDefectClient

set_option autoImplicit false
set_option warningAsError true

/-! # Scale-relative phase tails from the unpinned source -/

open MeasureTheory
open SquareIce SquareIce.Components SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.Analysis.CumulativeSelectedCutoffPhaseTail

open CumulativePhaseCorrectedMass

noncomputable section

/-- A genuine supplied `SourceInput` reaches the same result through its
actual `toFirstDefectInputs`; this theorem constructs no such inhabitant. -/
theorem source_exists_uniform_phaseTailEnergy_east_log
    {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
    {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (S0 : UnpinnedDKKLM.SourceInput D μ arrows height)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D
      S0.toFirstDefectInputs.toAuxiliaryTails)
    (S : CoherentE3Input D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, 4 ≤ k.natAbs →
      phaseTailEnergy D (actualOddFiniteField D
        S0.toFirstDefectInputs.toAuxiliaryTails S0.toFirstDefectInputs.radiusInterface)
        (Nat.log 2 k.natAbs) ((k, 0) : Lattice) ≤ C := by
  exact inputs_exists_uniform_phaseTailEnergy_east_log S0.toFirstDefectInputs hcross S

end
end SquareIce.Analysis.CumulativeSelectedCutoffPhaseTail
