import SquareIce.Probability.RaySpinkaSurvivingReturnFibres

set_option warningAsError true

/-!
# Clients on the constructed nonempty corrected-return fibres

The two results below use the actual normalized `interiorUniformLaw` on the
radius-ten parent.  The previously separate nonemptiness obligations are
proved by `repeatedTenCorrectedReturn_nonempty`, not assumed.  The
`StoppedHistoryGeometry` reflection input and the bounded-good source mass
remain explicit and are not consequences of this fibre construction.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.SurvivingReturnFibres.Client

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.UnconditionedStoppedReturn
open SquareIce.RaySpinka.Cor43GenuineProbability
open SquareIce.RaySpinka.SurvivingReturnFibres
open LoopGeometry

noncomputable section
local instance survivingReturnClientPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

local instance repeatedTenClientInteriorFintype :
    Fintype (InteriorExtension (repeatedGeometry 10) repeatedTenAnchor 0) :=
  repeatedTenInteriorFintype

local instance repeatedTenClientInteriorNonempty :
    Nonempty (InteriorExtension (repeatedGeometry 10) repeatedTenAnchor 0) :=
  repeatedTenInterior_nonempty

/-- One genuinely nonempty corrected-return fibre feeds the normalized return
calculation, with no conditional nonemptiness wrapper. -/
theorem repeatedTen_probability_returnHistory_mul_le_returnSuccess
    (B : Finset (ℤ × ℤ)) (j b : ℕ) (hjb : j ≤ b) (hb : b ≤ 3)
    (hgeom : StoppedHistoryGeometry (repeatedGeometry 10) repeatedTenAnchor
      repeatedTenAnchor_circuit 0 repeatedTenZeroEven
      (2 * zeroHeightReturnIndex j)) :
    (1 / (2 * Real.sqrt (b + 2))) *
        Coupling.probability (interiorUniformLaw (repeatedGeometry 10)
          repeatedTenAnchor 0)
          (returnHistoryEvent B (repeatedGeometry 10) repeatedTenAnchor
            repeatedTenZeroEven j) ≤
      Coupling.probability (interiorUniformLaw (repeatedGeometry 10)
        repeatedTenAnchor 0)
        (returnSuccessEvent B (repeatedGeometry 10) repeatedTenAnchor
          repeatedTenZeroEven j) := by
  let _ : Fintype (SurvivingExtension (repeatedGeometry 10) repeatedTenAnchor 0
      repeatedTenZeroEven (2 * zeroHeightReturnIndex j)) :=
    survivingExtensionFintype (repeatedGeometry 10) repeatedTenAnchor 0
      repeatedTenZeroEven (2 * zeroHeightReturnIndex j)
  let _ : Nonempty (SurvivingExtension (repeatedGeometry 10) repeatedTenAnchor 0
      repeatedTenZeroEven (2 * zeroHeightReturnIndex j)) :=
    repeatedTenCorrectedReturn_nonempty j (hjb.trans hb)
  exact UnconditionedStoppedReturn.probability_returnHistory_mul_le_returnSuccess
    B (repeatedGeometry 10) repeatedTenAnchor repeatedTenAnchor_circuit
    repeatedTenZeroEven j b hjb hgeom

/-- The unconditioned stopped return bound through outside-loop index three,
with every corrected-fibre nonemptiness premise discharged by the genuine
radius-ten cone history. -/
theorem repeatedTen_probability_boundedGood_exactZeroFirstInsideOnInterior_uniform_lower
    (B : Finset (ℤ × ℤ)) (b : ℕ) (hb : b ≤ 3)
    (hgeom : ∀ j ≤ b, StoppedHistoryGeometry (repeatedGeometry 10)
      repeatedTenAnchor repeatedTenAnchor_circuit 0 repeatedTenZeroEven
      (2 * zeroHeightReturnIndex j))
    (hgood : 1 / 2 ≤ Coupling.probability
      (interiorUniformLaw (repeatedGeometry 10) repeatedTenAnchor 0)
      {h | BoundedGoodCor43History B b
        (stageHistory B (repeatedGeometry 10) repeatedTenAnchor 0
          repeatedTenZeroEven 4 h)}) :
    1 / (4 * Real.sqrt (b + 2)) ≤
      Coupling.probability (interiorUniformLaw (repeatedGeometry 10)
        repeatedTenAnchor 0)
        {h | HasExactZeroFirstInsideOnInterior B (repeatedGeometry 10)
          repeatedTenAnchor repeatedTenZeroEven 4 h} := by
  exact UnconditionedStoppedReturn.probability_boundedGood_exactZeroFirstInsideOnInterior_uniform_lower
    B (repeatedGeometry 10) repeatedTenAnchor repeatedTenAnchor_circuit
    repeatedTenZeroEven 4 b
    (fun j hj => correctedReturnDepth_le_four (hj.trans hb)) hgeom
    (fun j hj => repeatedTenCorrectedReturn_nonempty j (hj.trans hb)) hgood

end
end SquareIce.RaySpinka.SurvivingReturnFibres.Client
