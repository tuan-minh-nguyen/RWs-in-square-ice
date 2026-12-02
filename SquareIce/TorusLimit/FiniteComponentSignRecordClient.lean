/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.FiniteComponentSignRecord
import SquareIce.Components.NativeBoundedComponentDLRClient

/-!
# Common-model and native clients of finite-component/sign records

The common rectangular/balanced/both-zero limit has equal masses on the two
sign fibres of every fixed finite-component/rightmost-face record.  Positive
conditioning mass is kept as an explicit hypothesis of the one-half formula.
A separate native four-point defect client computes the selected face and the
record before and after the actual component flip.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.TorusLimit

namespace SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.Client

open SquareIce SquareIce.Environment
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord
open SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR.Client
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.TorusLimit.Entropy SquareIce.TorusLimit.M7
open SquareIce.FiniteOrbitExample
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData

noncomputable section

/-- The exact common model has equal sign masses on every fixed record. -/
theorem commonLimit_measure_selectedComponentSignRecord_false_eq_true
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (seed : Lattice) (hseed : OddFace seed) (C : Finset Lattice) (v : Lattice) :
    (commonLimitCertificate H U).balancedPlaneLimit.model.π
        (selectedComponentSignRecord seed ⁻¹' {some (C, v, false)}) =
      (commonLimitCertificate H U).balancedPlaneLimit.model.π
        (selectedComponentSignRecord seed ⁻¹' {some (C, v, true)}) :=
  measure_selectedComponentSignRecord_false_eq_true_of_map_reverse seed
    (commonLimit_map_reverseRecordedSign_selectedComponentSignRecord H U seed hseed) C v

/-- Positive mass of the fixed unsigned record gives exact conditional sign
probability one half on the same common full-plane model. -/
theorem commonLimit_conditional_selectedComponentSignRecord_probability
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (seed : Lattice) (hseed : OddFace seed) (C : Finset Lattice) (v : Lattice)
    (hpos : 0 < (commonLimitCertificate H U).balancedPlaneLimit.model.π.real
      ((selectedComponentSignRecord seed ⁻¹' {some (C, v, false)}) ∪
        (selectedComponentSignRecord seed ⁻¹' {some (C, v, true)}))) :
    (commonLimitCertificate H U).balancedPlaneLimit.model.π.real
        (selectedComponentSignRecord seed ⁻¹' {some (C, v, false)}) /
      (commonLimitCertificate H U).balancedPlaneLimit.model.π.real
        ((selectedComponentSignRecord seed ⁻¹' {some (C, v, false)}) ∪
          (selectedComponentSignRecord seed ⁻¹' {some (C, v, true)})) = 1 / 2 :=
  measureReal_selectedComponentSignRecord_false_div_geometry_of_map_reverse seed
    (commonLimit_map_reverseRecordedSign_selectedComponentSignRecord H U seed hseed)
    C v hpos

/-- On the native non-singleton defect cylinder, `(3,0)` is the unique
rightmost face and hence the actual least-code selection. -/
theorem selectedRightmostComponentFace_defect {ω : Environment}
    (hω : ω ∈ defectCylinder) :
    selectedRightmostComponentFace seed
      ⟨ω, finiteComponent_of_mem_defectCylinder hω⟩ = outerDefectFace := by
  let hC := finiteComponent_of_mem_defectCylinder hω
  let ωf : FiniteComponentEnvironment seed := ⟨ω, hC⟩
  have hspec := selectedRightmostComponentFace_spec seed ωf
  have houter : outerDefectFace ∈ complementComponent (normalizedHeight ω) seed :=
    outerDefectFace_mem_component hω
  have hmax (q : Lattice) (hq : q ∈ complementComponent (normalizedHeight ω) seed) :
      q.1 ≤ outerDefectFace.1 := by
    rw [complementComponent_eq_envelope_of_mem_defectCylinder hω] at hq
    have hq' : q = (1, 0) ∨ q = (2, -1) ∨ q = (2, 1) ∨ q = (3, 0) := by
      simpa +decide [envelope, seed] using hq
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num [outerDefectFace]
  have hx : (selectedRightmostComponentFace seed ωf).1 = 3 := by
    apply le_antisymm
    · exact (hmax _ hspec.2.1).trans_eq rfl
    · exact hspec.2.2 outerDefectFace houter
  have hmem := hspec.2.1
  rw [complementComponent_eq_envelope_of_mem_defectCylinder hω] at hmem
  have hmem' : selectedRightmostComponentFace seed ωf = (1, 0) ∨
      selectedRightmostComponentFace seed ωf = (2, -1) ∨
      selectedRightmostComponentFace seed ωf = (2, 1) ∨
      selectedRightmostComponentFace seed ωf = (3, 0) := by
    simpa +decide [envelope, seed] using hmem
  rcases hmem' with heq | heq | heq | heq
  · rw [heq] at hx; norm_num at hx
  · rw [heq] at hx; norm_num at hx
  · rw [heq] at hx; norm_num at hx
  · exact heq

/-- The native sign at the defect seed is `false` (`oddSpin = -1`). -/
theorem nativeOddSign_defect {ω : Environment} (hω : ω ∈ defectCylinder) :
    nativeOddSign seed ω = false := by
  unfold nativeOddSign HeightEnsemble.spinBool
  rw [oddSpin_eq_neg_one_of_mem_defectCylinder hω (seed_mem_complementComponent _ _)]
  decide

/-- The explicit finite record is nonempty and contains the computed selector. -/
theorem selectedComponentSignRecord_defect {ω : Environment}
    (hω : ω ∈ defectCylinder) :
    selectedComponentSignRecord seed ω =
      some ((finiteComponent_of_mem_defectCylinder hω).toFinset,
        outerDefectFace, false) := by
  rw [selectedComponentSignRecord, dif_pos (finiteComponent_of_mem_defectCylinder hω),
    selectedRightmostComponentFaceOrZero_of_finite,
    selectedRightmostComponentFace_defect hω, nativeOddSign_defect hω]
  exact finiteComponent_of_mem_defectCylinder hω

/-- After the native flip, the same defect component and selected face carry
exactly the opposite sign. -/
theorem selectedComponentSignRecord_defect_flip {ω : Environment}
    (hω : ω ∈ defectCylinder) :
    selectedComponentSignRecord seed (boundedComponentFlip seed odd_seed ω) =
      some ((finiteComponent_of_mem_defectCylinder hω).toFinset,
        outerDefectFace, true) := by
  rw [selectedComponentSignRecord_boundedComponentFlip,
    selectedComponentSignRecord_defect hω]
  rfl

end
end SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord.Client
