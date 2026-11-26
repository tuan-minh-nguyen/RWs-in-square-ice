import SquareIce.Probability.RaySpinkaAdaptiveShellSaturation
import SquareIce.Probability.RaySpinkaSimpleDiagonalGeometryClient
import SquareIce.Probability.NestedConeScale

/-!
# Nontrivial client for adaptive outermost-shell saturation

The radius-six Manhattan cone is reflected inside an arbitrary genuinely
selected outermost shell. The resulting full-plane height is nonidentity and
still unit-step. A closed radius-four simple diagonal circuit is a genuine
eligible competitor after reflection, and the general saturation theorem
contains it in the originally selected domain.
-/

open scoped BigOperators
namespace SquareIce.RaySpinka.AdaptiveShellSaturation.Client

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SimpleDiagonalGeometry.Client
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.AdaptiveShellSaturation
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Closed-list representative of the source's radius-four simple `×`-loop. -/
def closedSourceCircuit : List (ℤ × ℤ) :=
  outerDiamondCircuit ++ [(0, -4)]

@[simp] lemma mem_closedSourceCircuit {z : ℤ × ℤ} :
    z ∈ closedSourceCircuit ↔ z ∈ outerDiamondCircuit := by
  simp only [closedSourceCircuit, List.mem_append, List.mem_singleton]
  constructor
  · rintro (hz | rfl)
    · exact hz
    · simp [outerDiamondCircuit]
  · intro hz
    exact Or.inl hz

/-- The closed source circuit with its already certified Manhattan fill. -/
def closedSourceGeometry : LoopGeometry (0 : ℤ × ℤ) where
  circuit := closedSourceCircuit
  enclosed := diamond 4
  exterior := (6, 6)
  target_mem := outerDiamondGeometry.target_mem
  circuit_subset := by
    intro z hz
    exact mem_diamond_four_of_mem_outerDiamondCircuit (mem_closedSourceCircuit.mp hz)
  exterior_not_mem := outerDiamondGeometry.exterior_not_mem
  exterior_not_circuit := by norm_num [closedSourceCircuit, outerDiamondCircuit]
  separates := by
    intro z
    have hs := outerDiamondGeometry.separates z
    change z ∈ diamond 4 ↔ z ∈ outerDiamondCircuit ∨
      ¬ Relation.ReflTransGen (AvoidingColoringStep outerDiamondCircuit) z (6, 6) at hs
    have hrel : AvoidingColoringStep closedSourceCircuit =
        AvoidingColoringStep outerDiamondCircuit := by
      funext x y
      simp only [AvoidingColoringStep, mem_closedSourceCircuit]
    simp only [mem_closedSourceCircuit, hrel]
    exact hs
  level := by intro z hz; simp
  circuit_ne := by simp [closedSourceCircuit, outerDiamondCircuit]

@[simp] lemma closedSource_height :
    circuitHeight closedSourceGeometry sixConeHeight = 2 := by
  norm_num [closedSourceGeometry, closedSourceCircuit, circuitHeight,
    outerDiamondCircuit, sixConeHeight, coneHeight]

lemma closedSource_eligible :
    EssentialChildGeometry closedSourceGeometry sixConeParent := by
  refine ⟨diamond_mono (by omega), ?_, ?_⟩
  · change |circuitHeight closedSourceGeometry sixConeHeight - 0| = 2
    rw [closedSource_height]
    norm_num
  · intro z hz
    exact (sixConeHeight_on_outerDiamondCircuit
      (mem_closedSourceCircuit.mp hz)).trans closedSource_height.symm

/-- The client circuit has precisely Ray--Spinka's closed simple even
`×`-loop geometry. -/
theorem closedSource_simpleDiagonalLoop : SimpleDiagonalLoop closedSourceGeometry := by
  refine { even := ?_, chain := ?_, closed := ?_, simple := ?_, nontrivial := ?_ }
  · norm_num [closedSourceGeometry, closedSourceCircuit, outerDiamondCircuit,
      EvenVertex, Int.even_iff]
  · norm_num [closedSourceGeometry, closedSourceCircuit, outerDiamondCircuit,
      DiagonalAdjacent, List.isChain_cons_cons]
  · decide
  · decide
  · decide

/-- Recertify the same outer radius-six boundary after reflecting inside the
actual selected shell. -/
def reflectedConeParent {δ : LoopGeometry (0 : ℤ × ℤ)}
    (hselect : genuineOutermostEssentialGeometry? sixConeParent = some δ) :
    EssentialLoopDatum (shellReflection δ sixConeHeight) 0 where
  certificate := {
    circuit := sixConeParent.certificate.circuit
    enclosed := sixConeParent.certificate.enclosed
    exterior := sixConeParent.certificate.exterior
    target_mem := sixConeParent.certificate.target_mem
    circuit_subset := sixConeParent.certificate.circuit_subset
    exterior_not_mem := sixConeParent.certificate.exterior_not_mem
    exterior_not_circuit := sixConeParent.certificate.exterior_not_circuit
    separates := sixConeParent.certificate.separates
    level := by
      intro z hz
      change z ∈ outerSixCircuit at hz
      have hzout : z ∉ δ.enclosed := by
        rw [firstSix_selected_enclosed_middle hselect]
        intro hz4
        have hr6 := mem_outerSixCircuit_iff_latticeRadius.mp hz
        have hr4 := mem_diamond_iff_latticeRadius.mp hz4
        change latticeRadius z ≤ 4 at hr4
        change latticeRadius z = 6 at hr6
        omega
      rw [shellReflection_of_not_mem δ sixConeHeight hzout,
        sixConeHeight_on_outerSixCircuit hz]
      decide
    circuit_ne := sixConeParent.certificate.circuit_ne }
  height := 0
  exact_level := by
    intro z hz
    change z ∈ outerSixCircuit at hz
    have hzout : z ∉ δ.enclosed := by
      rw [firstSix_selected_enclosed_middle hselect]
      intro hz4
      have hr6 := mem_outerSixCircuit_iff_latticeRadius.mp hz
      have hr4 := mem_diamond_iff_latticeRadius.mp hz4
      change latticeRadius z ≤ 4 at hr4
      change latticeRadius z = 6 at hr6
      omega
    rw [shellReflection_of_not_mem δ sixConeHeight hzout]
    exact sixConeHeight_on_outerSixCircuit hz

/-- The nonidentity resampling still is an actual full-plane unit-step
height, not an auxiliary height-like model. -/
theorem isHeight_reflectedCone {δ : LoopGeometry (0 : ℤ × ℤ)}
    (hselect : genuineOutermostEssentialGeometry? sixConeParent = some δ) :
    IsHeight (shellReflection δ sixConeHeight) := by
  let child := EssentialLoopDatum.ofGeometry δ sixConeParent
    (genuineOutermostEssentialGeometry?_eligible hselect)
  have hh := isHeight_reflectHeightWithin child sixConeHeight_isHeight
  simpa [shellReflection, child] using hh

/-- Reflection about the actual selected level gives a nontrivial change at
the enclosed origin. -/
theorem reflectedCone_origin {δ : LoopGeometry (0 : ℤ × ℤ)}
    (hselect : genuineOutermostEssentialGeometry? sixConeParent = some δ) :
    shellReflection δ sixConeHeight 0 = -2 := by
  rw [shellReflection_of_mem δ sixConeHeight δ.target_mem,
    firstSix_selected_height hselect, sixConeHeight_origin]
  norm_num

/-- Every vertex of the closed source circuit remains exactly level two,
even when the selected old representative is a different certified list. -/
theorem closedSource_reflected_apply {δ : LoopGeometry (0 : ℤ × ℤ)}
    (hselect : genuineOutermostEssentialGeometry? sixConeParent = some δ)
    {z : ℤ × ℤ} (hz : z ∈ closedSourceGeometry.circuit) :
    shellReflection δ sixConeHeight z = 2 := by
  have hzouter : z ∈ outerDiamondCircuit := mem_closedSourceCircuit.mp hz
  have hzδ : z ∈ δ.enclosed := by
    rw [firstSix_selected_enclosed_middle hselect]
    exact mem_diamond_four_of_mem_outerDiamondCircuit hzouter
  rw [shellReflection_of_mem δ sixConeHeight hzδ,
    firstSix_selected_height hselect, sixConeHeight_on_outerDiamondCircuit hzouter]
  norm_num

/-- The closed source circuit remains exactly level two after reflection. -/
theorem closedSource_reflected_height {δ : LoopGeometry (0 : ℤ × ℤ)}
    (hselect : genuineOutermostEssentialGeometry? sixConeParent = some δ) :
    circuitHeight closedSourceGeometry (shellReflection δ sixConeHeight) = 2 :=
  closedSource_reflected_apply hselect (List.head_mem closedSourceGeometry.circuit_ne)

/-- A genuine nontrivial application of the new competitor-containment
argument on actual source geometry and a nonidentity interior resampling. -/
theorem closedSource_contained_after_reflection {δ : LoopGeometry (0 : ℤ × ℤ)}
    (hselect : genuineOutermostEssentialGeometry? sixConeParent = some δ) :
    closedSourceGeometry.enclosed ⊆ δ.enclosed := by
  have hδ := genuineOutermostEssentialGeometry?_eligible hselect
  have hδeven : δ.circuit.Forall EvenVertex := by
    apply List.forall_iff_forall_mem.mpr
    intro z hz
    exact evenVertex_of_mem_outerDiamondCircuit
      (firstSix_eligible_circuit_mem_outer hδ hz)
  have hsource : EssentialChildGeometry closedSourceGeometry
      (reflectedConeParent hselect) := by
    refine ⟨diamond_mono (by omega), ?_, ?_⟩
    · change |circuitHeight closedSourceGeometry (shellReflection δ sixConeHeight) - 0| = 2
      rw [closedSource_reflected_height hselect]
      norm_num
    · intro z hz
      exact (closedSource_reflected_apply hselect hz).trans
        (closedSource_reflected_height hselect).symm
  exact enclosed_subset_revealed_of_shellResampling_simple
    sixCone_unrestricted_interfaces.1 hselect hsource hδeven
    closedSource_simpleDiagonalLoop rfl rfl rfl
    (shellResampling_shellReflection δ sixConeHeight hδ.2.2)

/-- In particular the concrete competitor has precisely the old selected
radius-four domain and exact level two. -/
theorem closedSource_reflected_domain {δ : LoopGeometry (0 : ℤ × ℤ)}
    (hselect : genuineOutermostEssentialGeometry? sixConeParent = some δ) :
    closedSourceGeometry.enclosed = δ.enclosed := by
  rw [firstSix_selected_enclosed_middle hselect]
  rfl

end
end SquareIce.RaySpinka.AdaptiveShellSaturation.Client
