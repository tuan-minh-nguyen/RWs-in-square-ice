import SquareIce.TorusLimit.SourceJordanArm
import SquareIce.TorusLimit.WiredAlternatingArm
import SquareIce.Components.ComponentNormalizedProtectiveTail

/-! O1/O3 protective circuit development. A common circuit bounds the
radii of all components with a face in its bounded side. The gradient of
every component above that radius vanishes along every enclosed lattice
path. The remaining source input is a probability estimate for one
circuit enclosing the entire observation region.
-/

open scoped ENNReal
open Set MeasureTheory Classical
open SquareIce Components InfiniteVolume
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail

namespace SquareIce.ComponentBandBridge.O1O3ProtectiveBatch

noncomputable section

/-- Two points in the same centered box are within twice its radius. -/
theorem mem_centeredFaceBox_twice {a v z : Lattice} {R : ℕ}
    (hv : v ∈ centeredFaceBox a R) (hz : z ∈ centeredFaceBox a R) :
    z ∈ centeredFaceBox v (2 * R) := by
  rw [mem_centeredFaceBox] at hv hz ⊢
  push_cast
  omega

/-- An enclosing agreement circuit can be regarded as a circuit about
each enclosed point, with no inner-radius requirement. -/
theorem circuitInAnnulus_recenter_zero {a v : Lattice} {r R : ℕ}
    {γ : List Lattice} (hann : CircuitInAnnulus a r R γ)
    (hv : v ∈ centeredFaceBox a R) :
    CircuitInAnnulus v 0 (2 * R) γ := by
  apply List.forall_iff_forall_mem.mpr
  intro z hz
  exact ⟨mem_centeredFaceBox_twice hv
    ((List.forall_iff_forall_mem.mp hann z hz).1), Nat.zero_le _⟩

/-- A single enclosing circuit traps the native component at each
enclosed lattice point, with radius at most 1+4R. The factor four
uses the recentered box of radius 2R. -/
theorem dualRadius_le_of_enclosing_circuit
    {h : Lattice → ℤ} {a v : Lattice} {κ : ℤ} {γ : List Lattice}
    {r R : ℕ} (C : SignedAgreementCircuit h κ γ)
    (hann : CircuitInAnnulus a r R γ)
    (hv : v ∈ centeredFaceBox a R)
    (hin : Pick.toReal v ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hf : (complementComponent h v).Finite) :
    dualRadius h v hf ≤ 1 + 4 * (R : ℝ) := by
  have hsep := circuitSeparates_of_mem_boundedComplementInterior C
    (circuitInAnnulus_recenter_zero hann hv) hin
  have hfill := planeFill_subset_closedBall_of_complement_subset hf
    (complementComponent_subset_centeredFaceBox_of_circuitSeparates hsep)
  have hdiam := Metric.diam_le_of_subset_closedBall (by positivity :
      0 ≤ ((2 * R : ℕ) : ℝ)) hfill
  unfold dualRadius
  push_cast at hdiam
  linarith

/-- Two seeds of one actual finite component have the same dual radius. -/
theorem dualRadius_eq_of_mem
    {h : Lattice → ℤ} {v w : Lattice}
    (hv : (complementComponent h v).Finite)
    (hw : (complementComponent h w).Finite)
    (hmem : w ∈ complementComponent h v) :
    dualRadius h v hv = dualRadius h w hw := by
  have hcomp : complementComponent h v = complementComponent h w := by
    ext z
    exact ⟨fun hz => Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ hmem) hz,
      fun hz => Relation.EqvGen.trans _ _ _ hmem hz⟩
  have hbound : finiteCoordinateBound hv = finiteCoordinateBound hw := by
    unfold finiteCoordinateBound
    rw [Set.Finite.toFinset_inj.mpr hcomp]
  have hfill : dualFill h v hv = dualFill h w hw := by
    ext z
    change (¬ ZeroConnected (componentForm 1 (evenSpin h)
      (complementComponent h v)) z (exteriorAnchor (finiteCoordinateBound hv))) ↔
      (¬ ZeroConnected (componentForm 1 (evenSpin h)
        (complementComponent h w)) z (exteriorAnchor (finiteCoordinateBound hw)))
    rw [hbound, hcomp]
  unfold dualRadius planeFill
  rw [hfill]

/-- Every component with radius above the bound is disjoint from an
enclosed set of face centers. Its potential can nevertheless be nonzero
there; the next theorem concerns its constancy, not its vanishing. -/
theorem large_component_disjoint_of_enclosing_circuit
    {h : Lattice → ℤ} {a v : Lattice} {κ : ℤ} {γ : List Lattice}
    {r R : ℕ} (C : SignedAgreementCircuit h κ γ)
    (hann : CircuitInAnnulus a r R γ)
    (S : Set Lattice)
    (hbox : ∀ w ∈ S, w ∈ centeredFaceBox a R)
    (hinside : ∀ w ∈ S, OddFace w →
      Pick.toReal w ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hv : OddFace v) (hf : (complementComponent h v).Finite)
    (hlarge : 1 + 4 * (R : ℝ) < dualRadius h v hf) :
    Disjoint S (complementComponent h v) := by
  apply Set.disjoint_left.mpr
  intro w hw hmem
  have hsep := circuitSeparates_of_mem_boundedComplementInterior C
    (circuitInAnnulus_recenter_zero hann (hbox w hw))
    (hinside w hw (oddFace_of_mem_complementComponent hv hmem))
  have hwfin := finite_complementComponent_of_circuitSeparates hsep
  have hr := dualRadius_le_of_enclosing_circuit C hann (hbox w hw)
    (hinside w hw (oddFace_of_mem_complementComponent hv hmem)) hwfin
  rw [← dualRadius_eq_of_mem hf hwfin hmem] at hr
  exact (not_lt_of_ge hr) hlarge

/-- Along a nearest-neighbor face path disjoint from a component, its
native potential is constant. -/
theorem componentPotential_eq_of_path_disjoint
    {h : Lattice → ℤ} {v x y : Lattice}
    (hf : (complementComponent h v).Finite)
    (S : Set Lattice) (hd : Disjoint S (complementComponent h v))
    (hp : Relation.ReflTransGen
      (fun u w : Lattice => Adjacent u w ∧ u ∈ S ∧ w ∈ S) x y) :
    componentPotential h v hf x = componentPotential h v hf y := by
  induction hp with
  | refl => rfl
  | @tail u w _ hstep ih =>
    obtain ⟨ha, hu, hw⟩ := hstep
    have hu' : u ∉ complementComponent h v := fun h => Set.disjoint_left.mp hd hu h
    have hw' : w ∉ complementComponent h v := fun h => Set.disjoint_left.mp hd hw h
    have hform : componentForm 1 (evenSpin h) (complementComponent h v) u w = 0 := by
      simp [componentForm, hu', hw']
    have hg := componentPotential_gradient h v hf ha
    rw [hform] at hg
    exact ih.trans (sub_eq_zero.mp hg).symm

/-- The same single enclosing circuit controls the literal two-endpoint
protective event at every band with lower radius at least 1+4R. -/
theorem protective_of_enclosing_circuit
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (ω : Environment) {a x y : Lattice} {κ : ℤ} {γ : List Lattice}
    {r R : ℕ} (C : SignedAgreementCircuit (normalizedHeight ω) κ γ)
    (hann : CircuitInAnnulus a r R γ)
    (S : Set Lattice)
    (hbox : ∀ w ∈ S, w ∈ centeredFaceBox a R)
    (hinside : ∀ w ∈ S, OddFace w →
      Pick.toReal w ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hp : Relation.ReflTransGen
      (fun u w : Lattice => Adjacent u w ∧ u ∈ S ∧ w ∈ S) x y)
    (hscale : 1 + 4 * (R : ℝ) ≤ B.scale) :
    ShellConstantBetween B x y ω := by
  intro i hi
  have hc : ∃ hf : FiniteComponentAt (B.seed i) ω,
      B.scale < dualRadius (normalizedHeight ω) (B.seed i) hf := by
    rcases hi with ⟨hf, _, hl, _⟩ | ⟨hf, _, hl, _⟩
    · exact ⟨hf, hl⟩
    · exact ⟨hf, hl⟩
  obtain ⟨hf, hl⟩ := hc
  rw [componentPotentialOrZero_of_finite hf, componentPotentialOrZero_of_finite hf]
  exact componentPotential_eq_of_path_disjoint hf S
    (large_component_disjoint_of_enclosing_circuit C hann S hbox hinside
      (B.oddSeed i) hf (hscale.trans_lt hl)) hp

end
end SquareIce.ComponentBandBridge.O1O3ProtectiveBatch

#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.mem_centeredFaceBox_twice
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.mem_centeredFaceBox_twice
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.circuitInAnnulus_recenter_zero
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.circuitInAnnulus_recenter_zero
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.dualRadius_le_of_enclosing_circuit
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.dualRadius_le_of_enclosing_circuit
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.dualRadius_eq_of_mem
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.dualRadius_eq_of_mem
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.large_component_disjoint_of_enclosing_circuit
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.large_component_disjoint_of_enclosing_circuit
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.componentPotential_eq_of_path_disjoint
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.componentPotential_eq_of_path_disjoint
#check @SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.protective_of_enclosing_circuit
#print axioms SquareIce.ComponentBandBridge.O1O3ProtectiveBatch.protective_of_enclosing_circuit
