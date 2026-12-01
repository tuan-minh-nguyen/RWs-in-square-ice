import SquareIce.Components.ActualProtectiveCircuitOrientation
import SquareIce.Components.ComponentNormalizedProtectiveTail
import SquareIce.TorusLimit.PolarGeometry

/-!
# Enclosing-circuit protection and its actual probability

A signed agreement circuit enclosing a root also encloses every vertex joined
to that root by an ordinary path which avoids the circuit. If the path lies
strictly inside the circuit's inner annular box, avoidance is automatic. We
use this to turn the existing nested signed-circuit event into the literal
`ShellConstantBetween` event at every sufficiently large actual band.

The probability conclusions concern the actual stationary arrow law. The
positive nested-circuit mass remains the explicit input already isolated by
`ActualUniformPositiveCircuitInput`; no source circuit theorem is asserted.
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
 enclosed lattice point, with radius at most `1 + 4R`. -/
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

/-- Every component with radius above the enclosing-circuit bound is
 disjoint from the enclosed set of face centers. -/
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

/-- The single-enclosing-circuit form of two-endpoint protection. -/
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

/-- Membership in a centered lattice box bounds the selected-face radius. -/
private theorem latticeRadius_le_of_mem_centeredFaceBox {a z : Lattice} {R : ℕ}
    (hz : z ∈ centeredFaceBox a R) : latticeRadius a z ≤ R := by
  rw [mem_centeredFaceBox] at hz
  have h1 : |z.1 - a.1| ≤ (R : ℤ) := abs_le.mpr ⟨hz.1.1, hz.1.2⟩
  have h2 : |z.2 - a.2| ≤ (R : ℤ) := abs_le.mpr ⟨hz.2.1, hz.2.2⟩
  rw [Int.abs_eq_natAbs] at h1 h2
  exact max_le (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- An ordinary step from the bounded Jordan side stays on that side unless
 it ends at a circuit vertex. -/
theorem mem_boundedComplementInterior_of_adjacent_of_not_mem
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {x y : Lattice}
    (hx : Pick.toReal x ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hxy : Adjacent x y) (hy : y ∉ γ) :
    Pick.toReal y ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
  by_contra hy'
  exact hy (TorusLimit.DKKLMAuxiliary.mem_circuit_of_adjacent_inside_outside
    C hxy hx hy')

/-- Jordan enclosure propagates along an ordinary path in a set disjoint
 from the actual signed circuit. -/
theorem mem_boundedComplementInterior_of_path
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {a y : Lattice}
    (ha : Pick.toReal a ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (S : Set Lattice) (hd : ∀ w ∈ S, w ∉ γ)
    (hp : Relation.ReflTransGen
      (fun u w : Lattice => Adjacent u w ∧ u ∈ S ∧ w ∈ S) a y) :
    Pick.toReal y ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
  induction hp with
  | refl => exact ha
  | @tail _ w _ hstep ih =>
    exact mem_boundedComplementInterior_of_adjacent_of_not_mem C ih hstep.1
      (hd w hstep.2.2)

/-- The inner signed circuit of either nested orientation protects every
 ordinary path whose carrier lies strictly inside its inner box. -/
theorem protective_of_mem_actualNestedSignedCircuitEvent
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {ω : Environment} {a x y : Lattice} {r R q : ℕ} {outerSign innerSign : ℤ}
    (hω : ω ∈ actualNestedSignedCircuitEvent a r R outerSign innerSign)
    (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a q) (hqr : q < r)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a R)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hp : Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) x y)
    (hscale : 1 + 4 * (R : ℝ) ≤ B.scale) :
    ShellConstantBetween B x y ω := by
  rcases hω with ⟨A⟩
  apply protective_of_enclosing_circuit B ω A.inner_signed A.inner_ann S houter
  · intro w hw _
    apply mem_boundedComplementInterior_of_path A.inner_signed A.inner_inside S
      (fun z hz hzγ => ?_) (hroot w hw)
    have hz := latticeRadius_le_of_mem_centeredFaceBox (hinner z hz)
    have hγ := (List.forall_iff_forall_mem.mp A.inner_ann z hzγ).2
    omega
  · exact hp
  · exact hscale

/-- The source-shaped union of both opposite-sign nested orientations also
 implies the literal protective event. -/
theorem protective_of_mem_actualTwoOrientationNestedCircuitEvent
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {ω : Environment} {a x y : Lattice} {r R q : ℕ}
    (hω : ω ∈ actualTwoOrientationNestedCircuitEvent a r R)
    (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a q) (hqr : q < r)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a R)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hp : Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) x y)
    (hscale : 1 + 4 * (R : ℝ) ≤ B.scale) :
    ShellConstantBetween B x y ω := by
  rcases hω with hω | hω
  · exact protective_of_mem_actualNestedSignedCircuitEvent B hω S hinner hqr
      houter hroot hp hscale
  · exact protective_of_mem_actualNestedSignedCircuitEvent B hω S hinner hqr
      houter hroot hp hscale

/-- Nested signed-circuit mass is a lower bound for literal protective mass. -/
theorem measure_nestedSignedCircuit_le_measure_protective
    {D : StationaryModel} {ι : Type*} [Countable ι] (B : AEActualBandData D ι)
    {a x y : Lattice} {r R q : ℕ} {outerSign innerSign : ℤ}
    (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a q) (hqr : q < r)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a R)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hp : Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) x y)
    (hscale : 1 + 4 * (R : ℝ) ≤ B.scale) :
    D.π (actualNestedSignedCircuitEvent a r R outerSign innerSign) ≤
      D.π {ω | ShellConstantBetween B x y ω} := by
  apply measure_mono
  intro ω hω
  exact protective_of_mem_actualNestedSignedCircuitEvent B hω S hinner hqr
    houter hroot hp hscale

/-- Mass of the manuscript's two-orientation nested-circuit event is a lower
 bound for its literal two-endpoint protective event. -/
theorem measure_twoOrientationNestedCircuit_le_measure_protective
    {D : StationaryModel} {ι : Type*} [Countable ι] (B : AEActualBandData D ι)
    {a x y : Lattice} {r R q : ℕ}
    (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a q) (hqr : q < r)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a R)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hp : Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) x y)
    (hscale : 1 + 4 * (R : ℝ) ≤ B.scale) :
    D.π (actualTwoOrientationNestedCircuitEvent a r R) ≤
      D.π {ω | ShellConstantBetween B x y ω} := by
  apply measure_mono
  intro ω hω
  exact protective_of_mem_actualTwoOrientationNestedCircuitEvent B hω S hinner hqr
    houter hroot hp hscale

/-- Any failure bound for the actual two-orientation circuit event transports
 unchanged to the literal two-endpoint protective failure event. -/
theorem measure_protective_compl_le_of_twoOrientation_failure
    {D : StationaryModel} {ι : Type*} [Countable ι] (B : AEActualBandData D ι)
    {a x y : Lattice} {r R q : ℕ} {c : ℝ≥0∞}
    (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a q) (hqr : q < r)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a R)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hp : Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) x y)
    (hscale : 1 + 4 * (R : ℝ) ≤ B.scale)
    (hfailure : D.π (actualTwoOrientationNestedCircuitEvent a r R)ᶜ ≤ c) :
    D.π {ω | ShellConstantBetween B x y ω}ᶜ ≤ c := by
  have hsub : {ω | ShellConstantBetween B x y ω}ᶜ ⊆
      (actualTwoOrientationNestedCircuitEvent a r R)ᶜ := by
    intro ω hω hG
    exact hω (protective_of_mem_actualTwoOrientationNestedCircuitEvent B hG S
      hinner hqr houter hroot hp hscale)
  exact (measure_mono hsub).trans hfailure

/-- A lower bound on nested signed-circuit mass gives a positive lower bound
 on the actual two-endpoint protective event. -/
theorem measure_protective_pos_of_nestedSignedCircuit_mass_pos
    {D : StationaryModel} {ι : Type*} [Countable ι] (B : AEActualBandData D ι)
    {a x y : Lattice} {r R q : ℕ} {outerSign innerSign : ℤ}
    (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a q) (hqr : q < r)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a R)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hp : Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) x y)
    (hscale : 1 + 4 * (R : ℝ) ≤ B.scale)
    (hmass : 0 < D.π (actualNestedSignedCircuitEvent a r R outerSign innerSign)) :
    0 < D.π {ω | ShellConstantBetween B x y ω} :=
  hmass.trans_le (measure_nestedSignedCircuit_le_measure_protective B S hinner hqr
    houter hroot hp hscale)

/-- A lower bound on nested signed-circuit mass controls protective failure. -/
theorem measure_protective_compl_le_one_sub_of_nestedSignedCircuit_mass
    {D : StationaryModel} {ι : Type*} [Countable ι] (B : AEActualBandData D ι)
    {a x y : Lattice} {r R q : ℕ} {outerSign innerSign : ℤ} {p : ℝ≥0∞}
    (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a q) (hqr : q < r)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a R)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hp : Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) x y)
    (hscale : 1 + 4 * (R : ℝ) ≤ B.scale)
    (hmass : p ≤ D.π (actualNestedSignedCircuitEvent a r R outerSign innerSign)) :
    D.π {ω | ShellConstantBetween B x y ω}ᶜ ≤ 1 - p := by
  have hm := hmass.trans (measure_nestedSignedCircuit_le_measure_protective B S
    hinner hqr houter hroot hp hscale)
  rw [measure_compl (measurableSet_shellConstantBetween B x y) (measure_ne_top _ _)]
  simp only [measure_univ]
  exact tsub_le_tsub_left hm 1

/-- The existing uniform positive-circuit input gives the same uniform mass
 lower bound on every compatible large actual band. -/
theorem measure_protective_ge_of_uniformPositiveInput
    {D : StationaryModel} {ι : Type*} [Countable ι] (B : AEActualBandData D ι)
    (P : ActualUniformPositiveCircuitInput D)
    {a x y : Lattice} {q : ℕ} (L : ℝ) (hL : 512 ≤ L)
    (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a q) (hq : q < 4)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊L / 8⌋₊)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hp : Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) x y)
    (hscale : 1 + 4 * (⌊L / 8⌋₊ : ℝ) ≤ B.scale) :
    P.mass ≤ D.π {ω | ShellConstantBetween B x y ω} := by
  apply (P.circuit_mass_le a L hL).trans
  rw [← actualNestedSignedCircuitEvent_one_neg_one]
  exact measure_nestedSignedCircuit_le_measure_protective B S hinner hq houter hroot hp
    hscale

/-- Uniform positive-circuit input also gives a uniform `1-p` protective
 failure bound on every compatible large actual band. -/
theorem measure_protective_compl_le_of_uniformPositiveInput
    {D : StationaryModel} {ι : Type*} [Countable ι] (B : AEActualBandData D ι)
    (P : ActualUniformPositiveCircuitInput D)
    {a x y : Lattice} {q : ℕ} (L : ℝ) (hL : 512 ≤ L)
    (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a q) (hq : q < 4)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊L / 8⌋₊)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hp : Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) x y)
    (hscale : 1 + 4 * (⌊L / 8⌋₊ : ℝ) ≤ B.scale) :
    D.π {ω | ShellConstantBetween B x y ω}ᶜ ≤ 1 - P.mass := by
  apply measure_protective_compl_le_one_sub_of_nestedSignedCircuit_mass B S
    hinner hq houter hroot hp hscale
  rw [actualNestedSignedCircuitEvent_one_neg_one]
  exact P.circuit_mass_le a L hL

/-- In particular the uniform input makes the actual protective event
 strictly positive on every compatible large band. -/
theorem measure_protective_pos_of_uniformPositiveInput
    {D : StationaryModel} {ι : Type*} [Countable ι] (B : AEActualBandData D ι)
    (P : ActualUniformPositiveCircuitInput D)
    {a x y : Lattice} {q : ℕ} (L : ℝ) (hL : 512 ≤ L)
    (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a q) (hq : q < 4)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊L / 8⌋₊)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hp : Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) x y)
    (hscale : 1 + 4 * (⌊L / 8⌋₊ : ℝ) ≤ B.scale) :
    0 < D.π {ω | ShellConstantBetween B x y ω} :=
  P.mass_pos.trans_le (measure_protective_ge_of_uniformPositiveInput B P L hL S
    hinner hq houter hroot hp hscale)

/-- A face belongs to every centered box about itself. -/
private theorem self_mem_centeredFaceBox (a : Lattice) (R : ℕ) :
    a ∈ centeredFaceBox a R := by
  rw [mem_centeredFaceBox]
  simp

/-- Adjacent-face form of the uniform positive protective-mass bound.  The
 two-vertex carrier has an explicit rooted ordinary path. -/
theorem measure_protective_ge_of_uniformPositiveInput_adjacent
    {D : StationaryModel} {ι : Type*} [Countable ι] (B : AEActualBandData D ι)
    (P : ActualUniformPositiveCircuitInput D)
    {a x : Lattice} {q : ℕ} (L : ℝ) (hL : 512 ≤ L)
    (hax : Adjacent a x)
    (hxq : x ∈ centeredFaceBox a q) (hq : q < 4)
    (haR : a ∈ centeredFaceBox a ⌊L / 8⌋₊)
    (hxR : x ∈ centeredFaceBox a ⌊L / 8⌋₊)
    (hscale : 1 + 4 * (⌊L / 8⌋₊ : ℝ) ≤ B.scale) :
    P.mass ≤ D.π {ω | ShellConstantBetween B a x ω} := by
  let S : Set Lattice := {a, x}
  have haS : a ∈ S := by simp [S]
  have hxS : x ∈ S := by simp [S]
  have hstep : Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a x :=
    Relation.ReflTransGen.tail Relation.ReflTransGen.refl ⟨hax, haS, hxS⟩
  have hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w := by
    intro w hw
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact hstep
  apply measure_protective_ge_of_uniformPositiveInput B P L hL S
    (fun w hw => ?_) hq (fun w hw => ?_) hroot hstep hscale
  · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hw | hw
    · subst w
      exact self_mem_centeredFaceBox a q
    · subst w
      exact hxq
  · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hw | hw
    · subst w
      exact haR
    · subst w
      exact hxR

end
end SquareIce.ComponentBandBridge.O1O3ProtectiveBatch
