import SquareIce.TorusLimit.GeometricPartialCircuitEvents
import SquareIce.TorusLimit.ProjectedBothZeroFourPointObstruction

set_option warningAsError true

/-!
# The projected four-point condition fails on a genuine positive circuit

The one-positive-edge counterexample in
`ProjectedBothZeroFourPointObstruction` does not by itself obstruct the
positive-circuit conditioning in DKKLM (330). This module strengthens that
checked example. Two actual period-four both-zero states have positive mass
and share the open positive unit circuit around `(0,1)`. At the disjoint
square `(1,2)`, their spins on the even diagonal are oppositely ordered.
Consequently both the meet and the join of their signed observations have
zero projected mass, although the two original observations have positive
mass. Thus the summed-atom four-point premise fails after restriction to a
nonvacuous positive-circuit event.

This is an obstruction to the currently implemented sufficient FKG mechanism,
not a counterexample to DKKLM (330), to Lemma 19.4, or to its inner-domain
Markov property. No large-width circuit bound is asserted.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.CircuitConditionedFourPointObstruction

open InfiniteVolume DKKLMPolarExplored ProjectedSignedLaw OddSpinCompletion
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.Lemma18_5Transport
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData

noncomputable section

/-- The square circuit shared by the two states. -/
def sharedPositiveCircuit : List Lattice := unitSelectedLoop (0, 1)

lemma oddFace_sharedPositiveCircuitSeed : OddFace (0, 1) := by
  norm_num [OddFace, Int.odd_iff]

/-- The flat reference circuit supplies exactly the same list geometry. -/
theorem signedAgreementCircuit_flat_sharedPositiveCircuit :
    SignedAgreementCircuit flatOddHeight 1 sharedPositiveCircuit := by
  rw [sharedPositiveCircuit, flatOddHeight_eq_zeroEvenHeight (0, 1)]
  exact signedAgreementCircuit_unitSelectedLoop oddFace_sharedPositiveCircuitSeed true

/-- All odd heights are `-1`; on the shared circuit every even height is `0`.
The defect square has spins `(-,+)` on `((2,2),(1,3))`. -/
def circuitFirstData : FourData where
  o10 := -1; o30 := -1; o01 := -1; o21 := -1
  o03 := -1; o23 := -1; o12 := -1; o32 := -1
  e00 := 0; e20 := -2; e02 := 0; e22 := -2
  e11 := 0; e31 := 0; e13 := 0; e33 := -2

/-- The second state agrees on the shared circuit and has spins `(+,-)` on
the defect diagonal. -/
def circuitSecondData : FourData where
  o10 := -1; o30 := -1; o01 := -1; o21 := -1
  o03 := -1; o23 := -1; o12 := -1; o32 := -1
  e00 := 0; e20 := -2; e02 := 0; e22 := 0
  e11 := 0; e31 := 0; e13 := -2; e33 := -2

lemma circuitFirstData_valid : Valid circuitFirstData := by
  apply valid_of_allCenters
  norm_num [AllCentersValid, centerValid, circuitFirstData]

lemma circuitSecondData_valid : Valid circuitSecondData := by
  apply valid_of_allCenters
  norm_num [AllCentersValid, centerValid, circuitSecondData]

def circuitFirstHeight : TorusHeight 4 := height circuitFirstData circuitFirstData_valid
def circuitSecondHeight : TorusHeight 4 := height circuitSecondData circuitSecondData_valid

noncomputable def circuitFirstEnv : ZeroWindingEnvironment 4 :=
  zeroWindingEnvironmentOfHeight 4 circuitFirstHeight

noncomputable def circuitSecondEnv : ZeroWindingEnvironment 4 :=
  zeroWindingEnvironmentOfHeight 4 circuitSecondHeight

/-- The canonical full-agreement auxiliary states on the actual both-zero
period-four carrier. -/
noncomputable def circuitFirstState : ZeroWindingState 4 :=
  ((circuitFirstEnv, false), evenAgreements circuitFirstEnv.1)

noncomputable def circuitSecondState : ZeroWindingState 4 :=
  ((circuitSecondEnv, false), evenAgreements circuitSecondEnv.1)

noncomputable instance circuitConditionedFourNonempty : Nonempty (ZeroWindingEnvironment 4) :=
  zeroWindingEnvironment_nonempty 1

@[simp] lemma zeroWindingHeight_circuitFirstEnv :
    zeroWindingHeight circuitFirstEnv = circuitFirstHeight := by
  exact zeroWindingHeight_environmentOfHeight 4 circuitFirstHeight

@[simp] lemma zeroWindingHeight_circuitSecondEnv :
    zeroWindingHeight circuitSecondEnv = circuitSecondHeight := by
  exact zeroWindingHeight_environmentOfHeight 4 circuitSecondHeight

lemma twoGaugeHeight_circuitFirstState :
    twoGaugeHeight circuitFirstState.1 = circuitFirstHeight.1.1 := by
  funext x
  change (zeroWindingHeight circuitFirstEnv).1.1 x + twoGaugeOffset false = _
  rw [zeroWindingHeight_circuitFirstEnv]
  simp [twoGaugeOffset]

lemma twoGaugeHeight_circuitSecondState :
    twoGaugeHeight circuitSecondState.1 = circuitSecondHeight.1.1 := by
  funext x
  change (zeroWindingHeight circuitSecondEnv).1.1 x + twoGaugeOffset false = _
  rw [zeroWindingHeight_circuitSecondEnv]
  simp [twoGaugeOffset]

lemma circuitFirst_evenSpin_on_shared (z : Lattice)
    (hz : z ∈ sharedPositiveCircuit) : evenSpin circuitFirstHeight.1.1 z = 1 := by
  simp only [sharedPositiveCircuit, unitSelectedLoop, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [circuitFirstHeight, FourData.height_apply, circuitFirstData,
      FourData.value, evenSpin, signPow, vertexMod] <;> simp +decide

lemma circuitSecond_evenSpin_on_shared (z : Lattice)
    (hz : z ∈ sharedPositiveCircuit) : evenSpin circuitSecondHeight.1.1 z = 1 := by
  simp only [sharedPositiveCircuit, unitSelectedLoop, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [circuitSecondHeight, FourData.height_apply, circuitSecondData,
      FourData.value, evenSpin, signPow, vertexMod] <;> simp +decide

/-- The first supported state really contains the shared positive agreement
circuit, with no appeal to the old one-edge cylinder. -/
theorem signedAgreementCircuit_circuitFirstState :
    SignedAgreementCircuit (twoGaugeHeight circuitFirstState.1) 1 sharedPositiveCircuit := by
  rw [twoGaugeHeight_circuitFirstState]
  apply (signedAgreementCircuit_congr_of_evenSpin
    (h := circuitFirstHeight.1.1) (g := flatOddHeight) (γ := sharedPositiveCircuit) ?_).mpr
  · exact signedAgreementCircuit_flat_sharedPositiveCircuit
  · intro z hz _he
    rw [circuitFirst_evenSpin_on_shared z hz]
    exact (evenSpin_mem_signedAgreementPath
      signedAgreementCircuit_flat_sharedPositiveCircuit.path hz).symm

/-- The second supported state contains the same circuit. -/
theorem signedAgreementCircuit_circuitSecondState :
    SignedAgreementCircuit (twoGaugeHeight circuitSecondState.1) 1 sharedPositiveCircuit := by
  rw [twoGaugeHeight_circuitSecondState]
  apply (signedAgreementCircuit_congr_of_evenSpin
    (h := circuitSecondHeight.1.1) (g := flatOddHeight) (γ := sharedPositiveCircuit) ?_).mpr
  · exact signedAgreementCircuit_flat_sharedPositiveCircuit
  · intro z hz _he
    rw [circuitSecond_evenSpin_on_shared z hz]
    exact (evenSpin_mem_signedAgreementPath
      signedAgreementCircuit_flat_sharedPositiveCircuit.path hz).symm

lemma actualOpenObservationCircuit_circuitFirstState :
    actualOpenObservationCircuit circuitFirstState true sharedPositiveCircuit := by
  apply actualOpenObservationCircuit_of_signedAgreementCircuit_of_canonicalEdges
    (a := circuitFirstState) (s := true) (γ := sharedPositiveCircuit) (by decide)
  · simpa only [observationSign] using signedAgreementCircuit_circuitFirstState
  · rfl

lemma actualOpenObservationCircuit_circuitSecondState :
    actualOpenObservationCircuit circuitSecondState true sharedPositiveCircuit := by
  apply actualOpenObservationCircuit_of_signedAgreementCircuit_of_canonicalEdges
    (a := circuitSecondState) (s := true) (γ := sharedPositiveCircuit) (by decide)
  · simpa only [observationSign] using signedAgreementCircuit_circuitSecondState
  · rfl

lemma circuitFirst_mem_positiveOpenCircuitEvent :
    signedObservation circuitFirstState ∈ positiveOpenCircuitEvent sharedPositiveCircuit := by
  change actualOpenObservationCircuit circuitFirstState true sharedPositiveCircuit
  exact actualOpenObservationCircuit_circuitFirstState

lemma circuitSecond_mem_positiveOpenCircuitEvent :
    signedObservation circuitSecondState ∈ positiveOpenCircuitEvent sharedPositiveCircuit := by
  change actualOpenObservationCircuit circuitSecondState true sharedPositiveCircuit
  exact actualOpenObservationCircuit_circuitSecondState

lemma circuitFirst_mem_positiveBoundaryPreimage :
    circuitFirstState ∈ positiveBoundaryPreimage sharedPositiveCircuit := by
  rw [positiveBoundaryPreimage_eq_actual]
  exact actualOpenObservationCircuit_circuitFirstState

lemma circuitSecond_mem_positiveBoundaryPreimage :
    circuitSecondState ∈ positiveBoundaryPreimage sharedPositiveCircuit := by
  rw [positiveBoundaryPreimage_eq_actual]
  exact actualOpenObservationCircuit_circuitSecondState

/-- The square used for the four-point defect. -/
def defectSquare : Vertex 4 := (1, 2)

lemma spinEvenEndpoints_defectSquare :
    spinEvenEndpoints 4 defectSquare = ((2, 2), (1, 3)) := by
  norm_num [defectSquare, spinEvenEndpoints, evenDiagonal, vertexRep, vertexMod, EvenFace] ; decide

lemma signedObservation_spin_of_even (a : ZeroWindingState 4) (v : Vertex 4)
    (hv : EvenFace (vertexRep 4 v)) :
    (signedObservation a).1.1 v = torusSpin (includeZeroWinding a).1 v := by
  exact ProjectedBothZeroFourPointObstruction.projected_spin_of_even a v hv

lemma circuitFirst_spin22 : (signedObservation circuitFirstState).1.1 (2, 2) = false := by
  rw [signedObservation_spin_of_even]
  · change torusSpin (ofZeroWinding (zeroWindingEnvironmentOfHeight 4 circuitFirstHeight), false)
      _ = false
    rw [ProjectedBothZeroFourPointObstruction.torusSpin_environmentOfHeight]
    norm_num [circuitFirstHeight, FourData.height_apply, circuitFirstData, FourData.value,
      vertexRep, faceSpin, evenSpin, signPow, twoGaugeOffset, EvenFace] ; decide
  · norm_num [vertexRep, EvenFace]

lemma circuitFirst_spin13 : (signedObservation circuitFirstState).1.1 (1, 3) = true := by
  rw [signedObservation_spin_of_even]
  · change torusSpin (ofZeroWinding (zeroWindingEnvironmentOfHeight 4 circuitFirstHeight), false)
      _ = true
    rw [ProjectedBothZeroFourPointObstruction.torusSpin_environmentOfHeight]
    norm_num [circuitFirstHeight, FourData.height_apply, circuitFirstData, FourData.value,
      vertexRep, faceSpin, evenSpin, signPow, twoGaugeOffset, EvenFace] ; decide
  · norm_num [vertexRep, EvenFace] ; decide

lemma circuitSecond_spin22 : (signedObservation circuitSecondState).1.1 (2, 2) = true := by
  rw [signedObservation_spin_of_even]
  · change torusSpin (ofZeroWinding (zeroWindingEnvironmentOfHeight 4 circuitSecondHeight), false)
      _ = true
    rw [ProjectedBothZeroFourPointObstruction.torusSpin_environmentOfHeight]
    norm_num [circuitSecondHeight, FourData.height_apply, circuitSecondData, FourData.value,
      vertexRep, faceSpin, evenSpin, signPow, twoGaugeOffset, EvenFace] ; decide
  · norm_num [vertexRep, EvenFace]

lemma circuitSecond_spin13 : (signedObservation circuitSecondState).1.1 (1, 3) = false := by
  rw [signedObservation_spin_of_even]
  · change torusSpin (ofZeroWinding (zeroWindingEnvironmentOfHeight 4 circuitSecondHeight), false)
      _ = false
    rw [ProjectedBothZeroFourPointObstruction.torusSpin_environmentOfHeight]
    norm_num [circuitSecondHeight, FourData.height_apply, circuitSecondData, FourData.value,
      vertexRep, faceSpin, evenSpin, signPow, twoGaugeOffset, EvenFace] ; decide
  · norm_num [vertexRep, EvenFace] ; decide

/-- Positive signed-edge consistency at the defect square on square-ice
support. -/
lemma projected_positive_defectSquare_of_supported (a : ZeroWindingState 4)
    (hB : a.2 = evenAgreements a.1.1.1)
    (h22 : (signedObservation a).1.1 (2, 2) = true)
    (h13 : (signedObservation a).1.1 (1, 3) = true) :
    (signedObservation a).2.1 defectSquare = true := by
  have he22 : EvenFace (vertexRep 4 ((2, 2) : Vertex 4)) := by
    norm_num [vertexRep, EvenFace]
  have he13 : EvenFace (vertexRep 4 ((1, 3) : Vertex 4)) := by
    norm_num [vertexRep, EvenFace] ; decide
  rw [signedObservation_spin_of_even a _ he22] at h22
  rw [signedObservation_spin_of_even a _ he13] at h13
  change decide (defectSquare ∈ spinSignedOpenEdges
    (torusSpin (includeZeroWinding a).1) a.2 true) = true
  simp only [spinSignedOpenEdges, Finset.mem_filter, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rw [hB]
    apply (mem_evenAgreements_iff_torusSpin (by decide) (includeZeroWinding a).1 defectSquare).mpr
    change torusSpin (includeZeroWinding a).1 (spinEvenEndpoints 4 defectSquare).1 =
      torusSpin (includeZeroWinding a).1 (spinEvenEndpoints 4 defectSquare).2
    rw [spinEvenEndpoints_defectSquare, h22, h13]
  · rw [spinEvenEndpoints_defectSquare]
    exact ⟨h22, h13⟩

/-- Negative signed-edge consistency at the defect square. -/
lemma projected_negative_defectSquare_of_supported (a : ZeroWindingState 4)
    (hB : a.2 = evenAgreements a.1.1.1)
    (h22 : (signedObservation a).1.1 (2, 2) = false)
    (h13 : (signedObservation a).1.1 (1, 3) = false) :
    (signedObservation a).2.2 defectSquare = true := by
  have he22 : EvenFace (vertexRep 4 ((2, 2) : Vertex 4)) := by
    norm_num [vertexRep, EvenFace]
  have he13 : EvenFace (vertexRep 4 ((1, 3) : Vertex 4)) := by
    norm_num [vertexRep, EvenFace] ; decide
  rw [signedObservation_spin_of_even a _ he22] at h22
  rw [signedObservation_spin_of_even a _ he13] at h13
  change decide (defectSquare ∈ spinSignedOpenEdges
    (torusSpin (includeZeroWinding a).1) a.2 false) = true
  simp only [spinSignedOpenEdges, Finset.mem_filter, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rw [hB]
    apply (mem_evenAgreements_iff_torusSpin (by decide) (includeZeroWinding a).1 defectSquare).mpr
    change torusSpin (includeZeroWinding a).1 (spinEvenEndpoints 4 defectSquare).1 =
      torusSpin (includeZeroWinding a).1 (spinEvenEndpoints 4 defectSquare).2
    rw [spinEvenEndpoints_defectSquare, h22, h13]
  · rw [spinEvenEndpoints_defectSquare]
    exact ⟨h22, h13⟩

/-- No signed edge can occur at the defect square when its endpoint spins
differ. -/
lemma projected_signed_defectSquare_eq_false_of_spin_ne (a : ZeroWindingState 4)
    (hne : (signedObservation a).1.1 (2, 2) ≠ (signedObservation a).1.1 (1, 3)) :
    (signedObservation a).2.1 defectSquare = false ∧
      (signedObservation a).2.2 defectSquare = false := by
  have he22 : EvenFace (vertexRep 4 ((2, 2) : Vertex 4)) := by
    norm_num [vertexRep, EvenFace]
  have he13 : EvenFace (vertexRep 4 ((1, 3) : Vertex 4)) := by
    norm_num [vertexRep, EvenFace] ; decide
  rw [signedObservation_spin_of_even a _ he22, signedObservation_spin_of_even a _ he13] at hne
  constructor
  · change decide (defectSquare ∈ spinSignedOpenEdges
      (torusSpin (includeZeroWinding a).1) a.2 true) = false
    simp only [decide_eq_false_iff_not]
    intro hm
    have hs := (Finset.mem_filter.mp hm).2
    rw [spinEvenEndpoints_defectSquare] at hs
    exact hne (hs.1.trans hs.2.symm)
  · change decide (defectSquare ∈ spinSignedOpenEdges
      (torusSpin (includeZeroWinding a).1) a.2 false) = false
    simp only [decide_eq_false_iff_not]
    intro hm
    have hs := (Finset.mem_filter.mp hm).2
    rw [spinEvenEndpoints_defectSquare] at hs
    exact hne (hs.1.trans hs.2.symm)

lemma circuitFirst_signed_defectSquare :
    (signedObservation circuitFirstState).2.1 defectSquare = false ∧
      (signedObservation circuitFirstState).2.2 defectSquare = false := by
  apply projected_signed_defectSquare_eq_false_of_spin_ne
  rw [circuitFirst_spin22, circuitFirst_spin13]
  decide

lemma circuitSecond_signed_defectSquare :
    (signedObservation circuitSecondState).2.1 defectSquare = false ∧
      (signedObservation circuitSecondState).2.2 defectSquare = false := by
  apply projected_signed_defectSquare_eq_false_of_spin_ne
  rw [circuitSecond_spin22, circuitSecond_spin13]
  decide

/-- The defect square cannot index an edge of the shared positive circuit.
In particular, the example does not put a negative scar on that contour. -/
lemma defectSquare_not_on_sharedPositiveCircuit {u v : Lattice}
    (h : ObservationEdge defectSquare u v) : u ∉ sharedPositiveCircuit := by
  intro hu
  change spinEvenEndpoints 4 defectSquare = (vertexMod 4 u, vertexMod 4 v) ∨
    spinEvenEndpoints 4 defectSquare = (vertexMod 4 v, vertexMod 4 u) at h
  rw [spinEvenEndpoints_defectSquare] at h
  simp only [sharedPositiveCircuit, unitSelectedLoop, List.mem_cons,
    List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl <;>
    rcases h with h | h <;> simp_all +decide [vertexMod]

lemma defectSquare_not_consecutive_sharedPositiveCircuit {u v : Lattice}
    (h : ObservationEdge defectSquare u v) :
    ¬ (ConsecutivePair sharedPositiveCircuit u v ∨ ConsecutivePair sharedPositiveCircuit v u) := by
  intro hp
  apply defectSquare_not_on_sharedPositiveCircuit h
  exact hp.elim (fun huv => (mem_of_consecutivePair huv).1)
    (fun hvu => (mem_of_consecutivePair hvu).2)

lemma circuitFirstState_pmfRealWeight_pos :
    0 < pmfRealWeight (zeroWindingPMF 4 1 le_rfl) circuitFirstState := by
  norm_num [pmfRealWeight, zeroWindingPMF_one_apply, circuitFirstState,
    TorusLimit.NativeFourTorusFlatSectorFloor.card_zeroWinding_four]

lemma circuitSecondState_pmfRealWeight_pos :
    0 < pmfRealWeight (zeroWindingPMF 4 1 le_rfl) circuitSecondState := by
  norm_num [pmfRealWeight, zeroWindingPMF_one_apply, circuitSecondState,
    TorusLimit.NativeFourTorusFlatSectorFloor.card_zeroWinding_four]

lemma circuitFirst_projected_weight_pos :
    0 < pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) (signedObservation circuitFirstState) := by
  exact ProjectedBothZeroFourPointObstruction.projected_pmfRealWeight_pos_of_source_pos
    circuitFirstState circuitFirstState_pmfRealWeight_pos

lemma circuitSecond_projected_weight_pos :
    0 < pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) (signedObservation circuitSecondState) := by
  exact ProjectedBothZeroFourPointObstruction.projected_pmfRealWeight_pos_of_source_pos
    circuitSecondState circuitSecondState_pmfRealWeight_pos

/-- The meet is inconsistent at the off-circuit defect square on every
positive-mass source, hence has zero projected mass. -/
lemma circuitFirst_inf_circuitSecond_projected_weight_zero :
    pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl)
      (signedObservation circuitFirstState ⊓ signedObservation circuitSecondState) = 0 := by
  apply ProjectedBothZeroFourPointObstruction.projected_pmfRealWeight_eq_zero_of_sources
  intro a ha
  have ha' : signedObservation a =
      signedObservation circuitFirstState ⊓ signedObservation circuitSecondState := ha
  by_contra hw
  have hB := ProjectedBothZeroFourPointObstruction.auxiliary_eq_evenAgreements_of_pmfRealWeight_ne_zero
    a hw
  have h22 : (signedObservation a).1.1 (2, 2) = false := by
    rw [ha']
    change (signedObservation circuitFirstState).1.1 (2, 2) ⊓
      (signedObservation circuitSecondState).1.1 (2, 2) = false
    rw [circuitFirst_spin22, circuitSecond_spin22]
    decide
  have h13 : (signedObservation a).1.1 (1, 3) = false := by
    rw [ha']
    change (signedObservation circuitFirstState).1.1 (1, 3) ⊓
      (signedObservation circuitSecondState).1.1 (1, 3) = false
    rw [circuitFirst_spin13, circuitSecond_spin13]
    decide
  have hn := projected_negative_defectSquare_of_supported a hB h22 h13
  rw [ha'] at hn
  change (signedObservation circuitFirstState).2.2 defectSquare ⊔
    (signedObservation circuitSecondState).2.2 defectSquare = true at hn
  rw [circuitFirst_signed_defectSquare.2, circuitSecond_signed_defectSquare.2] at hn
  contradiction

/-- The join likewise has zero projected mass. -/
lemma circuitFirst_sup_circuitSecond_projected_weight_zero :
    pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl)
      (signedObservation circuitFirstState ⊔ signedObservation circuitSecondState) = 0 := by
  apply ProjectedBothZeroFourPointObstruction.projected_pmfRealWeight_eq_zero_of_sources
  intro a ha
  have ha' : signedObservation a =
      signedObservation circuitFirstState ⊔ signedObservation circuitSecondState := ha
  by_contra hw
  have hB := ProjectedBothZeroFourPointObstruction.auxiliary_eq_evenAgreements_of_pmfRealWeight_ne_zero
    a hw
  have h22 : (signedObservation a).1.1 (2, 2) = true := by
    rw [ha']
    change (signedObservation circuitFirstState).1.1 (2, 2) ⊔
      (signedObservation circuitSecondState).1.1 (2, 2) = true
    rw [circuitFirst_spin22, circuitSecond_spin22]
    decide
  have h13 : (signedObservation a).1.1 (1, 3) = true := by
    rw [ha']
    change (signedObservation circuitFirstState).1.1 (1, 3) ⊔
      (signedObservation circuitSecondState).1.1 (1, 3) = true
    rw [circuitFirst_spin13, circuitSecond_spin13]
    decide
  have hp := projected_positive_defectSquare_of_supported a hB h22 h13
  rw [ha'] at hp
  change (signedObservation circuitFirstState).2.1 defectSquare ⊔
    (signedObservation circuitSecondState).2.1 defectSquare = true at hp
  rw [circuitFirst_signed_defectSquare.1, circuitSecond_signed_defectSquare.1] at hp
  contradiction

/-- **Circuit-conditioned four-point obstruction.** The exact `hlattice`
premise of `zeroWindingPMF_openCircuit_step_330_of_atomLattice` is false for
this nonvacuous positive open-circuit event. -/
theorem projectedBothZeroPMF_fourPoint_fails_on_sharedPositiveCircuit :
    ¬ (∀ a ∈ positiveOpenCircuitEvent sharedPositiveCircuit,
      ∀ b ∈ positiveOpenCircuitEvent sharedPositiveCircuit,
      pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) a *
          pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) b ≤
        pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) (a ⊓ b) *
          pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) (a ⊔ b)) := by
  intro h
  have hab := h _ circuitFirst_mem_positiveOpenCircuitEvent
    _ circuitSecond_mem_positiveOpenCircuitEvent
  rw [circuitFirst_inf_circuitSecond_projected_weight_zero,
    circuitFirst_sup_circuitSecond_projected_weight_zero] at hab
  simp only [zero_mul] at hab
  exact (not_le_of_gt (mul_pos circuitFirst_projected_weight_pos
    circuitSecond_projected_weight_pos)) hab

/-- The positive conditioning event has positive mass on the actual
both-zero carrier, so the obstruction is not a vacuous restriction. -/
theorem zeroWindingPMF_sharedPositiveCircuit_pos :
    0 < (zeroWindingPMF 4 1 le_rfl).toOuterMeasure
      (positiveBoundaryPreimage sharedPositiveCircuit) := by
  have hatom : zeroWindingPMF 4 1 le_rfl circuitFirstState ≠ 0 := by
    rw [zeroWindingPMF_one_apply, if_pos (show circuitFirstState.2 =
      evenAgreements circuitFirstState.1.1.1 from rfl)]
    exact ENNReal.inv_ne_zero.mpr
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))
  have hsingle : zeroWindingPMF 4 1 le_rfl circuitFirstState ≤
      (zeroWindingPMF 4 1 le_rfl).toOuterMeasure
        (positiveBoundaryPreimage sharedPositiveCircuit) := by
    calc
      zeroWindingPMF 4 1 le_rfl circuitFirstState =
          (zeroWindingPMF 4 1 le_rfl).toOuterMeasure {circuitFirstState} :=
        (PMF.toOuterMeasure_apply_singleton _ _).symm
      _ ≤ _ := measure_mono
        (Set.singleton_subset_iff.mpr circuitFirst_mem_positiveBoundaryPreimage)
  exact (bot_lt_iff_ne_bot.mpr hatom).trans_le hsingle

end

end SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.CircuitConditionedFourPointObstruction
