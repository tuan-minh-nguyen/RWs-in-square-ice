import SquareIce.TorusLimit.ProjectedSignedLaw
import SquareIce.TorusLimit.DKKLMLemma18_5Transport
import SquareIce.TorusLimit.NativeFourTorusFlatSectorFloor

set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-!
# A four-torus obstruction to the projected both-zero four-point condition

The two explicit square-ice states below have positive projected mass and a
common positive signed edge. Their lattice meet and join have zero projected
mass. Thus the summed projected atom weights do not satisfy the four-point
condition, even after restriction to the fixed positive-edge cylinder. This
is an obstruction to that sufficient FKG mechanism, not to DKKLM (330).
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedBothZeroFourPointObstruction

open InfiniteVolume
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedSignedLaw
open SquareIce.TorusLimit.DKKLMAuxiliary.Lemma18_5Transport
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData

noncomputable section

/-- The literal signed observation of an actual both-zero auxiliary state. -/
noncomputable def bothZeroSignedProjection {L : ℕ} [NeZero L]
    (a : ZeroWindingState L) : ProjectedSignedState L :=
  toProjectedSignedState (toSpinState (includeZeroWinding a))

/-- The actual both-zero law observed in the signed coordinates. -/
noncomputable def projectedBothZeroPMF (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (c : ℝ≥0) (hc : 1 ≤ c) :
    PMF (ProjectedSignedState L) :=
  (zeroWindingPMF L c hc).map bothZeroSignedProjection

local instance zeroWindingFourNonempty : Nonempty (ZeroWindingEnvironment 4) :=
  zeroWindingEnvironment_nonempty 1

/-- Real projected atoms are sums of the actual both-zero atoms. -/
theorem pmfRealWeight_projectedBothZeroPMF :
    pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) =
      pushforwardWeight bothZeroSignedProjection
        (pmfRealWeight (zeroWindingPMF 4 1 le_rfl)) := by
  exact pmfRealWeight_map (zeroWindingPMF 4 1 le_rfl) bothZeroSignedProjection

/-- The projected spin at an even face is the original torus spin. -/
lemma projected_spin_of_even {L : ℕ} [NeZero L]
    (a : ZeroWindingState L) (v : Vertex L)
    (hv : EvenFace (vertexRep L v)) :
    (bothZeroSignedProjection a).1.1 v = torusSpin (includeZeroWinding a).1 v := by
  simp [bothZeroSignedProjection, toProjectedSignedState, toSpinState,
    evenSpinRepresentative, hv]

/-- A nonzero square-ice atom uses the full even-agreement auxiliary set. -/
lemma auxiliary_eq_evenAgreements_of_pmfRealWeight_ne_zero
    (a : ZeroWindingState 4)
    (ha : pmfRealWeight (zeroWindingPMF 4 1 le_rfl) a ≠ 0) :
    a.2 = evenAgreements a.1.1.1 := by
  by_contra h
  apply ha
  simp [pmfRealWeight, zeroWindingPMF_one_apply, h]

/-- Explicit even diagonal at square `(0,2)`. -/
lemma spinEvenEndpoints_zeroTwo :
    spinEvenEndpoints 4 ((0, 2) : Vertex 4) = ((0, 2), (1, 3)) := by
  norm_num [spinEvenEndpoints, evenDiagonal, vertexRep, vertexMod, EvenFace]
  decide

/-- Positive signed-edge consistency at square `(0,2)` on square-ice support. -/
lemma projected_positive_zeroTwo_of_supported (a : ZeroWindingState 4)
    (hB : a.2 = evenAgreements a.1.1.1)
    (h02 : (bothZeroSignedProjection a).1.1 (0, 2) = true)
    (h13 : (bothZeroSignedProjection a).1.1 (1, 3) = true) :
    (bothZeroSignedProjection a).2.1 (0, 2) = true := by
  have he02 : EvenFace (vertexRep 4 ((0, 2) : Vertex 4)) := by
    norm_num [vertexRep, EvenFace] ; decide
  have he13 : EvenFace (vertexRep 4 ((1, 3) : Vertex 4)) := by
    norm_num [vertexRep, EvenFace] ; decide
  rw [projected_spin_of_even a _ he02] at h02
  rw [projected_spin_of_even a _ he13] at h13
  change decide ((0, 2) ∈ spinSignedOpenEdges
    (torusSpin (includeZeroWinding a).1) a.2 true) = true
  simp only [spinSignedOpenEdges, Finset.mem_filter, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rw [hB]
    apply (mem_evenAgreements_iff_torusSpin (by decide) (includeZeroWinding a).1
      ((0, 2) : Vertex 4)).mpr
    change torusSpin (includeZeroWinding a).1 (spinEvenEndpoints 4 (0, 2)).1 =
      torusSpin (includeZeroWinding a).1 (spinEvenEndpoints 4 (0, 2)).2
    rw [spinEvenEndpoints_zeroTwo, h02, h13]
  · rw [spinEvenEndpoints_zeroTwo]
    exact ⟨h02, h13⟩

/-- Negative signed-edge consistency at square `(0,2)` on square-ice support. -/
lemma projected_negative_zeroTwo_of_supported (a : ZeroWindingState 4)
    (hB : a.2 = evenAgreements a.1.1.1)
    (h02 : (bothZeroSignedProjection a).1.1 (0, 2) = false)
    (h13 : (bothZeroSignedProjection a).1.1 (1, 3) = false) :
    (bothZeroSignedProjection a).2.2 (0, 2) = true := by
  have he02 : EvenFace (vertexRep 4 ((0, 2) : Vertex 4)) := by
    norm_num [vertexRep, EvenFace] ; decide
  have he13 : EvenFace (vertexRep 4 ((1, 3) : Vertex 4)) := by
    norm_num [vertexRep, EvenFace] ; decide
  rw [projected_spin_of_even a _ he02] at h02
  rw [projected_spin_of_even a _ he13] at h13
  change decide ((0, 2) ∈ spinSignedOpenEdges
    (torusSpin (includeZeroWinding a).1) a.2 false) = true
  simp only [spinSignedOpenEdges, Finset.mem_filter, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rw [hB]
    apply (mem_evenAgreements_iff_torusSpin (by decide) (includeZeroWinding a).1
      ((0, 2) : Vertex 4)).mpr
    change torusSpin (includeZeroWinding a).1 (spinEvenEndpoints 4 (0, 2)).1 =
      torusSpin (includeZeroWinding a).1 (spinEvenEndpoints 4 (0, 2)).2
    rw [spinEvenEndpoints_zeroTwo, h02, h13]
  · rw [spinEvenEndpoints_zeroTwo]
    exact ⟨h02, h13⟩

/-- The height data for the first explicit state. -/
def firstData : FourData where
  o10 := -1; o30 := -1; o01 := -1; o21 := -1
  o03 := -1; o23 := -1; o12 := -1; o32 := -1
  e00 := 0; e20 := 0; e02 := 0; e22 := -2
  e11 := 0; e31 := 0; e13 := -2; e33 := -2

/-- The height data for the second explicit state. -/
def secondData : FourData where
  o10 := -1; o30 := -1; o01 := -1; o21 := -1
  o03 := -1; o23 := -1; o12 := -1; o32 := -1
  e00 := 0; e20 := 0; e02 := 0; e22 := 0
  e11 := 0; e31 := 0; e13 := -2; e33 := 0

lemma firstData_valid : Valid firstData := by
  apply valid_of_allCenters
  norm_num [AllCentersValid, centerValid, firstData]

lemma secondData_valid : Valid secondData := by
  apply valid_of_allCenters
  norm_num [AllCentersValid, centerValid, secondData]

/-- First explicit periodic height. -/
def firstHeight : TorusHeight 4 := height firstData firstData_valid

/-- Second explicit periodic height. -/
def secondHeight : TorusHeight 4 := height secondData secondData_valid

/-- First actual both-zero environment. -/
noncomputable def firstEnv : ZeroWindingEnvironment 4 :=
  zeroWindingEnvironmentOfHeight 4 firstHeight

/-- Second actual both-zero environment. -/
noncomputable def secondEnv : ZeroWindingEnvironment 4 :=
  zeroWindingEnvironmentOfHeight 4 secondHeight

/-- The first state uses gauge `2`; the second uses gauge `0`. -/
noncomputable def firstState : ZeroWindingState 4 :=
  ((firstEnv, true), evenAgreements firstEnv.1)

/-- The second square-ice state. -/
noncomputable def secondState : ZeroWindingState 4 :=
  ((secondEnv, false), evenAgreements secondEnv.1)

/-- Normalized lift of an environment constructed from a periodic height. -/
lemma normalizedHeight_environmentOfHeight (h : TorusHeight 4) :
    normalizedHeight (periodicLift (zeroWindingEnvironmentOfHeight 4 h).1) = h.1.1 := by
  have hh := congrArg (fun k : TorusHeight 4 => k.1.1)
    (zeroWindingHeight_environmentOfHeight 4 h)
  exact hh

/-- Gauge height on an environment constructed from a periodic height. -/
lemma gaugeHeight_environmentOfHeight (h : TorusHeight 4) (g : Bool) :
    gaugeHeight (ofZeroWinding (zeroWindingEnvironmentOfHeight 4 h), g) =
      fun x => h.1.1 x + twoGaugeOffset g := by
  funext x
  change normalizedHeight (periodicLift (zeroWindingEnvironmentOfHeight 4 h).1) x +
    twoGaugeOffset g = h.1.1 x + twoGaugeOffset g
  rw [normalizedHeight_environmentOfHeight]

/-- Spin evaluation on an environment constructed from a periodic height. -/
lemma torusSpin_environmentOfHeight (h : TorusHeight 4) (g : Bool) (v : Vertex 4) :
    torusSpin (ofZeroWinding (zeroWindingEnvironmentOfHeight 4 h), g) v =
      decide (faceSpin (fun x => h.1.1 x + twoGaugeOffset g) (vertexRep 4 v) = 1) := by
  simp [torusSpin, gaugeHeight_environmentOfHeight]

lemma first_spin02 : (bothZeroSignedProjection firstState).1.1 (0, 2) = false := by
  rw [projected_spin_of_even firstState]
  · change torusSpin (ofZeroWinding (zeroWindingEnvironmentOfHeight 4 firstHeight), true)
      _ = false
    rw [torusSpin_environmentOfHeight]
    norm_num [firstHeight, height_apply, firstData, value, vertexRep, faceSpin,
      evenSpin, signPow, twoGaugeOffset, EvenFace] ; decide
  · norm_num [vertexRep, EvenFace] ; decide

lemma first_spin13 : (bothZeroSignedProjection firstState).1.1 (1, 3) = true := by
  rw [projected_spin_of_even firstState]
  · change torusSpin (ofZeroWinding (zeroWindingEnvironmentOfHeight 4 firstHeight), true)
      _ = true
    rw [torusSpin_environmentOfHeight]
    norm_num [firstHeight, height_apply, firstData, value, vertexRep, faceSpin,
      evenSpin, signPow, twoGaugeOffset, EvenFace] ; decide
  · norm_num [vertexRep, EvenFace] ; decide

lemma second_spin02 : (bothZeroSignedProjection secondState).1.1 (0, 2) = true := by
  rw [projected_spin_of_even secondState]
  · change torusSpin (ofZeroWinding (zeroWindingEnvironmentOfHeight 4 secondHeight), false)
      _ = _
    rw [torusSpin_environmentOfHeight]
    norm_num [secondHeight, height_apply, secondData, value, vertexRep, faceSpin,
      evenSpin, signPow, twoGaugeOffset, EvenFace] ; decide
  · norm_num [vertexRep, EvenFace] ; decide

lemma second_spin13 : (bothZeroSignedProjection secondState).1.1 (1, 3) = false := by
  rw [projected_spin_of_even secondState]
  · change torusSpin (ofZeroWinding (zeroWindingEnvironmentOfHeight 4 secondHeight), false)
      _ = _
    rw [torusSpin_environmentOfHeight]
    norm_num [secondHeight, height_apply, secondData, value, vertexRep, faceSpin,
      evenSpin, signPow, twoGaugeOffset, EvenFace] ; decide
  · norm_num [vertexRep, EvenFace] ; decide

end

end SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedBothZeroFourPointObstruction


namespace SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedBothZeroFourPointObstruction

open InfiniteVolume
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedSignedLaw
open SquareIce.TorusLimit.DKKLMAuxiliary.Lemma18_5Transport
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData

noncomputable section

local instance zeroWindingFourNonemptyContinuation : Nonempty (ZeroWindingEnvironment 4) :=
  zeroWindingEnvironment_nonempty 1

/-- Explicit even diagonal at square `(2,2)`. -/
lemma spinEvenEndpoints_twoTwo :
    spinEvenEndpoints 4 ((2, 2) : Vertex 4) = ((2, 2), (3, 3)) := by
  norm_num [spinEvenEndpoints, evenDiagonal, vertexRep, vertexMod, EvenFace]

/-- Positive signed-edge consistency at square `(2,2)` on square-ice support. -/
lemma projected_positive_twoTwo_of_supported (a : ZeroWindingState 4)
    (hB : a.2 = evenAgreements a.1.1.1)
    (h22 : (bothZeroSignedProjection a).1.1 (2, 2) = true)
    (h33 : (bothZeroSignedProjection a).1.1 (3, 3) = true) :
    (bothZeroSignedProjection a).2.1 (2, 2) = true := by
  have he22 : EvenFace (vertexRep 4 ((2, 2) : Vertex 4)) := by
    norm_num [vertexRep, EvenFace]
  have he33 : EvenFace (vertexRep 4 ((3, 3) : Vertex 4)) := by
    norm_num [vertexRep, EvenFace]
  rw [projected_spin_of_even a _ he22] at h22
  rw [projected_spin_of_even a _ he33] at h33
  change decide ((2, 2) ∈ spinSignedOpenEdges
    (torusSpin (includeZeroWinding a).1) a.2 true) = true
  simp only [spinSignedOpenEdges, Finset.mem_filter, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rw [hB]
    apply (mem_evenAgreements_iff_torusSpin (by decide) (includeZeroWinding a).1
      ((2, 2) : Vertex 4)).mpr
    change torusSpin (includeZeroWinding a).1 (spinEvenEndpoints 4 (2, 2)).1 =
      torusSpin (includeZeroWinding a).1 (spinEvenEndpoints 4 (2, 2)).2
    rw [spinEvenEndpoints_twoTwo, h22, h33]
  · rw [spinEvenEndpoints_twoTwo]
    exact ⟨h22, h33⟩

/-- No signed edge can occur at `(0,2)` when its endpoint spins differ. -/
lemma projected_signed_zeroTwo_eq_false_of_spin_ne (a : ZeroWindingState 4)
    (hne : (bothZeroSignedProjection a).1.1 (0, 2) ≠
      (bothZeroSignedProjection a).1.1 (1, 3)) :
    (bothZeroSignedProjection a).2.1 (0, 2) = false ∧
      (bothZeroSignedProjection a).2.2 (0, 2) = false := by
  have he02 : EvenFace (vertexRep 4 ((0, 2) : Vertex 4)) := by
    norm_num [vertexRep, EvenFace] ; decide
  have he13 : EvenFace (vertexRep 4 ((1, 3) : Vertex 4)) := by
    norm_num [vertexRep, EvenFace] ; decide
  rw [projected_spin_of_even a _ he02, projected_spin_of_even a _ he13] at hne
  constructor
  · change decide ((0, 2) ∈ spinSignedOpenEdges
      (torusSpin (includeZeroWinding a).1) a.2 true) = false
    simp only [decide_eq_false_iff_not]
    intro hm
    have hs := (Finset.mem_filter.mp hm).2
    rw [spinEvenEndpoints_zeroTwo] at hs
    exact hne (hs.1.trans hs.2.symm)
  · change decide ((0, 2) ∈ spinSignedOpenEdges
      (torusSpin (includeZeroWinding a).1) a.2 false) = false
    simp only [decide_eq_false_iff_not]
    intro hm
    have hs := (Finset.mem_filter.mp hm).2
    rw [spinEvenEndpoints_zeroTwo] at hs
    exact hne (hs.1.trans hs.2.symm)

lemma first_spin22 : (bothZeroSignedProjection firstState).1.1 (2, 2) = true := by
  rw [projected_spin_of_even firstState]
  · change torusSpin (ofZeroWinding (zeroWindingEnvironmentOfHeight 4 firstHeight), true)
      _ = true
    rw [torusSpin_environmentOfHeight]
    norm_num [firstHeight, height_apply, firstData, value, vertexRep, faceSpin,
      evenSpin, signPow, twoGaugeOffset, EvenFace] ; decide
  · norm_num [vertexRep, EvenFace]

lemma first_spin33 : (bothZeroSignedProjection firstState).1.1 (3, 3) = true := by
  rw [projected_spin_of_even firstState]
  · change torusSpin (ofZeroWinding (zeroWindingEnvironmentOfHeight 4 firstHeight), true)
      _ = true
    rw [torusSpin_environmentOfHeight]
    norm_num [firstHeight, height_apply, firstData, value, vertexRep, faceSpin,
      evenSpin, signPow, twoGaugeOffset, EvenFace] ; decide
  · norm_num [vertexRep, EvenFace]

lemma second_spin22 : (bothZeroSignedProjection secondState).1.1 (2, 2) = true := by
  rw [projected_spin_of_even secondState]
  · change torusSpin (ofZeroWinding (zeroWindingEnvironmentOfHeight 4 secondHeight), false)
      _ = true
    rw [torusSpin_environmentOfHeight]
    norm_num [secondHeight, height_apply, secondData, value, vertexRep, faceSpin,
      evenSpin, signPow, twoGaugeOffset, EvenFace] ; decide
  · norm_num [vertexRep, EvenFace]

lemma second_spin33 : (bothZeroSignedProjection secondState).1.1 (3, 3) = true := by
  rw [projected_spin_of_even secondState]
  · change torusSpin (ofZeroWinding (zeroWindingEnvironmentOfHeight 4 secondHeight), false)
      _ = true
    rw [torusSpin_environmentOfHeight]
    norm_num [secondHeight, height_apply, secondData, value, vertexRep, faceSpin,
      evenSpin, signPow, twoGaugeOffset, EvenFace] ; decide
  · norm_num [vertexRep, EvenFace]

lemma first_signed_zeroTwo :
    (bothZeroSignedProjection firstState).2.1 (0, 2) = false ∧
      (bothZeroSignedProjection firstState).2.2 (0, 2) = false := by
  apply projected_signed_zeroTwo_eq_false_of_spin_ne
  rw [first_spin02, first_spin13]
  decide

lemma second_signed_zeroTwo :
    (bothZeroSignedProjection secondState).2.1 (0, 2) = false ∧
      (bothZeroSignedProjection secondState).2.2 (0, 2) = false := by
  apply projected_signed_zeroTwo_eq_false_of_spin_ne
  rw [second_spin02, second_spin13]
  decide

lemma first_positive_twoTwo :
    (bothZeroSignedProjection firstState).2.1 (2, 2) = true :=
  projected_positive_twoTwo_of_supported firstState rfl first_spin22 first_spin33

lemma second_positive_twoTwo :
    (bothZeroSignedProjection secondState).2.1 (2, 2) = true :=
  projected_positive_twoTwo_of_supported secondState rfl second_spin22 second_spin33

/-- Positivity of the two explicit square-ice source atoms. -/
lemma firstState_pmfRealWeight_pos :
    0 < pmfRealWeight (zeroWindingPMF 4 1 le_rfl) firstState := by
  norm_num [pmfRealWeight, zeroWindingPMF_one_apply, firstState,
    TorusLimit.NativeFourTorusFlatSectorFloor.card_zeroWinding_four]

lemma secondState_pmfRealWeight_pos :
    0 < pmfRealWeight (zeroWindingPMF 4 1 le_rfl) secondState := by
  norm_num [pmfRealWeight, zeroWindingPMF_one_apply, secondState,
    TorusLimit.NativeFourTorusFlatSectorFloor.card_zeroWinding_four]

/-- A source atom makes its projected image an atom of positive mass. -/
lemma projected_pmfRealWeight_pos_of_source_pos (a : ZeroWindingState 4)
    (ha : 0 < pmfRealWeight (zeroWindingPMF 4 1 le_rfl) a) :
    0 < pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl)
      (bothZeroSignedProjection a) := by
  rw [pmfRealWeight_projectedBothZeroPMF]
  unfold pushforwardWeight
  apply Finset.sum_pos'
  · intro b _hb
    by_cases h : bothZeroSignedProjection b = bothZeroSignedProjection a
    · simp [h, pmfRealWeight]
    · simp [h]
  · exact ⟨a, Finset.mem_univ a, by simpa using ha⟩

lemma first_projected_weight_pos :
    0 < pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl)
      (bothZeroSignedProjection firstState) :=
  projected_pmfRealWeight_pos_of_source_pos firstState firstState_pmfRealWeight_pos

lemma second_projected_weight_pos :
    0 < pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl)
      (bothZeroSignedProjection secondState) :=
  projected_pmfRealWeight_pos_of_source_pos secondState secondState_pmfRealWeight_pos

/-- A projected atom vanishes when every source in its fibre vanishes. -/
lemma projected_pmfRealWeight_eq_zero_of_sources (z : ProjectedSignedState 4)
    (hz : ∀ a : ZeroWindingState 4, bothZeroSignedProjection a = z →
      pmfRealWeight (zeroWindingPMF 4 1 le_rfl) a = 0) :
    pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) z = 0 := by
  rw [pmfRealWeight_projectedBothZeroPMF]
  unfold pushforwardWeight
  apply Finset.sum_eq_zero
  intro a _ha
  by_cases h : bothZeroSignedProjection a = z
  · simpa [h] using hz a h
  · simp [h]

/-- The meet of the two explicit projected atoms has zero mass. -/
lemma first_inf_second_projected_weight_zero :
    pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl)
      (bothZeroSignedProjection firstState ⊓ bothZeroSignedProjection secondState) = 0 := by
  apply projected_pmfRealWeight_eq_zero_of_sources
  intro a ha
  by_contra hw
  have hB := auxiliary_eq_evenAgreements_of_pmfRealWeight_ne_zero a hw
  have h02 : (bothZeroSignedProjection a).1.1 (0, 2) = false := by
    rw [ha]
    change (bothZeroSignedProjection firstState).1.1 (0, 2) ⊓
      (bothZeroSignedProjection secondState).1.1 (0, 2) = false
    rw [first_spin02, second_spin02]
    decide
  have h13 : (bothZeroSignedProjection a).1.1 (1, 3) = false := by
    rw [ha]
    change (bothZeroSignedProjection firstState).1.1 (1, 3) ⊓
      (bothZeroSignedProjection secondState).1.1 (1, 3) = false
    rw [first_spin13, second_spin13]
    decide
  have hn := projected_negative_zeroTwo_of_supported a hB h02 h13
  rw [ha] at hn
  change (bothZeroSignedProjection firstState).2.2 (0, 2) ⊔
    (bothZeroSignedProjection secondState).2.2 (0, 2) = true at hn
  rw [first_signed_zeroTwo.2, second_signed_zeroTwo.2] at hn
  contradiction

/-- The join of the two explicit projected atoms has zero mass. -/
lemma first_sup_second_projected_weight_zero :
    pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl)
      (bothZeroSignedProjection firstState ⊔ bothZeroSignedProjection secondState) = 0 := by
  apply projected_pmfRealWeight_eq_zero_of_sources
  intro a ha
  by_contra hw
  have hB := auxiliary_eq_evenAgreements_of_pmfRealWeight_ne_zero a hw
  have h02 : (bothZeroSignedProjection a).1.1 (0, 2) = true := by
    rw [ha]
    change (bothZeroSignedProjection firstState).1.1 (0, 2) ⊔
      (bothZeroSignedProjection secondState).1.1 (0, 2) = true
    rw [first_spin02, second_spin02]
    decide
  have h13 : (bothZeroSignedProjection a).1.1 (1, 3) = true := by
    rw [ha]
    change (bothZeroSignedProjection firstState).1.1 (1, 3) ⊔
      (bothZeroSignedProjection secondState).1.1 (1, 3) = true
    rw [first_spin13, second_spin13]
    decide
  have hp := projected_positive_zeroTwo_of_supported a hB h02 h13
  rw [ha] at hp
  change (bothZeroSignedProjection firstState).2.1 (0, 2) ⊔
    (bothZeroSignedProjection secondState).2.1 (0, 2) = true at hp
  rw [first_signed_zeroTwo.1, second_signed_zeroTwo.1] at hp
  contradiction

/-- The exact summed projected four-point condition fails at square ice. -/
theorem projectedBothZeroPMF_fourPoint_fails :
    ¬ (pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl)
          (bothZeroSignedProjection firstState) *
        pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl)
          (bothZeroSignedProjection secondState) ≤
      pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl)
          (bothZeroSignedProjection firstState ⊓ bothZeroSignedProjection secondState) *
        pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl)
          (bothZeroSignedProjection firstState ⊔ bothZeroSignedProjection secondState)) := by
  rw [first_inf_second_projected_weight_zero, first_sup_second_projected_weight_zero]
  simp only [zero_mul]
  exact not_le_of_gt (mul_pos first_projected_weight_pos second_projected_weight_pos)

/-- Conditioning on the common positive edge at `(2,2)` does not repair it. -/
theorem projectedBothZeroPMF_fourPoint_fails_on_positiveTwoTwo_cylinder :
    ¬ (∀ a ∈ {z : ProjectedSignedState 4 | z.2.1 (2, 2) = true},
      ∀ b ∈ {z : ProjectedSignedState 4 | z.2.1 (2, 2) = true},
      pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) a *
        pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) b ≤
      pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) (a ⊓ b) *
        pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) (a ⊔ b)) := by
  intro h
  apply projectedBothZeroPMF_fourPoint_fails
  exact h _ first_positive_twoTwo _ second_positive_twoTwo

end

end SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedBothZeroFourPointObstruction
