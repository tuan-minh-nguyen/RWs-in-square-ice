import SquareIce.TorusLimit.DKKLMPlaneExteriorClopen
import SquareIce.TorusLimit.DKKLMRectangleExteriorFiniteEnergyClient
import SquareIce.Probability.BoundedCovariantFiniteRangeBridgeClient

set_option autoImplicit false
set_option warningAsError true

/-!
# Charged finite-coordinate plane exterior client

The conditioning event observes only `(24,16)` and `(28,16)`, outside the
`1/5` buffer of the existing east rectangle at `(16,16)`.  It accepts the
three patterns in which at least one spin is positive; the all-negative
pattern is excluded.  Either a state or its gauge flip is accepted.  Since
E8 weights do not depend on the Boolean gauge, the conditioning mass is at
least `1/2` at every period.  The target is the one-spin all-plus event at
`(18,16)`, which is disjoint from the observed residues at periods at least
`32`.

Compactness yields an actual weak cluster of the increasing even-period E8
plane laws with positive limiting denominator and the exact one-site bound
`1/32`.  The event is not a complete exterior fibre, and the cluster is not
identified with the intended full-plane DKKLM law or with raw unrestricted
square-torus clusters.

A separate explicit sample with height `|x|+|y|` proves that the carrier and
this exterior cell include a genuinely nonperiodic square-ice configuration.
It is nonvacuity for the definition, not a measure assertion about the E8
cluster.
-/

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open SquareIce.UnpinnedDKKLM.FullPlaneConditional
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior.Client
open SquareIce.ComponentBandBridge

noncomputable section

/-- The two exterior coordinates, not a complete canonical exterior fibre. -/
noncomputable def chargedCoordinates : Finset Lattice := {negativeFace, positiveFace}

lemma negative_mem_chargedCoordinates : negativeFace ∈ chargedCoordinates := by
  simp [chargedCoordinates]

lemma positive_mem_chargedCoordinates : positiveFace ∈ chargedCoordinates := by
  simp [chargedCoordinates]

lemma targetFace_mem_chargedTarget : targetFace ∈ ({targetFace} : Finset Lattice) := by
  simp

/-- Three exact cells: every pattern except the all-negative one. -/
def chargedPatterns : Set (chargedCoordinates → Bool) :=
  {ξ | ξ ⟨negativeFace, negative_mem_chargedCoordinates⟩ = true ∨
    ξ ⟨positiveFace, positive_mem_chargedCoordinates⟩ = true}

/-- The actual plane conditioning event and one-site all-plus target. -/
def chargedEvent : Set PlaneSpinState := planePatternEvent chargedCoordinates chargedPatterns

def chargedTargetEvent : Set PlaneSpinState := planeAllPlusEvent {targetFace}

lemma chargedPatterns_allFalse_notMem :
    (fun _ => false) ∉ chargedPatterns := by
  simp [chargedPatterns]

/-- A flat square-ice environment in the opposite gauge has all-negative
spins, so the disjunction is not universal. -/
noncomputable def allNegativeSample : PlaneSpinState :=
  (SquareIce.arrowOfHeight flatOddHeight flatOddHeight_oneLipschitz, true)

lemma normalizedHeight_allNegativeSample :
    normalizedHeight allNegativeSample.1 = flatOddHeight := by
  symm
  apply normalizedHeight_unique (by norm_num [flatOddHeight_apply, EvenFace])
  change HeightRep (SquareIce.arrowOfHeight flatOddHeight flatOddHeight_oneLipschitz)
    flatOddHeight
  exact SquareIce.arrowOfHeight_rep _ _

lemma planeSpin_allNegativeSample {z : Lattice} (hz : EvenFace z) :
    planeSpin allNegativeSample z = false := by
  have hh : planeHeight allNegativeSample z = 2 := by
    change normalizedHeight allNegativeSample.1 z + twoGaugeOffset true = 2
    rw [normalizedHeight_allNegativeSample]
    norm_num [flatOddHeight_apply, hz, twoGaugeOffset]
  norm_num [planeSpin, hh, evenSpin, signPow]

lemma allNegativeSample_notMem_chargedEvent : allNegativeSample ∉ chargedEvent := by
  intro h
  rcases h with hn | hp
  · change planeSpin allNegativeSample negativeFace = true at hn
    rw [planeSpin_allNegativeSample negativeFace_even] at hn
    contradiction
  · change planeSpin allNegativeSample positiveFace = true at hp
    rw [planeSpin_allNegativeSample positiveFace_even] at hp
    contradiction

lemma chargedEvent_ne_univ : chargedEvent ≠ Set.univ := by
  intro h
  exact allNegativeSample_notMem_chargedEvent (by rw [h]; exact Set.mem_univ _)

/-- Flip the retained DKKLM gauge without changing the arrows. -/
def planeGaugeFlip : PlaneSpinState → PlaneSpinState := fun s => (s.1, !s.2)

lemma planeGaugeFlip_involutive : Function.Involutive planeGaugeFlip := by
  rintro ⟨ω, g⟩
  cases g <;> rfl

lemma continuous_planeGaugeFlip : Continuous planeGaugeFlip := by
  have hg : Continuous (fun g : Bool => !g) := continuous_of_discreteTopology
  exact continuous_fst.prodMk (hg.comp continuous_snd)

lemma evenSpin_planeGaugeFlip (s : PlaneSpinState) (z : Lattice) :
    evenSpin (planeHeight (planeGaugeFlip s)) z = -evenSpin (planeHeight s) z := by
  rcases s with ⟨ω, g⟩
  cases g <;>
    unfold planeGaugeFlip SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.planeHeight
      SquareIce.TorusLimit.twoGaugeOffset <;>
    simp [evenSpin_add_two]

lemma planeSpin_planeGaugeFlip (s : PlaneSpinState) (z : Lattice) :
    planeSpin (planeGaugeFlip s) z = !planeSpin s z := by
  have hf := evenSpin_planeGaugeFlip s z
  have h₁ := evenSpin_eq_if_planeSpin s z
  have h₂ := evenSpin_eq_if_planeSpin (planeGaugeFlip s) z
  cases hs : planeSpin s z <;> cases ht : planeSpin (planeGaugeFlip s) z <;>
    simp_all

lemma mem_chargedEvent_or_gaugeFlip (s : PlaneSpinState) :
    s ∈ chargedEvent ∨ planeGaugeFlip s ∈ chargedEvent := by
  by_cases hn : planeSpin s negativeFace = true
  · exact Or.inl (Or.inl hn)
  · right
    exact Or.inl (by
      change planeSpin (planeGaugeFlip s) negativeFace = true
      rw [planeSpin_planeGaugeFlip]
      cases h : planeSpin s negativeFace <;> simp_all)

/-- Gauge flip on the original finite E8 carrier. -/
def stateGaugeFlip {L : ℕ} : State L → State L :=
  fun a => ((a.1.1, !a.1.2), a.2)

lemma stateGaugeFlip_involutive {L : ℕ} : Function.Involutive (stateGaugeFlip (L := L)) := by
  rintro ⟨⟨ω, g⟩, B⟩
  cases g <;> rfl

/-- The same flip as an equivalence for outer-measure reindexing. -/
def stateGaugeFlipEquiv {L : ℕ} : State L ≃ State L where
  toFun := stateGaugeFlip
  invFun := stateGaugeFlip
  left_inv := stateGaugeFlip_involutive
  right_inv := stateGaugeFlip_involutive

lemma stateWeight_stateGaugeFlip {L : ℕ} [NeZero L] (c : ℝ≥0) (a : State L) :
    stateWeight c (stateGaugeFlip a) = stateWeight c a := rfl

lemma e8PMF_stateGaugeFlip {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) (a : State L) :
    e8PMF L c hc (stateGaugeFlip a) = e8PMF L c hc a := by
  rw [e8PMF_apply, e8PMF_apply, stateWeight_stateGaugeFlip]

/-- The exact original E8 measure is gauge invariant at every `c ≥ 1`. -/
theorem measurePreserving_stateGaugeFlip {L : ℕ} [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (c : ℝ≥0) (hc : 1 ≤ c) :
    MeasurePreserving stateGaugeFlip (e8PMF L c hc).toMeasure
      (e8PMF L c hc).toMeasure := by
  refine ⟨Measurable.of_discrete, ?_⟩
  ext A hA
  rw [Measure.map_apply Measurable.of_discrete hA,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
    PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  calc
    (∑' a, (stateGaugeFlip ⁻¹' A).indicator (e8PMF L c hc) a) =
        ∑' a, A.indicator (e8PMF L c hc) (stateGaugeFlip a) := by
      apply tsum_congr
      intro a
      by_cases ha : stateGaugeFlip a ∈ A <;>
        simp [Set.indicator, ha, e8PMF_stateGaugeFlip]
    _ = ∑' a, A.indicator (e8PMF L c hc) a := stateGaugeFlipEquiv.tsum_eq _

/-- Plane gauge flip commutes with the periodic representative. -/
lemma planeGaugeFlip_planeOfState {L : ℕ} [NeZero L] (a : State L) :
    planeGaugeFlip (planeOfState a) = planeOfState (stateGaugeFlip a) := rfl

/-- The pushed-forward plane E8 law retains the exact gauge symmetry. -/
theorem measurePreserving_planeGaugeFlip_e8Plane {L : ℕ} [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (c : ℝ≥0) (hc : 1 ≤ c) :
    MeasurePreserving planeGaugeFlip (e8PlaneProbability L c hc : Measure PlaneSpinState)
      (e8PlaneProbability L c hc : Measure PlaneSpinState) := by
  refine ⟨continuous_planeGaugeFlip.measurable, ?_⟩
  change Measure.map planeGaugeFlip (e8PlanePMF L c hc).toMeasure =
    (e8PlanePMF L c hc).toMeasure
  calc
    Measure.map planeGaugeFlip (e8PlanePMF L c hc).toMeasure =
        Measure.map (planeGaugeFlip ∘ planeOfState) (e8PMF L c hc).toMeasure := by
      rw [e8PlanePMF, ← PMF.toMeasure_map planeOfState (e8PMF L c hc) Measurable.of_discrete,
        Measure.map_map continuous_planeGaugeFlip.measurable Measurable.of_discrete]
    _ = Measure.map (planeOfState ∘ stateGaugeFlip) (e8PMF L c hc).toMeasure := by
      congr 1
    _ = Measure.map planeOfState (Measure.map stateGaugeFlip (e8PMF L c hc).toMeasure) :=
      (Measure.map_map Measurable.of_discrete Measurable.of_discrete).symm
    _ = Measure.map planeOfState (e8PMF L c hc).toMeasure := by
      rw [(measurePreserving_stateGaugeFlip c hc).2]
    _ = (e8PlanePMF L c hc).toMeasure :=
      PMF.toMeasure_map planeOfState (e8PMF L c hc) Measurable.of_discrete

/-- Any gauge-invariant plane law gives the three-cell event mass at least
one half. -/
theorem one_half_le_measureReal_chargedEvent {μ : Measure PlaneSpinState}
    [IsProbabilityMeasure μ] (hflip : MeasurePreserving planeGaugeFlip μ μ) :
    (1 : ℝ) / 2 ≤ μ.real chargedEvent := by
  have hmeas : MeasurableSet chargedEvent := by
    exact isClopen_planePatternEvent chargedCoordinates chargedPatterns |>.1.measurableSet
  have hpre : μ.real (planeGaugeFlip ⁻¹' chargedEvent) = μ.real chargedEvent := by
    rw [Measure.real, Measure.real, hflip.measure_preimage hmeas.nullMeasurableSet]
  have hcover : chargedEvent ∪ planeGaugeFlip ⁻¹' chargedEvent = Set.univ := by
    apply Set.eq_univ_of_forall
    exact mem_chargedEvent_or_gaugeFlip
  have hsum := measureReal_union_le (μ := μ) chargedEvent (planeGaugeFlip ⁻¹' chargedEvent)
  rw [hcover, probReal_univ, hpre] at hsum
  linarith

/-- The increasing positive-even E8 plane sequence used below. -/
noncomputable def e8Sequence (k : ℕ) : ProbabilityMeasure PlaneSpinState :=
  e8PlaneProbability (2 * (k + 1)) 1 le_rfl

lemma one_half_le_e8Sequence_chargedEvent (k : ℕ) :
    (1 : ℝ) / 2 ≤ (e8Sequence k : Measure PlaneSpinState).real chargedEvent := by
  exact one_half_le_measureReal_chargedEvent (measurePreserving_planeGaugeFlip_e8Plane 1 le_rfl)

lemma e8_residue_denominator_pos {L : ℕ} [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) :
    0 < (e8PMF L 1 le_rfl).toMeasure.real
      (residueEvent (planeResidues L chargedCoordinates)
        (compatibleResiduePatterns L chargedCoordinates chargedPatterns)) := by
  rw [planeOfState_preimage_residueEvent hL chargedCoordinates
    (by
      intro z hz
      simp only [chargedCoordinates, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact negativeFace_even
      · exact positiveFace_even)
    chargedPatterns]
  change 0 < (e8PMF L 1 le_rfl).toMeasure.real (planeOfState ⁻¹' chargedEvent)
  have hfloor := one_half_le_measureReal_chargedEvent
    (μ := (e8PlaneProbability L 1 le_rfl : Measure PlaneSpinState))
    (measurePreserving_planeGaugeFlip_e8Plane 1 le_rfl)
  rw [← e8Plane_measureReal 1 le_rfl chargedEvent
    (isClopen_planePatternEvent chargedCoordinates chargedPatterns).1.measurableSet]
  exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le hfloor

end

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client


namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open SquareIce.UnpinnedDKKLM.FullPlaneConditional
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior.Client
open SquareIce.ComponentBandBridge
open GeometricPartialCircuit ProtectiveFiniteFibre

noncomputable section

lemma chargedCoordinates_even : ∀ z ∈ chargedCoordinates, EvenFace z := by
  intro z hz
  simp only [chargedCoordinates, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact negativeFace_even
  · exact positiveFace_even

lemma chargedTarget_even : ∀ z ∈ ({targetFace} : Finset Lattice), EvenFace z := by
  intro z hz
  rw [Finset.mem_singleton.mp hz]
  exact targetFace_even

lemma chargedCoordinates_exterior :
    ∀ z ∈ chargedCoordinates, z ∈ rectangleExteriorSupport finiteSeed 1 0 := by
  intro z hz
  simp only [chargedCoordinates, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact negativeFace_mem_rectangleExteriorSupport
  · exact positiveFace_mem_rectangleExteriorSupport

/-- The three-cell conditioning event is in the literal exterior sigma field. -/
theorem measurableSet_chargedEvent_exterior :
    MeasurableSet[rectangleExteriorSigma planeHeight finiteSeed 1 0] chargedEvent := by
  exact measurableSet_planePatternEvent_exterior finiteSeed 1 0 chargedCoordinates
    chargedCoordinates_exterior chargedPatterns

lemma vertexRep_negativeFace_of_large {L : ℕ} [NeZero L] (hL : (32 : ℤ) ≤ L) :
    vertexRep L (vertexMod L negativeFace) = negativeFace := by
  apply DKKLMAuxiliary.vertexRep_vertexMod_of_coords <;> norm_num [negativeFace] <;> omega

lemma vertexRep_positiveFace_of_large {L : ℕ} [NeZero L] (hL : (32 : ℤ) ≤ L) :
    vertexRep L (vertexMod L positiveFace) = positiveFace := by
  apply DKKLMAuxiliary.vertexRep_vertexMod_of_coords <;> norm_num [positiveFace] <;> omega

lemma vertexRep_targetFace_of_large {L : ℕ} [NeZero L] (hL : (32 : ℤ) ≤ L) :
    vertexRep L (vertexMod L targetFace) = targetFace := by
  apply DKKLMAuxiliary.vertexRep_vertexMod_of_coords <;> norm_num [targetFace] <;> omega

/-- At period at least `32`, the observed and target residues are disjoint. -/
lemma chargedResidues_disjoint {L : ℕ} [NeZero L] (hL : (32 : ℤ) ≤ L) :
    Disjoint (planeResidues L chargedCoordinates) (planeResidues L {targetFace}) := by
  apply Finset.disjoint_left.mpr
  intro v hvJ hvS
  obtain ⟨z, hz, hzv⟩ := Finset.mem_image.mp hvJ
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hvS
  have hEq : vertexMod L w = vertexMod L z := hwv.trans hzv.symm
  rw [Finset.mem_singleton.mp hw] at hEq
  simp only [chargedCoordinates, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · have hre := congrArg (vertexRep L) hEq
    rw [vertexRep_targetFace_of_large hL, vertexRep_negativeFace_of_large hL] at hre
    norm_num [targetFace, negativeFace] at hre
  · have hre := congrArg (vertexRep L) hEq
    rw [vertexRep_targetFace_of_large hL, vertexRep_positiveFace_of_large hL] at hre
    norm_num [targetFace, positiveFace] at hre

/-- Every sufficiently large stage has the exact `1/32` normalized estimate. -/
theorem eventually_e8Sequence_charged_ratio :
    ∀ᶠ k in atTop, (1 : ℝ) / 32 ≤
      (e8Sequence k : Measure PlaneSpinState).real
        (chargedEvent ∩ chargedTargetEvent) /
      (e8Sequence k : Measure PlaneSpinState).real chargedEvent := by
  filter_upwards [eventually_ge_atTop 15] with k hk
  have hL : (32 : ℤ) ≤ (2 * (k + 1) : ℕ) := by
    exact_mod_cast (show (32 : ℕ) ≤ 2 * (k + 1) by omega)
  have hmain := inv_mul_le_e8Plane_patternEvent_positiveSpinConditionalProbability
    (L := 2 * (k + 1)) ⟨k + 1, by omega⟩ 1 le_rfl chargedCoordinates {targetFace}
    chargedCoordinates_even chargedTarget_even (chargedResidues_disjoint hL)
    chargedPatterns (e8_residue_denominator_pos ⟨k + 1, by omega⟩)
  norm_num at hmain
  exact hmain

/-- An actual weak cluster with a positive exact denominator and the normalized
one-site estimate. -/
theorem exists_charged_e8Plane_cluster :
    ∃ (π : ProbabilityMeasure PlaneSpinState) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (e8Sequence ∘ φ) atTop (𝓝 π) ∧
      0 < (π : Measure PlaneSpinState).real chargedEvent ∧
      (1 : ℝ) / 32 ≤ (π : Measure PlaneSpinState).real
        (chargedEvent ∩ chargedTargetEvent) /
      (π : Measure PlaneSpinState).real chargedEvent := by
  obtain ⟨π, φ, hφ, hπ⟩ := SeqCompactSpace.tendsto_subseq e8Sequence
  have hK := SquareIce.RaySpinka.LimitCoupling.tendsto_measureReal_of_isClopen hπ
    (isClopen_planePatternEvent chargedCoordinates chargedPatterns)
  have hfloor : ∀ᶠ k in atTop, (1 : ℝ) / 2 ≤
      ((e8Sequence ∘ φ) k : Measure PlaneSpinState).real chargedEvent := by
    exact Filter.Eventually.of_forall (fun k => one_half_le_e8Sequence_chargedEvent (φ k))
  have hpos : 0 < (π : Measure PlaneSpinState).real chargedEvent := by
    exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ge_of_tendsto hK hfloor)
  refine ⟨π, φ, hφ, hπ, hpos, ?_⟩
  apply le_plane_pattern_ratio_of_tendsto hπ chargedCoordinates {targetFace}
    chargedPatterns (1 / 32) (1 / 2) (by norm_num) hfloor
  exact hφ.tendsto_atTop.eventually eventually_e8Sequence_charged_ratio

/-- An explicit one-Lipschitz height which is folded in both coordinate
axis directions. -/
def crossFoldHeight (z : Lattice) : ℤ := |z.1| + |z.2|

lemma crossFoldHeight_oneLipschitz : OneLipschitz crossFoldHeight := by
  intro x y hxy
  rcases hxy with rfl | rfl | rfl | rfl
  · have h := abs_int_add_one_sub_abs x.1
    rw [abs_sub_comm] at h
    simpa [crossFoldHeight] using h
  · have h := abs_int_add_one_sub_abs y.1
    simpa [crossFoldHeight] using h
  · have h := abs_int_add_one_sub_abs x.2
    rw [abs_sub_comm] at h
    simpa [crossFoldHeight] using h
  · have h := abs_int_add_one_sub_abs y.2
    simpa [crossFoldHeight] using h

/-- The actual square-ice environment generated by the doubly folded height. -/
def crossFoldEnvironment : Environment :=
  SquareIce.arrowOfHeight crossFoldHeight crossFoldHeight_oneLipschitz

lemma normalizedHeight_crossFoldEnvironment :
    normalizedHeight crossFoldEnvironment = crossFoldHeight := by
  symm
  apply normalizedHeight_unique (by norm_num [crossFoldHeight])
  exact SquareIce.arrowOfHeight_rep _ _

/-- No nonzero translation fixes this environment. -/
theorem crossFoldEnvironment_not_period (z : Lattice) (hz : z ≠ 0) :
    translate z crossFoldEnvironment ≠ crossFoldEnvironment := by
  intro hper
  have hadd (x : Lattice) : crossFoldHeight (x + z) =
      crossFoldHeight x + crossFoldHeight z := by
    have hh := congrFun (SquareIce.normalizedHeight_translate crossFoldEnvironment z) x
    rw [hper, normalizedHeight_crossFoldEnvironment] at hh
    omega
  have hdiff (x : Lattice) : crossFoldHeight (x + z) - crossFoldHeight x =
      crossFoldHeight z := by
    rw [hadd]
    omega
  have hm := hdiff (-2 * z.1, -2 * z.2)
  have hrewrite : (-2 * z.1, -2 * z.2) + z = (-z.1, -z.2) := by
    apply Prod.ext <;> simp <;> ring
  rw [hrewrite] at hm
  have hneg : crossFoldHeight (-z.1, -z.2) = crossFoldHeight z := by
    simp [crossFoldHeight, abs_neg]
  have htwo : crossFoldHeight (-2 * z.1, -2 * z.2) = 2 * crossFoldHeight z := by
    simp only [crossFoldHeight]
    rw [abs_mul, abs_mul]
    norm_num
    ring
  rw [hneg, htwo] at hm
  have hzero : crossFoldHeight z = 0 := by linarith
  have habs1 : 0 ≤ |z.1| := abs_nonneg _
  have habs2 : 0 ≤ |z.2| := abs_nonneg _
  have hz1 : |z.1| = 0 := by
    change |z.1| + |z.2| = 0 at hzero
    omega
  have hz2 : |z.2| = 0 := by
    change |z.1| + |z.2| = 0 at hzero
    omega
  exact hz (Prod.ext (abs_eq_zero.mp hz1) (abs_eq_zero.mp hz2))

lemma planeSpin_crossFold_positiveFace :
    planeSpin (crossFoldEnvironment, false) positiveFace = true := by
  have hh : planeHeight (crossFoldEnvironment, false) positiveFace = 44 := by
    change normalizedHeight crossFoldEnvironment positiveFace + twoGaugeOffset false = 44
    rw [normalizedHeight_crossFoldEnvironment]
    norm_num [crossFoldHeight, positiveFace, twoGaugeOffset]
  norm_num [planeSpin, hh, evenSpin, signPow]

lemma planeSpin_crossFold_negativeFace :
    planeSpin (crossFoldEnvironment, false) negativeFace = true := by
  have hh : planeHeight (crossFoldEnvironment, false) negativeFace = 40 := by
    change normalizedHeight crossFoldEnvironment negativeFace + twoGaugeOffset false = 40
    rw [normalizedHeight_crossFoldEnvironment]
    norm_num [crossFoldHeight, negativeFace, twoGaugeOffset]
  norm_num [planeSpin, hh, evenSpin, signPow]

/-- The charged clopen exterior cell contains a sample with no nonzero
translation period. -/
theorem exists_nonperiodic_mem_chargedEvent :
    ∃ s ∈ chargedEvent, ∀ z : Lattice, z ≠ 0 → translate z s.1 ≠ s.1 := by
  refine ⟨(crossFoldEnvironment, false), Or.inr planeSpin_crossFold_positiveFace, ?_⟩
  intro z hz
  exact crossFoldEnvironment_not_period z hz

end

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
