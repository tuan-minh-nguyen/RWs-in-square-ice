import SquareIce.TorusLimit.DKKLMGeneralExteriorFiniteEnergy
import SquareIce.Probability.ExternalFiniteCoordinateClopenClient

set_option autoImplicit false
set_option warningAsError true

/-!
# Finite-coordinate plane exterior observations and their weak limits

The sample carrier is `Environment × Bool`: the first component is the actual
square-ice arrow configuration and the second is the DKKLM spin gauge.  The
height is normalized height plus `twoGaugeOffset`; forgetting the gauge would
change the even spins.  A finite observation can select any disjunction of
patterns on finitely many exterior faces.  Its cells are clopen in the product
cylinder topology and measurable for the literal `rectangleExteriorSigma`.

For a finite even period we observe the image of the plane coordinates under
`vertexMod`.  Compatible residue cells form an exact partition of the original
E8 law.  The fixed-reveal finite-energy theorem applies to each cell, including
null cells, and hence to the whole varying disjunction.  These finite identities
are then transported to the plane pushforward and passed to a weak limit with
an explicit positive lower bound on every conditioning denominator.

No full periodic exterior fibre, full-sequence convergence, intended DKKLM
plane law, adaptive path estimate, (332), (333), or large-width estimate is
constructed here.
-/

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open SquareIce.UnpinnedDKKLM.FullPlaneConditional
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior.General

noncomputable section

/-- The full-plane arrow configuration together with its retained DKKLM gauge. -/
abbrev PlaneSpinState := Environment × Bool

/-- The unpinned plane height.  The gauge is part of the carrier and is not
normalized away. -/
def planeHeight (s : PlaneSpinState) : Lattice → ℤ :=
  fun z => normalizedHeight s.1 z + twoGaugeOffset s.2

/-- The canonical periodic plane representative of an original E8 state. -/
def planeOfState {L : ℕ} [NeZero L] (a : State L) : PlaneSpinState :=
  (periodicLift a.1.1.1, a.1.2)

@[simp] lemma planeHeight_planeOfState {L : ℕ} [NeZero L] (a : State L) :
    planeHeight (planeOfState a) = gaugeHeight a.1 := rfl

/-- Positive (`true`) or negative (`false`) even spin at one plane face. -/
noncomputable def planeSpin (s : PlaneSpinState) (z : Lattice) : Bool :=
  decide (evenSpin (planeHeight s) z = 1)

lemma evenSpin_eq_if_planeSpin (s : PlaneSpinState) (z : Lattice) :
    evenSpin (planeHeight s) z = if planeSpin s z then 1 else -1 := by
  rcases evenSpin_eq_or (planeHeight s) z with h | h <;> simp [planeSpin, h]

/-- The raw Boolean even-spin field on all plane coordinates. -/
noncomputable def planeSpinField (s : PlaneSpinState) : Lattice → Bool :=
  fun z => planeSpin s z

/-- Observation on precisely a finite set of plane coordinates. -/
noncomputable def finitePlaneObservation (J : Finset Lattice) (s : PlaneSpinState) :
    J → Bool := fun z => planeSpin s z.1

/-- One exact finite-coordinate plane pattern cell. -/
def planePatternCell (J : Finset Lattice) (ξ : J → Bool) : Set PlaneSpinState :=
  {s | finitePlaneObservation J s = ξ}

/-- A genuine disjunction of finitely many finite-coordinate observations.
The pattern type is finite even though `F` is given as a set. -/
def planePatternEvent (J : Finset Lattice) (F : Set (J → Bool)) :
    Set PlaneSpinState := {s | finitePlaneObservation J s ∈ F}

/-- The all-plus event on a finite plane face set. -/
def planeAllPlusEvent (S : Finset Lattice) : Set PlaneSpinState :=
  {s | ∀ z ∈ S, planeSpin s z = true}

lemma continuous_planeSpin (z : Lattice) : Continuous (fun s : PlaneSpinState => planeSpin s z) := by
  have hg : Continuous (fun g : Bool => twoGaugeOffset g) := continuous_of_discreteTopology
  have hh : Continuous (fun s : PlaneSpinState => planeHeight s z) := by
    exact (continuous_normalizedHeight_int z).comp continuous_fst |>.add
      (hg.comp continuous_snd)
  have hs : Continuous (fun k : ℤ => decide (signPow (k / 2) = 1)) :=
    continuous_of_discreteTopology
  exact hs.comp hh

lemma continuous_planeSpinField : Continuous (planeSpinField : PlaneSpinState → Lattice → Bool) := by
  exact continuous_pi continuous_planeSpin

/-- Exact cells are the finite-coordinate boxes used by the accepted external
clopen lemma. -/
theorem planePatternCell_eq_preimage_pi (J : Finset Lattice) (ξ : J → Bool) :
    planePatternCell J ξ = planeSpinField ⁻¹'
      ((J : Set Lattice).pi (fun z =>
        if hz : z ∈ J then ({ξ ⟨z, hz⟩} : Set Bool) else Set.univ)) := by
  ext s
  simp only [planePatternCell, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi,
    planeSpinField]
  constructor
  · intro h z hz
    have hv : planeSpin s z = ξ ⟨z, hz⟩ := congrFun h ⟨z, hz⟩
    split_ifs with h
    · exact hv
    · exact (h hz).elim
  · intro h
    funext z
    change planeSpin s z.1 = ξ z
    simpa [z.2] using h z.1 z.2

theorem isClopen_planePatternCell (J : Finset Lattice) (ξ : J → Bool) :
    IsClopen (planePatternCell J ξ) := by
  rw [planePatternCell_eq_preimage_pi]
  exact (ProbabilityTheory.isClopen_finset_pi_of_discrete J _).preimage
    continuous_planeSpinField

lemma planePatternEvent_eq_iUnion (J : Finset Lattice) (F : Set (J → Bool)) :
    planePatternEvent J F = ⋃ ξ : {ξ : J → Bool // ξ ∈ F}, planePatternCell J ξ.1 := by
  ext s
  constructor
  · intro hs
    exact Set.mem_iUnion.mpr ⟨⟨finitePlaneObservation J s, hs⟩, rfl⟩
  · intro hs
    obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.mp hs
    change finitePlaneObservation J s ∈ F
    change finitePlaneObservation J s = ξ.1 at hξ
    rw [hξ]
    exact ξ.2

theorem isClopen_planePatternEvent (J : Finset Lattice) (F : Set (J → Bool)) :
    IsClopen (planePatternEvent J F) := by
  rw [planePatternEvent_eq_iUnion]
  exact isClopen_iUnion_of_finite (fun ξ => isClopen_planePatternCell J ξ.1)

lemma planeAllPlusEvent_eq_cell (S : Finset Lattice) :
    planeAllPlusEvent S = planePatternCell S (fun _ => true) := by
  ext s
  simp only [planeAllPlusEvent, planePatternCell, Set.mem_ofPred_eq]
  constructor
  · intro h
    funext z
    exact h z.1 z.2
  · intro h z hz
    exact congrFun h ⟨z, hz⟩

theorem isClopen_planeAllPlusEvent (S : Finset Lattice) :
    IsClopen (planeAllPlusEvent S) := by
  rw [planeAllPlusEvent_eq_cell]
  exact isClopen_planePatternCell S _

/-- A finite exterior cell is measurable for the actual masked-spin sigma
field.  No assertion is made that it is a full exterior fibre. -/
theorem measurableSet_planePatternCell_exterior
    (x : Lattice) (n : ℕ) (d : Fin 4) (J : Finset Lattice)
    (hJ : ∀ z ∈ J, z ∈ rectangleExteriorSupport x n d) (ξ : J → Bool) :
    MeasurableSet[rectangleExteriorSigma planeHeight x n d] (planePatternCell J ξ) := by
  classical
  let C : Set (Lattice → ℤ) := {g | ∀ z (hz : z ∈ J),
    g z = if ξ ⟨z, hz⟩ then 1 else -1}
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨C, ?_, ?_⟩
  · simp only [C, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro z
    apply MeasurableSet.iInter
    intro hz
    exact (measurable_pi_apply z) (measurableSet_singleton _)
  · ext s
    change (rectangleExteriorSpinField planeHeight x n d s ∈ C) ↔
      finitePlaneObservation J s = ξ
    constructor
    · intro hs
      funext z
      have hv := hs z.1 z.2
      simp only [rectangleExteriorSpinField, maskedEvenSpin, if_pos (hJ z.1 z.2)] at hv
      change planeSpin s z.1 = ξ z
      cases hspin : planeSpin s z.1 <;> cases hξ : ξ z <;>
        simp_all [planeSpin]
    · intro hs z hz
      have hv := congrFun hs ⟨z, hz⟩
      change rectangleExteriorSpinField planeHeight x n d s z = _
      simp only [rectangleExteriorSpinField, maskedEvenSpin, if_pos (hJ z hz)]
      change planeSpin s z = ξ ⟨z, hz⟩ at hv
      rw [evenSpin_eq_if_planeSpin, hv]

theorem measurableSet_planePatternEvent_exterior
    (x : Lattice) (n : ℕ) (d : Fin 4) (J : Finset Lattice)
    (hJ : ∀ z ∈ J, z ∈ rectangleExteriorSupport x n d) (F : Set (J → Bool)) :
    MeasurableSet[rectangleExteriorSigma planeHeight x n d] (planePatternEvent J F) := by
  rw [planePatternEvent_eq_iUnion]
  exact MeasurableSet.iUnion (fun ξ => measurableSet_planePatternCell_exterior x n d J hJ ξ.1)

/-- A spin-only reveal on an arbitrary residue set. -/
noncomputable def residueReveal {L : ℕ} [NeZero L] (I : Finset (Vertex L))
    (hI : ∀ v ∈ I, EvenFace (vertexRep L v)) (ξ : I → Bool) : EvenSpinReveal L where
  spinSupport := I
  edgeSupport := ∅
  spinValue := fun v => if hv : v ∈ I then ξ ⟨v, hv⟩ else false
  edgeValue _ := false
  spin_even := hI
  endpoints_mem := by simp

/-- The observation on precisely a finite set of torus residues. -/
noncomputable def residueObservation {L : ℕ} [NeZero L] (I : Finset (Vertex L))
    (a : State L) : I → Bool := fun v => (toSpinState a).1 v.1

/-- One exact residue-pattern cell on the original E8 carrier. -/
def residueCell {L : ℕ} [NeZero L] (I : Finset (Vertex L)) (ξ : I → Bool) :
    Set (State L) := {a | residueObservation I a = ξ}

/-- A finite disjunction of residue observations. -/
def residueEvent {L : ℕ} [NeZero L] (I : Finset (Vertex L)) (F : Set (I → Bool)) :
    Set (State L) := {a | residueObservation I a ∈ F}

lemma residueCell_eq_preimage_reveal {L : ℕ} [NeZero L] (I : Finset (Vertex L))
    (hI : ∀ v ∈ I, EvenFace (vertexRep L v)) (ξ : I → Bool) :
    residueCell I ξ = toSpinState ⁻¹' (residueReveal I hI ξ).event := by
  classical
  ext a
  constructor
  · intro ha
    constructor
    · intro v hv
      have hvI : v ∈ I := hv
      have h := congrFun ha ⟨v, hvI⟩
      change (toSpinState a).1 v = ξ ⟨v, hvI⟩ at h
      change (toSpinState a).1 v = if hv : v ∈ I then ξ ⟨v, hv⟩ else false
      rw [dif_pos hvI]
      exact h
    · simp [EvenSpinReveal.edgeEvent, residueReveal]
  · intro ha
    funext v
    have h := ha.1 v.1 v.2
    change (toSpinState a).1 v.1 = ξ v
    simpa [residueReveal, v.2] using h

lemma residueCell_subset_event {L : ℕ} [NeZero L] {I : Finset (Vertex L)}
    {F : Set (I → Bool)} {ξ : I → Bool} (hξ : ξ ∈ F) :
    residueCell I ξ ⊆ residueEvent I F := by
  intro a ha
  change residueObservation I a ∈ F
  rwa [show residueObservation I a = ξ from ha]

lemma pairwiseDisjoint_residueCell {L : ℕ} [NeZero L] (I : Finset (Vertex L)) :
    Pairwise (fun ξ η : I → Bool => Disjoint (residueCell I ξ) (residueCell I η)) := by
  intro ξ η hne
  apply Set.disjoint_left.mpr
  intro a haξ haη
  apply hne
  exact (show residueObservation I a = ξ from haξ).symm.trans
    (show residueObservation I a = η from haη)

lemma mem_residueCell_observation {L : ℕ} [NeZero L] (I : Finset (Vertex L))
    (a : State L) : a ∈ residueCell I (residueObservation I a) := rfl

/-- Exact E8 ratio on any supported spin-only reveal.  Unlike the canonical
buffered version, this theorem has no geometric representative hypothesis. -/
theorem inv_mul_le_e8_reveal_positiveSpinConditionalProbability
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (T : Finset (Vertex L)) (hTR : ∀ v ∈ T, v ∉ R.spinSupport)
    (hTE : ∀ v ∈ T, EvenFace (vertexRep L v)) :
    ((32 * (c : ℝ) ^ 4) ^ T.card)⁻¹ ≤
      (e8PMF L c hc).toMeasure.real
        (toSpinState ⁻¹' R.event ∩ e8SignedEvent (signedPositiveSetEvent T)) /
      (e8PMF L c hc).toMeasure.real (toSpinState ⁻¹' R.event) := by
  have hcore := inv_mul_le_normalizedProjected_measureReal_positiveSetEvent
    hL c hc R h T hTR hTE
  rw [pmf_measureReal_eq_toOuterMeasure_toReal,
    normalizedProjected_toOuterMeasure_event_eq_preimage_reveal
      hL c hc R h (signedPositiveSetEvent T), ENNReal.toReal_div] at hcore
  rw [pmf_measureReal_eq_toOuterMeasure_toReal,
    pmf_measureReal_eq_toOuterMeasure_toReal]
  exact hcore

/-- One residue cell in division-free form.  Null cells need no support
hypothesis: both sides vanish. -/
theorem inv_mul_mul_e8_residueCell_le
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (I : Finset (Vertex L))
    (hI : ∀ v ∈ I, EvenFace (vertexRep L v)) (ξ : I → Bool)
    (T : Finset (Vertex L)) (hTI : ∀ v ∈ T, v ∉ I)
    (hTE : ∀ v ∈ T, EvenFace (vertexRep L v)) :
    ((32 * (c : ℝ) ^ 4) ^ T.card)⁻¹ *
        (e8PMF L c hc).toMeasure.real (residueCell I ξ) ≤
      (e8PMF L c hc).toMeasure.real
        (residueCell I ξ ∩ e8SignedEvent (signedPositiveSetEvent T)) := by
  classical
  let p := e8PMF L c hc
  let P := residueCell I ξ
  by_cases hP : 0 < p.toMeasure.real P
  · have hPouter : 0 < p.toOuterMeasure P := by
      rw [pmf_measureReal_eq_toOuterMeasure_toReal] at hP
      exact (ENNReal.toReal_pos_iff.mp hP).1
    have hnd : ¬ Disjoint p.support P := by
      intro hd
      have hz := (PMF.toOuterMeasure_apply_eq_zero_iff p P).mpr hd
      rw [hz] at hPouter
      exact (lt_irrefl 0 hPouter)
    obtain ⟨a, ha, haP⟩ := Set.not_disjoint_iff.mp hnd
    have haspin : toSpinState a ∈ (spinPMF L c hc).support := by
      change toSpinState a ∈ ((e8PMF L c hc).map toSpinState).support
      exact (PMF.mem_support_map_iff toSpinState (e8PMF L c hc)
        (toSpinState a)).mpr ⟨a, ha, rfl⟩
    have hsupport : ∃ s ∈ (residueReveal I hI ξ).event,
        s ∈ (spinPMF L c hc).support := by
      refine ⟨toSpinState a, ?_, haspin⟩
      have haP' : a ∈ residueCell I ξ := haP
      rw [residueCell_eq_preimage_reveal I hI ξ] at haP'
      exact haP'
    have hratio : ((32 * (c : ℝ) ^ 4) ^ T.card)⁻¹ ≤
        p.toMeasure.real (P ∩ e8SignedEvent (signedPositiveSetEvent T)) /
          p.toMeasure.real P := by
      change ((32 * (c : ℝ) ^ 4) ^ T.card)⁻¹ ≤
        p.toMeasure.real (residueCell I ξ ∩ e8SignedEvent (signedPositiveSetEvent T)) /
          p.toMeasure.real (residueCell I ξ)
      rw [residueCell_eq_preimage_reveal I hI ξ]
      exact inv_mul_le_e8_reveal_positiveSpinConditionalProbability
        hL c hc (residueReveal I hI ξ) hsupport T (by intro v hv; exact hTI v hv) hTE
    exact (le_div_iff₀ hP).mp hratio
  · have hzero : p.toMeasure.real P = 0 :=
      le_antisymm (le_of_not_gt hP) measureReal_nonneg
    have hnzero : p.toMeasure.real (P ∩ e8SignedEvent (signedPositiveSetEvent T)) = 0 :=
      measureReal_mono_null Set.inter_subset_left hzero
    change ((32 * (c : ℝ) ^ 4) ^ T.card)⁻¹ * p.toMeasure.real P ≤
      p.toMeasure.real (P ∩ e8SignedEvent (signedPositiveSetEvent T))
    rw [hzero, hnzero, mul_zero]

/-- Uniform all-plus lower bound on an arbitrary finite residue disjunction,
with its actual E8 denominator. -/
theorem inv_mul_le_e8_residueEvent_positiveSpinConditionalProbability
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (I : Finset (Vertex L))
    (hI : ∀ v ∈ I, EvenFace (vertexRep L v)) (F : Set (I → Bool))
    (hF : 0 < (e8PMF L c hc).toMeasure.real (residueEvent I F))
    (T : Finset (Vertex L)) (hTI : ∀ v ∈ T, v ∉ I)
    (hTE : ∀ v ∈ T, EvenFace (vertexRep L v)) :
    ((32 * (c : ℝ) ^ 4) ^ T.card)⁻¹ ≤
      (e8PMF L c hc).toMeasure.real
        (residueEvent I F ∩ e8SignedEvent (signedPositiveSetEvent T)) /
      (e8PMF L c hc).toMeasure.real (residueEvent I F) := by
  classical
  let p := e8PMF L c hc
  let cells : (I → Bool) → Set (State L) := fun ξ => residueCell I ξ
  have hdisjoint : Pairwise fun ξ η => Disjoint (cells ξ) (cells η) :=
    pairwiseDisjoint_residueCell I
  have hcover : ∀ a : State L, ∃ ξ, a ∈ cells ξ := by
    intro a
    exact ⟨residueObservation I a, mem_residueCell_observation I a⟩
  apply le_measureReal_div_of_finite_partition p cells hdisjoint hcover
    _ _ _ hF
  intro ξ
  by_cases hξ : ξ ∈ F
  · have hsub : cells ξ ⊆ residueEvent I F := residueCell_subset_event hξ
    have hKP : residueEvent I F ∩ cells ξ = cells ξ := Set.inter_eq_right.mpr hsub
    have hnum : (residueEvent I F ∩ e8SignedEvent (signedPositiveSetEvent T)) ∩ cells ξ =
        cells ξ ∩ e8SignedEvent (signedPositiveSetEvent T) := by
      ext a
      constructor
      · rintro ⟨⟨haF, haU⟩, haCell⟩
        exact ⟨haCell, haU⟩
      · rintro ⟨haCell, haU⟩
        exact ⟨⟨hsub haCell, haU⟩, haCell⟩
    rw [hKP, hnum]
    exact inv_mul_mul_e8_residueCell_le hL c hc I hI ξ T hTI hTE
  · have hKP : residueEvent I F ∩ cells ξ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a ha
      apply hξ
      have hobs : residueObservation I a = ξ := ha.2
      have haF : residueObservation I a ∈ F := ha.1
      rwa [hobs] at haF
    have hnum : (residueEvent I F ∩ e8SignedEvent (signedPositiveSetEvent T)) ∩ cells ξ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have ha' : a ∈ residueEvent I F ∩ cells ξ := ⟨ha.1.1, ha.2⟩
      rw [hKP] at ha'
      exact ha'
    simp [hKP, hnum]

end

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior


namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open SquareIce.UnpinnedDKKLM.FullPlaneConditional
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior

noncomputable section

/-- The residues seen by a fixed plane coordinate set at period `L`. -/
def planeResidues (L : ℕ) (J : Finset Lattice) : Finset (Vertex L) :=
  J.image (vertexMod L)

lemma mem_planeResidues (L : ℕ) {J : Finset Lattice} {z : Lattice} (hz : z ∈ J) :
    vertexMod L z ∈ planeResidues L J := Finset.mem_image.mpr ⟨z, hz, rfl⟩

/-- Residue patterns compatible with at least one selected plane pattern. -/
def compatibleResiduePatterns (L : ℕ) (J : Finset Lattice) (F : Set (J → Bool)) :
    Set ((planeResidues L J) → Bool) :=
  {θ | ∃ ξ ∈ F, ∀ z : J, θ ⟨vertexMod L z.1, mem_planeResidues L z.2⟩ = ξ z}

lemma evenFace_mem_planeResidues {L : ℕ} [NeZero L] (hL : Even L) {J : Finset Lattice}
    (hJ : ∀ z ∈ J, EvenFace z) :
    ∀ v ∈ planeResidues L J, EvenFace (vertexRep L v) := by
  intro v hv
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
  exact (evenFace_vertexMod_iff hL (vertexMod_vertexRep L (vertexMod L z)).symm).mp
    (hJ z hz)

/-- Plane spin evaluation is exactly torus spin evaluation on the residue. -/
lemma planeSpin_planeOfState {L : ℕ} [NeZero L] (hL : Even L) {z : Lattice} (hz : EvenFace z)
    (a : State L) :
    planeSpin (planeOfState a) z = (toSpinState a).1 (vertexMod L z) := by
  have h := torusSpin_vertexMod hL a.1 z
  change (if (toSpinState a).1 (vertexMod L z) then (1 : ℤ) else -1) =
    faceSpin (gaugeHeight a.1) z at h
  rw [faceSpin, if_pos hz, ← planeHeight_planeOfState] at h
  have hp := evenSpin_eq_if_planeSpin (planeOfState a) z
  rw [← h] at hp
  cases hs : planeSpin (planeOfState a) z <;>
    cases ht : (toSpinState a).1 (vertexMod L z) <;> simp [hs, ht] at hp ⊢

lemma finitePlaneObservation_planeOfState {L : ℕ} [NeZero L] (hL : Even L) {J : Finset Lattice}
    (hJ : ∀ z ∈ J, EvenFace z) (a : State L) :
    finitePlaneObservation J (planeOfState a) = fun z =>
      residueObservation (planeResidues L J) a
        ⟨vertexMod L z.1, mem_planeResidues L z.2⟩ := by
  funext z
  exact planeSpin_planeOfState hL (hJ z.1 z.2) a

/-- The exact preimage of the compatible residue disjunction. -/
theorem planeOfState_preimage_residueEvent {L : ℕ} [NeZero L] (hL : Even L) (J : Finset Lattice)
    (hJ : ∀ z ∈ J, EvenFace z) (F : Set (J → Bool)) :
    residueEvent (planeResidues L J) (compatibleResiduePatterns L J F) =
      (planeOfState (L := L) : State L → PlaneSpinState) ⁻¹' planePatternEvent J F := by
  ext a
  constructor
  · intro ha
    obtain ⟨ξ, hξF, hξ⟩ := ha
    change finitePlaneObservation J (planeOfState a) ∈ F
    have heq : finitePlaneObservation J (planeOfState a) = ξ := by
      rw [finitePlaneObservation_planeOfState hL hJ]
      funext z
      exact hξ z
    rwa [heq]
  · intro ha
    refine ⟨finitePlaneObservation J (planeOfState a), ha, ?_⟩
    intro z
    exact (planeSpin_planeOfState hL (hJ z.1 z.2) a).symm

/-- The signed all-plus event is just the raw positive spin cylinder on an
even residue set. -/
lemma e8SignedEvent_signedPositiveSetEvent_eq {L : ℕ} [NeZero L] (T : Finset (Vertex L))
    (hT : ∀ v ∈ T, EvenFace (vertexRep L v)) :
    e8SignedEvent (signedPositiveSetEvent T) =
      {a : State L | ∀ v ∈ T, (toSpinState a).1 v = true} := by
  ext a
  change (∀ v ∈ T, evenSpinRepresentative (torusSpin a.1) v = true) ↔
    (∀ v ∈ T, torusSpin a.1 v = true)
  apply forall_congr'
  intro v
  apply forall_congr'
  intro hv
  simp [evenSpinRepresentative, hT v hv]

/-- Exact preimage of the residue all-plus target. -/
theorem planeOfState_preimage_allPlus {L : ℕ} [NeZero L] (hL : Even L) (S : Finset Lattice)
    (hS : ∀ z ∈ S, EvenFace z) :
    e8SignedEvent (signedPositiveSetEvent (planeResidues L S)) =
      (planeOfState (L := L) : State L → PlaneSpinState) ⁻¹' planeAllPlusEvent S := by
  rw [e8SignedEvent_signedPositiveSetEvent_eq _
    (evenFace_mem_planeResidues hL hS)]
  ext a
  constructor
  · intro ha z hz
    have hv := ha (vertexMod L z) (mem_planeResidues L hz)
    exact (planeSpin_planeOfState hL (hS z hz) a).trans hv
  · intro ha v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    exact (planeSpin_planeOfState hL (hS z hz) a).symm.trans (ha z hz)

/-- Original E8 law pushed forward to the plane while retaining its gauge. -/
noncomputable def e8PlanePMF (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) : PMF PlaneSpinState :=
  (e8PMF L c hc).map planeOfState

/-- The same pushforward as a probability measure on the compact cylinder
carrier. -/
noncomputable def e8PlaneProbability (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (c : ℝ≥0) (hc : 1 ≤ c) :
    ProbabilityMeasure PlaneSpinState := ⟨(e8PlanePMF L c hc).toMeasure, inferInstance⟩

@[simp] lemma e8PlaneProbability_toMeasure (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (c : ℝ≥0) (hc : 1 ≤ c) :
    (e8PlaneProbability L c hc : Measure PlaneSpinState) =
      (e8PlanePMF L c hc).toMeasure := rfl

lemma e8Plane_measureReal {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) (A : Set PlaneSpinState) (hA : MeasurableSet A) :
    (e8PlaneProbability L c hc : Measure PlaneSpinState).real A =
      (e8PMF L c hc).toMeasure.real (planeOfState ⁻¹' A) := by
  rw [Measure.real, Measure.real, e8PlaneProbability_toMeasure, e8PlanePMF,
    ← PMF.toMeasure_map planeOfState (e8PMF L c hc) Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete hA]

/-- The finite plane estimate with the fixed exponent `S.card`. -/
theorem inv_mul_le_e8Plane_patternEvent_positiveSpinConditionalProbability
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (J S : Finset Lattice)
    (hJ : ∀ z ∈ J, EvenFace z) (hS : ∀ z ∈ S, EvenFace z)
    (hdis : Disjoint (planeResidues L J) (planeResidues L S))
    (F : Set (J → Bool))
    (hF : 0 < (e8PMF L c hc).toMeasure.real
      (residueEvent (planeResidues L J) (compatibleResiduePatterns L J F))) :
    ((32 * (c : ℝ) ^ 4) ^ S.card)⁻¹ ≤
      (e8PlaneProbability L c hc : Measure PlaneSpinState).real
        (planePatternEvent J F ∩ planeAllPlusEvent S) /
      (e8PlaneProbability L c hc : Measure PlaneSpinState).real
        (planePatternEvent J F) := by
  have hTI : ∀ v ∈ planeResidues L S, v ∉ planeResidues L J := by
    intro v hvT hvI
    exact Finset.disjoint_left.mp hdis hvI hvT
  have hratio := inv_mul_le_e8_residueEvent_positiveSpinConditionalProbability
    hL c hc (planeResidues L J) (evenFace_mem_planeResidues hL hJ)
    (compatibleResiduePatterns L J F) hF (planeResidues L S) hTI
    (evenFace_mem_planeResidues hL hS)
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc4 : (1 : ℝ) ≤ (c : ℝ) ^ 4 := one_le_pow₀ hcR
  have hb : (1 : ℝ) ≤ 32 * (c : ℝ) ^ 4 := by nlinarith
  have hpow : (32 * (c : ℝ) ^ 4) ^ (planeResidues L S).card ≤
      (32 * (c : ℝ) ^ 4) ^ S.card :=
    pow_le_pow_right₀ hb Finset.card_image_le
  have hleft : ((32 * (c : ℝ) ^ 4) ^ S.card)⁻¹ ≤
      ((32 * (c : ℝ) ^ 4) ^ (planeResidues L S).card)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le
      (pow_pos (zero_lt_one.trans_le hb) _) hpow
  apply hleft.trans
  rw [e8Plane_measureReal c hc (planePatternEvent J F)
      (isClopen_planePatternEvent J F).1.measurableSet,
    e8Plane_measureReal c hc (planePatternEvent J F ∩ planeAllPlusEvent S)
      ((isClopen_planePatternEvent J F).inter (isClopen_planeAllPlusEvent S)).1.measurableSet,
    Set.preimage_inter, ← planeOfState_preimage_residueEvent hL J hJ F,
    ← planeOfState_preimage_allPlus hL S hS]
  exact hratio

/-- Ratios on fixed clopen plane disjunctions pass to a weak limit whenever
an eventual, strictly positive lower bound on the actual denominator is
available. -/
theorem le_plane_pattern_ratio_of_tendsto
    {Q : ℕ → ProbabilityMeasure PlaneSpinState} {π : ProbabilityMeasure PlaneSpinState}
    (hQ : Tendsto Q atTop (𝓝 π)) (J S : Finset Lattice) (F : Set (J → Bool))
    (δ d : ℝ) (hd : 0 < d)
    (hfloor : ∀ᶠ k in atTop, d ≤ (Q k : Measure PlaneSpinState).real (planePatternEvent J F))
    (hbound : ∀ᶠ k in atTop, δ ≤
      (Q k : Measure PlaneSpinState).real (planePatternEvent J F ∩ planeAllPlusEvent S) /
        (Q k : Measure PlaneSpinState).real (planePatternEvent J F)) :
    δ ≤ (π : Measure PlaneSpinState).real (planePatternEvent J F ∩ planeAllPlusEvent S) /
      (π : Measure PlaneSpinState).real (planePatternEvent J F) := by
  have hK := SquareIce.RaySpinka.LimitCoupling.tendsto_measureReal_of_isClopen hQ
    (isClopen_planePatternEvent J F)
  have hN := SquareIce.RaySpinka.LimitCoupling.tendsto_measureReal_of_isClopen hQ
    ((isClopen_planePatternEvent J F).inter (isClopen_planeAllPlusEvent S))
  have hπK : 0 < (π : Measure PlaneSpinState).real (planePatternEvent J F) :=
    hd.trans_le (ge_of_tendsto hK hfloor)
  exact ge_of_tendsto (hN.div hK hπK.ne') hbound

end

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
