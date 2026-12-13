import SquareIce.DKKLM.FiniteEnergy.SpinRaiseFiniteEnergy
import SquareIce.Components.Annuli.FullPlaneConditionalDKKLM

set_option warningAsError true

/-!
# Finite energy on a full buffered rectangle-exterior reveal

A spin-only reveal is formed from every torus residue whose canonical lift is
in the literal `rectangleExteriorSupport`. Its conditioning event is proved
measurable for the original E8 gauge-height `rectangleExteriorSigma`, and the
all-plus estimate is written as a ratio on the original E8 law. Unlike the
both-zero transport theorem, no homogeneous positive open boundary is needed.
This is one canonical-representative exterior cylinder, not a full
exterior fibre, an arbitrary exterior event, or (333). Periodic lifts are
treated separately in `DKKLMPeriodicExteriorObstruction`.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open SquareIce.UnpinnedDKKLM.FullPlaneConditional
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Every torus residue whose canonical representative belongs to the literal
buffered exterior of the source rectangle. -/
def rectangleExteriorVertexSupport (x : Lattice) (n : ℕ) (d : Fin 4) :
    Finset (Vertex L) := by
  classical
  exact Finset.univ.filter fun v => vertexRep L v ∈ rectangleExteriorSupport x n d

@[simp] lemma mem_rectangleExteriorVertexSupport {x : Lattice} {n : ℕ} {d : Fin 4}
    {v : Vertex L} :
    v ∈ rectangleExteriorVertexSupport (L := L) x n d ↔
      vertexRep L v ∈ rectangleExteriorSupport x n d := by
  classical
  simp [rectangleExteriorVertexSupport]

/-- The spin cylinder on all buffered exterior canonical representatives.
There are no auxiliary-edge restrictions. Remote periodic lifts are not
claimed to be unread. -/
def bufferedExteriorReveal (x : Lattice) (n : ℕ) (d : Fin 4)
    (ξ : Vertex L → Bool) : EvenSpinReveal L where
  spinSupport := rectangleExteriorVertexSupport x n d
  edgeSupport := ∅
  spinValue := ξ
  edgeValue _ := false
  spin_even := by
    intro v hv
    exact (mem_rectangleExteriorVertexSupport.mp hv).1
  endpoints_mem := by simp

@[simp] lemma mem_bufferedExteriorReveal_spinSupport {x : Lattice} {n : ℕ}
    {d : Fin 4} {ξ : Vertex L → Bool} {v : Vertex L} :
    v ∈ (bufferedExteriorReveal x n d ξ).spinSupport ↔
      vertexRep L v ∈ rectangleExteriorSupport x n d :=
  mem_rectangleExteriorVertexSupport

lemma bufferedExteriorReveal_event_eq_spinEvent (x : Lattice) (n : ℕ) (d : Fin 4)
    (ξ : Vertex L → Bool) :
    (bufferedExteriorReveal (L := L) x n d ξ).event =
      (bufferedExteriorReveal (L := L) x n d ξ).spinEvent := by
  ext s
  simp [EvenSpinReveal.event, EvenSpinReveal.edgeEvent, bufferedExteriorReveal]

lemma notMem_bufferedExteriorReveal_spinSupport {x : Lattice} {n : ℕ} {d : Fin 4}
    {ξ : Vertex L → Bool} {v : Vertex L}
    (hv : vertexRep L v ∉ rectangleExteriorSupport x n d) :
    v ∉ (bufferedExteriorReveal x n d ξ).spinSupport := by
  simpa only [mem_bufferedExteriorReveal_spinSupport] using hv

/-- The spin on an even canonical representative is read directly from the
original E8 gauge height. -/
lemma evenSpin_gaugeHeight_vertexRep (hL : Even L) (a : E8Environment L × Bool)
    {v : Vertex L} (hv : EvenFace (vertexRep L v)) :
    evenSpin (gaugeHeight a) (vertexRep L v) =
      if torusSpin a v then 1 else -1 := by
  have hread := torusSpin_vertexMod hL a (vertexRep L v)
  rw [vertexMod_vertexRep] at hread
  simpa only [faceSpin, if_pos hv] using hread.symm

/-- The canonical-representative exterior cylinder is measurable for the
literal DKKLM rectangle exterior sigma field on the original E8 state
carrier. It is not asserted to be a full fibre of that sigma field. -/
theorem measurableSet_toSpinState_bufferedExteriorReveal_event (hL : Even L)
    (x : Lattice) (n : ℕ) (d : Fin 4) (ξ : Vertex L → Bool) :
    MeasurableSet[rectangleExteriorSigma (fun a : State L => gaugeHeight a.1) x n d]
      (toSpinState ⁻¹' (bufferedExteriorReveal x n d ξ).event) := by
  classical
  let R := bufferedExteriorReveal (L := L) x n d ξ
  let C : Set (Lattice → ℤ) := {g | ∀ v ∈ R.spinSupport,
    g (vertexRep L v) = if ξ v then 1 else -1}
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨C, ?_, ?_⟩
  · simp only [C, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro v
    apply MeasurableSet.iInter
    intro _hv
    exact (measurable_pi_apply (vertexRep L v)) (measurableSet_singleton _)
  · ext a
    rw [bufferedExteriorReveal_event_eq_spinEvent]
    change (rectangleExteriorSpinField (fun a : State L => gaugeHeight a.1) x n d a ∈ C) ↔
      toSpinState a ∈ R.spinEvent
    constructor
    · intro ha v hv
      have hvalue := ha v hv
      have hvrep : vertexRep L v ∈ rectangleExteriorSupport x n d := by
        exact mem_bufferedExteriorReveal_spinSupport.mp hv
      have heven : EvenFace (vertexRep L v) := hvrep.1
      simp only [rectangleExteriorSpinField, maskedEvenSpin, if_pos hvrep] at hvalue
      rw [evenSpin_gaugeHeight_vertexRep hL a.1 heven] at hvalue
      change torusSpin a.1 v = ξ v
      cases hspin : torusSpin a.1 v <;> cases hxi : ξ v <;> simp_all
    · intro ha v hv
      have hvrep : vertexRep L v ∈ rectangleExteriorSupport x n d := by
        exact mem_bufferedExteriorReveal_spinSupport.mp hv
      have heven : EvenFace (vertexRep L v) := hvrep.1
      change rectangleExteriorSpinField (fun a : State L => gaugeHeight a.1) x n d a
        (vertexRep L v) = if ξ v then 1 else -1
      simp only [rectangleExteriorSpinField, maskedEvenSpin, if_pos hvrep]
      rw [evenSpin_gaugeHeight_vertexRep hL a.1 heven]
      have hspin : torusSpin a.1 v = ξ v := ha v hv
      rw [hspin]

/-- Exact finite-PMF real event mass through its outer measure. -/
theorem pmf_measureReal_eq_toOuterMeasure_toReal {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α) (A : Set α) :
    p.toMeasure.real A = (p.toOuterMeasure A).toReal := by
  rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    (Set.toFinite _).measurableSet]

/-- The normalized-filter outer-mass formula, retaining the exact original
conditioning denominator. -/
theorem toOuterMeasure_filter {α : Type*} (p : PMF α) (S T : Set α)
    (h : ∃ s ∈ T, s ∈ p.support) :
    (p.filter T h).toOuterMeasure S = p.toOuterMeasure (S ∩ T) / p.toOuterMeasure T := by
  classical
  rw [PMF.toOuterMeasure_apply]
  calc
    _ = ∑' x, (S ∩ T).indicator p x * (∑' y, T.indicator p y)⁻¹ := by
      apply tsum_congr
      intro x
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [hs, ht]
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply,
        ← PMF.toOuterMeasure_apply, div_eq_mul_inv]

/-- For any reveal, the normalized projected law has the exact conditional
mass on the original E8 carrier. No homogeneous-boundary premise occurs. -/
theorem normalizedProjected_toOuterMeasure_event_eq_preimage_reveal
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (A : Set (TorusSignedState L)) :
    (normalizedProjectedTorusSignedPMF L hL c hc R h).toOuterMeasure A =
      (e8PMF L c hc).toOuterMeasure
        (toSpinState ⁻¹' R.event ∩ e8SignedEvent A) /
      (e8PMF L c hc).toOuterMeasure (toSpinState ⁻¹' R.event) := by
  rw [← map_filter_reveal_eq_normalizedProjectedTorusSignedPMF L hL c hc R h,
    PMF.toOuterMeasure_map_apply, toOuterMeasure_filter]
  simp only [spinPMF, PMF.toOuterMeasure_map_apply, Set.preimage_inter]
  change (e8PMF L c hc).toOuterMeasure
      (e8SignedEvent A ∩ toSpinState ⁻¹' R.event) /
      (e8PMF L c hc).toOuterMeasure (toSpinState ⁻¹' R.event) = _
  rw [Set.inter_comm]

/-- A supported reveal has positive mass on the original E8 carrier. -/
theorem e8_preimage_reveal_pos [Nonempty (ZeroWindingEnvironment L)] (c : ℝ≥0)
    (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support) :
    0 < (e8PMF L c hc).toOuterMeasure (toSpinState ⁻¹' R.event) := by
  obtain ⟨s, hsR, hs⟩ := h
  change s ∈ ((e8PMF L c hc).map toSpinState).support at hs
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff toSpinState (e8PMF L c hc) s).mp hs
  have hatom : 0 < e8PMF L c hc a :=
    lt_of_le_of_ne bot_le (Ne.symm ((PMF.mem_support_iff _ _).mp ha))
  apply hatom.trans_le
  calc
    e8PMF L c hc a = (e8PMF L c hc).toOuterMeasure {a} :=
      (PMF.toOuterMeasure_apply_singleton _ _).symm
    _ ≤ _ := measure_mono (Set.singleton_subset_iff.mpr hsR)

/-- **Exact E8 ratio on a canonical buffered rectangle-exterior cylinder.**
The denominator is the original E8 mass of this cylinder. The target is
disjoint from every revealed canonical coordinate. No full-exterior-fibre
interpretation is made. -/
theorem inv_mul_le_e8_bufferedExterior_positiveSpinConditionalProbability
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (x : Lattice) (n : ℕ) (d : Fin 4) (ξ : Vertex L → Bool)
    (h : ∃ s ∈ (bufferedExteriorReveal x n d ξ).event,
      s ∈ (spinPMF L c hc).support)
    (S : Finset (Vertex L))
    (hS : ∀ v ∈ S, vertexRep L v ∉ rectangleExteriorSupport x n d)
    (hSE : ∀ v ∈ S, EvenFace (vertexRep L v)) :
    let R := bufferedExteriorReveal (L := L) x n d ξ
    let U := e8SignedEvent (signedPositiveSetEvent S)
    let P := toSpinState ⁻¹' R.event
    ((32 * (c : ℝ) ^ 4) ^ S.card)⁻¹ ≤
      (e8PMF L c hc).toMeasure.real (P ∩ U) /
        (e8PMF L c hc).toMeasure.real P := by
  dsimp only
  let R := bufferedExteriorReveal (L := L) x n d ξ
  have hSR : ∀ v ∈ S, v ∉ R.spinSupport := by
    intro v hv
    exact notMem_bufferedExteriorReveal_spinSupport (hS v hv)
  have hcore := inv_mul_le_normalizedProjected_measureReal_positiveSetEvent
    hL c hc R h S hSR hSE
  rw [pmf_measureReal_eq_toOuterMeasure_toReal,
    normalizedProjected_toOuterMeasure_event_eq_preimage_reveal
      hL c hc R h (signedPositiveSetEvent S), ENNReal.toReal_div] at hcore
  rw [pmf_measureReal_eq_toOuterMeasure_toReal,
    pmf_measureReal_eq_toOuterMeasure_toReal]
  exact hcore

/-- A reveal with a prescribed negative spin cannot be a homogeneous positive
open reveal for any polar domain. This isolates the missing both-zero input. -/
theorem not_isHomogeneousOpenReveal_of_negative {D : PolarDomain L}
    {R : EvenSpinReveal L} {v : Vertex L} (hv : v ∈ R.spinSupport)
    (hneg : R.spinValue v = false) : ¬ IsHomogeneousOpenReveal D R := by
  intro hR
  have hp := hR.positive v hv
  rw [hneg] at hp
  exact Bool.noConfusion hp

end

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior
