import SquareIce.DKKLM.FiniteEnergy.RectangleExteriorFiniteEnergy

set_option warningAsError true

/-!
# Finite energy on a general canonical exterior clopen event

A canonical exterior observation assigns a Boolean value to each torus residue
whose canonical representative is in the literal buffered rectangle exterior.
Every set of such observations is a finite union of pairwise-disjoint exact
spin reveals.  We sum the original-E8 all-plus estimate over these atoms.  Null
atoms are handled by measure monotonicity, while each positive atom supplies a
supported reveal and hence its true positive normalizer.

The event can prescribe different, mixed-sign values on its different atoms.
This is not a second exact rectangle reveal, a full exterior fibre, an
arbitrary general exterior event on the infinite lattice, or DKKLM (333).
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior.General

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open SquareIce.UnpinnedDKKLM.FullPlaneConditional
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise

noncomputable section

variable {L : ℕ} [NeZero L]

/-- The spins on precisely the canonical buffered-exterior representatives.
No remote periodic lift and no auxiliary edge is included in this observation. -/
def exteriorSpinObservation (x : Lattice) (n : ℕ) (d : Fin 4) (a : State L) :
    rectangleExteriorVertexSupport (L := L) x n d → Bool :=
  fun v => (toSpinState a).1 v.1

/-- The exact reveal associated with one canonical exterior pattern.  Its
values outside the support are transparent defaults and are not observed. -/
noncomputable def exteriorPatternReveal (x : Lattice) (n : ℕ) (d : Fin 4)
    (ξ : rectangleExteriorVertexSupport (L := L) x n d → Bool) : EvenSpinReveal L :=
  bufferedExteriorReveal x n d (fun v =>
    if hv : v ∈ rectangleExteriorVertexSupport (L := L) x n d then ξ ⟨v, hv⟩ else false)

/-- An arbitrary clopen event determined by the canonical exterior spin
observation.  Since the torus and the pattern type are finite, every set `F`
gives a finite union of exact pattern cells. -/
def exteriorPatternEvent (x : Lattice) (n : ℕ) (d : Fin 4)
    (F : Set (rectangleExteriorVertexSupport (L := L) x n d → Bool)) : Set (State L) :=
  {a | exteriorSpinObservation x n d a ∈ F}

/-- On the support, the reveal reads precisely the supplied pattern. -/
theorem exteriorPatternReveal_spinValue_of_mem {x : Lattice} {n : ℕ} {d : Fin 4}
    {ξ : rectangleExteriorVertexSupport (L := L) x n d → Bool} {v : Vertex L}
    (hv : vertexRep L v ∈ rectangleExteriorSupport x n d) :
    (exteriorPatternReveal x n d ξ).spinValue v =
      ξ ⟨v, mem_rectangleExteriorVertexSupport.mpr hv⟩ := by
  classical
  simp [exteriorPatternReveal, bufferedExteriorReveal, hv]

/-- Membership in an exact pattern reveal is equality on every canonical
exterior coordinate. -/
theorem mem_exteriorPatternReveal_event {x : Lattice} {n : ℕ} {d : Fin 4}
    {ξ : rectangleExteriorVertexSupport (L := L) x n d → Bool}
    {s : SpinState L} :
    s ∈ (exteriorPatternReveal x n d ξ).event ↔
      ∀ v : rectangleExteriorVertexSupport (L := L) x n d, s.1 v.1 = ξ v := by
  classical
  rw [show (exteriorPatternReveal (L := L) x n d ξ).event =
      (exteriorPatternReveal x n d ξ).spinEvent from
    bufferedExteriorReveal_event_eq_spinEvent x n d _]
  constructor
  · intro hs v
    have hvrep : vertexRep L v.1 ∈ rectangleExteriorSupport x n d :=
      mem_rectangleExteriorVertexSupport.mp v.2
    have hv : v.1 ∈ (exteriorPatternReveal (L := L) x n d ξ).spinSupport :=
      mem_bufferedExteriorReveal_spinSupport.mpr hvrep
    have h := hs v.1 hv
    rw [exteriorPatternReveal_spinValue_of_mem hvrep] at h
    exact h
  · intro hs v hv
    have hvrep := mem_bufferedExteriorReveal_spinSupport.mp hv
    rw [exteriorPatternReveal_spinValue_of_mem hvrep]
    exact hs ⟨v, mem_rectangleExteriorVertexSupport.mpr hvrep⟩

/-- Every state belongs to the cell of its own exterior observation. -/
theorem toSpinState_mem_exteriorPatternReveal_observation
    (x : Lattice) (n : ℕ) (d : Fin 4) (a : State L) :
    toSpinState a ∈ (exteriorPatternReveal x n d
      (exteriorSpinObservation x n d a)).event := by
  apply mem_exteriorPatternReveal_event.mpr
  intro v
  rfl

/-- Different exterior patterns have disjoint exact cells on the original E8
state carrier. -/
theorem pairwiseDisjoint_toSpinState_exteriorPatternReveal
    (x : Lattice) (n : ℕ) (d : Fin 4) :
    Pairwise (fun ξ η : rectangleExteriorVertexSupport (L := L) x n d → Bool =>
      Disjoint (toSpinState ⁻¹' (exteriorPatternReveal x n d ξ).event)
        (toSpinState ⁻¹' (exteriorPatternReveal x n d η).event)) := by
  intro ξ η hξη
  apply Set.disjoint_left.mpr
  intro a haξ haη
  apply hξη
  funext v
  have hξ := mem_exteriorPatternReveal_event.mp haξ v
  have hη := mem_exteriorPatternReveal_event.mp haη v
  exact hξ.symm.trans hη

/-- A selected pattern cell is contained in the corresponding general
exterior event. -/
theorem preimage_exteriorPatternReveal_subset_event {x : Lattice} {n : ℕ} {d : Fin 4}
    {F : Set (rectangleExteriorVertexSupport (L := L) x n d → Bool)}
    {ξ : rectangleExteriorVertexSupport (L := L) x n d → Bool} (hξ : ξ ∈ F) :
    toSpinState ⁻¹' (exteriorPatternReveal x n d ξ).event ⊆
      exteriorPatternEvent x n d F := by
  intro a ha
  have hobs : exteriorSpinObservation x n d a = ξ :=
    funext (mem_exteriorPatternReveal_event.mp ha)
  change exteriorSpinObservation x n d a ∈ F
  rw [hobs]
  exact hξ

/-- Every set of canonical exterior observations is measurable for the actual
buffered rectangle-exterior sigma field on the original E8 state carrier. -/
theorem measurableSet_exteriorPatternEvent (hL : Even L)
    (x : Lattice) (n : ℕ) (d : Fin 4)
    (F : Set (rectangleExteriorVertexSupport (L := L) x n d → Bool)) :
    MeasurableSet[rectangleExteriorSigma (fun a : State L => gaugeHeight a.1) x n d]
      (exteriorPatternEvent x n d F) := by
  classical
  have hdecomp : exteriorPatternEvent (L := L) x n d F =
      ⋃ ξ : {ξ : rectangleExteriorVertexSupport (L := L) x n d → Bool // ξ ∈ F},
        toSpinState ⁻¹' (exteriorPatternReveal x n d ξ.1).event := by
    ext a
    constructor
    · intro ha
      apply Set.mem_iUnion.mpr
      refine ⟨⟨exteriorSpinObservation x n d a, ha⟩, ?_⟩
      exact toSpinState_mem_exteriorPatternReveal_observation x n d a
    · intro ha
      obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.mp ha
      have hobs : exteriorSpinObservation x n d a = ξ.1 :=
        funext (mem_exteriorPatternReveal_event.mp hξ)
      change exteriorSpinObservation x n d a ∈ F
      rw [hobs]
      exact ξ.2
  rw [hdecomp]
  apply MeasurableSet.iUnion
  intro ξ
  exact measurableSet_toSpinState_bufferedExteriorReveal_event hL x n d _

/-- Exact real-mass summation over a finite pairwise-disjoint cover, after
intersecting every cell with an arbitrary event. -/
theorem measureReal_eq_sum_inter_of_finite_partition
    {α ι : Type*} [Fintype α] [Fintype ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (cells : ι → Set α)
    (hdisjoint : Pairwise fun i j => Disjoint (cells i) (cells j))
    (hcover : ∀ a, ∃ i, a ∈ cells i) (K : Set α) :
    μ.toMeasure.real K = ∑ i, μ.toMeasure.real (K ∩ cells i) := by
  classical
  have hK : K = ⋃ i, K ∩ cells i := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi⟩ := hcover a
      exact Set.mem_iUnion.mpr ⟨i, ha, hi⟩
    · intro ha
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
      exact hi.1
  calc
    μ.toMeasure.real K = μ.toMeasure.real (⋃ i, K ∩ cells i) := congrArg _ hK
    _ = ∑ i, μ.toMeasure.real (K ∩ cells i) := by
      apply measureReal_iUnion_fintype
      · intro i j hij
        exact (hdisjoint hij).mono Set.inter_subset_right Set.inter_subset_right
      · intro i
        exact (Set.toFinite _).measurableSet
      · intro i
        exact measure_ne_top _ _

/-- Cross-multiplied lower bounds on a finite partition sum to the same lower
bound for the exact conditional ratio. -/
theorem le_measureReal_div_of_finite_partition
    {α ι : Type*} [Fintype α] [Fintype ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (cells : ι → Set α)
    (hdisjoint : Pairwise fun i j => Disjoint (cells i) (cells j))
    (hcover : ∀ a, ∃ i, a ∈ cells i) (K A : Set α) (δ : ℝ)
    (hK : 0 < μ.toMeasure.real K)
    (hbound : ∀ i, δ * μ.toMeasure.real (K ∩ cells i) ≤
      μ.toMeasure.real ((K ∩ A) ∩ cells i)) :
    δ ≤ μ.toMeasure.real (K ∩ A) / μ.toMeasure.real K := by
  classical
  apply (le_div_iff₀ hK).mpr
  calc
    δ * μ.toMeasure.real K = δ * ∑ i, μ.toMeasure.real (K ∩ cells i) := by
      rw [measureReal_eq_sum_inter_of_finite_partition μ cells hdisjoint hcover]
    _ = ∑ i, δ * μ.toMeasure.real (K ∩ cells i) := Finset.mul_sum _ _ _
    _ ≤ ∑ i, μ.toMeasure.real ((K ∩ A) ∩ cells i) := by
      exact Finset.sum_le_sum fun i _ => hbound i
    _ = μ.toMeasure.real (K ∩ A) :=
      (measureReal_eq_sum_inter_of_finite_partition μ cells hdisjoint hcover _).symm

/-- The all-plus estimate on one exterior atom in division-free form.  If the
atom has positive mass, a supporting E8 state supplies the exact reveal
conditioning; if it is null, both sides vanish. -/
theorem inv_mul_mul_e8_exteriorPattern_cell_le
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (x : Lattice) (n : ℕ) (d : Fin 4)
    (ξ : rectangleExteriorVertexSupport (L := L) x n d → Bool)
    (S : Finset (Vertex L))
    (hS : ∀ v ∈ S, vertexRep L v ∉ rectangleExteriorSupport x n d)
    (hSE : ∀ v ∈ S, EvenFace (vertexRep L v)) :
    ((32 * (c : ℝ) ^ 4) ^ S.card)⁻¹ *
        (e8PMF L c hc).toMeasure.real
          (toSpinState ⁻¹' (exteriorPatternReveal x n d ξ).event) ≤
      (e8PMF L c hc).toMeasure.real
        ((toSpinState ⁻¹' (exteriorPatternReveal x n d ξ).event) ∩
          e8SignedEvent (signedPositiveSetEvent S)) := by
  classical
  let p := e8PMF L c hc
  let P := toSpinState ⁻¹' (exteriorPatternReveal (L := L) x n d ξ).event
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
    have hsupport : ∃ s ∈ (exteriorPatternReveal (L := L) x n d ξ).event,
        s ∈ (spinPMF L c hc).support :=
      ⟨toSpinState a, haP, haspin⟩
    have hlocal := inv_mul_le_e8_bufferedExterior_positiveSpinConditionalProbability
      hL c hc x n d
      (fun v => if hv : v ∈ rectangleExteriorVertexSupport (L := L) x n d then
        ξ ⟨v, hv⟩ else false) hsupport S hS hSE
    have hratio : ((32 * (c : ℝ) ^ 4) ^ S.card)⁻¹ ≤
        p.toMeasure.real (P ∩ e8SignedEvent (signedPositiveSetEvent S)) /
          p.toMeasure.real P := by
      simpa only [p, P, exteriorPatternReveal] using hlocal
    exact (le_div_iff₀ hP).mp hratio
  · have hzero : p.toMeasure.real P = 0 :=
      le_antisymm (le_of_not_gt hP) measureReal_nonneg
    have hnzero : p.toMeasure.real (P ∩ e8SignedEvent (signedPositiveSetEvent S)) = 0 :=
      measureReal_mono_null Set.inter_subset_left hzero
    change ((32 * (c : ℝ) ^ 4) ^ S.card)⁻¹ * p.toMeasure.real P ≤
      p.toMeasure.real (P ∩ e8SignedEvent (signedPositiveSetEvent S))
    rw [hzero, hnzero, mul_zero]

/-- **General nonhomogeneous canonical-exterior finite energy.**  An arbitrary
set of canonical exterior observations has the same uniform all-plus lower
bound as each of its exact reveal atoms.  The denominator is the actual E8
mass of the whole varying event, and no per-atom positivity is assumed. -/
theorem inv_mul_le_e8_exteriorPatternEvent_positiveSpinConditionalProbability
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (x : Lattice) (n : ℕ) (d : Fin 4)
    (F : Set (rectangleExteriorVertexSupport (L := L) x n d → Bool))
    (hF : 0 < (e8PMF L c hc).toMeasure.real (exteriorPatternEvent x n d F))
    (S : Finset (Vertex L))
    (hS : ∀ v ∈ S, vertexRep L v ∉ rectangleExteriorSupport x n d)
    (hSE : ∀ v ∈ S, EvenFace (vertexRep L v)) :
    ((32 * (c : ℝ) ^ 4) ^ S.card)⁻¹ ≤
      (e8PMF L c hc).toMeasure.real
        (exteriorPatternEvent x n d F ∩ e8SignedEvent (signedPositiveSetEvent S)) /
      (e8PMF L c hc).toMeasure.real (exteriorPatternEvent x n d F) := by
  classical
  let cells : (rectangleExteriorVertexSupport (L := L) x n d → Bool) → Set (State L) :=
    fun ξ => toSpinState ⁻¹' (exteriorPatternReveal x n d ξ).event
  have hdisjoint : Pairwise fun ξ η => Disjoint (cells ξ) (cells η) :=
    pairwiseDisjoint_toSpinState_exteriorPatternReveal x n d
  have hcover : ∀ a : State L, ∃ ξ, a ∈ cells ξ := by
    intro a
    exact ⟨exteriorSpinObservation x n d a,
      toSpinState_mem_exteriorPatternReveal_observation x n d a⟩
  apply le_measureReal_div_of_finite_partition (e8PMF L c hc) cells hdisjoint hcover
    _ _ _ hF
  intro ξ
  by_cases hξ : ξ ∈ F
  · have hsub : cells ξ ⊆ exteriorPatternEvent x n d F :=
      preimage_exteriorPatternReveal_subset_event hξ
    have hKP : exteriorPatternEvent x n d F ∩ cells ξ = cells ξ :=
      Set.inter_eq_right.mpr hsub
    have hnum : (exteriorPatternEvent x n d F ∩
        e8SignedEvent (signedPositiveSetEvent S)) ∩ cells ξ =
        cells ξ ∩ e8SignedEvent (signedPositiveSetEvent S) := by
      ext a
      constructor
      · rintro ⟨⟨_haK, haU⟩, haCell⟩
        exact ⟨haCell, haU⟩
      · rintro ⟨haCell, haU⟩
        exact ⟨⟨hsub haCell, haU⟩, haCell⟩
    rw [hKP, hnum]
    simpa only [cells] using
      (inv_mul_mul_e8_exteriorPattern_cell_le hL c hc x n d ξ S hS hSE)
  · have hKP : exteriorPatternEvent x n d F ∩ cells ξ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have hobs : exteriorSpinObservation x n d a = ξ :=
        funext (mem_exteriorPatternReveal_event.mp ha.2)
      apply hξ
      have haF : exteriorSpinObservation x n d a ∈ F := ha.1
      rwa [hobs] at haF
    have hnum : (exteriorPatternEvent x n d F ∩
        e8SignedEvent (signedPositiveSetEvent S)) ∩ cells ξ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have ha' : a ∈ exteriorPatternEvent x n d F ∩ cells ξ := ⟨ha.1.1, ha.2⟩
      rw [hKP] at ha'
      exact ha'
    simp [hKP, hnum]

end

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior.General
