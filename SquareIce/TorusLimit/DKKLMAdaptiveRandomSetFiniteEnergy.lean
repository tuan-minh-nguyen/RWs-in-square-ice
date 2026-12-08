import SquareIce.TorusLimit.DKKLMPlaneExteriorClopen

set_option autoImplicit false
set_option warningAsError true

/-!
# Adaptive finite energy on the original E8 law

This file sums the genuine fixed-set spin-raising estimate over an arbitrary
finite family of adaptive resampling regions. A cell records the realized
region, every even spin outside it, and every auxiliary edge whose endpoints
are both outside it. The stopping rule is invariant on each such cell. No
monotonicity or self-avoidance restriction is imposed on the geometric process
producing the regions.

The conclusion is first proved in division-free form, so null cells are handled
exactly. A positive-denominator conditional ratio follows by ordinary real
division. This is the probabilistic adaptive-set step used by small-width
DKKLM; a geometric highest-path stopping rule and its below-path region are not
constructed here.
-/

open scoped BigOperators ENNReal NNReal Classical
open SquareIce Environment.Torus MeasureTheory Set

namespace SquareIce.TorusLimit.DKKLMAuxiliary.AdaptiveRandomSetFiniteEnergy

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior.General
open SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Every even residue outside the proposed resampling region. -/
def offResidues (T : Finset (Vertex L)) : Finset (Vertex L) :=
  Finset.univ.filter fun v => EvenFace (vertexRep L v) ∧ v ∉ T

@[simp] theorem mem_offResidues {T : Finset (Vertex L)} {v : Vertex L} :
    v ∈ offResidues (L := L) T ↔ EvenFace (vertexRep L v) ∧ v ∉ T := by
  simp [offResidues]

theorem even_of_mem_offResidues {T : Finset (Vertex L)} {v : Vertex L}
    (hv : v ∈ offResidues (L := L) T) : EvenFace (vertexRep L v) :=
  (mem_offResidues.mp hv).1

theorem notMem_offResidues (T : Finset (Vertex L)) :
    ∀ v ∈ T, v ∉ offResidues (L := L) T := by
  intro v hvT hv
  exact (mem_offResidues.mp hv).2 hvT

/-- Exactly the edge squares with both even endpoints outside the region. -/
def offSquares (T : Finset (Vertex L)) : Finset (Vertex L) :=
  Finset.univ.filter fun q =>
    (spinEvenEndpoints L q).1 ∈ offResidues T ∧
      (spinEvenEndpoints L q).2 ∈ offResidues T

@[simp] theorem mem_offSquares {T : Finset (Vertex L)} {q : Vertex L} :
    q ∈ offSquares (L := L) T ↔
      (spinEvenEndpoints L q).1 ∈ offResidues T ∧
        (spinEvenEndpoints L q).2 ∈ offResidues T := by
  simp [offSquares]

/-- The auxiliary-edge observation available outside the region. -/
def offEdgeObservation (T : Finset (Vertex L)) (a : State L) :
    offSquares (L := L) T → Bool :=
  fun q => decide (q.1 ∈ a.2)

/-- A genuine DKKLM reveal of the exterior spin/edge data. -/
noncomputable def adaptiveReveal (T : Finset (Vertex L))
    (ξ : offResidues (L := L) T → Bool)
    (θ : offSquares (L := L) T → Bool) : EvenSpinReveal L where
  spinSupport := offResidues T
  edgeSupport := offSquares T
  spinValue := fun v => if hv : v ∈ offResidues T then ξ ⟨v, hv⟩ else false
  edgeValue := fun q => if hq : q ∈ offSquares T then θ ⟨q, hq⟩ else false
  spin_even := fun _ hv => even_of_mem_offResidues hv
  endpoints_mem := by
    intro q hq
    exact mem_offSquares.mp hq

/-- All-plus spins on a region which may depend on the sample. -/
def adaptiveAllPlusEvent (S : State L → Finset (Vertex L)) : Set (State L) :=
  {a | ∀ v ∈ S a, (toSpinState a).1 v = true}

/-- Exact atoms of the adaptive observation. -/
def adaptiveCell (S : State L → Finset (Vertex L))
    (u : Σ T : Finset (Vertex L),
      (offResidues (L := L) T → Bool) × (offSquares (L := L) T → Bool)) :
    Set (State L) :=
  {a | S a = u.1} ∩
    toSpinState ⁻¹' (adaptiveReveal u.1 u.2.1 u.2.2).event

theorem mem_adaptiveCell_observation (S : State L → Finset (Vertex L)) (a : State L) :
    a ∈ adaptiveCell S ⟨S a, residueObservation (offResidues (S a)) a,
      offEdgeObservation (S a) a⟩ := by
  refine ⟨rfl, ?_⟩
  constructor
  · intro v hv
    change v ∈ offResidues (S a) at hv
    simp only [adaptiveReveal, hv, dif_pos, residueObservation]
  · intro q hq
    change q ∈ offSquares (S a) at hq
    change decide (q ∈ a.2) = _
    simp only [adaptiveReveal, hq, dif_pos, offEdgeObservation]

theorem same_offSpins_of_mem_adaptiveCell
    {T : Finset (Vertex L)}
    {ξ : offResidues (L := L) T → Bool} {θ : offSquares (L := L) T → Bool}
    {a b : State L}
    (ha : a ∈ toSpinState ⁻¹' (adaptiveReveal T ξ θ).event)
    (hb : b ∈ toSpinState ⁻¹' (adaptiveReveal T ξ θ).event) :
    ∀ v, EvenFace (vertexRep L v) → v ∉ T →
      (toSpinState a).1 v = (toSpinState b).1 v := by
  intro v hv hvT
  have hvI : v ∈ offResidues (L := L) T := mem_offResidues.mpr ⟨hv, hvT⟩
  have ha' := ha.1 v hvI
  have hb' := hb.1 v hvI
  exact ha'.trans hb'.symm

theorem same_offEdges_of_mem_adaptiveCell
    {T : Finset (Vertex L)}
    {ξ : offResidues (L := L) T → Bool} {θ : offSquares (L := L) T → Bool}
    {a b : State L}
    (ha : a ∈ toSpinState ⁻¹' (adaptiveReveal T ξ θ).event)
    (hb : b ∈ toSpinState ⁻¹' (adaptiveReveal T ξ θ).event) :
    ∀ q, q ∈ offSquares (L := L) T →
      decide (q ∈ a.2) = decide (q ∈ b.2) := by
  intro q hq
  have ha' := ha.2 q hq
  have hb' := hb.2 q hq
  change decide (q ∈ a.2) = (adaptiveReveal T ξ θ).edgeValue q at ha'
  change decide (q ∈ b.2) = (adaptiveReveal T ξ θ).edgeValue q at hb'
  exact ha'.trans hb'.symm

/-- The stopped cell is invariant under precisely its off-region data. -/
def CellStable (C : Set (State L)) (S : State L → Finset (Vertex L))
    (T : Finset (Vertex L)) : Prop :=
  ∀ a b : State L,
    (∀ v, EvenFace (vertexRep L v) → v ∉ T →
      (toSpinState a).1 v = (toSpinState b).1 v) →
    (∀ q, q ∈ offSquares (L := L) T →
      decide (q ∈ a.2) = decide (q ∈ b.2)) →
    ((a ∈ C ∧ S a = T) ↔ (b ∈ C ∧ S b = T))

theorem chargedCell_eq_reveal
    {C : Set (State L)} {S : State L → Finset (Vertex L)}
    {T : Finset (Vertex L)} {ξ : offResidues (L := L) T → Bool}
    {θ : offSquares (L := L) T → Bool}
    (hstable : CellStable C S T) {a : State L}
    (ha : a ∈ C ∩ adaptiveCell S ⟨T, ξ, θ⟩) :
    adaptiveCell S ⟨T, ξ, θ⟩ = toSpinState ⁻¹' (adaptiveReveal T ξ θ).event := by
  ext b
  constructor
  · intro hb
    exact hb.2
  · intro hb
    have hs := same_offSpins_of_mem_adaptiveCell ha.2.2 hb
    have he := same_offEdges_of_mem_adaptiveCell ha.2.2 hb
    have hb' := (hstable a b hs he).mp ⟨ha.1, ha.2.1⟩
    exact ⟨hb'.2, hb⟩

theorem chargedCell_subset_condition
    {C : Set (State L)} {S : State L → Finset (Vertex L)}
    {T : Finset (Vertex L)} {ξ : offResidues (L := L) T → Bool}
    {θ : offSquares (L := L) T → Bool}
    (hstable : CellStable C S T) {a : State L}
    (ha : a ∈ C ∩ adaptiveCell S ⟨T, ξ, θ⟩) :
    adaptiveCell S ⟨T, ξ, θ⟩ ⊆ C := by
  intro b hb
  have hs := same_offSpins_of_mem_adaptiveCell ha.2.2 hb.2
  have he := same_offEdges_of_mem_adaptiveCell ha.2.2 hb.2
  exact ((hstable a b hs he).mp ⟨ha.1, ha.2.1⟩).1

theorem adaptiveAllPlus_inter_cell_of_subset
    {C : Set (State L)} {S : State L → Finset (Vertex L)}
    {T : Finset (Vertex L)} {ξ : offResidues (L := L) T → Bool}
    {θ : offSquares (L := L) T → Bool}
    (hsubC : adaptiveCell S ⟨T, ξ, θ⟩ ⊆ C)
    (hT : ∀ v ∈ T, EvenFace (vertexRep L v)) :
    (C ∩ adaptiveAllPlusEvent S) ∩ adaptiveCell S ⟨T, ξ, θ⟩ =
      adaptiveCell S ⟨T, ξ, θ⟩ ∩ e8SignedEvent (signedPositiveSetEvent T) := by
  rw [e8SignedEvent_signedPositiveSetEvent_eq T hT]
  ext b
  constructor
  · rintro ⟨⟨_hbC, hbplus⟩, hbcell⟩
    refine ⟨hbcell, ?_⟩
    intro v hv
    have hbS : S b = T := hbcell.1
    exact hbplus v (by simpa only [hbS] using hv)
  · rintro ⟨hbcell, hbplus⟩
    refine ⟨⟨hsubC hbcell, ?_⟩, hbcell⟩
    intro v hv
    have hbS : S b = T := hbcell.1
    exact hbplus v (by simpa only [hbS] using hv)

/-- Division-free estimate on any exact spin/edge reveal, including null atoms. -/
theorem inv_mul_mul_e8_preimageReveal_le
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (T : Finset (Vertex L))
    (hTR : ∀ v ∈ T, v ∉ R.spinSupport)
    (hTE : ∀ v ∈ T, EvenFace (vertexRep L v)) :
    ((32 * (c : ℝ) ^ 4) ^ T.card)⁻¹ *
        (e8PMF L c hc).toMeasure.real (toSpinState ⁻¹' R.event) ≤
      (e8PMF L c hc).toMeasure.real
        (toSpinState ⁻¹' R.event ∩ e8SignedEvent (signedPositiveSetEvent T)) := by
  let p := e8PMF L c hc
  let P := toSpinState ⁻¹' R.event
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
    have hsupport : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support :=
      ⟨toSpinState a, haP, haspin⟩
    exact (le_div_iff₀ hP).mp
      (inv_mul_le_e8_reveal_positiveSpinConditionalProbability
        hL c hc R hsupport T hTR hTE)
  · have hzero : p.toMeasure.real P = 0 :=
      le_antisymm (le_of_not_gt hP) measureReal_nonneg
    have hnzero : p.toMeasure.real (P ∩ e8SignedEvent (signedPositiveSetEvent T)) = 0 :=
      measureReal_mono_null Set.inter_subset_left hzero
    change ((32 * (c : ℝ) ^ 4) ^ T.card)⁻¹ * p.toMeasure.real P ≤
      p.toMeasure.real (P ∩ e8SignedEvent (signedPositiveSetEvent T))
    rw [hzero, hnzero, mul_zero]

/-- Raising the exponent of a base at least one lowers its inverse power. -/
theorem inv_pow_le_inv_pow_of_card_le_adaptive {a : ℝ} (ha : 1 ≤ a)
    {k B : ℕ} (hk : k ≤ B) : (a ^ B)⁻¹ ≤ (a ^ k)⁻¹ := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  exact inv_anti₀ (pow_pos ha0 _) (pow_le_pow_right₀ ha hk)

/-- **Adaptive finite energy on the actual E8 law.** -/
theorem inv_mul_mul_le_e8_adaptiveAllPlus
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (C : Set (State L)) (S : State L → Finset (Vertex L))
    (hEven : ∀ a ∈ C, ∀ v ∈ S a, EvenFace (vertexRep L v))
    (hstable : ∀ T, CellStable C S T) (B : ℕ)
    (hcard : ∀ a ∈ C, (S a).card ≤ B) :
    ((32 * (c : ℝ) ^ 4) ^ B)⁻¹ * (e8PMF L c hc).toMeasure.real C ≤
      (e8PMF L c hc).toMeasure.real (C ∩ adaptiveAllPlusEvent S) := by
  classical
  let p := e8PMF L c hc
  let cells := adaptiveCell (L := L) S
  have hdisjoint : Pairwise (fun u v => Disjoint (cells u) (cells v)) := by
    rintro ⟨T, ξ, θ⟩ ⟨U, ξ', θ'⟩ hne
    apply Set.disjoint_left.mpr
    intro a ha hb
    have hTU : T = U := ha.1.symm.trans hb.1
    subst U
    have hξ : ξ = ξ' := by
      funext v
      have ha' := ha.2.1 v.1 v.2
      have hb' := hb.2.1 v.1 v.2
      change (toSpinState a).1 v.1 = (adaptiveReveal T ξ θ).spinValue v.1 at ha'
      change (toSpinState a).1 v.1 = (adaptiveReveal T ξ' θ').spinValue v.1 at hb'
      have hvalue := ha'.symm.trans hb'
      simpa only [adaptiveReveal, v.2, dif_pos] using hvalue
    subst ξ'
    have hθ : θ = θ' := by
      funext q
      have ha' := ha.2.2 q.1 q.2
      have hb' := hb.2.2 q.1 q.2
      change decide (q.1 ∈ a.2) = (adaptiveReveal T ξ θ).edgeValue q.1 at ha'
      change decide (q.1 ∈ a.2) = (adaptiveReveal T ξ θ').edgeValue q.1 at hb'
      have hvalue := ha'.symm.trans hb'
      simpa only [adaptiveReveal, q.2, dif_pos] using hvalue
    subst θ'
    exact hne rfl
  have hcover : ∀ a : State L, ∃ u, a ∈ cells u := by
    intro a
    exact ⟨⟨S a, residueObservation (offResidues (S a)) a,
      offEdgeObservation (S a) a⟩, mem_adaptiveCell_observation S a⟩
  have hsum := measureReal_eq_sum_inter_of_finite_partition p cells hdisjoint hcover C
  have hsumA := measureReal_eq_sum_inter_of_finite_partition p cells hdisjoint hcover
    (C ∩ adaptiveAllPlusEvent S)
  rw [hsum, Finset.mul_sum, hsumA]
  apply Finset.sum_le_sum
  rintro ⟨T, ξ, θ⟩ _hu
  dsimp only [cells]
  by_cases hcharged : ∃ a : State L, a ∈ C ∩ cells ⟨T, ξ, θ⟩
  · obtain ⟨a, haC, haS, haR⟩ := hcharged
    have hpre := chargedCell_eq_reveal (hstable T) ⟨haC, haS, haR⟩
    have hsubC := chargedCell_subset_condition (hstable T) ⟨haC, haS, haR⟩
    have hcellC : C ∩ cells ⟨T, ξ, θ⟩ = cells ⟨T, ξ, θ⟩ :=
      Set.inter_eq_right.mpr hsubC
    have haSeq : S a = T := haS
    have hTEven : ∀ v ∈ T, EvenFace (vertexRep L v) := by
      intro v hv
      have haSeq : S a = T := haS
      rw [← haSeq] at hv
      exact hEven a haC v hv
    have hcellA : (C ∩ adaptiveAllPlusEvent S) ∩ cells ⟨T, ξ, θ⟩ =
        cells ⟨T, ξ, θ⟩ ∩ e8SignedEvent (signedPositiveSetEvent T) :=
      adaptiveAllPlus_inter_cell_of_subset hsubC hTEven
    dsimp only [cells] at hcellC hcellA ⊢
    rw [hcellC, hcellA, hpre]
    have hbase : (1 : ℝ) ≤ 32 * (c : ℝ) ^ 4 := by
      have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
      nlinarith [sq_nonneg ((c : ℝ) ^ 2 - 1)]
    calc
      ((32 * (c : ℝ) ^ 4) ^ B)⁻¹ * p.toMeasure.real
          (toSpinState ⁻¹' (adaptiveReveal T ξ θ).event) ≤
        ((32 * (c : ℝ) ^ 4) ^ T.card)⁻¹ * p.toMeasure.real
          (toSpinState ⁻¹' (adaptiveReveal T ξ θ).event) :=
        mul_le_mul_of_nonneg_right
          (inv_pow_le_inv_pow_of_card_le_adaptive hbase (by rw [← haSeq]; exact hcard a haC)) measureReal_nonneg
      _ ≤ _ := inv_mul_mul_e8_preimageReveal_le hL c hc (adaptiveReveal T ξ θ) T
        (notMem_offResidues T) hTEven
  · have hempty : C ∩ cells ⟨T, ξ, θ⟩ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hcharged ⟨a, ha⟩
    have hzero : p.toMeasure.real (C ∩ cells ⟨T, ξ, θ⟩) = 0 := by
      rw [hempty, measureReal_empty]
    have hnzero : p.toMeasure.real
        ((C ∩ adaptiveAllPlusEvent S) ∩ cells ⟨T, ξ, θ⟩) = 0 := by
      apply measureReal_mono_null _ hzero
      intro b hb
      exact ⟨hb.1.1, hb.2⟩
    rw [hzero, hnzero, mul_zero]

/-- Positive-denominator ratio form of the same actual-E8 estimate. -/
theorem inv_mul_le_e8_adaptiveAllPlus_div
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (C : Set (State L)) (S : State L → Finset (Vertex L))
    (hEven : ∀ a ∈ C, ∀ v ∈ S a, EvenFace (vertexRep L v))
    (hstable : ∀ T, CellStable C S T) (B : ℕ)
    (hcard : ∀ a ∈ C, (S a).card ≤ B)
    (hC : 0 < (e8PMF L c hc).toMeasure.real C) :
    ((32 * (c : ℝ) ^ 4) ^ B)⁻¹ ≤
      (e8PMF L c hc).toMeasure.real (C ∩ adaptiveAllPlusEvent S) /
        (e8PMF L c hc).toMeasure.real C := by
  exact (le_div_iff₀ hC).mpr (inv_mul_mul_le_e8_adaptiveAllPlus
    hL c hc C S hEven hstable B hcard)

end

end SquareIce.TorusLimit.DKKLMAuxiliary.AdaptiveRandomSetFiniteEnergy
