import SquareIce.DKKLM.FiniteEnergy.SignedOpenFiniteEnergyClient
import SquareIce.TorusLimit.GeometricPartialCircuitEvents

set_option warningAsError true

/-!
# Finite energy after summing over changing signed exterior fibres

The fixed-coordinate opening estimate is summed over an arbitrary family of
fixed even-spin/positive-edge observations. The conditioning and opening
events live on the same actual normalized projected E8 law. No both-zero or
circuit conclusion is asserted in this module.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open GeometricPartialCircuit
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected

variable {L : ℕ} [NeZero L]

/-- The fixed even-spin/positive-edge observation belongs to `Q`, and every
negative edge in `K` is open. Other negative coordinates remain summed over. -/
def exteriorOpenEvent (Q : Set ((Vertex L → Bool) × (Vertex L → Bool)))
    (K : Finset (Vertex L)) : Set (TorusSignedState L) :=
  {z | (z.1, z.2.1) ∈ Q ∧ ∀ q ∈ K, z.2.2 q = true}

omit [NeZero L] in
@[simp] lemma mem_exteriorOpenEvent {Q : Set ((Vertex L → Bool) × (Vertex L → Bool))}
    {K : Finset (Vertex L)} {z : TorusSignedState L} :
    z ∈ exteriorOpenEvent Q K ↔ (z.1, z.2.1) ∈ Q ∧ ∀ q ∈ K, z.2.2 q = true :=
  Iff.rfl

/-- Exact real mass of a summed exterior-fibre event on the normalized
projected law. -/
theorem normalizedProjected_measureReal_exteriorOpenEvent
    [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (Q : Set ((Vertex L → Bool) × (Vertex L → Bool))) (K : Finset (Vertex L)) :
    (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
        (exteriorOpenEvent Q K) =
      ∑ x ∈ (Set.toFinite Q).toFinset,
        projectedNegativeOpenFibreMass hL (c : ℝ) R x.1 x.2 K /
          totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R) := by
  classical
  have hmeasure :
      (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
          (exteriorOpenEvent Q K) =
        ((normalizedProjectedTorusSignedPMF L hL c hc R h).toOuterMeasure
          (exteriorOpenEvent Q K)).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (Set.toFinite _).measurableSet]
  rw [hmeasure, PMF.toOuterMeasure_apply_fintype]
  have hne (z : TorusSignedState L) (_ : z ∈ (Finset.univ : Finset (TorusSignedState L))) :
      (exteriorOpenEvent Q K).indicator
        (normalizedProjectedTorusSignedPMF L hL c hc R h) z ≠ ∞ := by
    by_cases hz : z ∈ exteriorOpenEvent Q K <;>
      simp [hz, PMF.apply_ne_top]
  rw [ENNReal.toReal_sum hne]
  simp only [Set.indicator_apply, apply_ite,
    normalizedProjected_apply_toReal hL c hc R h, ENNReal.toReal_zero]
  let F : TorusSignedState L → ℝ := fun z =>
    if z ∈ exteriorOpenEvent Q K then
      projectedTorusSignedJointWeight hL (c : ℝ) R z /
        totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R) else 0
  change (∑ z : TorusSignedState L, F z) = _
  let e := Equiv.prodAssoc (Vertex L → Bool) (Vertex L → Bool)
    (OrderDual (Vertex L → Bool))
  rw [← Equiv.sum_comp e F]
  rw [Fintype.sum_prod_type]
  simp only [F, e, Equiv.prodAssoc_apply, mem_exteriorOpenEvent]
  have hfactor (x : (Vertex L → Bool) × (Vertex L → Bool)) :
      (∑ bm : OrderDual (Vertex L → Bool),
        if (x.1, x.2) ∈ Q ∧ ∀ q ∈ K, bm q = true then
          projectedTorusSignedJointWeight hL (c : ℝ) R (x.1, x.2, bm) /
            totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R) else 0) =
        if (x.1, x.2) ∈ Q then
          projectedNegativeOpenFibreMass hL (c : ℝ) R x.1 x.2 K /
            totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R) else 0 := by
    by_cases hx : (x.1, x.2) ∈ Q
    · simp only [hx, true_and]
      rw [← Finset.sum_filter]
      simp [projectedNegativeOpenFibreMass, allOpen, Finset.sum_div]
      rfl
    · simp [hx]
  simp_rw [hfactor]
  rw [← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun x : (Vertex L → Bool) × (Vertex L → Bool) =>
      (x.1, x.2) ∈ Q) = (Set.toFinite Q).toFinset := by
    ext x
    simp
  rw [hfilter]

/-- The per-fibre finite-energy bounds sum with a common per-edge lower
bound.  No individual exterior fibre is required to have positive mass. -/
theorem pow_card_mul_normalizedProjected_measureReal_exteriorOpenEvent_empty_le
    [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (Q : Set ((Vertex L → Bool) × (Vertex L → Bool))) (K : Finset (Vertex L))
    (η : ℝ) (hη : 0 ≤ η)
    (hlower : ∀ x : (Vertex L → Bool) × (Vertex L → Bool), x ∈ Q → ∀ q ∈ K,
      η ≤ torusSignedCoupling false R.edgeSupport R.negativeEdges (c : ℝ)⁻¹ x.1 q) :
    η ^ K.card *
        (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
          (exteriorOpenEvent Q ∅) ≤
      (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
        (exteriorOpenEvent Q K) := by
  classical
  rw [normalizedProjected_measureReal_exteriorOpenEvent,
    normalizedProjected_measureReal_exteriorOpenEvent, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  have hxQ : x ∈ Q := (Set.toFinite Q).mem_toFinset.mp hx
  have hprod : η ^ K.card ≤
      ∏ q ∈ K, torusSignedCoupling false R.edgeSupport R.negativeEdges
        (c : ℝ)⁻¹ x.1 q := by
    calc
      η ^ K.card = ∏ q ∈ K, η := by simp
      _ ≤ _ := Finset.prod_le_prod (fun q _ => hη) (fun q hq => hlower x hxQ q hq)
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hM (J : Finset (Vertex L)) :
      0 ≤ projectedNegativeOpenFibreMass hL (c : ℝ) R x.1 x.2 J := by
    apply Finset.sum_nonneg
    intro bm _hbm
    exact projectedTorusSignedJointWeight_nonneg hL hc' R (x.1, x.2, bm)
  have hfibre : η ^ K.card *
        projectedNegativeOpenFibreMass hL (c : ℝ) R x.1 x.2 ∅ ≤
      projectedNegativeOpenFibreMass hL (c : ℝ) R x.1 x.2 K := by
    calc
      η ^ K.card * projectedNegativeOpenFibreMass hL (c : ℝ) R x.1 x.2 ∅ ≤
          (∏ q ∈ K, torusSignedCoupling false R.edgeSupport R.negativeEdges
            (c : ℝ)⁻¹ x.1 q) *
            projectedNegativeOpenFibreMass hL (c : ℝ) R x.1 x.2 ∅ :=
        mul_le_mul_of_nonneg_right hprod (hM ∅)
      _ ≤ _ := prod_negativeCoupling_mul_projectedMass_zero_le_projectedMass
        hL hc' R x.1 x.2 K
  have hT : 0 ≤ totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R) :=
    (totalMass_projectedTorusSignedJointWeight_pos L hL c hc R h).le
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hfibre (inv_nonneg.mpr hT)

/-- Conditional-probability form of the changing-exterior estimate. -/
theorem pow_card_le_normalizedProjected_exteriorConditionalProbability
    [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (Q : Set ((Vertex L → Bool) × (Vertex L → Bool))) (K : Finset (Vertex L))
    (η : ℝ) (hη : 0 ≤ η)
    (hlower : ∀ x : (Vertex L → Bool) × (Vertex L → Bool), x ∈ Q → ∀ q ∈ K,
      η ≤ torusSignedCoupling false R.edgeSupport R.negativeEdges (c : ℝ)⁻¹ x.1 q)
    (hQ : 0 < (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
      (exteriorOpenEvent Q ∅)) :
    η ^ K.card ≤
      (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
          (exteriorOpenEvent Q K) /
        (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
          (exteriorOpenEvent Q ∅) := by
  apply (le_div_iff₀ hQ).mpr
  exact pow_card_mul_normalizedProjected_measureReal_exteriorOpenEvent_empty_le
    hL c hc R h Q K η hη hlower

private theorem relation_of_consecutivePair {R : Lattice → Lattice → Prop}
    {γ : List Lattice} (hchain : γ.IsChain R) {u v : Lattice}
    (h : ConsecutivePair γ u v) : R u v := by
  obtain ⟨pre, post, rfl⟩ := h
  induction pre generalizing u v with
  | nil =>
      change List.IsChain R (u :: v :: post) at hchain
      exact (List.isChain_cons_cons.mp hchain).1
  | cons a pre ih =>
      change List.IsChain R (a :: (pre ++ u :: v :: post)) at hchain
      apply ih
      exact hchain.tail

/-- Every square indexing a consecutive edge of the prescribed circuit. -/
noncomputable def circuitSquareIndices (γ : List Lattice) : Finset (Vertex L) := by
  classical
  exact Finset.univ.filter fun q => ∃ u v,
    (ConsecutivePair γ u v ∨ ConsecutivePair γ v u) ∧ ObservationEdge q u v

lemma mem_circuitSquareIndices {γ : List Lattice} {q : Vertex L} :
    q ∈ circuitSquareIndices γ ↔ ∃ u v,
      (ConsecutivePair γ u v ∨ ConsecutivePair γ v u) ∧ ObservationEdge q u v := by
  classical
  simp [circuitSquareIndices]

/-- Additional exterior restriction forcing negative spins on a circuit. -/
def negativeCircuitExterior (A : Set ((Vertex L → Bool) × (Vertex L → Bool)))
    (γ : List Lattice) : Set ((Vertex L → Bool) × (Vertex L → Bool)) :=
  {x | x ∈ A ∧ ∀ u ∈ γ, x.1 (vertexMod L u) = false}

/-- The fixed negative open-circuit event on the full signed carrier. -/
def negativeFullOpenCircuitEvent (γ : List Lattice) : Set (TorusSignedState L) :=
  {z | OpenObservationCircuit z.1 z.2.2 false γ}

/-- On an unrevealed circuit cylinder, negative spins and openings produce a
literal signed open circuit, including the edge-indexing witnesses. -/
theorem exteriorOpenEvent_negativeCircuitExterior_subset
    (hL : Even L) {γ : List Lattice} (C : ObservationCircuitShape γ)
    (A : Set ((Vertex L → Bool) × (Vertex L → Bool))) :
    exteriorOpenEvent (negativeCircuitExterior A γ) (circuitSquareIndices γ) ⊆
      negativeFullOpenCircuitEvent γ := by
  rintro z ⟨⟨_hA, hspin⟩, hopen⟩
  refine ⟨C, hspin, ?_, ?_⟩
  · intro u v hp
    have huγ : u ∈ γ := hp.elim (fun h => (mem_of_consecutivePair h).1)
      (fun h => (mem_of_consecutivePair h).2)
    have hu : EvenFace u := List.forall_iff_forall_mem.mp C.1 u huγ
    have huv : DiagonalAdjacent u v := hp.elim
      (fun h => (relation_of_consecutivePair C.2.1 h).1)
      (fun h => diagonalAdjacent_symm (relation_of_consecutivePair C.2.1 h).1)
    exact exists_observationEdge_of_diagonalAdjacent hL hu huv
  · intro u v q hp hq
    exact hopen q (mem_circuitSquareIndices.mpr ⟨u, v, hp, hq⟩)

/-- The explicit coupling evaluation on an unrevealed circuit edge. -/
lemma inv_le_coupling_of_mem_negativeCircuitExterior
    (_hL : Even L) (c : ℝ≥0) (R : EvenSpinReveal L)
    {γ : List Lattice} {A : Set ((Vertex L → Bool) × (Vertex L → Bool))}
    {x : (Vertex L → Bool) × (Vertex L → Bool)}
    (hx : x ∈ negativeCircuitExterior A γ)
    {q : Vertex L} (hqK : q ∈ circuitSquareIndices γ)
    (hqR : q ∉ R.edgeSupport) :
    (c : ℝ)⁻¹ ≤ torusSignedCoupling false R.edgeSupport R.negativeEdges
      (c : ℝ)⁻¹ x.1 q := by
  obtain ⟨u, v, hp, hq⟩ := mem_circuitSquareIndices.mp hqK
  have hu : u ∈ γ := hp.elim (fun h => (mem_of_consecutivePair h).1)
    (fun h => (mem_of_consecutivePair h).2)
  have hv : v ∈ γ := hp.elim (fun h => (mem_of_consecutivePair h).2)
    (fun h => (mem_of_consecutivePair h).1)
  have hend : x.1 (spinEvenEndpoints L q).1 = false ∧
      x.1 (spinEvenEndpoints L q).2 = false := by
    rcases hq with hq | hq
    · rw [hq]
      exact ⟨hx.2 u hu, hx.2 v hv⟩
    · rw [hq]
      exact ⟨hx.2 v hv, hx.2 u hu⟩
  have hn : q ∉ R.negativeEdges := by
    intro hm
    exact hqR (Finset.mem_of_mem_filter q hm)
  rw [torusSignedCoupling_of_notMem false R.edgeSupport R.negativeEdges
    (c : ℝ)⁻¹ x.1 hqR hn, torusSignedCoupling_empty]
  change (c : ℝ)⁻¹ ≤ if x.1 (spinEvenEndpoints L q).1 = false ∧
    x.1 (spinEvenEndpoints L q).2 = false then (c : ℝ)⁻¹ else 0
  rw [if_pos hend]

/-- A uniform lower bound for an actual negative open circuit after summing
over every compatible exterior observation. The constant depends only on the
mass parameter and circuit-edge count, not on the exterior. -/
theorem pow_card_le_normalizedProjected_negativeCircuitConditionalProbability
    [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    {γ : List Lattice} (C : ObservationCircuitShape γ)
    (A : Set ((Vertex L → Bool) × (Vertex L → Bool)))
    (hfree : ∀ q ∈ circuitSquareIndices γ, q ∉ R.edgeSupport)
    (hQ : 0 < (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
      (exteriorOpenEvent (negativeCircuitExterior A γ) ∅)) :
    ((c : ℝ)⁻¹) ^ (circuitSquareIndices (L := L) γ).card ≤
      (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
          (negativeFullOpenCircuitEvent (L := L) γ ∩
            exteriorOpenEvent (negativeCircuitExterior A γ) ∅) /
        (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
          (exteriorOpenEvent (negativeCircuitExterior A γ) ∅) := by
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hη : 0 ≤ (c : ℝ)⁻¹ := inv_nonneg.mpr (zero_le_one.trans hc')
  have hlower : ∀ x : (Vertex L → Bool) × (Vertex L → Bool),
      x ∈ negativeCircuitExterior A γ → ∀ q ∈ circuitSquareIndices γ,
        (c : ℝ)⁻¹ ≤ torusSignedCoupling false R.edgeSupport R.negativeEdges
          (c : ℝ)⁻¹ x.1 q := by
    intro x hx q hq
    exact inv_le_coupling_of_mem_negativeCircuitExterior hL c R hx hq (hfree q hq)
  have hbound := pow_card_le_normalizedProjected_exteriorConditionalProbability
    hL c hc R h (negativeCircuitExterior A γ) (circuitSquareIndices γ)
    (c : ℝ)⁻¹ hη hlower hQ
  apply hbound.trans
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  apply measureReal_mono
  · intro z hz
    exact ⟨exteriorOpenEvent_negativeCircuitExterior_subset hL C A hz,
      hz.1, by simp⟩
  · rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.toFinite _).measurableSet]
    exact CircuitBoundReduction.pmf_toOuterMeasure_ne_top _ _

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior
