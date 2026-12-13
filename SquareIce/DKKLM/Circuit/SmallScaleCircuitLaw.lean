import Mathlib.GroupTheory.SpecificGroups.KleinFour
import SquareIce.DKKLM.FiniteEnergy.BothZeroSpinLower
import SquareIce.TorusLimit.SmallScaleCircuitWitnesses

set_option warningAsError true

/-!
# Uniform bounded-scale both-zero circuit law

The canonical centre-surrounding diamond and the direct both-zero spin-lower
bound give a common positive constant at every bounded scale.  The edge count
is deliberately crude: indexed edges inject into ordered or reversed pairs of
circuit vertices for even periods at least four, while the period-two carrier
has only four squares.  No period-dependent constant is used.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open GeometricPartialCircuit SmallScaleWitnesses
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior

variable {L : ℕ} [NeZero L]

/-- Unit squares on an even torus of side at least four are determined by
their ordered even diagonal endpoints. -/
lemma spinEvenEndpoints_injective (hL : Even L) (hL4 : 4 ≤ L) :
    Function.Injective (spinEvenEndpoints L) := by
  intro q q' he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  by_cases hq : EvenFace (vertexRep L q) <;> by_cases hq' : EvenFace (vertexRep L q')
  · simpa [spinEvenEndpoints, evenDiagonal, hq, hq', vertexMod_vertexRep] using h₁
  · exfalso
    have hd := congrArg (fun p : Vertex L × Vertex L => p.2 - p.1) he
    simp only [spinEvenEndpoints, evenDiagonal, hq, hq', vertexMod_add,
      vertexMod_vertexRep, ite_true, ite_false] at hd
    have hone : vertexMod L (1, 1) = vertexMod L (-1, 1) := by
      rw [show q + vertexMod L (1, 1) - q = vertexMod L (1, 1) by abel,
        show q' + vertexMod L (0, 1) - (q' + vertexMod L (1, 0)) =
          vertexMod L (-1, 1) by
          calc
            _ = vertexMod L (0, 1) - vertexMod L (1, 0) := by abel
            _ = vertexMod L ((0, 1) - (1, 0)) := (vertexMod_sub _ _ _).symm
            _ = vertexMod L (-1, 1) := by congr 1] at hd
      exact hd
    have hf := congrArg Prod.fst hone
    change ((1 : ℤ) : ZMod L) = ((-1 : ℤ) : ZMod L) at hf
    have hdvd : (L : ℤ) ∣ (-1 : ℤ) - 1 :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (-1) L).mp hf
    have hnot : ¬ (L : ℤ) ∣ (2 : ℤ) := by
      intro hl
      have he' : Even (L : ℤ) := by exact_mod_cast hL
      have hnonneg : 0 ≤ (L : ℤ) := by positivity
      have hle : (L : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hl
      exact (by omega : ¬ (4 : ℤ) ≤ L) (by exact_mod_cast hL4)
    apply hnot
    simpa using hdvd
  · exfalso
    have hd := congrArg (fun p : Vertex L × Vertex L => p.2 - p.1) he
    simp only [spinEvenEndpoints, evenDiagonal, hq, hq', vertexMod_add,
      vertexMod_vertexRep, ite_true, ite_false] at hd
    have hone : vertexMod L (-1, 1) = vertexMod L (1, 1) := by
      rw [show q + vertexMod L (0, 1) - (q + vertexMod L (1, 0)) =
          vertexMod L (-1, 1) by
          calc
            _ = vertexMod L (0, 1) - vertexMod L (1, 0) := by abel
            _ = vertexMod L ((0, 1) - (1, 0)) := (vertexMod_sub _ _ _).symm
            _ = vertexMod L (-1, 1) := by congr 1,
        show q' + vertexMod L (1, 1) - q' = vertexMod L (1, 1) by abel] at hd
      exact hd
    have hf := congrArg Prod.fst hone
    change (((-1 : ℤ)) : ZMod L) = ((1 : ℤ) : ZMod L) at hf
    have hdvd : (L : ℤ) ∣ (1 : ℤ) - (-1 : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) 1 L).mp hf
    have hnot : ¬ (L : ℤ) ∣ (2 : ℤ) := by
      intro hl
      have he' : Even (L : ℤ) := by exact_mod_cast hL
      have hnonneg : 0 ≤ (L : ℤ) := by positivity
      have hle : (L : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hl
      exact (by omega : ¬ (4 : ℤ) ≤ L) (by exact_mod_cast hL4)
    apply hnot
    simpa using hdvd
  · simp only [spinEvenEndpoints, evenDiagonal, hq, hq', vertexMod_add,
      vertexMod_vertexRep, ite_false] at h₁
    exact add_right_cancel h₁

/-- The number of indexed edges is bounded by twice the square of the planar
circuit length, uniformly in the torus period. -/
lemma circuitSquareIndices_card_le_two_mul_length_sq
    (hL : Even L) {γ : List Lattice} (C : ObservationCircuitShape γ) :
    (circuitSquareIndices (L := L) γ).card ≤ 2 * γ.length * γ.length := by
  classical
  by_cases hL2 : L = 2
  · subst L
    have hcard : (circuitSquareIndices (L := 2) γ).card ≤ 4 := by
      calc
        _ ≤ Fintype.card (Vertex 2) := Finset.card_le_univ _
        _ = 4 := by norm_num [Vertex]
    have hlen := C.2.2.2.2
    nlinarith
  · have hL4 : 4 ≤ L := by
      obtain ⟨k, hk⟩ := hL
      have h0 : L ≠ 0 := NeZero.ne L
      omega
    let S : Finset (Vertex L × Vertex L) := (γ.toFinset ×ˢ γ.toFinset).image
      (fun uv => (vertexMod L uv.1, vertexMod L uv.2))
    let T : Finset (Vertex L × Vertex L) := S.image (fun uv => (uv.2, uv.1))
    have hmaps : Set.MapsTo (spinEvenEndpoints L)
        (circuitSquareIndices (L := L) γ : Set (Vertex L))
        ((S ∪ T : Finset (Vertex L × Vertex L)) : Set _) := by
      intro q hq
      obtain ⟨u, v, hp, hobs⟩ := mem_circuitSquareIndices.mp hq
      have hu : u ∈ γ.toFinset := by
        apply List.mem_toFinset.mpr
        rcases hp with hp | hp
        · exact (mem_of_consecutivePair hp).1
        · exact (mem_of_consecutivePair hp).2
      have hv : v ∈ γ.toFinset := by
        apply List.mem_toFinset.mpr
        rcases hp with hp | hp
        · exact (mem_of_consecutivePair hp).2
        · exact (mem_of_consecutivePair hp).1
      have huv : (u, v) ∈ γ.toFinset ×ˢ γ.toFinset := Finset.mem_product.mpr ⟨hu, hv⟩
      rcases hobs with hobs | hobs
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨(u, v), huv, hobs.symm⟩
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(vertexMod L u, vertexMod L v), ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩
        · exact hobs.symm
    have hinj : Set.InjOn (spinEvenEndpoints L)
        (circuitSquareIndices (L := L) γ : Set (Vertex L)) :=
      (spinEvenEndpoints_injective hL hL4).injOn
    calc
      (circuitSquareIndices (L := L) γ).card ≤ (S ∪ T).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
      _ ≤ S.card + T.card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ 2 * (γ.toFinset.card * γ.toFinset.card) := by
        have hS : S.card ≤ γ.toFinset.card * γ.toFinset.card := by
          calc
            S.card ≤ (γ.toFinset ×ˢ γ.toFinset).card := Finset.card_image_le
            _ = γ.toFinset.card * γ.toFinset.card := Finset.card_product _ _
        omega
      _ ≤ 2 * γ.length * γ.length := by
        have hc := List.toFinset_card_le γ
        nlinarith

/-- The canonical small-scale event is contained in the existential negative
circuit preimage. -/
lemma negativeFullOpenCircuit_smallScale_subset [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (seed : Lattice) {r : ℕ} (hr : 4 ≤ r)
    (hsupp : ∀ w ∈ smallScaleCircuit seed r, D.Inside w) :
    includeZeroWinding ⁻¹' e8SignedEvent
        (negativeFullOpenCircuitEvent (L := L) (smallScaleCircuit seed r)) ⊆
      negativeCircuitPreimage D seed r (smallScaleOuter r) := by
  intro a ha
  apply fixed_smallScaleCircuit_mem_negativeCircuitPreimage hr hsupp
  exact ha


/-- The exponent bounding the canonical circuit's planar length at scales at
most `N`. -/
def smallScaleLengthBudget (N : ℕ) : ℕ := 8 * (N + 1) + 1

/-- A positive constant valid for every canonical small-scale circuit at scales
at most `N`, independently of centre, domain and torus period. -/
noncomputable def smallScaleCircuitConstant (c : ℝ≥0) (N : ℕ) : ℝ :=
  ((32 * (c : ℝ) ^ 4) ^ smallScaleLengthBudget N)⁻¹ *
    ((c : ℝ)⁻¹) ^ (2 * smallScaleLengthBudget N * smallScaleLengthBudget N)

lemma smallScaleCircuitConstant_pos (c : ℝ≥0) (hc : 1 ≤ c) (N : ℕ) :
    0 < smallScaleCircuitConstant c N := by
  have hc0 : 0 < (c : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hc)
  unfold smallScaleCircuitConstant
  positivity

/-- The common bounded-scale constant is below the factor produced by
spin-lower finite energy for each particular canonical circuit. -/
lemma smallScaleCircuitConstant_le_fixedFactor (hL : Even L)
    (c : ℝ≥0) (hc : 1 ≤ c) {seed : Lattice} {r N : ℕ}
    (hr : 4 ≤ r) (hrN : r ≤ N) :
    let γ := smallScaleCircuit seed r
    smallScaleCircuitConstant c N ≤
      ((32 * (c : ℝ) ^ 4) ^ (negativeSpinSet (L := L) γ).card)⁻¹ *
        ((c : ℝ)⁻¹) ^ (circuitSquareIndices (L := L) γ).card := by
  dsimp only
  let M := smallScaleLengthBudget N
  let K := 2 * M * M
  have hlen : (smallScaleCircuit seed r).length ≤ M := by
    have h := smallScaleCircuit_length_sub_one_le (seed := seed) (r := r) hrN
    have hlen5 : 5 ≤ (smallScaleCircuit seed r).length :=
      (smallScaleCircuit_observationShape seed hr).2.2.2.2
    dsimp [M, smallScaleLengthBudget]
    omega
  have hspin : (negativeSpinSet (L := L) (smallScaleCircuit seed r)).card ≤ M :=
    (negativeSpinSet_card_le _).trans hlen
  have hedge : (circuitSquareIndices (L := L) (smallScaleCircuit seed r)).card ≤ K := by
    have h := circuitSquareIndices_card_le_two_mul_length_sq (L := L) hL
      (smallScaleCircuit_observationShape seed hr)
    dsimp [K]
    calc
      _ ≤ 2 * (smallScaleCircuit seed r).length * (smallScaleCircuit seed r).length := h
      _ = 2 * ((smallScaleCircuit seed r).length * (smallScaleCircuit seed r).length) := by ring
      _ ≤ 2 * (M * M) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hlen hlen)
      _ = 2 * M * M := by ring
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc0 : 0 < (c : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hc)
  have hc4 : 1 ≤ (c : ℝ) ^ 4 := one_le_pow₀ hc'
  have hA : 1 ≤ 32 * (c : ℝ) ^ 4 := by nlinarith
  have hApow : (32 * (c : ℝ) ^ 4) ^
      (negativeSpinSet (L := L) (smallScaleCircuit seed r)).card ≤
      (32 * (c : ℝ) ^ 4) ^ M := pow_le_pow_right₀ hA hspin
  have hApos : 0 < (32 * (c : ℝ) ^ 4) ^
      (negativeSpinSet (L := L) (smallScaleCircuit seed r)).card := by positivity
  have hinv : ((32 * (c : ℝ) ^ 4) ^ M)⁻¹ ≤
      ((32 * (c : ℝ) ^ 4) ^
        (negativeSpinSet (L := L) (smallScaleCircuit seed r)).card)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hApos hApow
  have hB : ((c : ℝ)⁻¹) ^ K ≤
      ((c : ℝ)⁻¹) ^ (circuitSquareIndices (L := L)
        (smallScaleCircuit seed r)).card := by
    apply pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hc') hedge
  unfold smallScaleCircuitConstant
  change ((32 * (c : ℝ) ^ 4) ^ M)⁻¹ * ((c : ℝ)⁻¹) ^ K ≤ _
  exact mul_le_mul hinv hB (by positivity) (by positivity)

/-- **Uniform bounded-scale circuit law on literal both-zero winding.**
Conditioning is only on the positive reveal.  The lower bound is common to
all centres and all domains containing the canonical circuit, and to every
`4 ≤ r ≤ N`, independently of the torus period. -/
theorem smallScaleCircuitConstant_le_zeroWinding_negativeCircuitConditionalProbability
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    {R : EvenSpinReveal L} (hR : IsHomogeneousOpenReveal D R)
    (c : ℝ≥0) (hc : 1 ≤ c)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (seed : Lattice) {r N : ℕ} (hr : 4 ≤ r) (hrN : r ≤ N)
    (hsupp : ∀ w ∈ smallScaleCircuit seed r, D.Inside w)
    (hfree : ∀ q ∈ circuitSquareIndices (smallScaleCircuit seed r),
      q ∉ R.edgeSupport)
    (hP : 0 < (zeroWindingPMF L c hc).toOuterMeasure
      (includeZeroWinding ⁻¹' e8OpenBoundaryEvent D R.edgeSupport)) :
    let E := negativeCircuitPreimage D seed r (smallScaleOuter r)
    let P := e8OpenBoundaryEvent D R.edgeSupport
    smallScaleCircuitConstant c N ≤
      (zeroWindingPMF L c hc).toMeasure.real ((includeZeroWinding ⁻¹' P) ∩ E) /
        (zeroWindingPMF L c hc).toMeasure.real (includeZeroWinding ⁻¹' P) := by
  dsimp only
  let γ := smallScaleCircuit seed r
  let U : Set (State L) := e8SignedEvent (negativeFullOpenCircuitEvent (L := L) γ)
  let P : Set (State L) := e8OpenBoundaryEvent D R.edgeSupport
  let E : Set (ZeroWindingState L) := negativeCircuitPreimage D seed r (smallScaleOuter r)
  have hfixed := inv_mul_pow_le_zeroWinding_negativeFullOpenCircuitConditionalProbability
    hL hD hR c hc h (smallScaleCircuit_observationShape seed hr)
    (GeometricPartialCircuit.interiorObservationCircuitSupport_iff_inside.mpr hsupp)
    hfree hP
  have hconst := smallScaleCircuitConstant_le_fixedFactor (L := L) (seed := seed) hL c hc hr hrN
  dsimp only at hfixed hconst
  have hsub : includeZeroWinding ⁻¹' (P ∩ U) ⊆
      (includeZeroWinding ⁻¹' P) ∩ E := by
    intro a ha
    exact ⟨ha.1, negativeFullOpenCircuit_smallScale_subset D seed hr hsupp ha.2⟩
  have hmass := measureReal_mono (μ := (zeroWindingPMF L c hc).toMeasure) hsub
  calc
    smallScaleCircuitConstant c N ≤
        ((32 * (c : ℝ) ^ 4) ^ (negativeSpinSet (L := L) γ).card)⁻¹ *
          ((c : ℝ)⁻¹) ^ (circuitSquareIndices (L := L) γ).card := hconst
    _ ≤ (zeroWindingPMF L c hc).toMeasure.real (includeZeroWinding ⁻¹' (P ∩ U)) /
        (zeroWindingPMF L c hc).toMeasure.real (includeZeroWinding ⁻¹' P) := hfixed
    _ ≤ (zeroWindingPMF L c hc).toMeasure.real ((includeZeroWinding ⁻¹' P) ∩ E) /
        (zeroWindingPMF L c hc).toMeasure.real (includeZeroWinding ⁻¹' P) :=
      div_le_div_of_nonneg_right hmass measureReal_nonneg

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower
