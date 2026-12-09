import SquareIce.TorusLimit.DKKLMCrossDomainMarkov
import SquareIce.TorusLimit.E8WindowCircuitComparison

set_option autoImplicit false
set_option warningAsError true

/-!
# Conditional product bound for circuit events

We iterate the signed FKG comparison under a homogeneous positive boundary
for the circuit gluing in Duminil-Copin, Kozlowski, Lammers and Manolescu,
Lemma 19.1, arXiv:2603.06268v1. The product estimate keeps any exterior
event and an initial decreasing interior event. Each factor is a
single-event lower bound under the homogeneous positive boundary.
-/

open scoped ENNReal NNReal
open SquareIce Environment.Torus ProbabilityTheory MeasureTheory Set

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume ProjectedSignedLaw Lemma18_5Transport

private def signedEventPrefix {L : ℕ} [NeZero L] (A : ℕ → Set (TorusSignedState L))
    (m : ℕ) : Set (TorusSignedState L) := {z | ∀ j < m, z ∈ A j}

private theorem e8SignedEvent_signedEventPrefix {L : ℕ} [NeZero L]
    (A : ℕ → Set (TorusSignedState L)) (m : ℕ) :
    e8SignedEvent (signedEventPrefix A m) = {z | ∀ j < m, z ∈ e8SignedEvent (A j)} := rfl

private theorem e8SignedEvent_inter {L : ℕ} [NeZero L] (A B : Set (TorusSignedState L)) :
    e8SignedEvent (A ∩ B) = e8SignedEvent A ∩ e8SignedEvent B := rfl

private theorem pmfMass_ne_top {α : Type*} (p : PMF α) (A : Set α) :
    p.toOuterMeasure A ≠ ∞ := by
  rw [PMF.toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top A

/-- Iterating the local signed FKG comparison gives the product bound for a
finite family of decreasing events in the same positive-boundary window. -/
theorem zeroWindingPMF_openBoundary_decreasing_prefix_mul_le
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    {R : EvenSpinReveal L} (hR : IsHomogeneousOpenReveal D R)
    (c : ℝ≥0) (hc : 1 ≤ c) {B : Set (TorusSignedState L)}
    (hB : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ B → s ∈ B)
    (hBint : IsE8WindowInteriorEvent D (e8SignedEvent B))
    {V : Set (State L)} (hV : IsE8WindowExteriorEvent D V)
    (A : ℕ → Set (TorusSignedState L)) (m : ℕ) (δ : ℝ≥0∞)
    (hA : ∀ j < m, ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ A j → s ∈ A j)
    (hAint : ∀ j < m, IsE8WindowInteriorEvent D (e8SignedEvent (A j))) :
    let μ := (zeroWindingPMF L c hc).toOuterMeasure
    let P := includeZeroWinding ⁻¹' e8OpenBoundaryEvent D R.edgeSupport
    let E := P ∩ (includeZeroWinding ⁻¹' e8SignedEvent B ∩ includeZeroWinding ⁻¹' V)
    (∀ j < m, δ ≤ μ (P ∩ includeZeroWinding ⁻¹' e8SignedEvent (A j)) / μ P) →
    δ ^ m * μ E ≤
      μ (E ∩ {a | ∀ j < m, includeZeroWinding a ∈ e8SignedEvent (A j)}) := by
  dsimp only
  intro hprob
  let p := zeroWindingPMF L c hc
  let μ := p.toOuterMeasure
  let P : Set (ZeroWindingState L) := includeZeroWinding ⁻¹' e8OpenBoundaryEvent D R.edgeSupport
  let E : Set (ZeroWindingState L) :=
    P ∩ (includeZeroWinding ⁻¹' e8SignedEvent B ∩ includeZeroWinding ⁻¹' V)
  let W (j : ℕ) : Set (ZeroWindingState L) :=
    E ∩ {a | ∀ k < j, includeZeroWinding a ∈ e8SignedEvent (A k)}
  have hw (j : ℕ) :
      W j = P ∩ (includeZeroWinding ⁻¹' e8SignedEvent (B ∩ signedEventPrefix A j) ∩
        includeZeroWinding ⁻¹' V) := by
    ext a
    simp only [W, E, e8SignedEvent_inter, e8SignedEvent_signedEventPrefix, mem_inter_iff,
      mem_preimage, mem_ofPred_eq]
    tauto
  have hbound (j : ℕ) (hj : j ≤ m) : δ ^ j * μ E ≤ μ (W j) := by
    induction j with
    | zero =>
      have hW : W 0 = E := by ext a; simp [W]
      rw [pow_zero, one_mul, hW]
    | succ j ih =>
      have hjm : j < m := hj
      have hdec : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ B ∩ signedEventPrefix A j →
          s ∈ B ∩ signedEventPrefix A j :=
        fun _ _ h ha => ⟨hB h ha.1, fun k hk => hA k (hk.trans hjm) h (ha.2 k hk)⟩
      have hint : IsE8WindowInteriorEvent D (e8SignedEvent (B ∩ signedEventPrefix A j)) := by
        rw [e8SignedEvent_inter]
        refine hBint.inter ?_
        rw [e8SignedEvent_signedEventPrefix]
        intro a b h₁ h₂ h₃ h₄
        exact ⟨fun ha k hk => (hAint k (hk.trans hjm) h₁ h₂ h₃ h₄).mp (ha k hk),
          fun hb k hk => (hAint k (hk.trans hjm) h₁ h₂ h₃ h₄).mpr (hb k hk)⟩
      have hstep : δ * μ (W j) ≤ μ (W (j + 1)) := by
        by_cases hz : μ (W j) = 0
        · rw [hz, mul_zero]
          exact zero_le
        have hpos : 0 < μ (W j) := pos_iff_ne_zero.mpr hz
        rw [hw] at hpos
        have h := zeroWindingPMF_openBoundary_decreasing_comparison_exterior hL hD hR c hc
          (hA j hjm) hdec (hAint j hjm) hint hV hpos
        have hnext :
            W (j + 1) =
              P ∩ ((includeZeroWinding ⁻¹' e8SignedEvent (A j) ∩
                includeZeroWinding ⁻¹' e8SignedEvent (B ∩ signedEventPrefix A j)) ∩
                  includeZeroWinding ⁻¹' V) := by
          ext a
          simp only [W, E, e8SignedEvent_inter, e8SignedEvent_signedEventPrefix, mem_inter_iff,
            mem_preimage, mem_ofPred_eq]
          constructor
          · rintro ⟨⟨hp, hb, hv⟩, hAll⟩
            exact ⟨hp, ⟨hAll j (Nat.lt_succ_self j), hb,
              fun k hk => hAll k (lt_trans hk (Nat.lt_succ_self j))⟩, hv⟩
          · rintro ⟨hp, ⟨hu, hb, hAll⟩, hv⟩
            refine ⟨⟨hp, hb, hv⟩, fun k hk => ?_⟩
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk | rfl
            · exact hAll k hk
            · exact hu
        rw [← hw, ← hnext] at h
        exact (ENNReal.le_div_iff_mul_le (Or.inl hz)
          (Or.inl (pmfMass_ne_top p _))).mp ((hprob j hjm).trans h)
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_right (ih hjm.le) δ).trans hstep
  exact hbound m le_rfl

/-- A chain of partial negative-circuit events has the same product bound.
The support hypothesis concerns only the edges not already supplied by the
prescribed sets. The initial event fixes the actual negative open edges
along the retained boundaries. -/
theorem zeroWindingPMF_openBoundary_partialCircuits_mul_le
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    {R : EvenSpinReveal L} (hR : IsHomogeneousOpenReveal D R)
    (c : ℝ≥0) (hc : 1 ≤ c) (H : Finset (Vertex L))
    (hH : ∀ q ∈ H, D.InsideSquare q ∨ D.CrossingSquare q)
    {V : Set (State L)} (hV : IsE8WindowExteriorEvent D V)
    (F : ℕ → Set (Finset (Vertex L))) (J : ℕ → Finset (Vertex L)) (m : ℕ) (δ : ℝ≥0∞)
    (hF : ∀ j < m, ∀ K ∈ F j, ∀ q ∈ K, q ∉ J j → D.InsideSquare q ∨ D.CrossingSquare q) :
    let μ := (zeroWindingPMF L c hc).toOuterMeasure
    let P := includeZeroWinding ⁻¹' e8OpenBoundaryEvent D R.edgeSupport
    let E := P ∩ (includeZeroWinding ⁻¹' e8SignedEvent (negativeOpenFamilyEvent {H} ∅) ∩
      includeZeroWinding ⁻¹' V)
    (∀ j < m, δ ≤ μ (P ∩ includeZeroWinding ⁻¹' e8SignedEvent (negativeOpenFamilyEvent (F j) (J j))) /
      μ P) →
    δ ^ m * μ E ≤
      μ (E ∩ {a | ∀ j < m, ∃ K ∈ F j, ∀ q ∈ K,
        q ∈ J j ∨ q ∈ spinSignedOpenEdges (torusSpin (includeZeroWinding a).1) (includeZeroWinding a).2 false}) := by
  have hHinterior := isE8WindowInteriorEvent_negativeOpenFamilyEvent (D := D) hL {H} ∅ (by
    intro K hK q hq _
    rw [Set.mem_singleton_iff.mp hK] at hq
    exact hH q hq)
  have hA (j : ℕ) (hj : j < m) :
      IsE8WindowInteriorEvent D (e8SignedEvent (negativeOpenFamilyEvent (F j) (J j))) :=
    isE8WindowInteriorEvent_negativeOpenFamilyEvent hL (F j) (J j) (hF j hj)
  simpa only [mem_e8SignedEvent_negativeOpenFamilyEvent_iff] using
    zeroWindingPMF_openBoundary_decreasing_prefix_mul_le hL hD hR c hc
      (negativeOpenFamilyEvent_decreasing {H} ∅) hHinterior hV
      (fun j => negativeOpenFamilyEvent (F j) (J j)) m δ
      (fun j _ => negativeOpenFamilyEvent_decreasing (F j) (J j)) hA

end SquareIce.TorusLimit.DKKLMAuxiliary
