import SquareIce.TorusLimit.DKKLMSpinLaw

/-!
# Fibre normalization for fixed even spins and open edges

This file contains the finite-sum part of DKKLM (261).  The geometric
identification of the valid odd-spin completion fibre is a separate input:
`oddSpinCompletionCount` is its literal cardinality on the canonical spin
sample space.  The both-zero-winding law remains the actual filtered E8 law.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce.Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

/-- Raw weight in a finite event, with no additional normalization. -/
noncomputable def finEventWeight {α : Type*} [Fintype α] (w : α → ℝ≥0)
    (E : Set α) : ℝ≥0 := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a => a ∈ E), w a

/-- Number of valid completions in a finite event. -/
noncomputable def validCompletionCount {α : Type*} [Fintype α]
    (E : Set α) (Q : α → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a => a ∈ E ∧ Q a)).card

/-- A positive atom in a finite event makes its raw denominator positive. -/
theorem finEventWeight_pos_of_mem {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (E : Set α) {a : α} (haE : a ∈ E) (ha : 0 < w a) :
    0 < finEventWeight w E := by
  classical
  unfold finEventWeight
  apply Finset.sum_pos' (fun _ _ => zero_le)
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, haE⟩, ha⟩

/-- A supported weight which is constant on valid completions sums to that
constant times the literal completion cardinality. -/
theorem finEventWeight_eq_base_mul_count {α : Type*} [Fintype α]
    (w : α → ℝ≥0) (E : Set α) (Q : α → Prop) (v : ℝ≥0)
    (hq : ∀ a ∈ E, Q a → w a = v) (hnq : ∀ a ∈ E, ¬Q a → w a = 0) :
    finEventWeight w E = v * (validCompletionCount E Q : ℝ≥0) := by
  classical
  unfold finEventWeight validCompletionCount
  calc
    (∑ a ∈ Finset.univ.filter (fun a => a ∈ E), w a) =
        ∑ a ∈ Finset.univ.filter (fun a => a ∈ E), if Q a then v else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hQ : Q a
      · simp only [hQ, if_true]
        exact hq a (Finset.mem_filter.mp ha).2 hQ
      · simp only [hQ, if_false]
        exact hnq a (Finset.mem_filter.mp ha).2 hQ
    _ = v * ((Finset.univ.filter (fun a => a ∈ E ∧ Q a)).card : ℝ≥0) := by
      have hfilter : (Finset.univ.filter (fun a => a ∈ E)).filter Q =
          Finset.univ.filter (fun a => a ∈ E ∧ Q a) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        hfilter]
      exact mul_comm _ _

/-- Event mass for any pointwise normalized finite weight. -/
theorem tsum_indicator_of_apply_eq_weight {α : Type*} [Fintype α]
    (p : PMF α) (w : α → ℝ≥0) (Z : ℝ≥0)
    (hp : ∀ a, p a = (w a : ℝ≥0∞) / (Z : ℝ≥0)) (E : Set α) :
    (∑' a, E.indicator p a) = (finEventWeight w E : ℝ≥0∞) / (Z : ℝ≥0∞) := by
  classical
  rw [tsum_fintype]
  simp only [Set.indicator_apply, hp]
  rw [← Finset.sum_filter]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum]
  rfl

/-- Conditioning a normalized finite weight divides by the raw weight of the
conditioning event.  Outside the event both sides vanish. -/
theorem filter_apply_of_apply_eq_weight {α : Type*} [Fintype α]
    (p : PMF α) (w : α → ℝ≥0) (Z : ℝ≥0) (hZ : Z ≠ 0)
    (hp : ∀ a, p a = (w a : ℝ≥0∞) / (Z : ℝ≥0)) (E : Set α)
    (hE : ∃ a ∈ E, a ∈ p.support) (a : α) :
    (p.filter E hE) a = E.indicator
      (fun a => (w a : ℝ≥0∞) / (finEventWeight w E : ℝ≥0∞)) a := by
  classical
  by_cases ha : a ∈ E
  · rw [PMF.filter_apply, Set.indicator_of_mem ha, Set.indicator_of_mem ha,
      tsum_indicator_of_apply_eq_weight p w Z hp E, hp a, ← div_eq_mul_inv]
    exact ENNReal.mul_div_mul_right _ _
      (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hZ))
  · rw [PMF.filter_apply_eq_zero_of_notMem hE ha, Set.indicator_of_notMem ha]

/-- Agreement of two Boolean fields on the actual even-face coordinates. -/
def SameEvenSpins {L : ℕ} (σ τ : Vertex L → Bool) : Prop :=
  ∀ x : Vertex L, EvenFace (vertexRep L x) → σ x = τ x

/-- Fixed even spins and fixed open even edges on the canonical spin state. -/
def FixedEvenSpinEvent {L : ℕ} (τ : Vertex L → Bool) (B : Finset (Vertex L)) :
    Set (SpinState L) :=
  {s | SameEvenSpins τ s.1 ∧ s.2 = B}

/-- The literal E8 and auxiliary-edge admissibility conditions for an odd-spin
completion. -/
def ValidOddSpinCompletion {L : ℕ} [NeZero L] (s : SpinState L) : Prop :=
  IsE8SpinField L s.1 ∧ Admissible (spinEvenAgreements s.1) (spinOddAgreements s.1) s.2

/-- Raw cardinality of the fixed-even-spin/open-edge completion fibre. -/
noncomputable def oddSpinCompletionCount {L : ℕ} [NeZero L]
    (τ : Vertex L → Bool) (B : Finset (Vertex L)) : ℕ :=
  validCompletionCount (FixedEvenSpinEvent τ B) ValidOddSpinCompletion

/-- Every factor in (315), evaluated using only the fixed even spins and open
edges. -/
noncomputable def evenSpinOpenWeight {L : ℕ} [NeZero L] (c : ℝ≥0)
    (τ : Vertex L → Bool) (B : Finset (Vertex L)) : ℝ≥0 :=
  c ^ (spinEvenAgreements τ).card * c⁻¹ ^ B.card *
    (1 - c⁻¹) ^ ((spinEvenAgreements τ) \ B).card

private lemma evenFace_of_same_vertexMod {L : ℕ} (hL : Even L) {x y : Lattice}
    (hxy : vertexMod L x = vertexMod L y) : EvenFace x ↔ EvenFace y := by
  have hL' : Even (L : ℤ) := by exact_mod_cast hL
  obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x.1 y.1 L).mp
    (congrArg Prod.fst hxy)
  obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x.2 y.2 L).mp
    (congrArg Prod.snd hxy)
  have he₁ : Even (y.1 - x.1) := ha.symm ▸ hL'.mul_right a
  have he₂ : Even (y.2 - x.2) := hb.symm ▸ hL'.mul_right b
  unfold EvenFace
  rcases he₁ with ⟨a', ha'⟩
  rcases he₂ with ⟨b', hb'⟩
  exact ⟨fun ⟨k, hk⟩ => ⟨k + a' + b', by omega⟩,
    fun ⟨k, hk⟩ => ⟨k - a' - b', by omega⟩⟩

private lemma evenFace_evenDiagonal_fst {L : ℕ} [NeZero L] (hL : Even L)
    (x : Vertex L) :
    EvenFace (vertexRep L (vertexMod L (evenDiagonal (vertexRep L x)).1)) := by
  apply (evenFace_of_same_vertexMod hL (vertexMod_vertexRep L _)).mpr
  by_cases hx : EvenFace (vertexRep L x)
  · simpa only [evenDiagonal, if_pos hx] using hx
  · have ho := (evenFace_or_oddFace (vertexRep L x)).resolve_left hx
    have he := evenFace_of_odd_adjacent
      (show Adjacent (vertexRep L x + (1, 0)) (vertexRep L x) from
        Or.inr (Or.inl rfl)) ho
    simpa only [evenDiagonal, if_neg hx] using he

private lemma evenFace_evenDiagonal_snd {L : ℕ} [NeZero L] (hL : Even L)
    (x : Vertex L) :
    EvenFace (vertexRep L (vertexMod L (evenDiagonal (vertexRep L x)).2)) := by
  apply (evenFace_of_same_vertexMod hL (vertexMod_vertexRep L _)).mpr
  by_cases hx : EvenFace (vertexRep L x)
  · have hd : DiagonalAdjacent (vertexRep L x) (vertexRep L x + (1, 1)) := Or.inl rfl
    simpa only [evenDiagonal, if_pos hx] using evenFace_of_diagonal hd hx
  · have ho := (evenFace_or_oddFace (vertexRep L x)).resolve_left hx
    have he := evenFace_of_odd_adjacent
      (show Adjacent (vertexRep L x + (0, 1)) (vertexRep L x) from
        Or.inr (Or.inr (Or.inr rfl))) ho
    simpa only [evenDiagonal, if_neg hx] using he

/-- The even agreement set is determined by the fixed even spins. -/
theorem spinEvenAgreements_eq_of_sameEvenSpins {L : ℕ} [NeZero L]
    (hL : Even L) {σ τ : Vertex L → Bool} (h : SameEvenSpins τ σ) :
    spinEvenAgreements σ = spinEvenAgreements τ := by
  classical
  ext x
  simp only [spinEvenAgreements, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h _ (evenFace_evenDiagonal_fst hL x), h _ (evenFace_evenDiagonal_snd hL x)]

/-- On a valid member of the fixed fibre, the source weight is exactly the
fixed factor from (315). -/
theorem spinStateWeight_of_validOnFixedEvenSpinEvent {L : ℕ} [NeZero L]
    (hL : Even L) (c : ℝ≥0) (τ : Vertex L → Bool) (B : Finset (Vertex L))
    (s : SpinState L) (hs : s ∈ FixedEvenSpinEvent τ B)
    (hv : ValidOddSpinCompletion s) :
    spinStateWeight c s = evenSpinOpenWeight c τ B := by
  classical
  have hA := spinEvenAgreements_eq_of_sameEvenSpins hL hs.1
  simp only [spinStateWeight, evenSpinOpenWeight, hA, hs.2]
  exact if_pos (by simpa only [ValidOddSpinCompletion, hA, hs.2] using hv)

/-- An invalid member of the fixed fibre has zero source weight. -/
theorem spinStateWeight_of_notValidOnFixedEvenSpinEvent {L : ℕ} [NeZero L]
    (hL : Even L) (c : ℝ≥0) (τ : Vertex L → Bool) (B : Finset (Vertex L))
    (s : SpinState L) (hs : s ∈ FixedEvenSpinEvent τ B)
    (hv : ¬ValidOddSpinCompletion s) : spinStateWeight c s = 0 := by
  classical
  have hA := spinEvenAgreements_eq_of_sameEvenSpins hL hs.1
  simp only [spinStateWeight, hA, hs.2]
  exact if_neg (by
    intro h
    apply hv
    simpa only [ValidOddSpinCompletion, hA, hs.2] using h)

/-- The exact unnormalized fixed-even-spin/open-edge fibre weight. -/
theorem finEventWeight_spinStateWeight_fixedEvenSpinEvent {L : ℕ} [NeZero L]
    (hL : Even L) (c : ℝ≥0) (τ : Vertex L → Bool) (B : Finset (Vertex L)) :
    finEventWeight (spinStateWeight c) (FixedEvenSpinEvent τ B) =
      evenSpinOpenWeight c τ B * (oddSpinCompletionCount τ B : ℝ≥0) := by
  apply finEventWeight_eq_base_mul_count
  · intro s hs hv
    exact spinStateWeight_of_validOnFixedEvenSpinEvent hL c τ B s hs hv
  · intro s hs hv
    exact spinStateWeight_of_notValidOnFixedEvenSpinEvent hL c τ B s hs hv

/-- The finite completion count is the cardinality of the corresponding
canonical subtype. -/
theorem validCompletionCount_eq_card_subtype {α : Type*} [Fintype α]
    (E : Set α) (Q : α → Prop) :
    validCompletionCount E Q = Nat.card {a // a ∈ E ∧ Q a} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, validCompletionCount]

/-- Exact count interface for the geometric odd-completion theorem. -/
theorem oddSpinCompletionCount_eq_card_subtype {L : ℕ} [NeZero L]
    (τ : Vertex L → Bool) (B : Finset (Vertex L)) :
    oddSpinCompletionCount τ B =
      Nat.card {s : SpinState L // s ∈ FixedEvenSpinEvent τ B ∧
        ValidOddSpinCompletion s} := by
  exact validCompletionCount_eq_card_subtype _ _

/-- The conditional even-spin/open-edge numerator, divided by the original
full-E8 normalizer, is the exact mass of its fixed fibre. -/
theorem tsum_indicator_spinPMF_fixedEvenSpinEvent (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (τ : Vertex L → Bool) (B : Finset (Vertex L)) :
    (∑' s, (FixedEvenSpinEvent τ B).indicator (spinPMF L c hc) s) =
      ((evenSpinOpenWeight c τ B * (oddSpinCompletionCount τ B : ℝ≥0) : ℝ≥0) :
        ℝ≥0∞) / (normalizer L c : ℝ≥0∞) := by
  rw [tsum_indicator_of_apply_eq_weight (spinPMF L c hc) (spinStateWeight c)
    (normalizer L c) (spinPMF_apply_eq_weight L hL c hc),
    finEventWeight_spinStateWeight_fixedEvenSpinEvent hL]

/-- The power-of-two completion count is consumed only as an explicit
cardinality theorem about the canonical completion fibre. -/
theorem tsum_indicator_spinPMF_fixedEvenSpinEvent_of_count (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (τ : Vertex L → Bool) (B : Finset (Vertex L)) (fPlus fMinus : ℕ)
    (hcount : oddSpinCompletionCount τ B = 2 ^ (fPlus + fMinus - 1)) :
    (∑' s, (FixedEvenSpinEvent τ B).indicator (spinPMF L c hc) s) =
      ((evenSpinOpenWeight c τ B * ((2 ^ (fPlus + fMinus - 1) : ℕ) : ℝ≥0) : ℝ≥0) :
        ℝ≥0∞) / (normalizer L c : ℝ≥0∞) := by
  rw [tsum_indicator_spinPMF_fixedEvenSpinEvent L hL c hc, hcount]

/-- A positive source-weight completion makes the fixed event meet the actual
spin-law support. -/
theorem fixedEvenSpinEvent_meets_support (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (τ : Vertex L → Bool) (B : Finset (Vertex L))
    (hs : ∃ s ∈ FixedEvenSpinEvent τ B, spinStateWeight c s ≠ 0) :
    ∃ s ∈ FixedEvenSpinEvent τ B, s ∈ (spinPMF L c hc).support := by
  obtain ⟨s, hsE, hsw⟩ := hs
  refine ⟨s, hsE, ?_⟩
  rw [PMF.mem_support_iff, spinPMF_apply_eq_weight L hL c hc]
  exact ENNReal.div_ne_zero.mpr ⟨ENNReal.coe_ne_zero.mpr hsw, ENNReal.coe_ne_top⟩

/-- The denominator of the fixed-even-spin conditional law is strictly
positive whenever the prescribed support hypothesis holds. -/
theorem fixedEvenSpinEvent_normalizedDenominator_pos (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (_hc : 1 ≤ c)
    (τ : Vertex L → Bool) (B : Finset (Vertex L))
    (hs : ∃ s ∈ FixedEvenSpinEvent τ B, spinStateWeight c s ≠ 0) :
    0 < evenSpinOpenWeight c τ B * (oddSpinCompletionCount τ B : ℝ≥0) := by
  rw [← finEventWeight_spinStateWeight_fixedEvenSpinEvent hL]
  obtain ⟨s, hsE, hsw⟩ := hs
  exact finEventWeight_pos_of_mem (spinStateWeight c) (FixedEvenSpinEvent τ B) hsE
    (pos_iff_ne_zero.mpr hsw)

/-- The exact point masses after conditioning the spin law on the fixed even
spins and open edges.  All source factors and the fibre denominator are
retained. -/
theorem filter_spinPMF_fixedEvenSpinEvent_apply (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (τ : Vertex L → Bool) (B : Finset (Vertex L))
    (hs : ∃ s ∈ FixedEvenSpinEvent τ B, spinStateWeight c s ≠ 0) (s : SpinState L) :
    ((spinPMF L c hc).filter (FixedEvenSpinEvent τ B)
      (fixedEvenSpinEvent_meets_support L hL c hc τ B hs)) s =
      (FixedEvenSpinEvent τ B).indicator
        (fun s => (spinStateWeight c s : ℝ≥0∞) /
          ((evenSpinOpenWeight c τ B * (oddSpinCompletionCount τ B : ℝ≥0) : ℝ≥0) :
            ℝ≥0∞)) s := by
  rw [filter_apply_of_apply_eq_weight (spinPMF L c hc) (spinStateWeight c)
    (normalizer L c) (normalizer_pos L c hc).ne'
    (spinPMF_apply_eq_weight L hL c hc) (FixedEvenSpinEvent τ B)
    (fixedEvenSpinEvent_meets_support L hL c hc τ B hs) s,
    finEventWeight_spinStateWeight_fixedEvenSpinEvent hL]

/-- On a valid completion, the normalized conditional numerator is precisely
`evenSpinOpenWeight`; no completion-count cancellation is hidden. -/
theorem filter_spinPMF_fixedEvenSpinEvent_apply_of_valid (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (τ : Vertex L → Bool) (B : Finset (Vertex L))
    (hs : ∃ s ∈ FixedEvenSpinEvent τ B, spinStateWeight c s ≠ 0)
    (s : SpinState L) (hsE : s ∈ FixedEvenSpinEvent τ B)
    (hv : ValidOddSpinCompletion s) :
    ((spinPMF L c hc).filter (FixedEvenSpinEvent τ B)
      (fixedEvenSpinEvent_meets_support L hL c hc τ B hs)) s =
      (evenSpinOpenWeight c τ B : ℝ≥0∞) /
        ((evenSpinOpenWeight c τ B * (oddSpinCompletionCount τ B : ℝ≥0) : ℝ≥0) :
          ℝ≥0∞) := by
  rw [filter_spinPMF_fixedEvenSpinEvent_apply L hL c hc τ B hs,
    Set.indicator_of_mem hsE,
    spinStateWeight_of_validOnFixedEvenSpinEvent hL c τ B s hsE hv]

/-- The both-zero-winding point mass, obtained specifically from the actual
zero-winding filtration rather than from spin/edge measurability. -/
theorem filter_zeroWindingEvent_weight_apply (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (c : ℝ≥0) (hc : 1 ≤ c)
    (a : ZeroWindingState L) :
    ((e8PMF L c hc).filter (zeroWindingEvent L)
      (zeroWindingEvent_meets_support L c hc)) (includeZeroWinding a) =
      (stateWeight c (includeZeroWinding a) : ℝ≥0∞) /
        (zeroWindingNormalizer L c : ℝ≥0∞) := by
  rw [filter_zeroWindingEvent_apply, zeroWindingPMF_apply]

/-- Event mass under the actual both-zero-winding law has its own literal raw
weight and its own zero-winding normalizer. -/
theorem tsum_indicator_zeroWindingPMF (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (c : ℝ≥0) (hc : 1 ≤ c)
    (E : Set (ZeroWindingState L)) :
    (∑' a, E.indicator (zeroWindingPMF L c hc) a) =
      (finEventWeight (fun a => stateWeight c (includeZeroWinding a)) E : ℝ≥0∞) /
        (zeroWindingNormalizer L c : ℝ≥0∞) := by
  exact tsum_indicator_of_apply_eq_weight (zeroWindingPMF L c hc)
    (fun a => stateWeight c (includeZeroWinding a)) (zeroWindingNormalizer L c)
    (zeroWindingPMF_apply L c hc) E

/-- Further conditioning stays inside the actual both-zero-winding law, with
the explored/revealed event supplied separately. -/
theorem filter_zeroWindingPMF_apply (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (c : ℝ≥0) (hc : 1 ≤ c)
    (E : Set (ZeroWindingState L))
    (hE : ∃ a ∈ E, a ∈ (zeroWindingPMF L c hc).support) (a : ZeroWindingState L) :
    ((zeroWindingPMF L c hc).filter E hE) a =
      E.indicator (fun a => (stateWeight c (includeZeroWinding a) : ℝ≥0∞) /
        (finEventWeight (fun a => stateWeight c (includeZeroWinding a)) E : ℝ≥0∞)) a := by
  exact filter_apply_of_apply_eq_weight (zeroWindingPMF L c hc)
    (fun a => stateWeight c (includeZeroWinding a)) (zeroWindingNormalizer L c)
    (zeroWindingNormalizer_pos L c hc).ne' (zeroWindingPMF_apply L c hc) E hE a

end SquareIce.TorusLimit.DKKLMAuxiliary
