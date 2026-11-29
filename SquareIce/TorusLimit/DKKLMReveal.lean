import SquareIce.TorusLimit.DKKLMSpinLaw

/-!
# Exact finite reveals on the DKKLM spin and auxiliary-edge carrier

A reveal records values of even spins on `B` and Boolean open/closed values
on `Q`.  The proof field `endpoints_mem` is precisely the endpoint condition
in DKKLM, Definition 15.3.  The final probability formula conditions the
actual full E8 law; it does not identify this conditioning with the separate
both-zero-winding restriction.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce.Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

/-- The two torus endpoints of the even edge indexed by a unit square. -/
noncomputable def spinEvenEndpoints (L : ℕ) [NeZero L] (q : Vertex L) : Vertex L × Vertex L :=
  (vertexMod L (evenDiagonal (vertexRep L q)).1,
    vertexMod L (evenDiagonal (vertexRep L q)).2)

/-- A finite odd-lattice reveal in the notation of DKKLM Definition 15.3.
`spinSupport` is `B`, `edgeSupport` is `Q`, and the two values outside these
supports are irrelevant.  Open and closed auxiliary edges are both allowed. -/
structure EvenSpinReveal (L : ℕ) [NeZero L] where
  spinSupport : Finset (Vertex L)
  edgeSupport : Finset (Vertex L)
  spinValue : Vertex L → Bool
  edgeValue : Vertex L → Bool
  spin_even : ∀ x ∈ spinSupport, EvenFace (vertexRep L x)
  endpoints_mem : ∀ q ∈ edgeSupport,
    (spinEvenEndpoints L q).1 ∈ spinSupport ∧ (spinEvenEndpoints L q).2 ∈ spinSupport

namespace EvenSpinReveal

variable {L : ℕ} [NeZero L]

/-- The spin half of a lattice event. -/
def spinEvent (R : EvenSpinReveal L) : Set (SpinState L) :=
  {s | ∀ x ∈ R.spinSupport, s.1 x = R.spinValue x}

/-- The auxiliary-edge half of a lattice event, including closed reveals. -/
def edgeEvent (R : EvenSpinReveal L) : Set (SpinState L) :=
  {s | ∀ q ∈ R.edgeSupport, decide (q ∈ s.2) = R.edgeValue q}

/-- The exact event `{ω|Q = ζ} ∩ {σ◦|B = ξ}` on the canonical carrier. -/
def event (R : EvenSpinReveal L) : Set (SpinState L) := R.spinEvent ∩ R.edgeEvent

@[simp] theorem mem_spinEvent {R : EvenSpinReveal L} {s : SpinState L} :
    s ∈ R.spinEvent ↔ ∀ x ∈ R.spinSupport, s.1 x = R.spinValue x := Iff.rfl

@[simp] theorem mem_edgeEvent {R : EvenSpinReveal L} {s : SpinState L} :
    s ∈ R.edgeEvent ↔ ∀ q ∈ R.edgeSupport, decide (q ∈ s.2) = R.edgeValue q := Iff.rfl

@[simp] theorem mem_event {R : EvenSpinReveal L} {s : SpinState L} :
    s ∈ R.event ↔
      (∀ x ∈ R.spinSupport, s.1 x = R.spinValue x) ∧
        ∀ q ∈ R.edgeSupport, decide (q ∈ s.2) = R.edgeValue q := Iff.rfl

theorem event_eq_inter (R : EvenSpinReveal L) : R.event = R.spinEvent ∩ R.edgeEvent := rfl

/-- The finite coordinates observed by a reveal. -/
abbrev Coordinates (R : EvenSpinReveal L) :=
  (R.spinSupport → Bool) × (R.edgeSupport → Bool)

/-- Evaluation of precisely the spins and edge indicators in a reveal. -/
def observation (R : EvenSpinReveal L) (s : SpinState L) : Coordinates R :=
  (fun x => s.1 x.1, fun q => decide (q.1 ∈ s.2))

/-- The prescribed finite observation associated with a reveal. -/
def prescribed (R : EvenSpinReveal L) : Coordinates R :=
  (fun x => R.spinValue x.1, fun q => R.edgeValue q.1)

/-- The reveal event is exactly one cylinder of its finite observation map. -/
theorem event_eq_preimage (R : EvenSpinReveal L) :
    R.event = R.observation ⁻¹' ({R.prescribed} : Set R.Coordinates) := by
  ext s
  constructor
  · intro hs
    change R.observation s = R.prescribed
    apply Prod.ext
    · funext x
      exact hs.1 x.1 x.2
    · funext q
      exact hs.2 q.1 q.2
  · intro hs
    change R.observation s = R.prescribed at hs
    constructor
    · intro x hx
      exact congrFun (congrArg Prod.fst hs) ⟨x, hx⟩
    · intro q hq
      exact congrFun (congrArg Prod.snd hs) ⟨q, hq⟩

/-- The finite reveal observation is measurable on the canonical carrier. -/
theorem measurable_observation (R : EvenSpinReveal L) : Measurable R.observation :=
  measurable_of_finite R.observation

/-- Every exact reveal event is measurable, without replacing it by a larger
σ-algebra or forgetting the closed-edge reveals. -/
theorem measurableSet_event (R : EvenSpinReveal L) : MeasurableSet R.event := by
  rw [event_eq_preimage]
  exact R.measurable_observation (measurableSet_singleton R.prescribed)

/-- The empty lattice event is the whole canonical sample space. -/
def empty (L : ℕ) [NeZero L] : EvenSpinReveal L where
  spinSupport := ∅
  edgeSupport := ∅
  spinValue _ := false
  edgeValue _ := false
  spin_even := by simp
  endpoints_mem := by simp

@[simp] theorem event_empty : (empty L).event = Set.univ := by
  ext s
  simp [event, spinEvent, edgeEvent, empty]

/-- A signed open edge is open and has the prescribed spin at both endpoints.
On the support of Definition 18.1 this is the corresponding edge of `ω±`. -/
def signedOpen (s : SpinState L) (sign : Bool) (q : Vertex L) : Prop :=
  q ∈ s.2 ∧ s.1 (spinEvenEndpoints L q).1 = sign ∧
    s.1 (spinEvenEndpoints L q).2 = sign

/-- Revealed open edges with prescribed positive endpoint spin. -/
noncomputable def positiveEdges (R : EvenSpinReveal L) : Finset (Vertex L) :=
  R.edgeSupport.filter fun q => R.edgeValue q && R.spinValue (spinEvenEndpoints L q).1

/-- Revealed open edges with prescribed negative endpoint spin. -/
noncomputable def negativeEdges (R : EvenSpinReveal L) : Finset (Vertex L) :=
  R.edgeSupport.filter fun q => R.edgeValue q && !(R.spinValue (spinEvenEndpoints L q).1)

/-- Revealed closed edges. -/
def closedEdges (R : EvenSpinReveal L) : Finset (Vertex L) :=
  R.edgeSupport.filter fun q => !(R.edgeValue q)

@[simp] theorem mem_positiveEdges {R : EvenSpinReveal L} {q : Vertex L} :
    q ∈ R.positiveEdges ↔ q ∈ R.edgeSupport ∧ R.edgeValue q = true ∧
      R.spinValue (spinEvenEndpoints L q).1 = true := by
  simp [positiveEdges]

@[simp] theorem mem_negativeEdges {R : EvenSpinReveal L} {q : Vertex L} :
    q ∈ R.negativeEdges ↔ q ∈ R.edgeSupport ∧ R.edgeValue q = true ∧
      R.spinValue (spinEvenEndpoints L q).1 = false := by
  simp [negativeEdges]

@[simp] theorem mem_closedEdges {R : EvenSpinReveal L} {q : Vertex L} :
    q ∈ R.closedEdges ↔ q ∈ R.edgeSupport ∧ R.edgeValue q = false := by
  simp [closedEdges]

/-- The three revealed edge classes are pairwise disjoint. -/
theorem disjoint_positive_negative (R : EvenSpinReveal L) :
    Disjoint R.positiveEdges R.negativeEdges := by
  classical
  simp only [Finset.disjoint_left, mem_positiveEdges, mem_negativeEdges]
  rintro q ⟨_, _, hp⟩ ⟨_, _, hn⟩
  rw [hp] at hn
  contradiction

theorem disjoint_positive_closed (R : EvenSpinReveal L) :
    Disjoint R.positiveEdges R.closedEdges := by
  classical
  simp only [Finset.disjoint_left, mem_positiveEdges, mem_closedEdges]
  rintro q ⟨_, hp, _⟩ ⟨_, hc⟩
  rw [hp] at hc
  contradiction

theorem disjoint_negative_closed (R : EvenSpinReveal L) :
    Disjoint R.negativeEdges R.closedEdges := by
  classical
  simp only [Finset.disjoint_left, mem_negativeEdges, mem_closedEdges]
  rintro q ⟨_, hp, _⟩ ⟨_, hc⟩
  rw [hp] at hc
  contradiction

/-- Equation (260): every revealed edge is open-positive, open-negative, or
closed, with the three alternatives mutually exclusive. -/
theorem mem_signed_partition {R : EvenSpinReveal L} {q : Vertex L}
    (hq : q ∈ R.edgeSupport) :
    q ∈ R.positiveEdges ∨ q ∈ R.negativeEdges ∨ q ∈ R.closedEdges := by
  cases hv : R.edgeValue q <;> cases hs : R.spinValue (spinEvenEndpoints L q).1 <;>
    simp [hq, hv, hs]

/-- Open edges in a state with Definition 18.1's admissibility condition are
agreement edges, so their two revealed endpoint spins coincide. -/
theorem endpoint_spins_eq_of_open {s : SpinState L}
    (hs : Admissible (spinEvenAgreements s.1) (spinOddAgreements s.1) s.2)
    {q : Vertex L} (hq : q ∈ s.2) :
    s.1 (spinEvenEndpoints L q).1 = s.1 (spinEvenEndpoints L q).2 := by
  have hA := hs.1 hq
  simpa only [spinEvenAgreements, Finset.mem_filter, Finset.mem_univ, true_and,
    spinEvenEndpoints] using hA

/-- On an admissible state in the reveal event, `Q+` is exactly the revealed
open-positive class `Q ∩ ω+`. -/
theorem signedOpen_positive_iff {R : EvenSpinReveal L} {s : SpinState L}
    (hs : Admissible (spinEvenAgreements s.1) (spinOddAgreements s.1) s.2)
    (hR : s ∈ R.event) {q : Vertex L} (hq : q ∈ R.edgeSupport) :
    signedOpen s true q ↔ q ∈ R.positiveEdges := by
  have hend := R.endpoints_mem q hq
  constructor
  · rintro ⟨hopen, hp₁, hp₂⟩
    have hv := hR.2 q hq
    rw [mem_positiveEdges]
    refine ⟨hq, ?_, ?_⟩
    · simpa [hopen] using hv
    · rw [← hR.1 _ hend.1]
      exact hp₁
  · intro hp
    have hp' := mem_positiveEdges.mp hp
    have hopen : q ∈ s.2 := by
      have hv := hR.2 q hq
      simpa [hp'.2.1] using hv
    refine ⟨hopen, ?_, ?_⟩
    · rw [hR.1 _ hend.1]
      exact hp'.2.2
    · rw [← endpoint_spins_eq_of_open hs hopen, hR.1 _ hend.1]
      exact hp'.2.2

/-- Likewise `Q-` is exactly the revealed open-negative class. -/
theorem signedOpen_negative_iff {R : EvenSpinReveal L} {s : SpinState L}
    (hs : Admissible (spinEvenAgreements s.1) (spinOddAgreements s.1) s.2)
    (hR : s ∈ R.event) {q : Vertex L} (hq : q ∈ R.edgeSupport) :
    signedOpen s false q ↔ q ∈ R.negativeEdges := by
  have hend := R.endpoints_mem q hq
  constructor
  · rintro ⟨hopen, hp₁, hp₂⟩
    have hv := hR.2 q hq
    rw [mem_negativeEdges]
    refine ⟨hq, ?_, ?_⟩
    · simpa [hopen] using hv
    · rw [← hR.1 _ hend.1]
      exact hp₁
  · intro hp
    have hp' := mem_negativeEdges.mp hp
    have hopen : q ∈ s.2 := by
      have hv := hR.2 q hq
      simpa [hp'.2.1] using hv
    refine ⟨hopen, ?_, ?_⟩
    · rw [hR.1 _ hend.1]
      exact hp'.2.2
    · rw [← endpoint_spins_eq_of_open hs hopen, hR.1 _ hend.1]
      exact hp'.2.2

/-- No revealed closed edge occurs in either signed open configuration. -/
theorem not_signedOpen_of_mem_closed {R : EvenSpinReveal L} {s : SpinState L}
    (hR : s ∈ R.event) {q : Vertex L} (hq : q ∈ R.closedEdges) (sign : Bool) :
    ¬ signedOpen s sign q := by
  intro h
  have hq' := mem_closedEdges.mp hq
  have hv := hR.2 q hq'.1
  simp [h.1, hq'.2] at hv

end EvenSpinReveal

/-- Unnormalized mass of a single state after restriction to a reveal. -/
noncomputable def revealWeight {L : ℕ} [NeZero L] (c : ℝ≥0)
    (R : EvenSpinReveal L) (s : SpinState L) : ℝ≥0 := by
  classical
  exact if s ∈ R.event then spinStateWeight c s else 0

/-- The exact positive denominator associated with a finite reveal. -/
noncomputable def revealNormalizer (L : ℕ) [NeZero L] (c : ℝ≥0)
    (R : EvenSpinReveal L) : ℝ≥0 := by
  classical
  exact ∑ s : SpinState L, revealWeight c R s

@[simp] theorem revealWeight_pos_iff {L : ℕ} [NeZero L] (c : ℝ≥0)
    (R : EvenSpinReveal L) (s : SpinState L) :
    0 < revealWeight c R s ↔ s ∈ R.event ∧ 0 < spinStateWeight c s := by
  classical
  by_cases hs : s ∈ R.event <;> simp [revealWeight, hs]

/-- A spin atom has nonzero full-law mass exactly when its normalized weight
is nonzero; the global denominator is finite and positive. -/
theorem spinPMF_ne_zero_iff (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (s : SpinState L) :
    spinPMF L c hc s ≠ 0 ↔ spinStateWeight c s ≠ 0 := by
  rw [spinPMF_apply_eq_weight L hL c hc]
  constructor
  · intro h
    have hw := (ENNReal.div_ne_zero.mp h).1
    exact_mod_cast hw
  · intro h
    exact ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast h, ENNReal.coe_ne_top⟩

/-- Nonzero canonical spin weight retains both the E8 condition and the two
auxiliary-edge restrictions from Definition 18.1. -/
theorem e8_and_admissible_of_spinStateWeight_ne_zero {L : ℕ} [NeZero L]
    (c : ℝ≥0) {s : SpinState L} (hs : spinStateWeight c s ≠ 0) :
    IsE8SpinField L s.1 ∧
      Admissible (spinEvenAgreements s.1) (spinOddAgreements s.1) s.2 := by
  classical
  by_cases h : IsE8SpinField L s.1 ∧
      Admissible (spinEvenAgreements s.1) (spinOddAgreements s.1) s.2
  · exact h
  · exfalso
    apply hs
    simp [spinStateWeight, h]

/-- Every supporting sample of the full weighted spin law satisfies the
admissibility hypothesis needed for the signed-edge identifications. -/
theorem admissible_of_mem_spinPMF_support (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    {s : SpinState L} (hs : s ∈ (spinPMF L c hc).support) :
    Admissible (spinEvenAgreements s.1) (spinOddAgreements s.1) s.2 :=
  (e8_and_admissible_of_spinStateWeight_ne_zero c
    ((spinPMF_ne_zero_iff L hL c hc s).mp hs)).2

/-- Positive reveal denominator is equivalent to the actual support condition
required by `PMF.filter`; no positive-denominator hypothesis is hidden. -/
theorem exists_support_reveal_iff (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L) :
    (∃ s ∈ R.event, s ∈ (spinPMF L c hc).support) ↔ 0 < revealNormalizer L c R := by
  classical
  rw [revealNormalizer, Finset.sum_pos_iff]
  constructor
  · rintro ⟨s, hs, hsupp⟩
    refine ⟨s, Finset.mem_univ s, (revealWeight_pos_iff c R s).mpr ⟨hs, ?_⟩⟩
    exact pos_iff_ne_zero.mpr ((spinPMF_ne_zero_iff L hL c hc s).mp hsupp)
  · rintro ⟨s, _, hs⟩
    obtain ⟨hevent, hw⟩ := (revealWeight_pos_iff c R s).mp hs
    exact ⟨s, hevent, (spinPMF_ne_zero_iff L hL c hc s).mpr hw.ne'⟩

/-- The total full-law mass in a reveal, with every normalization factor
explicit. -/
theorem tsum_indicator_revealEvent (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) :
    (∑' s, R.event.indicator (spinPMF L c hc) s) =
      (revealNormalizer L c R : ℝ≥0∞) / (normalizer L c : ℝ≥0∞) := by
  classical
  rw [tsum_fintype]
  simp_rw [Set.indicator_apply, spinPMF_apply_eq_weight L hL c hc]
  calc
    (∑ s : SpinState L, if s ∈ R.event then
        (spinStateWeight c s : ℝ≥0∞) / (normalizer L c : ℝ≥0∞) else 0) =
        ∑ s : SpinState L, (if s ∈ R.event then (spinStateWeight c s : ℝ≥0∞) else 0) /
          (normalizer L c : ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro s _
      split <;> simp
    _ = (∑ s : SpinState L, if s ∈ R.event then (spinStateWeight c s : ℝ≥0∞) else 0) /
          (normalizer L c : ℝ≥0∞) := by
      simp only [div_eq_mul_inv]
      rw [Finset.sum_mul]
    _ = _ := by
      congr 1
      rw [revealNormalizer, ENNReal.ofNNReal_finsetSum Finset.univ]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : s ∈ R.event <;> simp [revealWeight, hs]

/-- Exact atom formula for conditioning the full E8 spin/auxiliary law on a
Proposition 15.4 reveal.  This is not a theorem about its separate
both-zero-winding conditioning. -/
theorem filter_revealEvent_apply (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support) (s : SpinState L) :
    ((spinPMF L c hc).filter R.event h) s =
      (revealWeight c R s : ℝ≥0∞) / (revealNormalizer L c R : ℝ≥0∞) := by
  classical
  by_cases hs : s ∈ R.event
  · have hR : 0 < revealNormalizer L c R :=
      (exists_support_reveal_iff L hL c hc R).mp h
    have hN : (normalizer L c : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (normalizer_pos L c hc).ne'
    rw [PMF.filter_apply, Set.indicator_of_mem hs, tsum_indicator_revealEvent L hL c hc,
      spinPMF_apply_eq_weight L hL c hc, revealWeight, if_pos hs, ← div_eq_mul_inv]
    exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
      (ENNReal.inv_ne_top.mpr hN)
  · rw [PMF.filter_apply_eq_zero_of_notMem h hs, revealWeight, if_neg hs]
    simp

/-- Support of the conditioned full law is the intersection of the exact
reveal with the original support. -/
theorem support_filter_revealEvent (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (_hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support) :
    ((spinPMF L c hc).filter R.event h).support = R.event ∩ (spinPMF L c hc).support :=
  PMF.support_filter h

/-- Boolean agreement score of one edge. -/
def boolAgreementScore (a b : Bool) : ℕ := if a = b then 1 else 0

private lemma boolAgreementScore_lattice :
    ∀ a b a' b' : Bool,
      boolAgreementScore a b + boolAgreementScore a' b' ≤
        boolAgreementScore (a ⊔ a') (b ⊔ b') +
          boolAgreementScore (a ⊓ a') (b ⊓ b') := by
  decide

/-- The even agreement cardinal is a sum of independent local edge scores. -/
theorem card_spinEvenAgreements_eq_sum {L : ℕ} [NeZero L] (σ : Vertex L → Bool) :
    (spinEvenAgreements σ).card =
      ∑ q : Vertex L, boolAgreementScore
        (σ (spinEvenEndpoints L q).1) (σ (spinEvenEndpoints L q).2) := by
  classical
  rw [spinEvenAgreements, Finset.card_filter]
  simp only [boolAgreementScore, spinEvenEndpoints]
  rfl

/-- The agreement exponent satisfies the lattice inequality used in (270).
This statement concerns only the explicit ferromagnetic factor, not the full
conditional spin weight. -/
theorem spinEvenAgreements_card_lattice {L : ℕ} [NeZero L]
    (σ τ : Vertex L → Bool) :
    (spinEvenAgreements σ).card + (spinEvenAgreements τ).card ≤
      (spinEvenAgreements (σ ⊔ τ)).card + (spinEvenAgreements (σ ⊓ τ)).card := by
  classical
  simp only [card_spinEvenAgreements_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  exact boolAgreementScore_lattice _ _ _ _

/-- The source parameter factor `c ^ #A(σ)` satisfies (270) for `c ≥ 1`. -/
theorem spinEvenAgreementWeight_lattice {L : ℕ} [NeZero L] (c : ℝ≥0) (hc : 1 ≤ c)
    (σ τ : Vertex L → Bool) :
    c ^ (spinEvenAgreements σ).card * c ^ (spinEvenAgreements τ).card ≤
      c ^ (spinEvenAgreements (σ ⊔ τ)).card * c ^ (spinEvenAgreements (σ ⊓ τ)).card := by
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ hc (spinEvenAgreements_card_lattice σ τ)

end SquareIce.TorusLimit.DKKLMAuxiliary
