import SquareIce.TorusLimit.ZeroWindingWeakLimit

/-!
# Involutive exchange of finite arrow patterns on a square-ice torus

Two finite torus arrow patterns are exchanged whenever exactly one of them
occurs on a fixed finite edge set. Configurations matching both patterns (in
particular, identical patterns) and configurations matching neither pattern
are fixed. Vanishing signed-outflow difference proves the ice rule for both
replacement directions. The operation fixes every edge outside the pattern
set and is an involution, hence gives exact uniform cardinality and measure
identities for pattern fibres with arbitrary fixed exterior observations.

For the both-zero-winding sector we separately assume that the two total
signed sums changed by the replacement vanish. Local outflow cancellation
alone does not exclude a nonzero toroidal homology class. No full-plane native
flip, weak limit, or vanishing-escape hypothesis is used.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set Classical
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.FinitePatternExchange

noncomputable section

/-- A configuration has pattern `p` on `E`. -/
def Matches {n : ℕ} (E : Finset (Vertex n × Fin 2))
    (p : Vertex n → Fin 2 → Arrow) (c : Configuration n) : Prop :=
  ∀ e ∈ E, c.arrow e.1 e.2 = p e.1 e.2

/-- Replace the arrows on `E` by `p`, and keep every other arrow. -/
def replace {n : ℕ} (E : Finset (Vertex n × Fin 2))
    (p : Vertex n → Fin 2 → Arrow) (c : Configuration n) : Configuration n where
  arrow x i := if (x, i) ∈ E then p x i else c.arrow x i

/-- Exchange `p` and `q` on `E`; overlap and nonmatching fibres are fixed. -/
def exchangeConfiguration {n : ℕ} (E : Finset (Vertex n × Fin 2))
    (p q : Vertex n → Fin 2 → Arrow) (c : Configuration n) : Configuration n :=
  if Matches E p c ∧ ¬ Matches E q c then replace E q c
    else if Matches E q c ∧ ¬ Matches E p c then replace E p c else c

/-- The complete arrow observation outside `E`. -/
def Exterior {n : ℕ} (E : Finset (Vertex n × Fin 2))
    (c : Configuration n) : {e : Vertex n × Fin 2 // e ∉ E} → Arrow :=
  fun e => c.arrow e.1.1 e.1.2

/-- Signed change on one edge when `p` is replaced by `q`. -/
def changedSignedValue {n : ℕ} (E : Finset (Vertex n × Fin 2))
    (p q : Vertex n → Fin 2 → Arrow) (x : Vertex n) (i : Fin 2) : ℝ :=
  if (x, i) ∈ E then (q x i).value - (p x i).value else 0

/-- Change in signed outflow at `x` when `p` is replaced by `q`. -/
def signedOutflowDifference {n : ℕ} (E : Finset (Vertex n × Fin 2))
    (p q : Vertex n → Fin 2 → Arrow) (x : Vertex n) : ℝ :=
  ∑ i, (changedSignedValue E p q x i -
    changedSignedValue E p q (x - step n i) i)

/-- Change of the horizontal-arrow sum in column `a`. -/
def horizontalWindingDifference {n : ℕ} [NeZero n] (E : Finset (Vertex n × Fin 2))
    (p q : Vertex n → Fin 2 → Arrow) (a : ZMod n) : ℤ :=
  ∑ b : ZMod n, if ((a, b), 0) ∈ E then
    arrowIntValue (q (a, b) 0) - arrowIntValue (p (a, b) 0) else 0

/-- Change of the vertical-arrow sum in row `b`. -/
def verticalWindingDifference {n : ℕ} [NeZero n] (E : Finset (Vertex n × Fin 2))
    (p q : Vertex n → Fin 2 → Arrow) (b : ZMod n) : ℤ :=
  ∑ a : ZMod n, if ((a, b), 1) ∈ E then
    arrowIntValue (q (a, b) 1) - arrowIntValue (p (a, b) 1) else 0

@[simp] lemma matches_replace {n : ℕ} (E : Finset (Vertex n × Fin 2))
    (p : Vertex n → Fin 2 → Arrow) (c : Configuration n) :
    Matches E p (replace E p c) := by
  intro e he
  simp [replace, he]

lemma replace_outside {n : ℕ} {E : Finset (Vertex n × Fin 2)}
    {p : Vertex n → Fin 2 → Arrow} {c : Configuration n}
    {x : Vertex n} {i : Fin 2} (hxi : (x, i) ∉ E) :
    (replace E p c).arrow x i = c.arrow x i := by
  simp [replace, hxi]

lemma replace_left_right {n : ℕ} (E : Finset (Vertex n × Fin 2))
    (p q : Vertex n → Fin 2 → Arrow) {c : Configuration n}
    (hc : Matches E p c) : replace E p (replace E q c) = c := by
  apply Configuration.ext
  funext x i
  by_cases hxi : (x, i) ∈ E
  · simp [replace, hxi, hc (x, i) hxi]
  · simp [replace, hxi]

lemma matches_original_of_matches_replace {n : ℕ}
    {E : Finset (Vertex n × Fin 2)} {p q : Vertex n → Fin 2 → Arrow}
    {c : Configuration n} (hc : Matches E p c)
    (h_after : Matches E p (replace E q c)) : Matches E q c := by
  intro e he
  have hpq : p e.1 e.2 = q e.1 e.2 := by
    have ha := h_after e he
    simpa only [replace, he, if_pos] using ha.symm
  exact (hc e he).trans hpq

@[simp] lemma exterior_replace {n : ℕ} (E : Finset (Vertex n × Fin 2))
    (p : Vertex n → Fin 2 → Arrow) (c : Configuration n) :
    Exterior E (replace E p c) = Exterior E c := by
  funext e
  exact replace_outside e.2

lemma exchangeConfiguration_involutive {n : ℕ}
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (c : Configuration n) :
    exchangeConfiguration E p q (exchangeConfiguration E p q c) = c := by
  by_cases hp : Matches E p c
  · by_cases hq : Matches E q c
    · simp [exchangeConfiguration, hp, hq]
    · have houtq : Matches E q (replace E q c) := matches_replace E q c
      have houtp : ¬ Matches E p (replace E q c) := by
        intro h
        exact hq (matches_original_of_matches_replace hp h)
      simp [exchangeConfiguration, hp, hq, houtq, houtp,
        replace_left_right E p q hp]
  · by_cases hq : Matches E q c
    · have houtp : Matches E p (replace E p c) := matches_replace E p c
      have houtq : ¬ Matches E q (replace E p c) := by
        intro h
        exact hp (matches_original_of_matches_replace hq h)
      simp [exchangeConfiguration, hp, hq, houtq, houtp,
        replace_left_right E q p hq]
    · simp [exchangeConfiguration, hp, hq]

/-- The pattern exchange as a self-equivalence of all arrow configurations. -/
def configurationExchangeEquiv {n : ℕ} (E : Finset (Vertex n × Fin 2))
    (p q : Vertex n → Fin 2 → Arrow) : Configuration n ≃ Configuration n where
  toFun := exchangeConfiguration E p q
  invFun := exchangeConfiguration E p q
  left_inv := exchangeConfiguration_involutive E p q
  right_inv := exchangeConfiguration_involutive E p q

@[simp] lemma configurationExchangeEquiv_apply {n : ℕ}
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (c : Configuration n) :
    configurationExchangeEquiv E p q c = exchangeConfiguration E p q c := rfl

@[simp] lemma exterior_exchangeConfiguration {n : ℕ}
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (c : Configuration n) : Exterior E (exchangeConfiguration E p q c) = Exterior E c := by
  by_cases hpq : Matches E p c ∧ ¬ Matches E q c
  · rw [exchangeConfiguration, if_pos hpq, exterior_replace]
  · by_cases hqp : Matches E q c ∧ ¬ Matches E p c
    · rw [exchangeConfiguration, if_neg hpq, if_pos hqp, exterior_replace]
    · rw [exchangeConfiguration, if_neg hpq, if_neg hqp]

lemma ice_replace_of_matches {n : ℕ} {E : Finset (Vertex n × Fin 2)}
    {p q : Vertex n → Fin 2 → Arrow} {c : Configuration n}
    (hflow : ∀ x, signedOutflowDifference E p q x = 0)
    (hc : Matches E p c) (hice : IceConfiguration c) :
    IceConfiguration (replace E q c) := by
  intro x
  have hterm (i : Fin 2) :
      ((replace E q c).arrow x i).value -
          ((replace E q c).arrow (x - step n i) i).value =
        ((c.arrow x i).value - (c.arrow (x - step n i) i).value) +
          (changedSignedValue E p q x i -
            changedSignedValue E p q (x - step n i) i) := by
    by_cases hx : (x, i) ∈ E
    · by_cases hp : (x - step n i, i) ∈ E
      · simp [replace, changedSignedValue, hx, hp, hc (x, i) hx,
          hc (x - step n i, i) hp]
        ring
      · simp [replace, changedSignedValue, hx, hp, hc (x, i) hx]
    · by_cases hp : (x - step n i, i) ∈ E
      · simp [replace, changedSignedValue, hx, hp,
          hc (x - step n i, i) hp]
      · simp [replace, changedSignedValue, hx, hp]
  change ∑ i, (((replace E q c).arrow x i).value -
    ((replace E q c).arrow (x - step n i) i).value) = 0
  calc
    _ = ∑ i, (((c.arrow x i).value - (c.arrow (x - step n i) i).value) +
        (changedSignedValue E p q x i -
          changedSignedValue E p q (x - step n i) i)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact hterm i
    _ = (∑ i, ((c.arrow x i).value - (c.arrow (x - step n i) i).value)) +
        signedOutflowDifference E p q x := by
      rw [Finset.sum_add_distrib, signedOutflowDifference]
    _ = 0 := by rw [hice x, hflow x, add_zero]

lemma signedOutflowDifference_comm {n : ℕ}
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (x : Vertex n) :
    signedOutflowDifference E q p x = -signedOutflowDifference E p q x := by
  simp only [signedOutflowDifference, changedSignedValue]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  split_ifs <;> ring

lemma ice_exchangeConfiguration {n : ℕ} {E : Finset (Vertex n × Fin 2)}
    {p q : Vertex n → Fin 2 → Arrow} {c : Configuration n}
    (hflow : ∀ x, signedOutflowDifference E p q x = 0)
    (hice : IceConfiguration c) : IceConfiguration (exchangeConfiguration E p q c) := by
  by_cases hpq : Matches E p c ∧ ¬ Matches E q c
  · rw [exchangeConfiguration, if_pos hpq]
    exact ice_replace_of_matches hflow hpq.1 hice
  · by_cases hqp : Matches E q c ∧ ¬ Matches E p c
    · rw [exchangeConfiguration, if_neg hpq, if_pos hqp]
      exact ice_replace_of_matches
        (fun x => by rw [signedOutflowDifference_comm, hflow x, neg_zero]) hqp.1 hice
    · rwa [exchangeConfiguration, if_neg hpq, if_neg hqp]

lemma ice_exchangeConfiguration_iff {n : ℕ} {E : Finset (Vertex n × Fin 2)}
    {p q : Vertex n → Fin 2 → Arrow} {c : Configuration n}
    (hflow : ∀ x, signedOutflowDifference E p q x = 0) :
    IceConfiguration (exchangeConfiguration E p q c) ↔ IceConfiguration c := by
  constructor
  · intro h
    have h' := ice_exchangeConfiguration hflow h
    rwa [exchangeConfiguration_involutive] at h'
  · exact ice_exchangeConfiguration hflow

/-- The involution on the actual finite square-ice state space. -/
def iceExchangeEquiv {n : ℕ} (E : Finset (Vertex n × Fin 2))
    (p q : Vertex n → Fin 2 → Arrow)
    (hflow : ∀ x, signedOutflowDifference E p q x = 0) :
    IceEnvironment n ≃ IceEnvironment n :=
  (configurationExchangeEquiv E p q).subtypeEquiv
    (fun c => (ice_exchangeConfiguration_iff (c := c) hflow).symm)

@[simp] lemma iceExchangeEquiv_apply {n : ℕ} {E : Finset (Vertex n × Fin 2)}
    {p q : Vertex n → Fin 2 → Arrow}
    {hflow : ∀ x, signedOutflowDifference E p q x = 0}
    (c : IceEnvironment n) :
    (iceExchangeEquiv E p q hflow c).1 = exchangeConfiguration E p q c.1 := rfl

/-- Exact uniform finite-torus transport from local outflow cancellation. -/
theorem measurePreserving_iceExchangeEquiv {n : ℕ} [NeZero n]
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (hflow : ∀ x, signedOutflowDifference E p q x = 0) :
    MeasurePreserving (iceExchangeEquiv E p q hflow)
      (uniformMeasure n) (uniformMeasure n) := by
  exact ⟨Measurable.of_discrete,
    uniformMeasure_map_equiv n (iceExchangeEquiv E p q hflow)⟩


lemma arrowIntValue_replace {n : ℕ} {E : Finset (Vertex n × Fin 2)}
    {p q : Vertex n → Fin 2 → Arrow} {c : Configuration n}
    (hc : Matches E p c) (x : Vertex n) (i : Fin 2) :
    arrowIntValue ((replace E q c).arrow x i) = arrowIntValue (c.arrow x i) +
      if (x, i) ∈ E then arrowIntValue (q x i) - arrowIntValue (p x i) else 0 := by
  by_cases hxi : (x, i) ∈ E
  · simp [replace, hxi, hc (x, i) hxi]
  · simp [replace, hxi]

lemma matches_exchangeConfiguration_left_iff {n : ℕ}
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (c : Configuration n) :
    Matches E p (exchangeConfiguration E p q c) ↔ Matches E q c := by
  by_cases hp : Matches E p c
  · by_cases hq : Matches E q c
    · simp [exchangeConfiguration, hp, hq]
    · have houtp : ¬ Matches E p (replace E q c) := by
        intro h
        exact hq (matches_original_of_matches_replace hp h)
      simp [exchangeConfiguration, hp, hq, houtp]
  · by_cases hq : Matches E q c
    · simp [exchangeConfiguration, hp, hq]
    · simp [exchangeConfiguration, hp, hq]

lemma matches_exchangeConfiguration_right_iff {n : ℕ}
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (c : Configuration n) :
    Matches E q (exchangeConfiguration E p q c) ↔ Matches E p c := by
  by_cases hp : Matches E p c
  · by_cases hq : Matches E q c
    · simp [exchangeConfiguration, hp, hq]
    · simp [exchangeConfiguration, hp, hq]
  · by_cases hq : Matches E q c
    · have houtq : ¬ Matches E q (replace E p c) := by
        intro h
        exact hp (matches_original_of_matches_replace hq h)
      simp [exchangeConfiguration, hp, hq, houtq]
    · simp [exchangeConfiguration, hp, hq]

/-- Exchange gives an equivalence of two ice fibres with the same complete
exterior observation. -/
def icePatternExteriorEquiv {n : ℕ} (E : Finset (Vertex n × Fin 2))
    (p q : Vertex n → Fin 2 → Arrow)
    (hflow : ∀ x, signedOutflowDifference E p q x = 0)
    (o : {e : Vertex n × Fin 2 // e ∉ E} → Arrow) :
    {c : IceEnvironment n // Matches E p c.1 ∧ Exterior E c.1 = o} ≃
      {c : IceEnvironment n // Matches E q c.1 ∧ Exterior E c.1 = o} :=
  (iceExchangeEquiv E p q hflow).subtypeEquiv (fun c => by
    change (Matches E p c.1 ∧ Exterior E c.1 = o) ↔
      (Matches E q (exchangeConfiguration E p q c.1) ∧
        Exterior E (exchangeConfiguration E p q c.1) = o)
    rw [matches_exchangeConfiguration_right_iff, exterior_exchangeConfiguration])

/-- Exact cardinality of pattern-and-exterior fibres under uniform ice. -/
theorem card_icePatternExteriorEquiv {n : ℕ} [NeZero n]
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (hflow : ∀ x, signedOutflowDifference E p q x = 0)
    (o : {e : Vertex n × Fin 2 // e ∉ E} → Arrow) :
    Fintype.card {c : IceEnvironment n // Matches E p c.1 ∧ Exterior E c.1 = o} =
      Fintype.card {c : IceEnvironment n // Matches E q c.1 ∧ Exterior E c.1 = o} :=
  Fintype.card_congr (icePatternExteriorEquiv E p q hflow o)

/-- Exact normalized probability of two pattern-and-exterior events. -/
theorem uniformMeasure_icePatternExterior_eq {n : ℕ} [NeZero n]
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (hflow : ∀ x, signedOutflowDifference E p q x = 0)
    (o : {e : Vertex n × Fin 2 // e ∉ E} → Arrow) :
    uniformMeasure n {c | Matches E p c.1 ∧ Exterior E c.1 = o} =
      uniformMeasure n {c | Matches E q c.1 ∧ Exterior E c.1 = o} := by
  let e := iceExchangeEquiv E p q hflow
  let Q : Set (IceEnvironment n) := {c | Matches E q c.1 ∧ Exterior E c.1 = o}
  have hpre : e ⁻¹' Q = {c | Matches E p c.1 ∧ Exterior E c.1 = o} := by
    ext c
    change (Matches E q (exchangeConfiguration E p q c.1) ∧
      Exterior E (exchangeConfiguration E p q c.1) = o) ↔ _
    rw [matches_exchangeConfiguration_right_iff, exterior_exchangeConfiguration]
    rfl
  have hm := measurePreserving_iceExchangeEquiv E p q hflow
  have heval := congrArg (fun μ : Measure (IceEnvironment n) => μ Q) hm.map_eq
  rw [Measure.map_apply hm.measurable (by trivial), hpre] at heval
  exact heval

/-- Real-valued form of the exact normalized pattern probability identity. -/
theorem uniformMeasure_real_icePatternExterior_eq {n : ℕ} [NeZero n]
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (hflow : ∀ x, signedOutflowDifference E p q x = 0)
    (o : {e : Vertex n × Fin 2 // e ∉ E} → Arrow) :
    (uniformMeasure n).real {c | Matches E p c.1 ∧ Exterior E c.1 = o} =
      (uniformMeasure n).real {c | Matches E q c.1 ∧ Exterior E c.1 = o} := by
  exact congrArg ENNReal.toReal (uniformMeasure_icePatternExterior_eq E p q hflow o)

lemma horizontalWindingDifference_comm {n : ℕ} [NeZero n]
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (a : ZMod n) :
    horizontalWindingDifference E q p a = -horizontalWindingDifference E p q a := by
  simp only [horizontalWindingDifference]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _hb
  split_ifs <;> ring

lemma verticalWindingDifference_comm {n : ℕ} [NeZero n]
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (b : ZMod n) :
    verticalWindingDifference E q p b = -verticalWindingDifference E p q b := by
  simp only [verticalWindingDifference]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  split_ifs <;> ring

/-- Replacement preserves both zero-winding conditions when its two total
row/column changes vanish. -/
lemma zeroWinding_replace {n : ℕ} [NeZero n] {E : Finset (Vertex n × Fin 2)}
    {p q : Vertex n → Fin 2 → Arrow}
    (hflow : ∀ x, signedOutflowDifference E p q x = 0)
    (hh : ∀ a, horizontalWindingDifference E p q a = 0)
    (hv : ∀ b, verticalWindingDifference E p q b = 0)
    (c : IceEnvironment n) (hc : Matches E p c.1) (hzero : ZeroWinding c) :
    ZeroWinding ⟨replace E q c.1, ice_replace_of_matches hflow hc c.2⟩ := by
  constructor
  · intro a
    change ∑ b : ZMod n, arrowIntValue ((replace E q c.1).arrow (a, b) 0) = 0
    calc
      _ = ∑ b : ZMod n, (arrowIntValue (c.1.arrow (a, b) 0) +
          if ((a, b), 0) ∈ E then
            arrowIntValue (q (a, b) 0) - arrowIntValue (p (a, b) 0) else 0) := by
        apply Finset.sum_congr rfl
        intro b _hb
        exact arrowIntValue_replace hc (a, b) 0
      _ = (∑ b : ZMod n, arrowIntValue (c.1.arrow (a, b) 0)) +
          horizontalWindingDifference E p q a := by
        rw [Finset.sum_add_distrib, horizontalWindingDifference]
      _ = 0 := by rw [hzero.1 a, hh a, add_zero]
  · intro b
    change ∑ a : ZMod n, arrowIntValue ((replace E q c.1).arrow (a, b) 1) = 0
    calc
      _ = ∑ a : ZMod n, (arrowIntValue (c.1.arrow (a, b) 1) +
          if ((a, b), 1) ∈ E then
            arrowIntValue (q (a, b) 1) - arrowIntValue (p (a, b) 1) else 0) := by
        apply Finset.sum_congr rfl
        intro a _ha
        exact arrowIntValue_replace hc (a, b) 1
      _ = (∑ a : ZMod n, arrowIntValue (c.1.arrow (a, b) 1)) +
          verticalWindingDifference E p q b := by
        rw [Finset.sum_add_distrib, verticalWindingDifference]
      _ = 0 := by rw [hzero.2 b, hv b, add_zero]

lemma zeroWinding_exchangeConfiguration {n : ℕ} [NeZero n]
    {E : Finset (Vertex n × Fin 2)} {p q : Vertex n → Fin 2 → Arrow}
    (hflow : ∀ x, signedOutflowDifference E p q x = 0)
    (hh : ∀ a, horizontalWindingDifference E p q a = 0)
    (hv : ∀ b, verticalWindingDifference E p q b = 0)
    (c : IceEnvironment n) (hzero : ZeroWinding c) :
    ZeroWinding ⟨exchangeConfiguration E p q c.1, ice_exchangeConfiguration hflow c.2⟩ := by
  by_cases hpq : Matches E p c.1 ∧ ¬ Matches E q c.1
  · rw [show (⟨exchangeConfiguration E p q c.1, ice_exchangeConfiguration hflow c.2⟩ :
        IceEnvironment n) =
      ⟨replace E q c.1, ice_replace_of_matches hflow hpq.1 c.2⟩ by
        apply Subtype.ext
        exact if_pos hpq]
    exact zeroWinding_replace hflow hh hv c hpq.1 hzero
  · by_cases hqp : Matches E q c.1 ∧ ¬ Matches E p c.1
    · rw [show (⟨exchangeConfiguration E p q c.1, ice_exchangeConfiguration hflow c.2⟩ :
          IceEnvironment n) =
        ⟨replace E p c.1, ice_replace_of_matches
          (fun x => by rw [signedOutflowDifference_comm, hflow x, neg_zero]) hqp.1 c.2⟩ by
          apply Subtype.ext
          simp only [exchangeConfiguration, if_neg hpq, if_pos hqp]]
      exact zeroWinding_replace
        (fun x => by rw [signedOutflowDifference_comm, hflow x, neg_zero])
        (fun a => by rw [horizontalWindingDifference_comm, hh a, neg_zero])
        (fun b => by rw [verticalWindingDifference_comm, hv b, neg_zero]) c hqp.1 hzero
    · rwa [show (⟨exchangeConfiguration E p q c.1, ice_exchangeConfiguration hflow c.2⟩ :
          IceEnvironment n) = c by
        apply Subtype.ext
        simp only [exchangeConfiguration, if_neg hpq, if_neg hqp]]

/-- The exchange on the actual both-zero-winding finite torus. -/
def zeroWindingExchangeEquiv {n : ℕ} [NeZero n]
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (hflow : ∀ x, signedOutflowDifference E p q x = 0)
    (hh : ∀ a, horizontalWindingDifference E p q a = 0)
    (hv : ∀ b, verticalWindingDifference E p q b = 0) :
    ZeroWindingEnvironment n ≃ ZeroWindingEnvironment n where
  toFun c := ⟨⟨exchangeConfiguration E p q c.1.1, ice_exchangeConfiguration hflow c.1.2⟩,
    zeroWinding_exchangeConfiguration hflow hh hv c.1 c.2⟩
  invFun c := ⟨⟨exchangeConfiguration E p q c.1.1, ice_exchangeConfiguration hflow c.1.2⟩,
    zeroWinding_exchangeConfiguration hflow hh hv c.1 c.2⟩
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    exact exchangeConfiguration_involutive E p q c.1.1
  right_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    exact exchangeConfiguration_involutive E p q c.1.1

@[simp] lemma zeroWindingExchangeEquiv_apply {n : ℕ} [NeZero n]
    {E : Finset (Vertex n × Fin 2)} {p q : Vertex n → Fin 2 → Arrow}
    {hflow : ∀ x, signedOutflowDifference E p q x = 0}
    {hh : ∀ a, horizontalWindingDifference E p q a = 0}
    {hv : ∀ b, verticalWindingDifference E p q b = 0}
    (c : ZeroWindingEnvironment n) :
    (zeroWindingExchangeEquiv E p q hflow hh hv c).1.1 =
      exchangeConfiguration E p q c.1.1 := rfl

/-- Exact normalized transport on the both-zero-winding uniform torus. -/
theorem measurePreserving_zeroWindingExchangeEquiv {n : ℕ}
    [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (hflow : ∀ x, signedOutflowDifference E p q x = 0)
    (hh : ∀ a, horizontalWindingDifference E p q a = 0)
    (hv : ∀ b, verticalWindingDifference E p q b = 0) :
    MeasurePreserving (zeroWindingExchangeEquiv E p q hflow hh hv)
      (zeroWindingMeasure n) (zeroWindingMeasure n) := by
  exact ⟨Measurable.of_discrete,
    uniformPmfMeasure_map_equiv (zeroWindingExchangeEquiv E p q hflow hh hv)⟩

/-- The zero-winding equivalence between pattern-and-exterior fibres. -/
def zeroWindingPatternExteriorEquiv {n : ℕ} [NeZero n]
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (hflow : ∀ x, signedOutflowDifference E p q x = 0)
    (hh : ∀ a, horizontalWindingDifference E p q a = 0)
    (hv : ∀ b, verticalWindingDifference E p q b = 0)
    (o : {e : Vertex n × Fin 2 // e ∉ E} → Arrow) :
    {c : ZeroWindingEnvironment n // Matches E p c.1.1 ∧ Exterior E c.1.1 = o} ≃
      {c : ZeroWindingEnvironment n // Matches E q c.1.1 ∧ Exterior E c.1.1 = o} :=
  (zeroWindingExchangeEquiv E p q hflow hh hv).subtypeEquiv (fun c => by
    change (Matches E p c.1.1 ∧ Exterior E c.1.1 = o) ↔
      (Matches E q (exchangeConfiguration E p q c.1.1) ∧
        Exterior E (exchangeConfiguration E p q c.1.1) = o)
    rw [matches_exchangeConfiguration_right_iff, exterior_exchangeConfiguration])

/-- Exact both-zero-winding cardinality with fixed exterior observations. -/
theorem card_zeroWindingPatternExteriorEquiv {n : ℕ} [NeZero n]
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (hflow : ∀ x, signedOutflowDifference E p q x = 0)
    (hh : ∀ a, horizontalWindingDifference E p q a = 0)
    (hv : ∀ b, verticalWindingDifference E p q b = 0)
    (o : {e : Vertex n × Fin 2 // e ∉ E} → Arrow) :
    Fintype.card {c : ZeroWindingEnvironment n // Matches E p c.1.1 ∧ Exterior E c.1.1 = o} =
      Fintype.card {c : ZeroWindingEnvironment n //
        Matches E q c.1.1 ∧ Exterior E c.1.1 = o} :=
  Fintype.card_congr (zeroWindingPatternExteriorEquiv E p q hflow hh hv o)

/-- Exact both-zero-winding normalized probability with fixed exterior. -/
theorem zeroWindingMeasure_patternExterior_eq {n : ℕ}
    [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (hflow : ∀ x, signedOutflowDifference E p q x = 0)
    (hh : ∀ a, horizontalWindingDifference E p q a = 0)
    (hv : ∀ b, verticalWindingDifference E p q b = 0)
    (o : {e : Vertex n × Fin 2 // e ∉ E} → Arrow) :
    zeroWindingMeasure n {c | Matches E p c.1.1 ∧ Exterior E c.1.1 = o} =
      zeroWindingMeasure n {c | Matches E q c.1.1 ∧ Exterior E c.1.1 = o} := by
  let e := zeroWindingExchangeEquiv E p q hflow hh hv
  let Q : Set (ZeroWindingEnvironment n) :=
    {c | Matches E q c.1.1 ∧ Exterior E c.1.1 = o}
  have hpre : e ⁻¹' Q = {c | Matches E p c.1.1 ∧ Exterior E c.1.1 = o} := by
    ext c
    change (Matches E q (exchangeConfiguration E p q c.1.1) ∧
      Exterior E (exchangeConfiguration E p q c.1.1) = o) ↔ _
    rw [matches_exchangeConfiguration_right_iff, exterior_exchangeConfiguration]
    rfl
  have hm := measurePreserving_zeroWindingExchangeEquiv E p q hflow hh hv
  have heval := congrArg (fun μ : Measure (ZeroWindingEnvironment n) => μ Q) hm.map_eq
  rw [Measure.map_apply hm.measurable (by trivial), hpre] at heval
  exact heval

/-- Real-valued exact probability on the both-zero-winding torus. -/
theorem zeroWindingMeasure_real_patternExterior_eq {n : ℕ}
    [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (E : Finset (Vertex n × Fin 2)) (p q : Vertex n → Fin 2 → Arrow)
    (hflow : ∀ x, signedOutflowDifference E p q x = 0)
    (hh : ∀ a, horizontalWindingDifference E p q a = 0)
    (hv : ∀ b, verticalWindingDifference E p q b = 0)
    (o : {e : Vertex n × Fin 2 // e ∉ E} → Arrow) :
    (zeroWindingMeasure n).real {c | Matches E p c.1.1 ∧ Exterior E c.1.1 = o} =
      (zeroWindingMeasure n).real {c | Matches E q c.1.1 ∧ Exterior E c.1.1 = o} := by
  exact congrArg ENNReal.toReal
    (zeroWindingMeasure_patternExterior_eq E p q hflow hh hv o)


/-- Two ice completions with the same exterior have zero local outflow
change on every exchanged edge set. -/
lemma signedOutflowDifference_of_sharedCompletion {n : ℕ}
    (E : Finset (Vertex n × Fin 2)) (p q : IceEnvironment n)
    (hout : ∀ x i, (x, i) ∉ E → p.1.arrow x i = q.1.arrow x i)
    (x : Vertex n) : signedOutflowDifference E p.1.arrow q.1.arrow x = 0 := by
  have hterm (i : Fin 2) :
      changedSignedValue E p.1.arrow q.1.arrow x i -
          changedSignedValue E p.1.arrow q.1.arrow (x - step n i) i =
        (((q.1.arrow x i).value - (q.1.arrow (x - step n i) i).value) -
          ((p.1.arrow x i).value - (p.1.arrow (x - step n i) i).value)) := by
    by_cases hx : (x, i) ∈ E
    · by_cases hp : (x - step n i, i) ∈ E
      · simp only [changedSignedValue, hx, hp, if_pos]
        ring
      · have hprev := hout (x - step n i) i hp
        simp [changedSignedValue, hx, hp, hprev]
    · by_cases hp : (x - step n i, i) ∈ E
      · simp [changedSignedValue, hx, hp, hout x i hx]
      · simp [changedSignedValue, hx, hp, hout x i hx,
          hout (x - step n i) i hp]
  change ∑ i, (changedSignedValue E p.1.arrow q.1.arrow x i -
    changedSignedValue E p.1.arrow q.1.arrow (x - step n i) i) = 0
  calc
    _ = ∑ i, (((q.1.arrow x i).value - (q.1.arrow (x - step n i) i).value) -
        ((p.1.arrow x i).value - (p.1.arrow (x - step n i) i).value)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact hterm i
    _ = (∑ i, ((q.1.arrow x i).value - (q.1.arrow (x - step n i) i).value)) -
        ∑ i, ((p.1.arrow x i).value - (p.1.arrow (x - step n i) i).value) := by
      rw [Finset.sum_sub_distrib]
    _ = 0 := by rw [q.2 x, p.2 x, sub_self]

/-- Shared zero-winding completions also have zero horizontal winding change. -/
lemma horizontalWindingDifference_of_sharedCompletion {n : ℕ} [NeZero n]
    (E : Finset (Vertex n × Fin 2)) (p q : ZeroWindingEnvironment n)
    (hout : ∀ x i, (x, i) ∉ E → p.1.1.arrow x i = q.1.1.arrow x i)
    (a : ZMod n) : horizontalWindingDifference E p.1.1.arrow q.1.1.arrow a = 0 := by
  change (∑ b : ZMod n, if ((a, b), 0) ∈ E then
    arrowIntValue (q.1.1.arrow (a, b) 0) - arrowIntValue (p.1.1.arrow (a, b) 0)
    else 0) = 0
  calc
    _ = ∑ b : ZMod n, (arrowIntValue (q.1.1.arrow (a, b) 0) -
        arrowIntValue (p.1.1.arrow (a, b) 0)) := by
      apply Finset.sum_congr rfl
      intro b _hb
      by_cases hm : ((a, b), 0) ∈ E
      · simp [hm]
      · simp [hm, hout (a, b) 0 hm]
    _ = (∑ b : ZMod n, arrowIntValue (q.1.1.arrow (a, b) 0)) -
        ∑ b : ZMod n, arrowIntValue (p.1.1.arrow (a, b) 0) := by
      rw [Finset.sum_sub_distrib]
    _ = 0 := by rw [q.2.1 a, p.2.1 a, sub_self]

/-- Shared zero-winding completions also have zero vertical winding change. -/
lemma verticalWindingDifference_of_sharedCompletion {n : ℕ} [NeZero n]
    (E : Finset (Vertex n × Fin 2)) (p q : ZeroWindingEnvironment n)
    (hout : ∀ x i, (x, i) ∉ E → p.1.1.arrow x i = q.1.1.arrow x i)
    (b : ZMod n) : verticalWindingDifference E p.1.1.arrow q.1.1.arrow b = 0 := by
  change (∑ a : ZMod n, if ((a, b), 1) ∈ E then
    arrowIntValue (q.1.1.arrow (a, b) 1) - arrowIntValue (p.1.1.arrow (a, b) 1)
    else 0) = 0
  calc
    _ = ∑ a : ZMod n, (arrowIntValue (q.1.1.arrow (a, b) 1) -
        arrowIntValue (p.1.1.arrow (a, b) 1)) := by
      apply Finset.sum_congr rfl
      intro a _ha
      by_cases hm : ((a, b), 1) ∈ E
      · simp [hm]
      · simp [hm, hout (a, b) 1 hm]
    _ = (∑ a : ZMod n, arrowIntValue (q.1.1.arrow (a, b) 1)) -
        ∑ a : ZMod n, arrowIntValue (p.1.1.arrow (a, b) 1) := by
      rw [Finset.sum_sub_distrib]
    _ = 0 := by rw [q.2.2 b, p.2.2 b, sub_self]

/-- If the two finite patterns have zero-winding ice completions with the same
exterior, their pattern-and-exterior probabilities are exactly equal with no
additional homological premise. -/
theorem zeroWindingMeasure_real_patternExterior_eq_of_sharedCompletion {n : ℕ}
    [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (E : Finset (Vertex n × Fin 2)) (p q : ZeroWindingEnvironment n)
    (hout : ∀ x i, (x, i) ∉ E → p.1.1.arrow x i = q.1.1.arrow x i)
    (o : {e : Vertex n × Fin 2 // e ∉ E} → Arrow) :
    (zeroWindingMeasure n).real {c | Matches E p.1.1.arrow c.1.1 ∧ Exterior E c.1.1 = o} =
      (zeroWindingMeasure n).real {c | Matches E q.1.1.arrow c.1.1 ∧ Exterior E c.1.1 = o} := by
  exact zeroWindingMeasure_real_patternExterior_eq E p.1.1.arrow q.1.1.arrow
    (signedOutflowDifference_of_sharedCompletion E p.1 q.1 hout)
    (horizontalWindingDifference_of_sharedCompletion E p q hout)
    (verticalWindingDifference_of_sharedCompletion E p q hout) o

end

end SquareIce.TorusLimit.FinitePatternExchange
