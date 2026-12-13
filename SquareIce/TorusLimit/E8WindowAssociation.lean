import SquareIce.TorusLimit.E8WindowMarkov
import SquareIce.TorusLimit.E8WindowReveal
import SquareIce.DKKLM.Circuit.PolarMarkov
import SquareIce.TorusLimit.ProjectedSignedAssociation

/-!
# The revealed E8 comparison with both windings zero

For decreasing signed interior events, the FKG inequality on the
revealed E8 law passes through the exact homogeneous-boundary identity.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open ProjectedSignedLaw Lemma18_5Transport

variable {L : ℕ} [NeZero L]

/-- Pull back a signed event to the actual E8 states. -/
noncomputable def e8SignedEvent (A : Set (TorusSignedState L)) : Set (State L) :=
  (projectedSignedStateInclusion ∘ toProjectedSignedState ∘ toSpinState) ⁻¹' A

private theorem pmf_mass_filter {α : Type*} (p : PMF α) (S T : Set α)
    (h : ∃ x ∈ T, x ∈ p.support) :
    (p.filter T h).toOuterMeasure S = p.toOuterMeasure (S ∩ T) / p.toOuterMeasure T := by
  classical
  rw [PMF.toOuterMeasure_apply]
  calc
    _ = ∑' x, (S ∩ T).indicator p x * (∑' y, T.indicator p y)⁻¹ := by
      apply tsum_congr
      intro x
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [hs, ht]
    _ = _ := by rw [ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply, ← PMF.toOuterMeasure_apply, div_eq_mul_inv]

private theorem pmfExpectation_event {α : Type*} [Fintype α] (p : PMF α) (A : Set α) :
    pmfExpectation p (A.indicator fun _ => (1 : ℝ)) = (p.toOuterMeasure A).toReal := by
  classical
  have hf (x : α) (_ : x ∈ Finset.univ) : A.indicator p x ≠ ∞ := by
    by_cases hx : x ∈ A <;> simp [hx, p.apply_ne_top x]
  rw [pmfExpectation, PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum hf]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ A <;> simp [hx]

private theorem pmfExpectation_neg_event {α : Type*} [Fintype α] (p : PMF α) (A : Set α) :
    pmfExpectation p (fun x => -A.indicator (fun _ => (1 : ℝ)) x) = -(p.toOuterMeasure A).toReal := by
  rw [← pmfExpectation_event p A]
  simp only [pmfExpectation, mul_neg, Finset.sum_neg_distrib]

omit [NeZero L] in
private theorem evenSignedMonotone_neg_indicator (A : Set (TorusSignedState L))
    (hA : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ A → s ∈ A) :
    EvenSignedMonotone (fun x => -A.indicator (fun _ => (1 : ℝ)) x) := by
  classical
  intro s t h
  by_cases ht : t ∈ A
  · simp [ht, hA h ht]
  · by_cases hs : s ∈ A <;> simp [ht, hs]

private theorem pmf_mass_ne_top {α : Type*} (p : PMF α) (S : Set α) : p.toOuterMeasure S ≠ ∞ := by
  rw [PMF.toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top S

private theorem projected_decreasing_event_comparison [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support) {A B : Set (TorusSignedState L)}
    (hA : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ A → s ∈ A)
    (hB : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ B → s ∈ B) :
    let p := ((spinPMF L c hc).filter R.event h).map toProjectedSignedState
    let a := projectedSignedStateInclusion ⁻¹' A
    let b := projectedSignedStateInclusion ⁻¹' B
    p.toOuterMeasure a * p.toOuterMeasure b ≤ p.toOuterMeasure (a ∩ b) := by
  classical
  let p := ((spinPMF L c hc).filter R.event h).map toProjectedSignedState
  let a := projectedSignedStateInclusion ⁻¹' A
  let b := projectedSignedStateInclusion ⁻¹' B
  let f (z : TorusSignedState L) : ℝ := -A.indicator (fun _ => 1) z
  let g (z : TorusSignedState L) : ℝ := -B.indicator (fun _ => 1) z
  have hfg := map_filter_reveal_pmfExpectation_mul_le_of_evenSignedMonotone L hL c hc R h f g
    (evenSignedMonotone_neg_indicator A hA) (evenSignedMonotone_neg_indicator B hB)
  change pmfExpectation p (fun z => -a.indicator (fun _ => 1) z) *
      pmfExpectation p (fun z => -b.indicator (fun _ => 1) z) ≤
    pmfExpectation p (fun z => (-a.indicator (fun _ => 1) z) * (-b.indicator (fun _ => 1) z)) at hfg
  have hprod : (fun z => (-a.indicator (fun _ => (1 : ℝ)) z) * (-b.indicator (fun _ => (1 : ℝ)) z)) =
      (a ∩ b).indicator (fun _ => 1) := by
    funext z
    by_cases ha : z ∈ a <;> by_cases hb : z ∈ b <;> simp [ha, hb]
  rw [hprod, pmfExpectation_neg_event, pmfExpectation_neg_event, pmfExpectation_event, neg_mul_neg] at hfg
  change p.toOuterMeasure a * p.toOuterMeasure b ≤ p.toOuterMeasure (a ∩ b)
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (pmf_mass_ne_top _ _) (pmf_mass_ne_top _ _))
    (pmf_mass_ne_top _ _)).mp
  rwa [ENNReal.toReal_mul]

private theorem e8PMF_reveal_projected_mass [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support) {P : Set (State L)}
    (hP : ∀ a ∈ (e8PMF L c hc).support, (a ∈ P ↔ toSpinState a ∈ R.event)) (A : Set (TorusSignedState L)) :
    (((spinPMF L c hc).filter R.event h).map toProjectedSignedState).toOuterMeasure
      (projectedSignedStateInclusion ⁻¹' A) =
    (e8PMF L c hc).toOuterMeasure (P ∩ e8SignedEvent A) / (e8PMF L c hc).toOuterMeasure P := by
  let p := e8PMF L c hc
  let T := toSpinState ⁻¹' R.event
  have heq (S : Set (State L)) : p.toOuterMeasure (S ∩ T) = p.toOuterMeasure (P ∩ S) := by
    apply p.toOuterMeasure_apply_eq_of_inter_support_eq
    ext a
    constructor
    · rintro ⟨⟨hs, ht⟩, ha⟩
      exact ⟨⟨(hP a ha).mpr ht, hs⟩, ha⟩
    · rintro ⟨⟨hp, hs⟩, ha⟩
      exact ⟨⟨hs, (hP a ha).mp hp⟩, ha⟩
  have hd : p.toOuterMeasure T = p.toOuterMeasure P := by
    simpa only [Set.univ_inter, Set.inter_univ] using heq Set.univ
  rw [PMF.toOuterMeasure_map_apply, pmf_mass_filter _ _ _ h]
  simp only [spinPMF, PMF.toOuterMeasure_map_apply, Set.preimage_inter]
  change p.toOuterMeasure (e8SignedEvent A ∩ T) / p.toOuterMeasure T = _
  rw [heq, hd]

/-- The raw E8 law has positive association of decreasing signed events
after an exact finite reveal, written without dividing by the reveal mass. -/
theorem e8PMF_reveal_decreasing_association [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    {A B : Set (TorusSignedState L)}
    (hA : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ A → s ∈ A)
    (hB : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ B → s ∈ B) :
    let μ := (e8PMF L c hc).toMeasure
    let P := toSpinState ⁻¹' R.event
    μ.real (P ∩ e8SignedEvent A) * μ.real (P ∩ e8SignedEvent B) ≤
      μ.real P * μ.real (P ∩ (e8SignedEvent A ∩ e8SignedEvent B)) := by
  let p := e8PMF L c hc
  let μ := p.toMeasure
  let P := toSpinState ⁻¹' R.event
  change μ.real (P ∩ e8SignedEvent A) * μ.real (P ∩ e8SignedEvent B) ≤
    μ.real P * μ.real (P ∩ (e8SignedEvent A ∩ e8SignedEvent B))
  have hm (S : Set (State L)) : μ.real S = (p.toOuterMeasure S).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.toFinite S).measurableSet]
  by_cases hP : 0 < μ.real P
  · have hpos : 0 < p.toOuterMeasure P := by
      rw [hm] at hP
      exact ENNReal.toReal_pos_iff.mp hP |>.1
    obtain ⟨a, ha, has⟩ : ∃ a ∈ P, a ∈ p.support := by
      by_contra! h
      exact hpos.ne' ((PMF.toOuterMeasure_apply_eq_zero_iff p P).mpr
        (Set.disjoint_left.mpr fun x hs hp => h x hp hs))
    have h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support :=
      ⟨toSpinState a, ha, (PMF.mem_support_map_iff toSpinState p (toSpinState a)).mpr ⟨a, has, rfl⟩⟩
    have hR : ∀ a ∈ p.support, a ∈ P ↔ toSpinState a ∈ R.event := fun _ _ => Iff.rfl
    have hassoc := projected_decreasing_event_comparison hL c hc R h hA hB
    dsimp only at hassoc
    rw [← Set.preimage_inter, e8PMF_reveal_projected_mass c hc R h hR,
      e8PMF_reveal_projected_mass c hc R h hR, e8PMF_reveal_projected_mass c hc R h hR] at hassoc
    change p.toOuterMeasure (P ∩ e8SignedEvent A) / p.toOuterMeasure P *
        (p.toOuterMeasure (P ∩ e8SignedEvent B) / p.toOuterMeasure P) ≤
      p.toOuterMeasure (P ∩ e8SignedEvent (A ∩ B)) / p.toOuterMeasure P at hassoc
    have hfinite : p.toOuterMeasure (P ∩ e8SignedEvent (A ∩ B)) / p.toOuterMeasure P ≠ ∞ :=
      ENNReal.div_ne_top (pmf_mass_ne_top _ _) hpos.ne'
    have hreal := ENNReal.toReal_mono hfinite hassoc
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ← hm] at hreal
    rw [show e8SignedEvent (A ∩ B) = e8SignedEvent A ∩ e8SignedEvent B by rfl,
      div_mul_div_comm] at hreal
    have hmul := (div_le_div_iff₀ (mul_pos hP hP) hP).mp hreal
    apply le_of_mul_le_mul_right _ hP
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul
  · have hzero : μ.real P = 0 := le_antisymm (le_of_not_gt hP) measureReal_nonneg
    have hzeroA : μ.real (P ∩ e8SignedEvent A) = 0 := le_antisymm
      ((measureReal_mono Set.inter_subset_left).trans_eq hzero) measureReal_nonneg
    simp [hzero, hzeroA]

/-- The E8 association comparison with a connected open reveal and the
literal both-zero-winding event. -/
theorem e8PMF_openBoundary_zeroWinding_decreasing_comparison [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    {R : EvenSpinReveal L} (hR : IsHomogeneousOpenReveal D R)
    (c : ℝ≥0) (hc : 1 ≤ c) {A B : Set (TorusSignedState L)}
    (hA : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ A → s ∈ A)
    (hB : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ B → s ∈ B)
    (hU : IsE8WindowInteriorEvent D (e8SignedEvent A)) (hV : IsE8WindowInteriorEvent D (e8SignedEvent B)) :
    let P := e8OpenBoundaryEvent D R.edgeSupport
    let μ := (e8PMF L c hc).toOuterMeasure
    let U := e8SignedEvent A
    let V := e8SignedEvent B
    let W := zeroWindingEvent L
    0 < μ (P ∩ (V ∩ W)) →
      μ (P ∩ (U ∩ W)) / μ (P ∩ W) ≤ μ (P ∩ ((U ∩ V) ∩ W)) / μ (P ∩ (V ∩ W)) := by
  classical
  let P := e8OpenBoundaryEvent D R.edgeSupport
  let p := e8PMF L c hc
  let μ := p.toOuterMeasure
  let U := e8SignedEvent A
  let V := e8SignedEvent B
  let W := zeroWindingEvent L
  change 0 < μ (P ∩ (V ∩ W)) →
    μ (P ∩ (U ∩ W)) / μ (P ∩ W) ≤ μ (P ∩ ((U ∩ V) ∩ W)) / μ (P ∩ (V ∩ W))
  intro hWV
  have hPV : 0 < μ (P ∩ V) := hWV.trans_le (measure_mono (fun _ h => ⟨h.1, h.2.1⟩))
  have hW : 0 < μ (P ∩ W) := hWV.trans_le (measure_mono (fun _ h => ⟨h.1, h.2.2⟩))
  have hP : 0 < μ P := hPV.trans_le (measure_mono Set.inter_subset_left)
  have hR' : ∀ a ∈ p.support, a ∈ P ↔ toSpinState a ∈ R.event :=
    fun _ ha => hR.event_iff c hc ha
  obtain ⟨a, ha, has⟩ : ∃ a ∈ P, a ∈ p.support := by
    by_contra! h
    exact hP.ne' ((PMF.toOuterMeasure_apply_eq_zero_iff p P).mpr
      (Set.disjoint_left.mpr fun x hs hp => h x hp hs))
  have h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support :=
    ⟨toSpinState a, (hR' a has).mp ha, (PMF.mem_support_map_iff toSpinState p (toSpinState a)).mpr ⟨a, has, rfl⟩⟩
  have hAssoc := projected_decreasing_event_comparison hL c hc R h hA hB
  dsimp only at hAssoc
  rw [← Set.preimage_inter, e8PMF_reveal_projected_mass c hc R h hR',
    e8PMF_reveal_projected_mass c hc R h hR', e8PMF_reveal_projected_mass c hc R h hR'] at hAssoc
  change μ (P ∩ U) / μ P * (μ (P ∩ V) / μ P) ≤ μ (P ∩ (U ∩ V)) / μ P at hAssoc
  rw [e8PMF_openBoundary_zeroWinding_conditional hL hD c hc R.edgeSupport hU hW,
    e8PMF_openBoundary_zeroWinding_conditional_inter hL hD c hc R.edgeSupport hU hV hWV]
  have hY0 : μ (P ∩ V) / μ P ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hPV.ne', pmf_mass_ne_top _ _⟩
  have hYt : μ (P ∩ V) / μ P ≠ ∞ := ENNReal.div_ne_top (pmf_mass_ne_top _ _) hP.ne'
  have hcomp := (ENNReal.le_div_iff_mul_le (Or.inl hY0) (Or.inl hYt)).mpr hAssoc
  rw [div_eq_mul_inv (μ (P ∩ (U ∩ V))) (μ P), div_eq_mul_inv (μ (P ∩ V)) (μ P),
    ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr (pmf_mass_ne_top _ _))
      (ENNReal.inv_ne_top.mpr hP.ne')] at hcomp
  exact hcomp

theorem e8PMF_window_zeroWinding_decreasing_comparison [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D) (hC : CrossingBoundaryConnected D)
    (c : ℝ≥0) (hc : 1 ≤ c) {A B : Set (TorusSignedState L)}
    (hA : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ A → s ∈ A)
    (hB : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ B → s ∈ B)
    (hU : IsE8WindowInteriorEvent D (e8SignedEvent A)) (hV : IsE8WindowInteriorEvent D (e8SignedEvent B)) :
    let P : Set (State L) := {a | E8WindowBoundary D a}
    let μ := (e8PMF L c hc).toOuterMeasure
    let U := e8SignedEvent A
    let V := e8SignedEvent B
    let W := zeroWindingEvent L
    0 < μ (P ∩ (V ∩ W)) →
      μ (P ∩ (U ∩ W)) / μ (P ∩ W) ≤ μ (P ∩ ((U ∩ V) ∩ W)) / μ (P ∩ (V ∩ W)) := by
  simpa only [e8OpenBoundaryEvent_homogeneousWindowReveal] using
    e8PMF_openBoundary_zeroWinding_decreasing_comparison hL hD
      (isHomogeneousOpenReveal_homogeneousWindowReveal hD hC) c hc hA hB hU hV

/-- A preimage in the actual both-zero state law has its original E8
probability conditional on the literal winding event. -/
theorem zeroWindingPMF_apply_preimage [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) (S : Set (State L)) :
    (zeroWindingPMF L c hc).toOuterMeasure (includeZeroWinding ⁻¹' S) =
      (e8PMF L c hc).toOuterMeasure (S ∩ zeroWindingEvent L) /
        (e8PMF L c hc).toOuterMeasure (zeroWindingEvent L) := by
  have himage : includeZeroWinding '' (includeZeroWinding ⁻¹' S) = S ∩ zeroWindingEvent L := by
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.1.1.2⟩
    · rintro ⟨ha, hw⟩
      let x : ZeroWindingState L := ((⟨a.1.1.1, hw⟩, a.1.2), a.2)
      exact ⟨x, ha, rfl⟩
  rw [← e8PMF_filter_zeroWindingEvent_image c hc, himage, pmf_mass_filter]
  simp only [Set.inter_assoc, Set.inter_self]

private theorem zeroWindingPMF_preimage_conditional [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) (S T : Set (State L)) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let μ := (e8PMF L c hc).toOuterMeasure
    p (includeZeroWinding ⁻¹' S) / p (includeZeroWinding ⁻¹' T) =
      μ (S ∩ zeroWindingEvent L) / μ (T ∩ zeroWindingEvent L) := by
  let μ := (e8PMF L c hc).toOuterMeasure
  let W := zeroWindingEvent L
  have h0 : μ W ≠ 0 := by
    intro h
    obtain ⟨a, ha, hsa⟩ := zeroWindingEvent_meets_support L c hc
    exact Set.disjoint_left.mp ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mp h) hsa ha
  have ht : μ W ≠ ∞ := pmf_mass_ne_top _ _
  dsimp only
  rw [zeroWindingPMF_apply_preimage, zeroWindingPMF_apply_preimage]
  change (μ (S ∩ W) / μ W) / (μ (T ∩ W) / μ W) = μ (S ∩ W) / μ (T ∩ W)
  rw [div_eq_mul_inv (μ (S ∩ W)) (μ W), div_eq_mul_inv (μ (T ∩ W)) (μ W)]
  exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr ht) (ENNReal.inv_ne_top.mpr h0)

/-- The conditional identity between the normalized both-zero and E8 laws
also holds with prescribed open edges. -/
theorem zeroWindingPMF_openBoundary_conditional_eq_e8 [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) (hc : 1 ≤ c) (K : Set (Vertex L)) {U : Set (State L)} (hU : IsE8WindowInteriorEvent D U) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let μ := (e8PMF L c hc).toOuterMeasure
    let P := e8OpenBoundaryEvent D K
    0 < p (includeZeroWinding ⁻¹' P) →
      p (includeZeroWinding ⁻¹' (P ∩ U)) / p (includeZeroWinding ⁻¹' P) = μ (P ∩ U) / μ P := by
  dsimp only
  intro hP
  rw [zeroWindingPMF_apply_preimage] at hP
  have hW := pos_iff_ne_zero.mpr (ENNReal.div_ne_zero.mp hP.ne').1
  rw [zeroWindingPMF_preimage_conditional, Set.inter_assoc]
  exact e8PMF_openBoundary_zeroWinding_conditional hL hD c hc K hU hW

theorem zeroWindingPMF_window_conditional_eq_e8 [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) (hc : 1 ≤ c) {U : Set (State L)} (hU : IsE8WindowInteriorEvent D U) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let μ := (e8PMF L c hc).toOuterMeasure
    let P : Set (State L) := {a | E8WindowBoundary D a}
    0 < p (includeZeroWinding ⁻¹' P) →
      p (includeZeroWinding ⁻¹' (P ∩ U)) / p (includeZeroWinding ⁻¹' P) = μ (P ∩ U) / μ P := by
  simpa only [e8OpenBoundaryEvent_empty] using zeroWindingPMF_openBoundary_conditional_eq_e8 hL hD c hc ∅ hU

/-- The full exterior observation on the E8 carrier restricts to the
existing polar exterior fibre on the both-zero carrier. -/
theorem preimage_e8WindowExteriorFibre (D : PolarDomain L) (a : ZeroWindingState L) :
    includeZeroWinding ⁻¹' e8WindowExteriorFibre D (includeZeroWinding a) = polarExteriorFibre D a := rfl

/-- Remove a positive-mass exterior observation after imposing the specified
open boundary, an interior event, and the literal winding event. -/
theorem zeroWindingPMF_openBoundary_exterior_conditional_inter [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) (hc : 1 ≤ c) (K : Set (Vertex L)) {U B V : Set (State L)}
    (hU : IsE8WindowInteriorEvent D U) (hB : IsE8WindowInteriorEvent D B)
    (hV : IsE8WindowExteriorEvent D V) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let P := e8OpenBoundaryEvent D K
    0 < p (includeZeroWinding ⁻¹' (P ∩ (B ∩ V))) →
      p (includeZeroWinding ⁻¹' (P ∩ ((U ∩ B) ∩ V))) / p (includeZeroWinding ⁻¹' (P ∩ (B ∩ V))) =
        p (includeZeroWinding ⁻¹' (P ∩ (U ∩ B))) / p (includeZeroWinding ⁻¹' (P ∩ B)) := by
  dsimp only
  intro hpos
  rw [zeroWindingPMF_apply_preimage] at hpos
  have hPVW := pos_iff_ne_zero.mpr (ENNReal.div_ne_zero.mp hpos.ne').1
  let P := e8OpenBoundaryEvent D K
  let W := zeroWindingEvent L
  have hsub : (P ∩ (B ∩ V)) ∩ W ⊆ (P ∩ B) ∩ W :=
    fun _ h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩
  have hPBW := hPVW.trans_le (measure_mono hsub)
  have hext := e8PMF_openBoundary_exterior_conditional_inter hL hD c hc K hU hB
    (hV.inter (isE8WindowExteriorEvent_zeroWindingEvent D)) (by simpa only [Set.inter_assoc] using hPVW)
  have hw := e8PMF_openBoundary_zeroWinding_conditional_inter hL hD c hc K hU hB
    (by simpa only [Set.inter_assoc] using hPBW)
  simp only [zeroWindingPMF_preimage_conditional, Set.inter_assoc]
  simpa only [Set.inter_assoc] using hext.trans hw.symm

/-- The decreasing comparison on the actual both-zero law with the full
set of prescribed open edges of the homogeneous reveal. -/
theorem zeroWindingPMF_openBoundary_decreasing_comparison [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    {R : EvenSpinReveal L} (hR : IsHomogeneousOpenReveal D R) (c : ℝ≥0) (hc : 1 ≤ c)
    {A B : Set (TorusSignedState L)}
    (hA : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ A → s ∈ A)
    (hB : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ B → s ∈ B)
    (hU : IsE8WindowInteriorEvent D (e8SignedEvent A)) (hV : IsE8WindowInteriorEvent D (e8SignedEvent B)) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let P : Set (ZeroWindingState L) := includeZeroWinding ⁻¹' e8OpenBoundaryEvent D R.edgeSupport
    let U := includeZeroWinding ⁻¹' e8SignedEvent A
    let V := includeZeroWinding ⁻¹' e8SignedEvent B
    0 < p (P ∩ V) → p (P ∩ U) / p P ≤ p (P ∩ (U ∩ V)) / p (P ∩ V) := by
  dsimp only
  simp only [← Set.preimage_inter, zeroWindingPMF_preimage_conditional]
  intro hpos
  rw [zeroWindingPMF_apply_preimage] at hpos
  have hp := (ENNReal.div_ne_zero.mp hpos.ne').1
  have h := e8PMF_openBoundary_zeroWinding_decreasing_comparison hL hD hR c hc hA hB hU hV
  simp only [Set.inter_assoc] at hp h ⊢
  exact h (pos_iff_ne_zero.mpr hp)

/-- The decreasing-event comparison under the actual both-zero law. -/
private theorem pmf_mass_partition_inter {α : Type*} [Fintype α] (p : PMF α)
    (A B : Set α) :
    p.toOuterMeasure A = p.toOuterMeasure (A ∩ B) + p.toOuterMeasure (A ∩ Bᶜ) := by
  classical
  simp only [PMF.toOuterMeasure_apply, tsum_fintype, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]

/-- An increasing signed interior observation decreases the probability
of a decreasing signed interior event under a homogeneous positive boundary. -/
theorem zeroWindingPMF_openBoundary_decreasing_given_increasing
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    {R : EvenSpinReveal L} (hR : IsHomogeneousOpenReveal D R) (c : ℝ≥0) (hc : 1 ≤ c)
    {A B : Set (TorusSignedState L)}
    (hA : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ A → s ∈ A)
    (hB : ∀ ⦃s t⦄, EvenSignedLE s t → s ∈ B → t ∈ B)
    (hU : IsE8WindowInteriorEvent D (e8SignedEvent A))
    (hV : IsE8WindowInteriorEvent D (e8SignedEvent B)) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let P := includeZeroWinding ⁻¹' e8OpenBoundaryEvent D R.edgeSupport
    let U := includeZeroWinding ⁻¹' e8SignedEvent A
    let V := includeZeroWinding ⁻¹' e8SignedEvent B
    0 < p (P ∩ V) → p (P ∩ (U ∩ V)) / p (P ∩ V) ≤ p (P ∩ U) / p P := by
  dsimp only
  let μ := zeroWindingPMF L c hc
  let p := μ.toOuterMeasure
  let P := includeZeroWinding ⁻¹' e8OpenBoundaryEvent D R.edgeSupport
  let U := includeZeroWinding ⁻¹' e8SignedEvent A
  let V := includeZeroWinding ⁻¹' e8SignedEvent B
  change 0 < p (P ∩ V) → p (P ∩ (U ∩ V)) / p (P ∩ V) ≤ p (P ∩ U) / p P
  intro hpos
  have hP := hpos.trans_le (measure_mono Set.inter_subset_left)
  let q := p (P ∩ U) / p P
  have hq : q * p P = p (P ∩ U) :=
    ENNReal.div_mul_cancel hP.ne' (pmf_mass_ne_top μ P)
  have hVcompl : IsE8WindowInteriorEvent D (e8SignedEvent Bᶜ) := by
    intro a b ha hb hs he
    exact not_congr (hV ha hb hs he)
  have hmul : q * p (P ∩ Vᶜ) ≤ p (P ∩ (U ∩ Vᶜ)) := by
    by_cases hzero : p (P ∩ Vᶜ) = 0
    · rw [hzero, mul_zero]
      exact zero_le
    have hpos' : 0 < p (P ∩ Vᶜ) := pos_iff_ne_zero.mpr hzero
    have hcomp := zeroWindingPMF_openBoundary_decreasing_comparison hL hD hR c hc
      (B := Bᶜ) hA (fun {_ _} hst ht hs => ht (hB hst hs)) hU hVcompl
    change 0 < p (P ∩ Vᶜ) → q ≤ p (P ∩ (U ∩ Vᶜ)) / p (P ∩ Vᶜ) at hcomp
    exact (ENNReal.le_div_iff_mul_le (Or.inl hzero) (Or.inl (pmf_mass_ne_top μ _))).mp (hcomp hpos')
  apply (ENNReal.div_le_iff_le_mul (Or.inl hpos.ne') (Or.inl (pmf_mass_ne_top μ _))).mpr
  apply ENNReal.le_of_add_le_add_right (pmf_mass_ne_top μ (P ∩ (U ∩ Vᶜ)))
  calc
    p (P ∩ (U ∩ V)) + p (P ∩ (U ∩ Vᶜ)) = p (P ∩ U) := by
      simpa only [Set.inter_assoc] using (pmf_mass_partition_inter μ (P ∩ U) V).symm
    _ = q * p (P ∩ V) + q * p (P ∩ Vᶜ) := by
      rw [← mul_add, ← pmf_mass_partition_inter μ P V, hq]
    _ ≤ q * p (P ∩ V) + p (P ∩ (U ∩ Vᶜ)) := add_le_add le_rfl hmul

theorem zeroWindingPMF_window_decreasing_comparison [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (hC : CrossingBoundaryConnected D) (c : ℝ≥0) (hc : 1 ≤ c)
    {A B : Set (TorusSignedState L)}
    (hA : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ A → s ∈ A)
    (hB : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ B → s ∈ B)
    (hU : IsE8WindowInteriorEvent D (e8SignedEvent A)) (hV : IsE8WindowInteriorEvent D (e8SignedEvent B)) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let P : Set (ZeroWindingState L) := includeZeroWinding ⁻¹' {a | E8WindowBoundary D a}
    let U := includeZeroWinding ⁻¹' e8SignedEvent A
    let V := includeZeroWinding ⁻¹' e8SignedEvent B
    0 < p (P ∩ V) → p (P ∩ U) / p P ≤ p (P ∩ (U ∩ V)) / p (P ∩ V) := by
  simpa only [e8OpenBoundaryEvent_homogeneousWindowReveal] using
    zeroWindingPMF_openBoundary_decreasing_comparison hL hD
      (isHomogeneousOpenReveal_homogeneousWindowReveal hD hC) c hc hA hB hU hV

end SquareIce.TorusLimit.DKKLMAuxiliary
