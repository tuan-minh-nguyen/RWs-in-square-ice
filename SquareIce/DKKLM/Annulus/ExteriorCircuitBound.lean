import SquareIce.DKKLM.Circuit.ExteriorCircuitMarkov
import SquareIce.DKKLM.Annulus.CircuitTail
import SquareIce.DKKLM.Plane.EvenSpinAssociation

set_option autoImplicit false
set_option warningAsError true

/-!
# The negative circuit bound under an exterior spin observation

Using the positive boundary of a window, we transport the conditional
negative circuit estimate from the both-zero law to the full E8 law.
We then use the exterior Markov identity on the full E8 law.
This is the comparison in DKKLM, arXiv:2603.06268v1, Corollary 16.6.
-/

open scoped Classical ENNReal Topology
open Filter MeasureTheory Set
open SquareIce Environment.Torus InfiniteVolume
open SquareIce.PartialCircuitBlocking

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior

open Client Entropy M7 DKKLMPolarExplored GeometricPartialCircuit ProjectedSignedLaw
open GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry

private def negativeInteriorSpinEvent {L : ℕ} [NeZero L] (D : PolarDomain L)
    (x : ℝ × ℝ) (r R : ℝ) : Set (State L) :=
  {a | ∃ (γ : List Lattice) (C : SignedAgreementCircuit (gaugeHeight a.1) (-1) γ),
    (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r R ∧
    x ∈ boundedComplementInterior (agreementCircuitPolygon C) ∧ ∀ u ∈ γ, D.Inside u}

private theorem isE8WindowInteriorEvent_negativeInteriorSpinEvent {L : ℕ} [NeZero L]
    (hL : Even L) (D : PolarDomain L) (x : ℝ × ℝ) (r R : ℝ) :
    IsE8WindowInteriorEvent D (negativeInteriorSpinEvent D x r R) := by
  have forward {a b : State L}
      (h : ∀ v : Vertex L, EvenFace (vertexRep L v) → v ∈ D.interior →
        torusSpin a.1 v = torusSpin b.1 v)
      (ha : a ∈ negativeInteriorSpinEvent D x r R) : b ∈ negativeInteriorSpinEvent D x r R := by
    obtain ⟨γ, C, hAnn, hx, hin⟩ := ha
    have heq (u : Lattice) (hu : u ∈ γ) (hEven : EvenFace u) :
        evenSpin (gaugeHeight a.1) u = evenSpin (gaugeHeight b.1) u := by
      have he := (evenFace_vertexMod_iff hL (vertexMod_vertexRep L (vertexMod L u)).symm).mp hEven
      rw [← planeHeight_planeOfState a, ← planeHeight_planeOfState b, evenSpin_eq_if_planeSpin,
        evenSpin_eq_if_planeSpin, planeSpin_planeOfState hL hEven, planeSpin_planeOfState hL hEven]
      rw [show (toSpinState a).1 (vertexMod L u) = (toSpinState b).1 (vertexMod L u) from h _ he (hin u hu)]
    exact ⟨γ, (signedAgreementCircuit_congr_of_evenSpin heq).mp C, hAnn, hx, hin⟩
  intro a b _ _ h _
  exact ⟨forward (fun v he hi => h v he (Or.inl hi)),
    forward (fun v he hi => (h v he (Or.inl hi)).symm)⟩

private theorem realNegativeInteriorCircuitEvent_preimage_subset {L : ℕ} [NeZero L]
    (hL : Even L) (D : PolarDomain L) (x : ℝ × ℝ) (r R : ℝ) :
    includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent D x r R ⊆
      includeZeroWinding ⁻¹' negativeInteriorSpinEvent D x r R := by
  intro a ha
  obtain ⟨γ, _, hγ, hAnn, hx, hin⟩ := (realNegativeInteriorCircuitEvent_iff hL D a).mp ha
  have C : SignedAgreementCircuit (gaugeHeight (includeZeroWinding a).1) (-1) γ := by
    rw [gaugeHeight_includeZeroWinding_eq_twoGaugeHeight]
    exact ((actualOpenObservationCircuit_iff hL a false γ).mp hγ).1
  exact ⟨γ, C, hAnn, hx, hin.1⟩

private theorem e8OpenBoundaryEvent_iff_planeAllPlus_on_support {L : ℕ} [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L)
    {D : PolarDomain L} {β : List Lattice} (G : CircuitBoundaryGeometry D β)
    {a : State L} (ha : a ∈ (e8PMF L 1 le_rfl).support) :
    a ∈ e8OpenBoundaryEvent D (positiveCircuitReveal hL G.shape).edgeSupport ↔
      planeOfState a ∈ planeAllPlusEvent β.toFinset := by
  let B := positiveCircuitReveal hL G.shape
  have hmem (v : Vertex L) : v ∈ B.spinSupport ↔ ∃ u ∈ β, vertexMod L u = v := by
    simp [B, positiveCircuitReveal]
  rw [(G.isHomogeneousOpenReveal hL).event_iff_of_even hL a]
  have hspin (u : Lattice) (hu : u ∈ β) :
      planeSpin (planeOfState a) u = (toSpinState a).1 (vertexMod L u) :=
    planeSpin_planeOfState hL (List.forall_iff_forall_mem.mp G.shape.1 u hu) a
  constructor
  · intro h u hu
    have hu' := List.mem_toFinset.mp hu
    exact (hspin u hu').trans (h.1 _ ((hmem _).mpr ⟨u, hu', rfl⟩))
  · intro h
    have hs (v : Vertex L) (hv : v ∈ B.spinSupport) : (toSpinState a).1 v = true := by
      obtain ⟨u, hu, rfl⟩ := (hmem v).mp hv
      exact (hspin u hu).symm.trans (h u (List.mem_toFinset.mpr hu))
    refine ⟨hs, fun q hq => decide_eq_true ?_⟩
    obtain ⟨hu, hv⟩ := B.endpoints_mem q hq
    change q ∈ a.2
    rw [e8PMF_one_edges_of_mem_support ha]
    exact (mem_evenAgreements_iff_torusSpin hL a.1 q).mpr
      ((hs _ hu).trans (hs _ hv).symm)

private theorem isE8WindowExteriorEvent_preimage_planePatternCell {L : ℕ} [NeZero L]
    (D : PolarDomain L) (J : Finset Lattice) (ξ : J → Bool)
    (hJ : ∀ u ∈ J, ¬ D.Inside u) :
    IsE8WindowExteriorEvent D ((planeOfState : State L → PlaneSpinState) ⁻¹' planePatternCell J ξ) := by
  intro a b h _
  have heq : finitePlaneObservation J (planeOfState a) = finitePlaneObservation J (planeOfState b) := by
    funext u
    change decide (evenSpin (gaugeHeight a.1) u.1 = 1) =
      decide (evenSpin (gaugeHeight b.1) u.1 = 1)
    rw [evenSpin, evenSpin, h u.1 (hJ u.1 u.2)]
  change finitePlaneObservation J (planeOfState a) = ξ ↔ finitePlaneObservation J (planeOfState b) = ξ
  rw [heq]

/-- A lower bound with homogeneous positive boundary on the both-zero law
survives an exterior spin observation under the full E8 law, with the
same lower bound and the positive boundary still imposed. -/
theorem e8Plane_negativeCircuit_lower_of_positive_boundary
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)] (hL : Even L)
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    {β : List Lattice} (G : CircuitBoundaryGeometry D β)
    (x : ℝ × ℝ) (r R : ℝ) (J : Finset Lattice) (ξ : J → Bool)
    (hJ : ∀ u ∈ J, ¬ D.Inside u) {δ : ℝ} (hδ : 0 < δ)
    (hlower : let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
      let Q := positiveBoundaryPreimage (L := L) β
      ENNReal.ofReal δ ≤ p (Q ∩ includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent D x r R) / p Q) :
    let μ : Measure PlaneSpinState := e8PlaneProbability L 1 le_rfl
    let E := planePatternCell J ξ ∩ planeAllPlusEvent β.toFinset
    δ * μ.real E ≤ μ.real (E ∩ planeAnnularCircuitEvent x r R (-1)) := by
  let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
  let q := e8PMF L 1 le_rfl
  let F : State L → PlaneSpinState := planeOfState
  let P := e8OpenBoundaryEvent D (positiveCircuitReveal hL G.shape).edgeSupport
  let V := F ⁻¹' planePatternCell J ξ
  let U := negativeInteriorSpinEvent D x r R
  let Q := positiveBoundaryPreimage (L := L) β
  have hQ : includeZeroWinding ⁻¹' P = Q := (positiveBoundaryPreimage_eq_e8OpenBoundaryEvent hL G).symm
  have hposQ : 0 < p Q := by
    by_contra! h
    have hzero' : p (Q ∩ includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent D x r R) = 0 :=
      le_antisymm ((measure_mono inter_subset_left).trans h) zero_le
    change ENNReal.ofReal δ ≤ p (Q ∩ includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent D x r R) / p Q at hlower
    rw [hzero', ENNReal.zero_div] at hlower
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hδ)) hlower
  have hlower' : ENNReal.ofReal δ ≤ q.toOuterMeasure (P ∩ U) / q.toOuterMeasure P := by
    have htransport := zeroWindingPMF_openBoundary_conditional_eq_e8 hL hD 1 le_rfl
      (positiveCircuitReveal hL G.shape).edgeSupport
      (isE8WindowInteriorEvent_negativeInteriorSpinEvent hL D x r R)
    change 0 < p (includeZeroWinding ⁻¹' P) →
      p (includeZeroWinding ⁻¹' (P ∩ U)) / p (includeZeroWinding ⁻¹' P) = _ at htransport
    rw [Set.preimage_inter, hQ] at htransport
    rw [← htransport hposQ]
    exact hlower.trans (ENNReal.div_le_div_right
      (measure_mono (inter_subset_inter_right Q (realNegativeInteriorCircuitEvent_preimage_subset hL D x r R))) _)
  have hMarkov := e8PMF_openBoundary_exterior_markov hL hD 1 le_rfl
    (positiveCircuitReveal hL G.shape).edgeSupport
    (isE8WindowInteriorEvent_negativeInteriorSpinEvent hL D x r R)
    (isE8WindowExteriorEvent_preimage_planePatternCell D J ξ hJ)
  have hP (T : Set (State L)) : q.toOuterMeasure (P ∩ T) =
      q.toOuterMeasure (F ⁻¹' planeAllPlusEvent β.toFinset ∩ T) := by
    apply q.toOuterMeasure_apply_eq_of_inter_support_eq
    ext a
    constructor
    · rintro ⟨⟨hp, ht⟩, ha⟩
      exact ⟨⟨(e8OpenBoundaryEvent_iff_planeAllPlus_on_support hL G ha).mp hp, ht⟩, ha⟩
    · rintro ⟨⟨hp, ht⟩, ha⟩
      exact ⟨⟨(e8OpenBoundaryEvent_iff_planeAllPlus_on_support hL G ha).mpr hp, ht⟩, ha⟩
  let E := planePatternCell J ξ ∩ planeAllPlusEvent β.toFinset
  let A := planeAnnularCircuitEvent x r R (-1)
  have he : q.toOuterMeasure (P ∩ V) = q.toOuterMeasure (F ⁻¹' E) := by
    rw [hP, Set.preimage_inter, Set.inter_comm]
  have hsub : (F ⁻¹' planeAllPlusEvent β.toFinset) ∩ (U ∩ V) ⊆ F ⁻¹' (E ∩ A) := by
    rintro a ⟨hb, ⟨γ, C, hAnn, hx, _⟩, hv⟩
    exact ⟨⟨hv, hb⟩, ⟨γ, C, hAnn, hx⟩⟩
  have hmul : ENNReal.ofReal δ * q.toOuterMeasure (P ∩ V) ≤ q.toOuterMeasure (P ∩ (U ∩ V)) := by
    have hf := CircuitBoundReduction.pmf_toOuterMeasure_ne_top q P
    have hpos : q.toOuterMeasure P ≠ 0 := by
      intro hz
      have hz' : q.toOuterMeasure (P ∩ U) = 0 :=
        le_antisymm ((measure_mono inter_subset_left).trans_eq hz) zero_le
      rw [hz', ENNReal.zero_div] at hlower'
      exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hδ)) hlower'
    apply (ENNReal.mul_le_mul_iff_right hpos hf).mp
    calc
      q.toOuterMeasure P * (ENNReal.ofReal δ * q.toOuterMeasure (P ∩ V)) =
          (ENNReal.ofReal δ * q.toOuterMeasure P) * q.toOuterMeasure (P ∩ V) := by ac_rfl
      _ ≤ q.toOuterMeasure (P ∩ U) * q.toOuterMeasure (P ∩ V) :=
        mul_le_mul_left ((ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hf)).mp hlower') _
      _ = _ := hMarkov
  have hle := hmul.trans ((hP (U ∩ V)).trans_le (measure_mono hsub))
  rw [he] at hle
  have hE : IsClopen E := (isClopen_planePatternCell J ξ).inter (isClopen_planeAllPlusEvent _)
  change δ * (e8PlaneProbability L 1 le_rfl : Measure PlaneSpinState).real E ≤
    (e8PlaneProbability L 1 le_rfl : Measure PlaneSpinState).real (E ∩ A)
  rw [e8Plane_measureReal 1 le_rfl E hE.1.measurableSet,
    e8Plane_measureReal 1 le_rfl (E ∩ A) (hE.1.measurableSet.inter (measurableSet_planeAnnularCircuitEvent _ _ _ _)),
    Measure.real, Measure.real,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    ← ENNReal.toReal_ofReal hδ.le, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (CircuitBoundReduction.pmf_toOuterMeasure_ne_top q _) hle

private theorem planeSpinLaw_negativeCircuit_lower_after_removing_positive_boundary
    (H : RectangularTorusLimitInput) (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (x : ℝ × ℝ) (r R : ℝ) (S J B : Finset Lattice) (ξ : J → Bool)
    (hS : S = annulusEvenFaces x 0 R) (hJ : ∀ z ∈ J, EvenFace z) (hB : B ⊆ S)
    (hdis : Disjoint J S) {δ : ℝ}
    (hlower : let μ : Measure PlaneSpinState := planeSpinLaw H.law
      let E := planePatternCell J ξ ∩ planeAllPlusEvent B
      δ * μ.real E ≤ μ.real (E ∩ planeAnnularCircuitEvent x r R (-1))) :
    let μ : Measure PlaneSpinState := planeSpinLaw H.law
    let E := planePatternCell J ξ
    δ * μ.real E ≤ μ.real (E ∩ planeAnnularCircuitEvent x r R (-1)) := by
  let μ : Measure PlaneSpinState := planeSpinLaw H.law
  let E := planePatternCell J ξ
  let A := planeAnnularCircuitEvent x r R (-1)
  let Q := planeAllPlusEvent B
  have hAm : IsClopen A := isClopen_planeAnnularCircuitEvent x r R (-1)
  have hQm : IsClopen Q := isClopen_planeAllPlusEvent B
  have heS (z : Lattice) (hz : z ∈ S) : EvenFace z := (mem_annulusEvenFaces x 0 R z).mp (hS ▸ hz) |>.1
  have hA (s t : PlaneSpinState) (h : ∀ z ∈ S, planeSpin s z = false → planeSpin t z = false)
      (hs : s ∈ A) : t ∈ A := by
    apply planeAnnularCircuitEvent_of_evenSpin_imp _ hs
    intro z hz hspin
    have hz' := (mem_annulusEvenFaces x r R z).mp hz
    have hzS : z ∈ S := hS.symm ▸ (mem_annulusEvenFaces x 0 R z).mpr ⟨hz'.1, dist_nonneg, hz'.2.2⟩
    rw [evenSpin_eq_if_planeSpin] at hspin ⊢
    have hs' : planeSpin s z = false := by cases hv : planeSpin s z <;> simp_all
    simp [h z hzS hs']
  have hQc (s t : PlaneSpinState) (h : ∀ z ∈ S, planeSpin s z = false → planeSpin t z = false)
      (hs : s ∈ Qᶜ) : t ∈ Qᶜ := by
    intro ht
    apply hs
    intro z hz
    cases hv : planeSpin s z
    · exact Bool.noConfusion ((h z (hB hz) hv).symm.trans (ht z hz))
    · rfl
  have hfkg := planeSpinLaw_evenSpin_association H U J S hJ heS ξ false hAm hQm.compl hA hQc
  change μ.real (E ∩ A) * μ.real (E ∩ Qᶜ) ≤ μ.real E * μ.real (E ∩ (A ∩ Qᶜ)) at hfkg
  have h₁ : μ.real (E ∩ Qᶜ) = μ.real E - μ.real (E ∩ Q) := by
    rw [← Set.sdiff_eq]
    linarith [measureReal_inter_add_sdiff (μ := μ) (s := E) hQm.1.measurableSet]
  have h₂ : μ.real (E ∩ (A ∩ Qᶜ)) = μ.real (E ∩ A) - μ.real (E ∩ (A ∩ Q)) := by
    rw [← Set.inter_assoc, ← Set.sdiff_eq, ← Set.inter_assoc]
    linarith [measureReal_inter_add_sdiff (μ := μ) (s := E ∩ A) hQm.1.measurableSet]
  rw [h₁, h₂] at hfkg
  have hneg : μ.real E * μ.real (E ∩ (A ∩ Q)) ≤ μ.real (E ∩ A) * μ.real (E ∩ Q) := by
    nlinarith only [hfkg]
  have hEq : E ∩ (A ∩ Q) = (E ∩ Q) ∩ A := by rw [Set.inter_comm A Q, Set.inter_assoc]
  rw [hEq] at hneg
  change δ * μ.real E ≤ μ.real (E ∩ A)
  rcases eq_or_lt_of_le (show 0 ≤ μ.real E from measureReal_nonneg) with hzero | hpos
  · rw [← hzero, mul_zero]
    exact measureReal_nonneg
  have hlim : Tendsto (e8Sequence ∘ id) atTop (𝓝 (planeSpinLaw H.law)) := by
    simpa only [Function.comp_id] using tendsto_e8Sequence_planeSpinLaw H U
  have hposQ : 0 < μ.real (E ∩ Q) := by
    rw [show E = planePatternEvent J {ξ} by rfl, show Q = planePatternCell B (fun _ => true) from
      planeAllPlusEvent_eq_cell B]
    have henergy := inv_pow_mul_le_planePatternCell_of_tendsto_e8Sequence tendsto_id hlim J B
      hJ (fun z hz => heS z (hB hz)) (hdis.mono_right hB) {ξ} (fun _ => true)
    exact (mul_pos (by positivity) hpos).trans_le henergy
  apply le_of_mul_le_mul_right _ hposQ
  calc
    δ * μ.real E * μ.real (E ∩ Q) = μ.real E * (δ * μ.real (E ∩ Q)) := by ring
    _ ≤ μ.real E * μ.real ((E ∩ Q) ∩ A) := mul_le_mul_of_nonneg_left hlower hpos.le
    _ ≤ _ := hneg

private theorem planeGaugeFlip_preimage_planeAnnularCircuitEvent_one (x : ℝ × ℝ) (r R : ℝ) :
    planeGaugeFlip ⁻¹' planeAnnularCircuitEvent x r R (-1) = planeAnnularCircuitEvent x r R 1 := by
  ext ω
  constructor
  · intro h
    exact planeAnnularCircuitEvent_of_evenSpin_imp (s := planeGaugeFlip ω) (t := ω)
      (fun z _ hz => by rw [evenSpin_planeGaugeFlip, neg_eq_iff_eq_neg] at hz; exact hz) h
  · intro h
    exact planeAnnularCircuitEvent_of_evenSpin_imp (s := ω) (t := planeGaugeFlip ω)
      (fun z _ hz => by rw [evenSpin_planeGaugeFlip, hz]) h

/-- The exterior-conditional circuit bound follows from the uniform bound
in windows with the same positive perimeter. The windows lie inside the
outer square and may be chosen separately for each even period. -/
theorem measure_planeAnnularCircuitEvent_lower_of_positive_boundary
    (H : RectangularTorusLimitInput) (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (x : ℝ × ℝ) (r R : ℝ) (β : List Lattice) (hβ : β.toFinset ⊆ annulusEvenFaces x 0 R)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlower : ∀ᶠ k : ℕ in atTop, let L := 2 * (k + 1)
      ∃ (D : PolarDomain L), InteriorInFundamentalSquare D ∧ CircuitBoundaryGeometry D β ∧
        (∀ v ∈ D.interior, dist (Pick.toReal (vertexRep L v)) x ≤ R) ∧
        let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
        let Q := positiveBoundaryPreimage (L := L) β
        ENNReal.ofReal δ ≤ p (Q ∩ includeZeroWinding ⁻¹' realNegativeInteriorCircuitEvent D x r R) / p Q)
    (κ : ℤ) (hκ : κ = 1 ∨ κ = -1) {E : Set PlaneSpinState}
    (hE : MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E) :
    let μ : Measure PlaneSpinState := planeSpinLaw H.law
    ENNReal.ofReal δ * μ E ≤ μ (E ∩ planeAnnularCircuitEvent x r R κ) := by
  let μ : Measure PlaneSpinState := planeSpinLaw H.law
  let S := annulusEvenFaces x 0 R
  have hlowerCell (J : Finset Lattice) (hJ : ∀ z ∈ J, EvenFace z) (hdis : Disjoint J S) (ξ : J → Bool) :
      δ * μ.real (planePatternCell J ξ) ≤ μ.real (planePatternCell J ξ ∩ planeAnnularCircuitEvent x r R (-1)) := by
    apply planeSpinLaw_negativeCircuit_lower_after_removing_positive_boundary H U x r R S J β.toFinset ξ
      rfl hJ hβ hdis
    let V := planePatternCell J ξ ∩ planeAllPlusEvent β.toFinset
    have hV := (isClopen_planePatternCell J ξ).inter (isClopen_planeAllPlusEvent β.toFinset)
    have hlim (C : Set PlaneSpinState) (hC : IsClopen C) :=
      SquareIce.RaySpinka.LimitCoupling.tendsto_measureReal_of_isClopen
        (tendsto_e8Sequence_planeSpinLaw H U) hC
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (hlim V hV))
      (hlim _ (hV.inter (isClopen_planeAnnularCircuitEvent x r R (-1))))
    filter_upwards [hlower, eventually_vertexMod_injOn (J ∪ S)] with k hk hinj
    obtain ⟨D, hD, G, hr, hb⟩ := hk
    have hJout (z : Lattice) (hz : z ∈ J) : ¬ D.Inside z := by
      intro hi
      let v := vertexMod (2 * (k + 1)) z
      have he := (evenFace_vertexMod_iff (even_two_mul (k + 1)) (vertexMod_vertexRep _ v).symm).mp (hJ z hz)
      have hvS : vertexRep (2 * (k + 1)) v ∈ S :=
        (mem_annulusEvenFaces x 0 R _).mpr ⟨he, dist_nonneg, hr v hi⟩
      have hzv := hinj (Finset.mem_union_left S hz) (Finset.mem_union_right J hvS) (vertexMod_vertexRep _ v).symm
      exact (Finset.disjoint_left.mp hdis hz) (hzv.symm ▸ hvS)
    exact e8Plane_negativeCircuit_lower_of_positive_boundary (even_two_mul _) hD G x r R J ξ hJout hδ hb
  have hCell (J : Finset Lattice) (hJ : ∀ z ∈ J, EvenFace z) (hdis : Disjoint J S) (ξ : J → Bool) :
      δ * μ.real (planePatternCell J ξ) ≤ μ.real (planePatternCell J ξ ∩ planeAnnularCircuitEvent x r R κ) := by
    rcases hκ with rfl | rfl
    · let ζ : J → Bool := fun z => !ξ z
      have hpre : planeGaugeFlip ⁻¹' planePatternCell J ζ = planePatternCell J ξ := by
        ext ω
        simp only [mem_preimage, planePatternCell, mem_ofPred_eq, funext_iff, finitePlaneObservation,
          planeSpin_planeGaugeFlip, ζ]
        apply forall_congr'
        intro z
        cases planeSpin ω z.1 <;> cases ξ z <;> decide
      have hpres := measurePreserving_planeGaugeFlip_planeSpinLaw H.law
      have hm := (isClopen_planePatternCell J ζ).1.measurableSet
      have hb := hlowerCell J hJ hdis ζ
      rwa [← hpres.measureReal_preimage hm.nullMeasurableSet,
        ← hpres.measureReal_preimage (hm.inter (measurableSet_planeAnnularCircuitEvent x r R (-1))).nullMeasurableSet,
        Set.preimage_inter, hpre, planeGaugeFlip_preimage_planeAnnularCircuitEvent_one] at hb
    · exact hlowerCell J hJ hdis ξ
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
  have hreal := mul_measureReal_exterior_le_inter_of_patternCells μ S
    (measurableSet_planeAnnularCircuitEvent x r R κ) hδ.le hδ₁ hCell hB
  simpa only [ENNReal.ofReal_mul hδ.le, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)] using
    ENNReal.ofReal_le_ofReal hreal

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
