import SquareIce.TorusLimit.E8WindowAssociation

set_option warningAsError true

/-!
# Markov and association across distinct inner window domains

The summed projected-atom four-point condition is not used here. All
identities are proved on the original E8 states, or on its literal
both-zero-winding normalization. The key support hypothesis is that the
second local observation and its boundary are exterior to the first domain.
Thus a messy event in one inner domain can be retained while applying the
Markov or decreasing-event comparison in another, without putting negative
scars on the enclosing positive contour.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume ProjectedSignedLaw Lemma18_5Transport

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- A homogeneous open boundary of `E` is an exterior observation of `D`
when all its marked heights and revealed edges have `D`-exterior support.
The hypotheses concern the actual domain supports; no equality of contours
or of their crossing squares is assumed. -/
theorem isE8WindowExteriorEvent_e8OpenBoundaryEvent_of_support
    (D E : PolarDomain L) (K : Set (Vertex L))
    (hmarked : ∀ v : Vertex L, E.boundarySign v ≠ none →
      ¬ D.Inside (vertexRep L v))
    (hcross : ∀ q : Vertex L, E.CrossingSquare q → ¬ D.InsideSquare q)
    (hK : ∀ q ∈ K, ¬ D.InsideSquare q) :
    IsE8WindowExteriorEvent D (e8OpenBoundaryEvent E K) := by
  intro a b hh he
  have hp : ¬ D.Inside (vertexRep L (vertexMod L E.plusFace)) :=
    hmarked _ (E.plus_sign.trans_ne (by decide))
  have hw : windowLevel E (gaugeHeight a.1) = windowLevel E (gaugeHeight b.1) :=
    hh _ hp
  have hboundary : E8WindowBoundary E a ↔ E8WindowBoundary E b := by
    constructor
    · intro ha
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← hw]
        exact ha.1.level_dvd
      · intro v hv
        rw [← hh _ (hmarked v hv), ← hw]
        exact ha.1.level_eq v hv
      · intro q hq
        exact (he q (hcross q hq)).mp (ha.2 q hq)
    · intro hb
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hw]
        exact hb.1.level_dvd
      · intro v hv
        rw [hh _ (hmarked v hv), hw]
        exact hb.1.level_eq v hv
      · intro q hq
        exact (he q (hcross q hq)).mpr (hb.2 q hq)
  change (E8WindowBoundary E a ∧ ∀ q ∈ K, q ∈ a.2) ↔
    (E8WindowBoundary E b ∧ ∀ q ∈ K, q ∈ b.2)
  rw [hboundary]
  apply and_congr Iff.rfl
  constructor
  · intro ha q hq
    exact (he q (hK q hq)).mp (ha q hq)
  · intro hb q hq
    exact (he q (hK q hq)).mpr (hb q hq)

/-- A boundary-supported local event of `E` is an exterior observation of
`D` under explicit disjoint-support conditions. Retaining the boundary is
essential: `IsE8WindowInteriorEvent` only asserts invariance between two
states satisfying that boundary. -/
theorem isE8WindowExteriorEvent_openBoundary_inter_interior_of_support
    (D E : PolarDomain L) (K : Set (Vertex L)) {U : Set (State L)}
    (hU : IsE8WindowInteriorEvent E U)
    (hmarked : ∀ v : Vertex L, E.boundarySign v ≠ none →
      ¬ D.Inside (vertexRep L v))
    (hcross : ∀ q : Vertex L, E.CrossingSquare q → ¬ D.InsideSquare q)
    (hK : ∀ q ∈ K, ¬ D.InsideSquare q)
    (hinside : ∀ v : Vertex L, v ∈ E.interior → ¬ D.Inside (vertexRep L v))
    (hedges : ∀ q : Vertex L, E.InsideSquare q ∨ E.CrossingSquare q →
      ¬ D.InsideSquare q) :
    IsE8WindowExteriorEvent D (e8OpenBoundaryEvent E K ∩ U) := by
  have hP := isE8WindowExteriorEvent_e8OpenBoundaryEvent_of_support
    D E K hmarked hcross hK
  intro a b hh he
  have hboundary := hP hh he
  have hspin (v : Vertex L) (hv : v ∈ E.interior ∨ E.boundarySign v ≠ none) :
      torusSpin a.1 v = torusSpin b.1 v := by
    have hout : ¬ D.Inside (vertexRep L v) := hv.elim (hinside v) (hmarked v)
    simp only [torusSpin, faceSpin]
    by_cases hx : EvenFace (vertexRep L v)
    · simp only [if_pos hx, decide_eq_decide, evenSpin]
      rw [hh _ hout]
    · simp only [if_neg hx, decide_eq_decide, oddSpin]
      rw [hh _ hout]
  have hspin' (v : Vertex L) (hv : v ∈ E.interior ∨ E.boundarySign v ≠ none) :
      torusSpin b.1 v = torusSpin a.1 v := (hspin v hv).symm
  constructor
  · rintro ⟨haP, haU⟩
    have hbP : b ∈ e8OpenBoundaryEvent E K := hboundary.mp haP
    refine ⟨hbP, (hU haP.1 hbP.1 (fun v _ hv => hspin v hv)
      (fun q hq => he q (hedges q hq))).mp haU⟩
  · rintro ⟨hbP, hbU⟩
    have haP : a ∈ e8OpenBoundaryEvent E K := hboundary.mpr hbP
    refine ⟨haP, (hU hbP.1 haP.1 (fun v _ hv => hspin' v hv)
      (fun q hq => (he q (hedges q hq)).symm)).mp hbU⟩

/-- Two exact applications of the E8 window exchange give a cross-domain
conditional identity. `U₁` is interior to `D₁`; the second boundary, the
second local event, and the retained observation are all exterior to `D₁`.
The denominators are the literal positive masses of the two conditioning
events. -/
theorem e8PMF_crossDomain_interior_conditional
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) (hc : 1 ≤ c) (K : Set (Vertex L))
    {U P₂ U₂ V : Set (State L)}
    (hU : IsE8WindowInteriorEvent D U)
    (hP₂ : IsE8WindowExteriorEvent D P₂)
    (hU₂ : IsE8WindowExteriorEvent D U₂)
    (hV : IsE8WindowExteriorEvent D V)
    (hpos : 0 < (e8PMF L c hc).toOuterMeasure
      (e8OpenBoundaryEvent D K ∩ (P₂ ∩ V)))
    (hpos₂ : 0 < (e8PMF L c hc).toOuterMeasure
      (e8OpenBoundaryEvent D K ∩ (P₂ ∩ (U₂ ∩ V)))) :
    (e8PMF L c hc).toOuterMeasure
        (e8OpenBoundaryEvent D K ∩ (U ∩ (P₂ ∩ (U₂ ∩ V)))) /
      (e8PMF L c hc).toOuterMeasure
        (e8OpenBoundaryEvent D K ∩ (P₂ ∩ (U₂ ∩ V))) =
    (e8PMF L c hc).toOuterMeasure
        (e8OpenBoundaryEvent D K ∩ (U ∩ (P₂ ∩ V))) /
      (e8PMF L c hc).toOuterMeasure
        (e8OpenBoundaryEvent D K ∩ (P₂ ∩ V)) := by
  have h₂ := e8PMF_openBoundary_exterior_conditional hL hD c hc K hU
    (hP₂.inter (hU₂.inter hV)) hpos₂
  have h₀ := e8PMF_openBoundary_exterior_conditional hL hD c hc K hU
    (hP₂.inter hV) hpos
  exact h₂.trans h₀.symm

/-- The same cross-domain identity after imposing the literal both-zero
winding event as part of the retained exterior observation. -/
theorem e8PMF_crossDomain_interior_conditional_bothZero
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) (hc : 1 ≤ c) (K : Set (Vertex L))
    {U P₂ U₂ V : Set (State L)}
    (hU : IsE8WindowInteriorEvent D U)
    (hP₂ : IsE8WindowExteriorEvent D P₂)
    (hU₂ : IsE8WindowExteriorEvent D U₂)
    (hV : IsE8WindowExteriorEvent D V)
    (hpos : 0 < (e8PMF L c hc).toOuterMeasure
      (e8OpenBoundaryEvent D K ∩ (P₂ ∩ (V ∩ zeroWindingEvent L))))
    (hpos₂ : 0 < (e8PMF L c hc).toOuterMeasure
      (e8OpenBoundaryEvent D K ∩
        (P₂ ∩ (U₂ ∩ (V ∩ zeroWindingEvent L))))) :
    (e8PMF L c hc).toOuterMeasure
        (e8OpenBoundaryEvent D K ∩
          (U ∩ (P₂ ∩ (U₂ ∩ (V ∩ zeroWindingEvent L))))) /
      (e8PMF L c hc).toOuterMeasure
        (e8OpenBoundaryEvent D K ∩
          (P₂ ∩ (U₂ ∩ (V ∩ zeroWindingEvent L)))) =
    (e8PMF L c hc).toOuterMeasure
        (e8OpenBoundaryEvent D K ∩
          (U ∩ (P₂ ∩ (V ∩ zeroWindingEvent L)))) /
      (e8PMF L c hc).toOuterMeasure
        (e8OpenBoundaryEvent D K ∩
          (P₂ ∩ (V ∩ zeroWindingEvent L))) := by
  exact e8PMF_crossDomain_interior_conditional hL hD c hc K hU hP₂ hU₂
    (hV.inter (isE8WindowExteriorEvent_zeroWindingEvent D)) hpos hpos₂

/-- A decreasing-event comparison remains valid after retaining any event
which is exterior to the local window. This is the raw signed E8
association mechanism, not the false summed projected-atom premise. -/
theorem zeroWindingPMF_openBoundary_decreasing_comparison_exterior
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    {R : EvenSpinReveal L} (hR : IsHomogeneousOpenReveal D R)
    (c : ℝ≥0) (hc : 1 ≤ c) {A B : Set (TorusSignedState L)}
    (hA : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ A → s ∈ A)
    (hB : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ B → s ∈ B)
    (hU : IsE8WindowInteriorEvent D (e8SignedEvent A))
    (hBint : IsE8WindowInteriorEvent D (e8SignedEvent B))
    {V : Set (State L)} (hV : IsE8WindowExteriorEvent D V) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let P : Set (ZeroWindingState L) :=
      includeZeroWinding ⁻¹' e8OpenBoundaryEvent D R.edgeSupport
    let U := includeZeroWinding ⁻¹' e8SignedEvent A
    let B' := includeZeroWinding ⁻¹' e8SignedEvent B
    let E := includeZeroWinding ⁻¹' V
    0 < p (P ∩ (B' ∩ E)) →
      p (P ∩ U) / p P ≤ p (P ∩ ((U ∩ B') ∩ E)) / p (P ∩ (B' ∩ E)) := by
  dsimp only
  intro hpos
  rw [← Set.preimage_inter, ← Set.preimage_inter] at hpos
  have hbase : 0 < (zeroWindingPMF L c hc).toOuterMeasure
      (includeZeroWinding ⁻¹' (e8OpenBoundaryEvent D R.edgeSupport ∩
        e8SignedEvent B)) :=
    hpos.trans_le (measure_mono (Set.preimage_mono (fun _ h => ⟨h.1, h.2.1⟩)))
  have hcomp := zeroWindingPMF_openBoundary_decreasing_comparison hL hD hR
    c hc hA hB hU hBint hbase
  have hext := zeroWindingPMF_openBoundary_exterior_conditional_inter hL hD
    c hc R.edgeSupport hU hBint hV hpos
  simp only [Set.preimage_inter] at hext
  rw [hext]
  exact hcomp


/-- The exterior-retained comparison with an actual second open boundary.
Its marked faces, crossing squares, and prescribed edges must be exterior
to the domain in which the decreasing comparison is performed. The further
observation `V` has the same exterior scope. -/
theorem zeroWindingPMF_twoDomain_openBoundary_decreasing_comparison_exterior
    [Nonempty (ZeroWindingEnvironment L)]
    {D E : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    {R : EvenSpinReveal L} (hR : IsHomogeneousOpenReveal D R)
    (c : ℝ≥0) (hc : 1 ≤ c) {A B : Set (TorusSignedState L)}
    (hA : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ A → s ∈ A)
    (hB : ∀ ⦃s t⦄, EvenSignedLE s t → t ∈ B → s ∈ B)
    (hU : IsE8WindowInteriorEvent D (e8SignedEvent A))
    (hBint : IsE8WindowInteriorEvent D (e8SignedEvent B))
    (K : Set (Vertex L))
    (hmarked : ∀ v : Vertex L, E.boundarySign v ≠ none →
      ¬ D.Inside (vertexRep L v))
    (hcross : ∀ q : Vertex L, E.CrossingSquare q → ¬ D.InsideSquare q)
    (hK : ∀ q ∈ K, ¬ D.InsideSquare q)
    {V : Set (State L)} (hV : IsE8WindowExteriorEvent D V) :
    let p := (zeroWindingPMF L c hc).toOuterMeasure
    let P : Set (ZeroWindingState L) :=
      includeZeroWinding ⁻¹' e8OpenBoundaryEvent D R.edgeSupport
    let U := includeZeroWinding ⁻¹' e8SignedEvent A
    let B' := includeZeroWinding ⁻¹' e8SignedEvent B
    let F := includeZeroWinding ⁻¹' (e8OpenBoundaryEvent E K ∩ V)
    0 < p (P ∩ (B' ∩ F)) →
      p (P ∩ U) / p P ≤ p (P ∩ ((U ∩ B') ∩ F)) / p (P ∩ (B' ∩ F)) := by
  have hE : IsE8WindowExteriorEvent D (e8OpenBoundaryEvent E K) :=
    isE8WindowExteriorEvent_e8OpenBoundaryEvent_of_support D E K hmarked hcross hK
  exact zeroWindingPMF_openBoundary_decreasing_comparison_exterior hL hD hR
    c hc hA hB hU hBint (hE.inter hV)

end SquareIce.TorusLimit.DKKLMAuxiliary
