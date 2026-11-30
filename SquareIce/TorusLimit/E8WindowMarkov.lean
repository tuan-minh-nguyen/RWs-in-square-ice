import SquareIce.TorusLimit.E8WindowWeight

/-!
# Homogeneous interior law before and after winding conditioning

Exchanging interiors preserves the product of the two weighted E8 masses.
Both winding constraints belong to the exterior state in this exchange.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

variable {L : ℕ} [NeZero L]

private theorem windowSpliceState_involution {D : PolarDomain L}
    (hL : Even L) (hD : InteriorInFundamentalSquare D) {a b : State L}
    (ha : E8WindowBoundary D a) (hb : E8WindowBoundary D b) :
    windowSpliceState hD (windowSpliceState hD a b ha hb) (windowSpliceState hD b a hb ha)
        (e8WindowBoundary_windowSpliceState hD ha hb) (e8WindowBoundary_windowSpliceState hD hb ha) = a := by
  classical
  apply Prod.ext
  · apply torusSpin_injective hL
    have hh : gaugeHeight
        (windowSpliceState hD (windowSpliceState hD a b ha hb) (windowSpliceState hD b a hb ha)
          (e8WindowBoundary_windowSpliceState hD ha hb) (e8WindowBoundary_windowSpliceState hD hb ha)).1 =
        gaugeHeight a.1 := by
      funext x
      rw [gaugeHeight_windowSpliceState]
      by_cases hx : D.Inside x
      · simp only [windowSpliceHeight, if_pos hx, windowLevel_windowSpliceState]
        rw [gaugeHeight_windowSpliceState hD ha hb, gaugeHeight_windowSpliceState hD hb ha,
          windowSpliceHeight_inside_rep D a.1 b.1 hx, windowSpliceHeight_inside_rep D b.1 a.1 hx]
        simp only [windowSpliceHeight, if_pos hx]
        abel
      · rw [windowSpliceHeight_outside _ _ _ hx, gaugeHeight_windowSpliceState_outside hD ha hb hx]
    funext v
    unfold torusSpin
    rw [hh]
  · ext q
    by_cases hq : D.InsideSquare q
    · simp only [mem_windowSpliceState_edges, if_pos hq]
    · simp only [mem_windowSpliceState_edges, if_neg hq]

/-- Simultaneously exchange the two interiors in the homogeneous event. -/
noncomputable def exchangeWindowPair {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D) :
    ({a : State L // E8WindowBoundary D a} × {a : State L // E8WindowBoundary D a}) ≃
      ({a : State L // E8WindowBoundary D a} × {a : State L // E8WindowBoundary D a}) :=
  let exchange (z : {a : State L // E8WindowBoundary D a} × {a : State L // E8WindowBoundary D a}) :
      {a : State L // E8WindowBoundary D a} × {a : State L // E8WindowBoundary D a} :=
    (⟨windowSpliceState hD z.1.1 z.2.1 z.1.2 z.2.2, e8WindowBoundary_windowSpliceState hD z.1.2 z.2.2⟩,
      ⟨windowSpliceState hD z.2.1 z.1.1 z.2.2 z.1.2, e8WindowBoundary_windowSpliceState hD z.2.2 z.1.2⟩)
  (show Function.Involutive exchange from fun z =>
    Prod.ext (Subtype.ext (windowSpliceState_involution hL hD z.1.2 z.2.2))
      (Subtype.ext (windowSpliceState_involution hL hD z.2.2 z.1.2))).toPerm exchange

private theorem torusSpin_eq_of_four_dvd {a b : E8Environment L × Bool} {v : Vertex L}
    (he : EvenFace (vertexRep L v))
    (hd : (4 : ℤ) ∣ gaugeHeight a (vertexRep L v) - gaugeHeight b (vertexRep L v)) :
    torusSpin a v = torusSpin b v := by
  obtain ⟨k, hk⟩ := hd
  let x := gaugeHeight a (vertexRep L v)
  let y := gaugeHeight b (vertexRep L v)
  change x - y = 4 * k at hk
  have hxy : x / 2 % 2 = y / 2 % 2 := by omega
  have hs : signPow (x / 2) = signPow (y / 2) := by
    rcases Int.even_or_odd (y / 2) with hp | hp
    · rw [signPow_of_even (Int.even_iff.mpr (hxy.trans (Int.even_iff.mp hp))), signPow_of_even hp]
    · rw [signPow_of_odd (Int.odd_iff.mpr (hxy.trans (Int.odd_iff.mp hp))), signPow_of_odd hp]
  simp only [torusSpin, faceSpin, if_pos he, evenSpin]
  change decide (signPow (x / 2) = 1) = decide (signPow (y / 2) = 1)
  rw [hs]

private theorem torusSpin_windowSpliceState {D : PolarDomain L}
    (hD : InteriorInFundamentalSquare D) {a b : State L} (ha : E8WindowBoundary D a)
    (hb : E8WindowBoundary D b) (v : Vertex L) (he : EvenFace (vertexRep L v))
    (hv : v ∈ D.interior ∨ D.boundarySign v ≠ none) :
    torusSpin (windowSpliceState hD a b ha hb).1 v = torusSpin b.1 v := by
  apply torusSpin_eq_of_four_dvd he
  have hd := dvd_sub ha.1.level_dvd hb.1.level_dvd
  rcases hv with hi | hm
  · rw [gaugeHeight_windowSpliceState hD ha hb, windowSpliceHeight_inside_rep D a.1 b.1 hi,
      add_sub_cancel_left]
    exact hd
  · have ho := D.boundary_outside (vertexRep L v) (by rwa [vertexMod_vertexRep])
    rw [gaugeHeight_windowSpliceState_outside hD ha hb ho, ha.1.level_eq v hm, hb.1.level_eq v hm]
    exact hd

/-- An event read from interior and marked-boundary even spins, and
from the open edges of interior and crossing squares. -/
def IsE8WindowInteriorEvent (D : PolarDomain L) (U : Set (State L)) : Prop :=
  ∀ ⦃a b : State L⦄, E8WindowBoundary D a → E8WindowBoundary D b →
    (∀ v : Vertex L, EvenFace (vertexRep L v) → v ∈ D.interior ∨ D.boundarySign v ≠ none →
      torusSpin a.1 v = torusSpin b.1 v) →
    (∀ q : Vertex L, D.InsideSquare q ∨ D.CrossingSquare q → (q ∈ a.2 ↔ q ∈ b.2)) →
    (a ∈ U ↔ b ∈ U)

theorem IsE8WindowInteriorEvent.inter {D : PolarDomain L} {U V : Set (State L)}
    (hU : IsE8WindowInteriorEvent D U) (hV : IsE8WindowInteriorEvent D V) :
    IsE8WindowInteriorEvent D (U ∩ V) := by
  intro a b ha hb hs he
  exact and_congr (hU ha hb hs he) (hV ha hb hs he)

theorem IsE8WindowInteriorEvent.windowSpliceState_mem_iff {D : PolarDomain L} {U : Set (State L)}
    (hU : IsE8WindowInteriorEvent D U) (hD : InteriorInFundamentalSquare D)
    {a b : State L} (ha : E8WindowBoundary D a) (hb : E8WindowBoundary D b) :
    windowSpliceState hD a b ha hb ∈ U ↔ b ∈ U := by
  classical
  have hB := e8WindowBoundary_windowSpliceState hD ha hb
  apply hU hB hb (torusSpin_windowSpliceState hD ha hb)
  intro q hq
  rcases hq with hi | hc
  · rw [mem_windowSpliceState_edges hD ha hb, if_pos hi]
  · exact iff_of_true (hB.2 q hc) (hb.2 q hc)

/-- An exterior event is determined by all exterior heights and by the
open edges of squares other than the interior squares. -/
def IsE8WindowExteriorEvent (D : PolarDomain L) (V : Set (State L)) : Prop :=
  ∀ ⦃a b : State L⦄,
    (∀ x : Lattice, ¬ D.Inside x → gaugeHeight a.1 x = gaugeHeight b.1 x) →
    (∀ q : Vertex L, ¬ D.InsideSquare q → (q ∈ a.2 ↔ q ∈ b.2)) →
    (a ∈ V ↔ b ∈ V)

/-- Fix all exterior heights and exterior auxiliary edges to those of the
reference state. -/
def e8WindowExteriorFibre (D : PolarDomain L) (a : State L) : Set (State L) :=
  {b | (∀ x : Lattice, ¬ D.Inside x → gaugeHeight b.1 x = gaugeHeight a.1 x) ∧
    ∀ q : Vertex L, ¬ D.InsideSquare q → (q ∈ b.2 ↔ q ∈ a.2)}

omit [NeZero L] in
theorem isE8WindowExteriorEvent_fibre (D : PolarDomain L) (a : State L) :
    IsE8WindowExteriorEvent D (e8WindowExteriorFibre D a) := by
  intro b b' hh he
  constructor
  · intro hb
    exact ⟨fun x hx => (hh x hx).symm.trans (hb.1 x hx), fun q hq => (he q hq).symm.trans (hb.2 q hq)⟩
  · intro hb
    exact ⟨fun x hx => (hh x hx).trans (hb.1 x hx), fun q hq => (he q hq).trans (hb.2 q hq)⟩

omit [NeZero L] in
theorem IsE8WindowExteriorEvent.inter {D : PolarDomain L} {U V : Set (State L)}
    (hU : IsE8WindowExteriorEvent D U) (hV : IsE8WindowExteriorEvent D V) :
    IsE8WindowExteriorEvent D (U ∩ V) := by
  intro a b hh he
  exact and_congr (hU hh he) (hV hh he)

theorem IsE8WindowExteriorEvent.windowSpliceState_mem_iff {D : PolarDomain L} {V : Set (State L)}
    (hV : IsE8WindowExteriorEvent D V) (hD : InteriorInFundamentalSquare D)
    {a b : State L} (ha : E8WindowBoundary D a) (hb : E8WindowBoundary D b) :
    windowSpliceState hD a b ha hb ∈ V ↔ a ∈ V := by
  classical
  apply hV (fun _ hx => gaugeHeight_windowSpliceState_outside hD ha hb hx)
  intro q hq
  rw [mem_windowSpliceState_edges hD ha hb, if_neg hq]

/-- The two integer period gains can be read from exterior heights at the
origin and its translates by the two torus periods. -/
theorem isE8WindowExteriorEvent_zeroWindingEvent (D : PolarDomain L) :
    IsE8WindowExteriorEvent D (zeroWindingEvent L) := by
  intro a b hh _
  have hgain (z : Lattice) (hz : vertexMod L z = vertexMod L 0) :
      normalizedHeight (periodicLift a.1.1.1) z = normalizedHeight (periodicLift b.1.1.1) z := by
    have ho : ¬ D.Inside z := by
      simpa only [PolarDomain.Inside, hz] using D.origin_outside
    have h : gaugeHeight a.1 z - gaugeHeight a.1 0 = gaugeHeight b.1 z - gaugeHeight b.1 0 := by
      rw [hh z ho, hh 0 D.origin_outside]
    simpa only [gaugeHeight, add_sub_add_right_eq_sub, normalizedHeight_zero, sub_zero] using h
  change ZeroWinding a.1.1.1 ↔ ZeroWinding b.1.1.1
  rw [zeroWinding_iff_periodicHeight, zeroWinding_iff_periodicHeight,
    hgain (0, (L : ℤ)) (by simp [vertexMod]), hgain ((L : ℤ), 0) (by simp [vertexMod])]

private theorem e8PMF_mul_windowSpliceState [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D) (c : ℝ≥0) (hc : 1 ≤ c)
    {a b : State L} (ha : E8WindowBoundary D a) (hb : E8WindowBoundary D b) :
    e8PMF L c hc (windowSpliceState hD a b ha hb) * e8PMF L c hc (windowSpliceState hD b a hb ha) =
      e8PMF L c hc a * e8PMF L c hc b := by
  let z := (normalizer L c : ℝ≥0∞)⁻¹
  have hw := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (stateWeight_mul_windowSpliceState hD c ha hb)
  rw [ENNReal.coe_mul, ENNReal.coe_mul] at hw
  simp only [e8PMF_apply, div_eq_mul_inv]
  calc
    _ = ((stateWeight c (windowSpliceState hD a b ha hb) : ℝ≥0∞) *
        (stateWeight c (windowSpliceState hD b a hb ha) : ℝ≥0∞)) * (z * z) := by dsimp only [z]; ac_rfl
    _ = _ := by rw [hw]; dsimp only [z]; ac_rfl

private theorem pmfToOuterMeasure_inter_subtype {α : Type*} (P : Set α) [Fintype P]
    (p : PMF α) (U : Set α) :
    p.toOuterMeasure (P ∩ U) = ∑ a : P, U.indicator p a.1 := by
  rw [PMF.toOuterMeasure_apply, ← Set.indicator_indicator, ← tsum_subtype]
  change (∑' a : P, U.indicator p a.1) = _
  rw [tsum_fintype]

private theorem mul_pmfToOuterMeasure_inter_subtype {α : Type*} (P : Set α) [Fintype P]
    (p : PMF α) (U V : Set α) :
    p.toOuterMeasure (P ∩ U) * p.toOuterMeasure (P ∩ V) =
      ∑ z : P × P, U.indicator p z.1.1 * V.indicator p z.2.1 := by
  rw [pmfToOuterMeasure_inter_subtype, pmfToOuterMeasure_inter_subtype,
    Finset.sum_mul_sum, Fintype.sum_prod_type]

private noncomputable instance e8OpenBoundaryEventFintype (D : PolarDomain L) (K : Set (Vertex L)) :
    Fintype (e8OpenBoundaryEvent D K) := by
  classical
  exact Subtype.fintype _

/-- For the homogeneous boundary with prescribed open edges, the weighted
exchange makes the interior independent of an exterior observation. -/
theorem e8PMF_openBoundary_exterior_markov [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) (hc : 1 ≤ c) (K : Set (Vertex L)) {U V : Set (State L)}
    (hU : IsE8WindowInteriorEvent D U) (hV : IsE8WindowExteriorEvent D V) :
    let P := e8OpenBoundaryEvent D K
    let μ := (e8PMF L c hc).toOuterMeasure
    μ (P ∩ U) * μ (P ∩ V) = μ P * μ (P ∩ (U ∩ V)) := by
  classical
  let p := e8PMF L c hc
  let P := e8OpenBoundaryEvent D K
  let swap (a b : P) : P :=
    ⟨windowSpliceState hD a.1 b.1 a.2.1 b.2.1, windowSpliceState_mem_e8OpenBoundaryEvent hD a.2 b.2⟩
  let exchange (z : P × P) : P × P := (swap z.1 z.2, swap z.2 z.1)
  have hinv : Function.Involutive exchange := fun z =>
    Prod.ext (Subtype.ext (windowSpliceState_involution hL hD z.1.2.1 z.2.2.1))
      (Subtype.ext (windowSpliceState_involution hL hD z.2.2.1 z.1.2.1))
  let ex := hinv.toPerm exchange
  calc
    _ = ∑ z : P × P, U.indicator p z.1.1 * V.indicator p z.2.1 :=
      mul_pmfToOuterMeasure_inter_subtype P p U V
    _ = ∑ z : P × P, U.indicator p (ex z).1.1 * V.indicator p (ex z).2.1 :=
      (Equiv.sum_comp ex (fun z : P × P => U.indicator p z.1.1 * V.indicator p z.2.1)).symm
    _ = ∑ z : P × P, Set.univ.indicator p z.1.1 * (U ∩ V).indicator p z.2.1 := by
      apply Finset.sum_congr rfl
      intro z _
      change U.indicator p (windowSpliceState hD z.1.1 z.2.1 z.1.2.1 z.2.2.1) *
        V.indicator p (windowSpliceState hD z.2.1 z.1.1 z.2.2.1 z.1.2.1) = _
      have hU' := hU.windowSpliceState_mem_iff hD z.1.2.1 z.2.2.1
      have hV' := hV.windowSpliceState_mem_iff hD z.2.2.1 z.1.2.1
      have hw := e8PMF_mul_windowSpliceState hD c hc z.1.2.1 z.2.2.1
      by_cases hu : z.2.1 ∈ U <;> by_cases hv : z.2.1 ∈ V <;>
        simp [hU', hV', hu, hv, p, hw]
    _ = _ := by simpa only [Set.inter_univ] using
      (mul_pmfToOuterMeasure_inter_subtype P p Set.univ (U ∩ V)).symm

theorem e8PMF_openBoundary_zeroWinding_markov [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) (hc : 1 ≤ c) (K : Set (Vertex L)) {U : Set (State L)}
    (hU : IsE8WindowInteriorEvent D U) :
    let P := e8OpenBoundaryEvent D K
    let μ := (e8PMF L c hc).toOuterMeasure
    μ (P ∩ U) * μ (P ∩ zeroWindingEvent L) = μ P * μ (P ∩ (U ∩ zeroWindingEvent L)) :=
  e8PMF_openBoundary_exterior_markov hL hD c hc K hU (isE8WindowExteriorEvent_zeroWindingEvent D)

/-- Conditional independence of the interior and winding event in the
E8 law at the homogeneous boundary. -/
theorem e8PMF_window_zeroWinding_markov [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) (hc : 1 ≤ c) {U : Set (State L)} (hU : IsE8WindowInteriorEvent D U) :
    let P : Set (State L) := {a | E8WindowBoundary D a}
    let μ := (e8PMF L c hc).toOuterMeasure
    μ (P ∩ U) * μ (P ∩ zeroWindingEvent L) = μ P * μ (P ∩ (U ∩ zeroWindingEvent L)) := by
  simpa only [e8OpenBoundaryEvent_empty] using e8PMF_openBoundary_zeroWinding_markov hL hD c hc ∅ hU

private theorem pmf_mass_ne_top {α : Type*} (p : PMF α) (S : Set α) : p.toOuterMeasure S ≠ ∞ := by
  rw [PMF.toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top S

/-- The conditional interior law is unchanged by a positive-mass exterior
observation, with prescribed open edges on the boundary event. -/
theorem e8PMF_openBoundary_exterior_conditional [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) (hc : 1 ≤ c) (K : Set (Vertex L)) {U V : Set (State L)}
    (hU : IsE8WindowInteriorEvent D U) (hV : IsE8WindowExteriorEvent D V)
    (hPV : 0 < (e8PMF L c hc).toOuterMeasure (e8OpenBoundaryEvent D K ∩ V)) :
    let P := e8OpenBoundaryEvent D K
    let μ := (e8PMF L c hc).toOuterMeasure
    μ (P ∩ (U ∩ V)) / μ (P ∩ V) = μ (P ∩ U) / μ P := by
  let μ := (e8PMF L c hc).toOuterMeasure
  let P := e8OpenBoundaryEvent D K
  have hP : 0 < μ P := hPV.trans_le (measure_mono Set.inter_subset_left)
  apply (ENNReal.div_eq_div_iff hP.ne' (pmf_mass_ne_top _ _) hPV.ne' (pmf_mass_ne_top _ _)).mpr
  exact (e8PMF_openBoundary_exterior_markov hL hD c hc K hU hV).symm.trans (mul_comm _ _)

theorem e8PMF_openBoundary_zeroWinding_conditional [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) (hc : 1 ≤ c) (K : Set (Vertex L)) {U : Set (State L)} (hU : IsE8WindowInteriorEvent D U)
    (hW : 0 < (e8PMF L c hc).toOuterMeasure (e8OpenBoundaryEvent D K ∩ zeroWindingEvent L)) :
    let P := e8OpenBoundaryEvent D K
    let μ := (e8PMF L c hc).toOuterMeasure
    μ (P ∩ (U ∩ zeroWindingEvent L)) / μ (P ∩ zeroWindingEvent L) = μ (P ∩ U) / μ P :=
  e8PMF_openBoundary_exterior_conditional hL hD c hc K hU (isE8WindowExteriorEvent_zeroWindingEvent D) hW

theorem e8PMF_window_zeroWinding_conditional [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) (hc : 1 ≤ c) {U : Set (State L)} (hU : IsE8WindowInteriorEvent D U)
    (hW : 0 < (e8PMF L c hc).toOuterMeasure ({a | E8WindowBoundary D a} ∩ zeroWindingEvent L)) :
    let P : Set (State L) := {a | E8WindowBoundary D a}
    let μ := (e8PMF L c hc).toOuterMeasure
    μ (P ∩ (U ∩ zeroWindingEvent L)) / μ (P ∩ zeroWindingEvent L) = μ (P ∩ U) / μ P := by
  have h := e8PMF_openBoundary_zeroWinding_conditional hL hD c hc ∅ hU
  simp only [e8OpenBoundaryEvent_empty] at h
  exact h hW

private theorem normalized_ratio (a b d : ℝ≥0∞) (hd₀ : d ≠ 0) (hd : d ≠ ∞) :
    (a / d) / (b / d) = a / b := by
  rw [div_eq_mul_inv a d, div_eq_mul_inv b d]
  exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr hd) (ENNReal.inv_ne_top.mpr hd₀)

/-- The exterior observation can also be removed after imposing an
additional interior event of positive joint mass. -/
theorem e8PMF_openBoundary_exterior_conditional_inter [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) (hc : 1 ≤ c) (K : Set (Vertex L)) {U B V : Set (State L)}
    (hU : IsE8WindowInteriorEvent D U) (hB : IsE8WindowInteriorEvent D B)
    (hV : IsE8WindowExteriorEvent D V)
    (hPBV : 0 < (e8PMF L c hc).toOuterMeasure (e8OpenBoundaryEvent D K ∩ (B ∩ V))) :
    let P := e8OpenBoundaryEvent D K
    let μ := (e8PMF L c hc).toOuterMeasure
    μ (P ∩ ((U ∩ B) ∩ V)) / μ (P ∩ (B ∩ V)) = μ (P ∩ (U ∩ B)) / μ (P ∩ B) := by
  let P := e8OpenBoundaryEvent D K
  let μ := (e8PMF L c hc).toOuterMeasure
  have hPV : 0 < μ (P ∩ V) := hPBV.trans_le (measure_mono (fun _ h => ⟨h.1, h.2.2⟩))
  have hP : 0 < μ P := hPV.trans_le (measure_mono Set.inter_subset_left)
  change μ (P ∩ ((U ∩ B) ∩ V)) / μ (P ∩ (B ∩ V)) = μ (P ∩ (U ∩ B)) / μ (P ∩ B)
  calc
    _ = (μ (P ∩ ((U ∩ B) ∩ V)) / μ (P ∩ V)) / (μ (P ∩ (B ∩ V)) / μ (P ∩ V)) :=
      (normalized_ratio _ _ _ hPV.ne' (pmf_mass_ne_top _ _)).symm
    _ = (μ (P ∩ (U ∩ B)) / μ P) / (μ (P ∩ B) / μ P) := by
      rw [e8PMF_openBoundary_exterior_conditional hL hD c hc K (hU.inter hB) hV hPV,
        e8PMF_openBoundary_exterior_conditional hL hD c hc K hB hV hPV]
    _ = _ := normalized_ratio _ _ _ hP.ne' (pmf_mass_ne_top _ _)

theorem e8PMF_openBoundary_zeroWinding_conditional_inter [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) (hc : 1 ≤ c) (K : Set (Vertex L)) {U V : Set (State L)}
    (hU : IsE8WindowInteriorEvent D U) (hV : IsE8WindowInteriorEvent D V)
    (hWV : 0 < (e8PMF L c hc).toOuterMeasure (e8OpenBoundaryEvent D K ∩ (V ∩ zeroWindingEvent L))) :
    let P := e8OpenBoundaryEvent D K
    let μ := (e8PMF L c hc).toOuterMeasure
    μ (P ∩ ((U ∩ V) ∩ zeroWindingEvent L)) / μ (P ∩ (V ∩ zeroWindingEvent L)) =
      μ (P ∩ (U ∩ V)) / μ (P ∩ V) :=
  e8PMF_openBoundary_exterior_conditional_inter hL hD c hc K hU hV
    (isE8WindowExteriorEvent_zeroWindingEvent D) hWV

theorem e8PMF_window_zeroWinding_conditional_inter [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (c : ℝ≥0) (hc : 1 ≤ c) {U V : Set (State L)}
    (hU : IsE8WindowInteriorEvent D U) (hV : IsE8WindowInteriorEvent D V)
    (hWV : 0 < (e8PMF L c hc).toOuterMeasure ({a | E8WindowBoundary D a} ∩ (V ∩ zeroWindingEvent L))) :
    let P : Set (State L) := {a | E8WindowBoundary D a}
    let μ := (e8PMF L c hc).toOuterMeasure
    μ (P ∩ ((U ∩ V) ∩ zeroWindingEvent L)) / μ (P ∩ (V ∩ zeroWindingEvent L)) =
      μ (P ∩ (U ∩ V)) / μ (P ∩ V) := by
  have h := e8PMF_openBoundary_zeroWinding_conditional_inter hL hD c hc ∅ hU hV
  simp only [e8OpenBoundaryEvent_empty] at h
  exact h hWV

end SquareIce.TorusLimit.DKKLMAuxiliary
