import SquareIce.TorusLimit.DKKLMPolarWeight

/-!
# The polar-domain Markov identity at both zero windings

We exchange the interiors of two states satisfying the same signed boundary
conditions. The exchange preserves the product of their masses under the
actual normalized auxiliary law. This proves the conditional Markov identity
for even spins and open edges inside the domain.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

variable {L : ℕ} [NeZero L]

private theorem polarSpliceState_height_outside {D : PolarDomain L} {a b : ZeroWindingState L}
    (ha : PolarBoundary D a) (hb : PolarBoundary D b) {x : Lattice} (hx : ¬ D.Inside x) :
    twoGaugeHeight (polarSpliceState a b ha hb).1 x = twoGaugeHeight a.1 x := by
  rw [twoGaugeHeight_polarSpliceState, polarSpliceHeight_outside _ _ hx]

private theorem polarSpliceState_splice {D : PolarDomain L} {a b : ZeroWindingState L}
    (ha : PolarBoundary D a) (hb : PolarBoundary D b) :
    polarSpliceState (polarSpliceState a b ha hb) (polarSpliceState b a hb ha)
        (polarBoundary_polarSpliceState ha hb) (polarBoundary_polarSpliceState hb ha) = a := by
  classical
  have hp := D.boundary_outside D.plusFace (D.plus_sign.trans_ne (by decide))
  have hm := D.boundary_outside D.minusFace (D.minus_sign.trans_ne (by decide))
  apply Prod.ext
  · apply twoGaugeHeight_injective
    funext x
    by_cases hx : D.Inside x
    · rw [twoGaugeHeight_polarSpliceState, polarSpliceHeight_inside _ _ hx]
      have halign (r : ℤ) :
          polarAlign D (twoGaugeHeight (polarSpliceState a b ha hb).1)
              (twoGaugeHeight (polarSpliceState b a hb ha).1) r =
            polarAlign D (twoGaugeHeight a.1) (twoGaugeHeight b.1) r := by
        unfold polarAlign
        rw [polarSpliceState_height_outside ha hb hp, polarSpliceState_height_outside ha hb hm,
          polarSpliceState_height_outside hb ha hp, polarSpliceState_height_outside hb ha hm]
      rw [halign, twoGaugeHeight_polarSpliceState, polarSpliceHeight_inside _ _ hx, polarAlign_cancel]
    · rw [twoGaugeHeight_polarSpliceState, polarSpliceHeight_outside _ _ hx,
        polarSpliceState_height_outside ha hb hx]
  · ext x
    by_cases hx : D.InsideSquare x
    · simp only [mem_polarSpliceState_edges, if_pos hx]
    · simp only [mem_polarSpliceState_edges, if_neg hx]

/-- Exchange the interiors of two states satisfying the polar boundary
conditions. The second exchange recovers the original pair. -/
noncomputable def polarExchange (D : PolarDomain L) :
    ({a : ZeroWindingState L // PolarBoundary D a} × {a : ZeroWindingState L // PolarBoundary D a}) ≃
      ({a : ZeroWindingState L // PolarBoundary D a} × {a : ZeroWindingState L // PolarBoundary D a}) where
  toFun p := (⟨polarSpliceState p.1.1 p.2.1 p.1.2 p.2.2, polarBoundary_polarSpliceState p.1.2 p.2.2⟩,
    ⟨polarSpliceState p.2.1 p.1.1 p.2.2 p.1.2, polarBoundary_polarSpliceState p.2.2 p.1.2⟩)
  invFun p := (⟨polarSpliceState p.1.1 p.2.1 p.1.2 p.2.2, polarBoundary_polarSpliceState p.1.2 p.2.2⟩,
    ⟨polarSpliceState p.2.1 p.1.1 p.2.2 p.1.2, polarBoundary_polarSpliceState p.2.2 p.1.2⟩)
  left_inv p := Prod.ext (Subtype.ext (polarSpliceState_splice p.1.2 p.2.2))
    (Subtype.ext (polarSpliceState_splice p.2.2 p.1.2))
  right_inv p := Prod.ext (Subtype.ext (polarSpliceState_splice p.1.2 p.2.2))
    (Subtype.ext (polarSpliceState_splice p.2.2 p.1.2))

/-- An event read from the even spins and open edges of interior faces
and squares. -/
def IsPolarInteriorEvent (D : PolarDomain L) (U : Set (ZeroWindingState L)) : Prop :=
  ∀ ⦃a b : ZeroWindingState L⦄,
    (∀ x, D.Inside x → EvenFace x → evenSpin (twoGaugeHeight a.1) x = evenSpin (twoGaugeHeight b.1) x) →
    (∀ x, D.InsideSquare x → (x ∈ a.2 ↔ x ∈ b.2)) → (a ∈ U ↔ b ∈ U)

/-- An event read from the exterior heights and open edges of all
squares other than the interior squares. -/
def IsPolarExteriorEvent (D : PolarDomain L) (V : Set (ZeroWindingState L)) : Prop :=
  ∀ ⦃a b : ZeroWindingState L⦄,
    (∀ x, ¬ D.Inside x → twoGaugeHeight a.1 x = twoGaugeHeight b.1 x) →
    (∀ x, ¬ D.InsideSquare x → (x ∈ a.2 ↔ x ∈ b.2)) → (a ∈ V ↔ b ∈ V)

/-- Fix every exterior height and all exterior auxiliary edges to their
values in the reference state. -/
def polarExteriorFibre (D : PolarDomain L) (a : ZeroWindingState L) : Set (ZeroWindingState L) :=
  {b | (∀ x, ¬ D.Inside x → twoGaugeHeight b.1 x = twoGaugeHeight a.1 x) ∧
    ∀ x, ¬ D.InsideSquare x → (x ∈ b.2 ↔ x ∈ a.2)}

theorem isPolarExteriorEvent_fibre (D : PolarDomain L) (a : ZeroWindingState L) :
    IsPolarExteriorEvent D (polarExteriorFibre D a) := by
  intro b b' hh hw
  constructor
  · intro hb
    exact ⟨fun x hx => (hh x hx).symm.trans (hb.1 x hx), fun x hx => (hw x hx).symm.trans (hb.2 x hx)⟩
  · intro hb
    exact ⟨fun x hx => (hh x hx).trans (hb.1 x hx), fun x hx => (hw x hx).trans (hb.2 x hx)⟩

theorem IsPolarInteriorEvent.polarSpliceState_mem_iff {D : PolarDomain L} {U : Set (ZeroWindingState L)}
    (hU : IsPolarInteriorEvent D U) {a b : ZeroWindingState L}
    (ha : PolarBoundary D a) (hb : PolarBoundary D b) : polarSpliceState a b ha hb ∈ U ↔ b ∈ U := by
  classical
  apply hU
  · intro x hx he
    exact evenSpin_polarSplice_inside a.1 b.1 ha.1 hb.1 he hx
  · intro x hx
    rw [mem_polarSpliceState_edges ha hb, if_pos hx]

theorem IsPolarExteriorEvent.polarSpliceState_mem_iff {D : PolarDomain L} {V : Set (ZeroWindingState L)}
    (hV : IsPolarExteriorEvent D V) {a b : ZeroWindingState L}
    (ha : PolarBoundary D a) (hb : PolarBoundary D b) : polarSpliceState a b ha hb ∈ V ↔ a ∈ V := by
  classical
  apply hV
  · intro x hx
    exact polarSpliceState_height_outside ha hb hx
  · intro x hx
    rw [mem_polarSpliceState_edges ha hb, if_neg hx]

private theorem zeroWindingPMF_mul_polarSplice [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (c : ℝ≥0) (hc : 1 ≤ c) {a b : ZeroWindingState L}
    (ha : PolarBoundary D a) (hb : PolarBoundary D b) :
    zeroWindingPMF L c hc (polarSpliceState a b ha hb) *
        zeroWindingPMF L c hc (polarSpliceState b a hb ha) =
      zeroWindingPMF L c hc a * zeroWindingPMF L c hc b := by
  simp only [zeroWindingPMF_apply, div_eq_mul_inv, mul_mul_mul_comm _ _ _
    ((zeroWindingNormalizer L c : ℝ≥0∞)⁻¹), ← ENNReal.coe_mul, stateWeight_mul_polarSplice c ha hb]

noncomputable instance polarBoundaryFintype (D : PolarDomain L) :
    Fintype {a : ZeroWindingState L // PolarBoundary D a} := by
  classical
  exact Subtype.fintype _

private theorem pmfToOuterMeasure_inter_polarBoundary (D : PolarDomain L)
    (μ : PMF (ZeroWindingState L)) (E : Set (ZeroWindingState L)) :
    μ.toOuterMeasure ({a | PolarBoundary D a} ∩ E) =
      ∑ a : {a : ZeroWindingState L // PolarBoundary D a}, E.indicator μ a.1 := by
  rw [PMF.toOuterMeasure_apply, ← Set.indicator_indicator, ← tsum_subtype]
  change (∑' a : {a : ZeroWindingState L // PolarBoundary D a}, E.indicator μ a.1) = _
  rw [tsum_fintype]

private theorem mul_pmfToOuterMeasure_inter_polarBoundary (D : PolarDomain L)
    (μ : PMF (ZeroWindingState L)) (U V : Set (ZeroWindingState L)) :
    μ.toOuterMeasure ({a | PolarBoundary D a} ∩ U) * μ.toOuterMeasure ({a | PolarBoundary D a} ∩ V) =
      ∑ p : {a : ZeroWindingState L // PolarBoundary D a} × {a : ZeroWindingState L // PolarBoundary D a},
        U.indicator μ p.1.1 * V.indicator μ p.2.1 := by
  rw [pmfToOuterMeasure_inter_polarBoundary, pmfToOuterMeasure_inter_polarBoundary,
    Finset.sum_mul_sum, Fintype.sum_prod_type]

/-- The Markov identity for polar boundary conditions in the normalized
both-zero-winding auxiliary law. -/
theorem zeroWindingPMF_polar_markov [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c) {U V : Set (ZeroWindingState L)}
    (hU : IsPolarInteriorEvent D U) (hV : IsPolarExteriorEvent D V) :
    let P : Set (ZeroWindingState L) := {a | PolarBoundary D a}
    let μ := (zeroWindingPMF L c hc).toOuterMeasure
    μ (P ∩ U) * μ (P ∩ V) = μ P * μ (P ∩ (U ∩ V)) := by
  classical
  let p := zeroWindingPMF L c hc
  let P : Set (ZeroWindingState L) := {a | PolarBoundary D a}
  let F := {a : ZeroWindingState L // PolarBoundary D a}
  change p.toOuterMeasure (P ∩ U) * p.toOuterMeasure (P ∩ V) = _
  calc
    _ = ∑ q : F × F, U.indicator p q.1.1 * V.indicator p q.2.1 :=
      mul_pmfToOuterMeasure_inter_polarBoundary D p U V
    _ = ∑ q : F × F, U.indicator p (polarExchange D q).1.1 * V.indicator p (polarExchange D q).2.1 :=
      (Equiv.sum_comp (polarExchange D) (fun q : F × F => U.indicator p q.1.1 * V.indicator p q.2.1)).symm
    _ = ∑ q : F × F, Set.univ.indicator p q.1.1 * (U ∩ V).indicator p q.2.1 := by
      apply Finset.sum_congr rfl
      intro q _
      change U.indicator p (polarSpliceState q.1.1 q.2.1 q.1.2 q.2.2) *
        V.indicator p (polarSpliceState q.2.1 q.1.1 q.2.2 q.1.2) = _
      simp only [Set.indicator_apply, Set.mem_univ, Set.mem_inter_iff,
        hU.polarSpliceState_mem_iff q.1.2 q.2.2, hV.polarSpliceState_mem_iff q.2.2 q.1.2, if_true]
      have hw := zeroWindingPMF_mul_polarSplice c hc q.1.2 q.2.2
      by_cases hu : q.2.1 ∈ U <;> by_cases hv : q.2.1 ∈ V <;>
        simp [hu, hv, p, hw]
    _ = _ := by simpa only [Set.inter_univ] using
      (mul_pmfToOuterMeasure_inter_polarBoundary D p Set.univ (U ∩ V)).symm

/-- For positive boundary and exterior conditioning events, the exact
interior conditional probabilities coincide. -/
theorem zeroWindingPMF_polar_conditional [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c) {U V : Set (ZeroWindingState L)}
    (hU : IsPolarInteriorEvent D U) (hV : IsPolarExteriorEvent D V)
    (hP : 0 < (zeroWindingPMF L c hc).toOuterMeasure {a | PolarBoundary D a})
    (hPV : 0 < (zeroWindingPMF L c hc).toOuterMeasure ({a | PolarBoundary D a} ∩ V)) :
    let P : Set (ZeroWindingState L) := {a | PolarBoundary D a}
    let μ := (zeroWindingPMF L c hc).toOuterMeasure
    μ (P ∩ (U ∩ V)) / μ (P ∩ V) = μ (P ∩ U) / μ P := by
  let μ := (zeroWindingPMF L c hc).toOuterMeasure
  have hfinite (S : Set (ZeroWindingState L)) : μ S ≠ ∞ := by
    apply ne_of_lt
    calc
      μ S ≤ μ Set.univ := measure_mono (Set.subset_univ S)
      _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
      _ < ∞ := ENNReal.one_lt_top
  apply (ENNReal.div_eq_div_iff hP.ne' (hfinite _) hPV.ne' (hfinite _)).mpr
  exact (zeroWindingPMF_polar_markov D c hc hU hV).symm.trans (mul_comm _ _)

/-- The polar conditional identity on a full exterior fibre of positive
mass. The polar boundary is determined by that exterior. -/
theorem zeroWindingPMF_polar_conditional_fibre [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c) {U : Set (ZeroWindingState L)}
    (hU : IsPolarInteriorEvent D U) {a : ZeroWindingState L} (ha : PolarBoundary D a)
    (hF : 0 < (zeroWindingPMF L c hc).toOuterMeasure (polarExteriorFibre D a)) :
    let P : Set (ZeroWindingState L) := {b | PolarBoundary D b}
    let μ := (zeroWindingPMF L c hc).toOuterMeasure
    μ (U ∩ polarExteriorFibre D a) / μ (polarExteriorFibre D a) = μ (P ∩ U) / μ P := by
  let F := polarExteriorFibre D a
  let P : Set (ZeroWindingState L) := {b | PolarBoundary D b}
  have hFP : F ⊆ P := fun _ hb => ha.of_agree_outside hb.1 hb.2
  have hPF : P ∩ F = F := Set.inter_eq_right.mpr hFP
  have hP : 0 < (zeroWindingPMF L c hc).toOuterMeasure P := hF.trans_le (measure_mono hFP)
  have hPFpos : 0 < (zeroWindingPMF L c hc).toOuterMeasure (P ∩ F) := by rw [hPF]; exact hF
  have hid := zeroWindingPMF_polar_conditional D c hc hU (isPolarExteriorEvent_fibre D a) hP hPFpos
  let μ := (zeroWindingPMF L c hc).toOuterMeasure
  change μ (P ∩ (U ∩ F)) / μ (P ∩ F) = μ (P ∩ U) / μ P at hid
  rw [Set.inter_left_comm P U F, hPF] at hid
  exact hid

private theorem includeZeroWinding_injective : Function.Injective (includeZeroWinding (L := L)) := by
  intro a b h
  exact Prod.ext (Prod.ext (Subtype.ext (congrArg (fun s : State L => s.1.1.1) h))
    (congrArg (fun s : State L => s.1.2) h)) (congrArg (fun s : State L => s.2) h)

/-- Express an event of the both-zero-winding state space in the full law
conditioned on the literal winding event. -/
theorem e8PMF_filter_zeroWindingEvent_image [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) (U : Set (ZeroWindingState L)) :
    ((e8PMF L c hc).filter (zeroWindingEvent L) (zeroWindingEvent_meets_support L c hc)).toOuterMeasure
        (includeZeroWinding '' U) =
      (zeroWindingPMF L c hc).toOuterMeasure U := by
  let p := (e8PMF L c hc).filter (zeroWindingEvent L) (zeroWindingEvent_meets_support L c hc)
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_subtype, ← tsum_subtype]
  calc
    _ = ∑' a : U, p (includeZeroWinding a.1) :=
      ((Equiv.Set.image includeZeroWinding U includeZeroWinding_injective).tsum_eq (fun a => p a.1)).symm
    _ = _ := tsum_congr (fun a => filter_zeroWindingEvent_apply L c hc a.1)

/-- The conditional Markov identity on the original E8 law with the
literal both-zero-winding conditioning event retained. -/
theorem e8PMF_polar_conditional_bothZero [Nonempty (ZeroWindingEnvironment L)]
    (D : PolarDomain L) (c : ℝ≥0) (hc : 1 ≤ c) {U V : Set (ZeroWindingState L)}
    (hU : IsPolarInteriorEvent D U) (hV : IsPolarExteriorEvent D V) :
    let P : Set (ZeroWindingState L) := {a | PolarBoundary D a}
    let μ := ((e8PMF L c hc).filter (zeroWindingEvent L) (zeroWindingEvent_meets_support L c hc)).toOuterMeasure
    0 < μ (includeZeroWinding '' P) → 0 < μ (includeZeroWinding '' (P ∩ V)) →
      μ (includeZeroWinding '' (P ∩ (U ∩ V))) / μ (includeZeroWinding '' (P ∩ V)) =
        μ (includeZeroWinding '' (P ∩ U)) / μ (includeZeroWinding '' P) := by
  dsimp only
  simp only [e8PMF_filter_zeroWindingEvent_image]
  exact zeroWindingPMF_polar_conditional D c hc hU hV

end SquareIce.TorusLimit.DKKLMAuxiliary
