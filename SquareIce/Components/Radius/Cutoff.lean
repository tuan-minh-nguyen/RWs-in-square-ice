import Mathlib.Data.Finset.Sort
import SquareIce.Probability.Estimates.Rademacher

/-!
# Finite component nesting and radius cutoffs

This module separates the deterministic finite-sign consequences in the
square-ice scale decomposition from their geometric inputs.

* `Geometry` contains vertex-indexed component potentials, their embedding
  into a planar ambient space, `Fill` and exterior-circuit interiors there,
  and the exact radius `1 + Metric.diam (Fill C)`.  It does not assert planar
  topology.
* `PlanarSupportInput` records the support conclusions obtained from planar
  duality in `prop:comp.rep` and `lem:nested.external.circuits` (i).
* `DKKLMInput` records only the level-line-tree input used in
  `lem:nested.external.circuits` (ii): strict nesting of active components,
  strict nesting of their fills, and sign alternation between consecutive
  exterior circuits.

From these inputs we prove the finite linear-order and enumeration statements,
radius monotonicity, exact conditional sign averages, edge masking, and the
range-zero covariance theorem.  No component is asserted to exist and no
full-plane measure or infinite-volume limit is constructed here.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped BigOperators
open Finset

namespace SquareIce.Components

noncomputable section

variable {ι A V : Type*}

/-- Finite-component geometric data.  `fill` and `interior` live in a planar
ambient metric space `A`, while potentials are defined on vertices `V`.
`toAmbient` is the vertex embedding.  Taking `A = ℝ × ℝ` with its product
(supremum) metric gives the paper's exact continuum diameter.  This interface
deliberately does not pretend to formalize the Jordan curve theorem. -/
structure Geometry (ι A V : Type*) [PseudoMetricSpace A] where
  toAmbient : V → A
  potential : ι → V → ℤ
  fill : ι → Set A
  interior : ι → Set A
  boundarySign : ι → ℤ
  boundarySign_values : ∀ c, boundarySign c = 1 ∨ boundarySign c = -1
  fill_bounded : ∀ c, Bornology.IsBounded (fill c)

/-- The real-valued `ℓ∞` distance used in the paper on integer faces. -/
def lInfinityDist (x y : ℤ × ℤ) : ℝ :=
  max (|(x.1 - y.1 : ℤ)| : ℝ) (|(x.2 - y.2 : ℤ)| : ℝ)

lemma lInfinityDist_eq_dist (x y : ℤ × ℤ) :
    lInfinityDist x y = dist x y := by
  rw [Prod.dist_eq]
  simp [lInfinityDist, Int.dist_eq']

/-- Canonical embedding of integer faces into the continuum plane. -/
def integerToPlane (x : ℤ × ℤ) : ℝ × ℝ := ((x.1 : ℝ), (x.2 : ℝ))

lemma dist_integerToPlane (x y : ℤ × ℤ) :
    dist (integerToPlane x) (integerToPlane y) = lInfinityDist x y := by
  rw [Prod.dist_eq]
  simp [integerToPlane, lInfinityDist, Real.dist_eq, ← Int.cast_sub]

namespace Geometry

variable [PseudoMetricSpace A]
variable (G : Geometry ι A V)

/-- Exact component-radius convention in the paper. -/
def radius (c : ι) : ℝ := 1 + Metric.diam (G.fill c)

/-- The components whose potentials are nonzero at `x`; this is `C_x`. -/
def Active (c : ι) (x : V) : Prop := G.potential c x ≠ 0

/-- Strict nesting of exterior-circuit interiors. -/
def Prec (c d : ι) : Prop := G.interior c ⊂ G.interior d

/-- No active component strictly between `c` and `d`. -/
def ConsecutiveAt (x : V) (c d : ι) : Prop :=
  G.Active c x ∧ G.Active d x ∧ G.Prec c d ∧
    ∀ e, G.Active e x → ¬ (G.Prec c e ∧ G.Prec e d)

/-- The finite set implementing `C_x`. -/
def componentsAt [Fintype ι] [DecidableEq ι] (x : V) : Finset ι := by
  classical
  exact Finset.univ.filter fun c ↦ G.Active c x

/-- Components active at a fixed vertex, as a type on which the nesting order
will be constructed. -/
abbrev ActiveComponent (x : V) := {c : ι // G.Active c x}

@[simp] lemma mem_componentsAt [Fintype ι] [DecidableEq ι] {c : ι} {x : V} :
    c ∈ G.componentsAt x ↔ G.Active c x := by
  simp [componentsAt]

@[simp] lemma boundarySign_sq (c : ι) : G.boundarySign c ^ 2 = 1 := by
  rcases G.boundarySign_values c with h | h <;> simp [h]

lemma one_le_radius (c : ι) : 1 ≤ G.radius c := by
  simpa [radius] using Metric.diam_nonneg (α := A) (s := G.fill c)

lemma radius_sub_one (c : ι) : G.radius c - 1 = Metric.diam (G.fill c) := by
  simp [radius]

end Geometry

/-- Support facts supplied by the planar component construction.  These are
explicit inputs, not consequences of the raw fields of `Geometry`. -/
structure PlanarSupportInput {ι A V : Type*} [PseudoMetricSpace A]
    (G : Geometry ι A V) : Prop where
  mem_fill : ∀ {c x}, G.Active c x → G.toAmbient x ∈ G.fill c
  mem_interior : ∀ {c x}, G.Active c x → G.toAmbient x ∈ G.interior c

/-- The external level-line-tree input in the finite-volume part of
`lem:nested.external.circuits` (ii).  The finite-to-full-plane limiting argument
is intentionally not part of this structure. -/
structure DKKLMInput {ι A V : Type*} [PseudoMetricSpace A]
    (G : Geometry ι A V) : Prop where
  nested : ∀ (x : V) {c d : ι}, G.Active c x → G.Active d x →
    c = d ∨ G.Prec c d ∨ G.Prec d c
  fill_ssubset : ∀ {x c d}, G.Active c x → G.Active d x → G.Prec c d →
    G.fill c ⊂ G.fill d
  sign_alternation : ∀ {x c d}, G.ConsecutiveAt x c d →
    G.boundarySign d = -G.boundarySign c

namespace Geometry

variable [PseudoMetricSpace A]
variable (G : Geometry ι A V)

lemma support_subset_fill (P : PlanarSupportInput G) (c : ι) :
    Function.support (G.potential c) ⊆ G.toAmbient ⁻¹' G.fill c := by
  intro x hx
  exact P.mem_fill hx

lemma support_subset_interior (P : PlanarSupportInput G) (c : ι) :
    Function.support (G.potential c) ⊆ G.toAmbient ⁻¹' G.interior c := by
  intro x hx
  exact P.mem_interior hx

lemma active_mem_fill (P : PlanarSupportInput G) {c : ι} {x : V}
    (hx : G.Active c x) : G.toAmbient x ∈ G.fill c := P.mem_fill hx

lemma active_mem_interior (P : PlanarSupportInput G) {c : ι} {x : V}
    (hx : G.Active c x) : G.toAmbient x ∈ G.interior c := P.mem_interior hx

/-- The exact metric consequence of two vertices lying in one filled
component. -/
lemma dist_le_radius_sub_one {c : ι} {x y : V}
    (hx : G.toAmbient x ∈ G.fill c) (hy : G.toAmbient y ∈ G.fill c) :
    dist (G.toAmbient x) (G.toAmbient y) ≤ G.radius c - 1 := by
  simpa [radius_sub_one] using
    Metric.dist_le_diam_of_mem (G.fill_bounded c) hx hy

lemma fill_ssubset_of_prec (N : DKKLMInput G) {x c d}
    (hc : G.Active c x) (hd : G.Active d x) (hcd : G.Prec c d) :
    G.fill c ⊂ G.fill d := N.fill_ssubset hc hd hcd

lemma boundarySign_eq_neg_of_consecutive (N : DKKLMInput G) {x c d}
    (h : G.ConsecutiveAt x c d) :
    G.boundarySign d = -G.boundarySign c := N.sign_alternation h

/-- Strict interior nesting forces radius monotonicity.  Strict inequality of
radii is not claimed: strict inclusion of bounded sets need not strictly
increase their diameters. -/
lemma radius_le_of_prec (N : DKKLMInput G) {x c d}
    (hc : G.Active c x) (hd : G.Active d x) (hcd : G.Prec c d) :
    G.radius c ≤ G.radius d := by
  have hfill := N.fill_ssubset hc hd hcd
  have hdiam := Metric.diam_mono hfill.1 (G.fill_bounded d)
  unfold radius
  linarith

/-- A closed radius condition is an interval condition in the nesting order.
This is the order-only part of the same-scale interval assertion; no crossing
or probabilistic count estimate is included here. -/
lemma radius_mem_Icc_of_between (N : DKKLMInput G) {x c e d} {a b : ℝ}
    (hc : G.Active c x) (he : G.Active e x) (hd : G.Active d x)
    (hce : G.Prec c e) (hed : G.Prec e d)
    (hca : G.radius c ∈ Set.Icc a b) (hdb : G.radius d ∈ Set.Icc a b) :
    G.radius e ∈ Set.Icc a b := by
  exact ⟨hca.1.trans (G.radius_le_of_prec N hc he hce),
    (G.radius_le_of_prec N he hd hed).trans hdb.2⟩

/-- The component nesting order really is a linear order on `C_x`. -/
@[instance_reducible]
def activeLinearOrder (N : DKKLMInput G) (x : V) :
    LinearOrder (G.ActiveComponent x) := by
  classical
  exact
    { le := fun c d ↦ G.interior c.1 ⊆ G.interior d.1
      le_refl := fun _ ↦ Set.Subset.rfl
      le_trans := fun _ _ _ ↦ Set.Subset.trans
      le_antisymm := by
        intro c d hcd hdc
        apply Subtype.ext
        by_contra hne
        rcases N.nested x c.2 d.2 with h | h | h
        · exact hne h
        · exact h.2 hdc
        · exact h.2 hcd
      le_total := by
        intro c d
        rcases N.nested x c.2 d.2 with h | h | h
        · left
          rw [h]
        · exact Or.inl h.1
        · exact Or.inr h.1
      toDecidableLE := Classical.decRel _
      toDecidableEq := Classical.decEq _ }

lemma active_lt_iff_prec (N : DKKLMInput G) (x : V)
    (c d : G.ActiveComponent x) :
    letI := G.activeLinearOrder N x
    c < d ↔ G.Prec c.1 d.1 := by
  letI := G.activeLinearOrder N x
  rfl

/-- Increasing enumeration of all of `C_x`, from innermost to outermost. -/
def enumeration [Fintype ι] (N : DKKLMInput G) (x : V) :
    letI := G.activeLinearOrder N x
    letI : Fintype (G.ActiveComponent x) := Fintype.ofFinite _
    Fin (Fintype.card (G.ActiveComponent x)) ≃o G.ActiveComponent x := by
  letI := G.activeLinearOrder N x
  letI : Fintype (G.ActiveComponent x) := Fintype.ofFinite _
  exact Fintype.orderIsoFinOfCardEq _ rfl

lemma enumeration_prec [Fintype ι] (N : DKKLMInput G) (x : V) :
    letI := G.activeLinearOrder N x
    letI : Fintype (G.ActiveComponent x) := Fintype.ofFinite _
    ∀ {i j : Fin (Fintype.card (G.ActiveComponent x))}, i < j →
      G.Prec ((G.enumeration N x i : ι)) ((G.enumeration N x j : ι)) := by
  letI := G.activeLinearOrder N x
  letI : Fintype (G.ActiveComponent x) := Fintype.ofFinite _
  intro i j hij
  have h : G.enumeration N x i < G.enumeration N x j :=
    (G.enumeration N x).lt_iff_lt.mpr hij
  exact (G.active_lt_iff_prec N x _ _).mp h

/-- The displayed sign-alternation formula for the innermost-to-outermost
enumeration.  Successive entries are consecutive by the order isomorphism;
the sign relation itself is the explicitly named DKKLM input. -/
lemma enumeration_boundarySign_succ [Fintype ι] (N : DKKLMInput G) (x : V) :
    letI := G.activeLinearOrder N x
    letI : Fintype (G.ActiveComponent x) := Fintype.ofFinite _
    ∀ (i : ℕ) (hi : i + 1 < Fintype.card (G.ActiveComponent x)),
      G.boundarySign (G.enumeration N x ⟨i + 1, hi⟩ : ι) =
        -G.boundarySign (G.enumeration N x ⟨i, by omega⟩ : ι) := by
  letI := G.activeLinearOrder N x
  letI : Fintype (G.ActiveComponent x) := Fintype.ofFinite _
  intro i hi
  apply N.sign_alternation
  refine ⟨(G.enumeration N x _).2, (G.enumeration N x _).2, ?_, ?_⟩
  · exact G.enumeration_prec N x
      (show (⟨i, by omega⟩ : Fin _) < ⟨i + 1, hi⟩ by
        change i < i + 1
        omega)
  · intro e he hbetween
    let e' : G.ActiveComponent x := ⟨e, he⟩
    let k := (G.enumeration N x).symm e'
    have hleft : G.enumeration N x ⟨i, by omega⟩ < G.enumeration N x k := by
      simpa [k, e'] using (G.active_lt_iff_prec N x _ e').mpr hbetween.1
    have hright : G.enumeration N x k < G.enumeration N x ⟨i + 1, hi⟩ := by
      simpa [k, e'] using (G.active_lt_iff_prec N x e' _).mpr hbetween.2
    have hik : (⟨i, by omega⟩ : Fin _) < k :=
      (G.enumeration N x).lt_iff_lt.mp hleft
    have hki : k < (⟨i + 1, hi⟩ : Fin _) :=
      (G.enumeration N x).lt_iff_lt.mp hright
    change i < (k : ℕ) at hik
    change (k : ℕ) < i + 1 at hki
    omega

/-- Components retained by a general finite radius band. -/
def bandComponents [Fintype ι] [DecidableEq ι] (I : Set ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun c ↦ G.radius c ∈ I

@[simp] lemma mem_bandComponents [Fintype ι] [DecidableEq ι]
    {I : Set ℝ} {c : ι} :
    c ∈ G.bandComponents I ↔ G.radius c ∈ I := by
  simp [bandComponents]

/-- `h_{≤ L}` retains the closed radius interval `[1,L]`. -/
def cutoffComponents [Fintype ι] [DecidableEq ι] (L : ℝ) : Finset ι :=
  G.bandComponents (Set.Icc 1 L)

@[simp] lemma mem_cutoffComponents [Fintype ι] [DecidableEq ι]
    {L : ℝ} {c : ι} :
    c ∈ G.cutoffComponents L ↔ G.radius c ≤ L := by
  simp only [cutoffComponents, mem_bandComponents, Set.mem_Icc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.one_le_radius c, h⟩⟩

lemma cutoffComponents_subset [Fintype ι] [DecidableEq ι]
    {R L : ℝ} (hRL : R ≤ L) :
    G.cutoffComponents R ⊆ G.cutoffComponents L := by
  intro c hc
  exact G.mem_cutoffComponents.mpr ((G.mem_cutoffComponents.mp hc).trans hRL)

lemma cutoffComponents_sdiff [Fintype ι] [DecidableEq ι] (R L : ℝ) :
    G.cutoffComponents L \ G.cutoffComponents R =
      G.bandComponents (Set.Ioc R L) := by
  ext c
  simp only [Finset.mem_sdiff, mem_cutoffComponents, mem_bandComponents,
    Set.mem_Ioc]
  constructor
  · rintro ⟨hcL, hcR⟩
    exact ⟨lt_of_not_ge hcR, hcL⟩
  · rintro ⟨hRc, hcL⟩
    exact ⟨hcL, not_le.mpr hRc⟩

/-- A signed finite component field, with the geometry frozen and all sign
coordinates averaged uniformly by the Rademacher module. -/
def signedField [Fintype ι] [DecidableEq ι] (I : Set ℝ) (x : V)
    (ε : ι → Bool) : ℝ :=
  ComponentSigns.band (G.bandComponents I)
    (fun c ↦ (G.potential c x : ℝ)) ε

/-- The cutoff field `h_{≤ L}` at a fixed geometry. -/
def cutoff [Fintype ι] [DecidableEq ι] (L : ℝ) (x : V)
    (ε : ι → Bool) : ℝ :=
  ComponentSigns.band (G.cutoffComponents L)
    (fun c ↦ (G.potential c x : ℝ)) ε

/-- The band identity `ψ_{R,L}=h_{≤L}-h_{≤R}`.  The finite sum is exact;
there is no truncation error. -/
lemma cutoff_sub_cutoff [Fintype ι] [DecidableEq ι]
    {R L : ℝ} (hRL : R ≤ L) (x : V) (ε : ι → Bool) :
    G.signedField (Set.Ioc R L) x ε = G.cutoff L x ε - G.cutoff R x ε := by
  unfold signedField cutoff
  rw [← G.cutoffComponents_sdiff]
  exact (ComponentSigns.band_sdiff (G.cutoffComponents_subset hRL) _ _).symm

lemma expect_signedField_zero [Fintype ι] [DecidableEq ι]
    (I : Set ℝ) (x : V) :
    (𝔼 ε : ι → Bool, G.signedField I x ε) = 0 := by
  exact ComponentSigns.expect_band_zero _ _

lemma expect_cutoff_zero [Fintype ι] [DecidableEq ι] (L : ℝ) (x : V) :
    (𝔼 ε : ι → Bool, G.cutoff L x ε) = 0 := by
  exact ComponentSigns.expect_band_zero _ _

/-- Conditional independence of disjoint radius bands, in the strong finite
observable form already established for product Rademacher signs. -/
lemma expect_disjoint_signedField_observable_mul [Fintype ι] [DecidableEq ι]
    {I J : Set ℝ} (hIJ : Disjoint I J) (x y : V) (F H : ℝ → ℝ) :
    (𝔼 ε : ι → Bool,
      F (G.signedField I x ε) * H (G.signedField J y ε)) =
    (𝔼 ε : ι → Bool, F (G.signedField I x ε)) *
      (𝔼 ε : ι → Bool, H (G.signedField J y ε)) := by
  apply ComponentSigns.expect_disjoint_band_observable_mul
  refine Finset.disjoint_left.mpr ?_
  intro c hcI hcJ
  exact Set.disjoint_left.mp hIJ (G.mem_bandComponents.mp hcI)
    (G.mem_bandComponents.mp hcJ)

/-- Exact conditional second-moment/covariance formula before imposing any
spatial separation. -/
lemma expect_cutoff_mul [Fintype ι] [DecidableEq ι]
    (L : ℝ) (x y : V) :
    (𝔼 ε : ι → Bool, G.cutoff L x ε * G.cutoff L y ε) =
      ∑ c ∈ G.cutoffComponents L,
        (G.potential c x : ℝ) * (G.potential c y : ℝ) := by
  unfold cutoff
  rw [ComponentSigns.expect_band_mul]
  simp

lemma cutoff_potential_mul_eq_zero_of_dist [Fintype ι] [DecidableEq ι]
    (P : PlanarSupportInput G) {L : ℝ} {x y : V}
    (hxy : L < dist (G.toAmbient x) (G.toAmbient y))
    {c : ι} (hc : c ∈ G.cutoffComponents L) :
    (G.potential c x : ℝ) * (G.potential c y : ℝ) = 0 := by
  by_cases hx : G.potential c x = 0
  · simp [hx]
  by_cases hy : G.potential c y = 0
  · simp [hy]
  have hdist := G.dist_le_radius_sub_one (P.mem_fill hx) (P.mem_fill hy)
  have hr : G.radius c ≤ L := G.mem_cutoffComponents.mp hc
  exfalso
  linarith

/-- `cor:cutoff.conditional.covariance.range`, for one frozen finite
geometry.  The hypothesis `L < dist x y` is the metric form of
`|x-y|_∞ > L` used in the paper. -/
lemma expect_cutoff_mul_eq_zero_of_dist [Fintype ι] [DecidableEq ι]
    (P : PlanarSupportInput G) {L : ℝ} {x y : V}
    (hxy : L < dist (G.toAmbient x) (G.toAmbient y)) :
    (𝔼 ε : ι → Bool, G.cutoff L x ε * G.cutoff L y ε) = 0 := by
  rw [G.expect_cutoff_mul]
  apply Finset.sum_eq_zero
  intro c hc
  exact G.cutoff_potential_mul_eq_zero_of_dist P hxy hc

/-- Literal integer-face and continuum-plane form of conditional covariance
range.  The coordinate hypothesis fixes the embedding used by the radius. -/
lemma expect_cutoff_mul_eq_zero_of_lInfinityDist [Fintype ι] [DecidableEq ι]
    (Gint : Geometry ι (ℝ × ℝ) (ℤ × ℤ)) (P : PlanarSupportInput Gint)
    (hcoords : Gint.toAmbient = integerToPlane)
    {L : ℝ} {x y : ℤ × ℤ} (hxy : L < lInfinityDist x y) :
    (𝔼 ε : ι → Bool, Gint.cutoff L x ε * Gint.cutoff L y ε) = 0 := by
  apply Gint.expect_cutoff_mul_eq_zero_of_dist P
  rw [hcoords, dist_integerToPlane]
  exact hxy

/-- An oriented nearest-neighbor interface.  The graph theory establishing
that square-ice edges have this form is outside this finite algebraic module. -/
structure DirectedEdge (V : Type*) where
  source : V
  target : V

/-- Signed component-potential increment on an oriented edge. -/
def potentialIncrement (c : ι) (e : DirectedEdge V) : ℝ :=
  (G.potential c e.target : ℝ) - (G.potential c e.source : ℝ)

/-- The one-component edge reconstruction input from `prop:comp.rep`, with
signs now explicit Boolean coordinates. -/
structure EdgeReconstructionInput where
  component : DirectedEdge V → ι
  heightIncrement : DirectedEdge V → (ι → Bool) → ℝ
  reconstruction : ∀ e ε, heightIncrement e ε =
    G.potentialIncrement (component e) e * ComponentSigns.spin (ε (component e))
  other_component : ∀ e c, c ≠ component e → G.potentialIncrement c e = 0
  abs_heightIncrement : ∀ e ε, |heightIncrement e ε| = 1

/-- Increment of a radius-band field on an oriented edge. -/
def signedFieldIncrement [Fintype ι] [DecidableEq ι] (I : Set ℝ)
    (e : DirectedEdge V) (ε : ι → Bool) : ℝ :=
  G.signedField I e.target ε - G.signedField I e.source ε

lemma signedFieldIncrement_eq_band [Fintype ι] [DecidableEq ι]
    (I : Set ℝ) (e : DirectedEdge V) (ε : ι → Bool) :
    G.signedFieldIncrement I e ε =
      ComponentSigns.band (G.bandComponents I)
        (fun c ↦ G.potentialIncrement c e) ε := by
  unfold signedFieldIncrement signedField potentialIncrement ComponentSigns.band
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  push_cast
  ring

/-- Exact conditional masking identity `dψ_I = dh · 1_{r(C(e)) ∈ I}`. -/
lemma signedFieldIncrement_mask [Fintype ι] [DecidableEq ι]
    (R : G.EdgeReconstructionInput) (I : Set ℝ)
    (e : DirectedEdge V) (ε : ι → Bool) :
    G.signedFieldIncrement I e ε =
      if R.component e ∈ G.bandComponents I then R.heightIncrement e ε else 0 := by
  rw [G.signedFieldIncrement_eq_band]
  exact ComponentSigns.band_eq_masked_gradient _ _ _
    (fun c hc hne ↦ R.other_component e c hne) _ _ (R.reconstruction e ε)

lemma abs_signedFieldIncrement_le_one [Fintype ι] [DecidableEq ι]
    (R : G.EdgeReconstructionInput) (I : Set ℝ)
    (e : DirectedEdge V) (ε : ι → Bool) :
    |G.signedFieldIncrement I e ε| ≤ 1 := by
  rw [G.signedFieldIncrement_eq_band]
  exact ComponentSigns.abs_band_le_one_of_masked_gradient _ _ _
    (fun c hc hne ↦ R.other_component e c hne) _ _
    (R.reconstruction e ε) (R.abs_heightIncrement e ε).le

end Geometry

/-- A finite arbitrary geometry law with independent uniform component signs.
Its joint mass is `weight ω` times the uniform Boolean-product mass.  This
models conditional Rademacher signs without requiring the geometry marginal
to be uniform. -/
structure FiniteGeometryLaw (ι A V Ω : Type*) [PseudoMetricSpace A]
    [Fintype Ω] where
  geometry : Ω → Geometry ι A V
  weight : Ω → ℝ
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  weight_sum : ∑ ω, weight ω = 1
  support : ∀ ω, PlanarSupportInput (geometry ω)

namespace FiniteGeometryLaw

variable [PseudoMetricSpace A] {Ω : Type*} [Fintype Ω]
variable (Λ : FiniteGeometryLaw ι A V Ω)

/-- Expectation under the finite geometry/sign product law. -/
def expect [Fintype ι] [DecidableEq ι]
    (f : ∀ _ : Ω, (ι → Bool) → ℝ) : ℝ :=
  ∑ ω, Λ.weight ω * (𝔼 ε : ι → Bool, f ω ε)

lemma expect_const_one [Fintype ι] [DecidableEq ι] :
    Λ.expect (fun _ _ ↦ (1 : ℝ)) = 1 := by
  unfold expect
  simp only [Fintype.expect_const, mul_one]
  exact Λ.weight_sum

/-- Unconditional covariance range for an arbitrary finite geometry marginal.
This is the total-expectation step in
`cor:cutoff.conditional.covariance.range`; it does not assert a full-plane
limit. -/
lemma expect_cutoff_mul_eq_zero_of_dist [Fintype ι] [DecidableEq ι]
    {L : ℝ} {x y : V}
    (hxy : ∀ ω, L < dist ((Λ.geometry ω).toAmbient x)
      ((Λ.geometry ω).toAmbient y)) :
    Λ.expect (fun ω ε ↦ (Λ.geometry ω).cutoff L x ε *
      (Λ.geometry ω).cutoff L y ε) = 0 := by
  unfold expect
  apply Finset.sum_eq_zero
  intro ω hω
  rw [(Λ.geometry ω).expect_cutoff_mul_eq_zero_of_dist (Λ.support ω) (hxy ω)]
  exact mul_zero _

/-- Integer-face `ℓ∞` specialization of the unconditional statement. -/
lemma expect_cutoff_mul_eq_zero_of_lInfinityDist [Fintype ι] [DecidableEq ι]
    (Λint : FiniteGeometryLaw ι (ℝ × ℝ) (ℤ × ℤ) Ω)
    (hcoords : ∀ ω, (Λint.geometry ω).toAmbient = integerToPlane)
    {L : ℝ} {x y : ℤ × ℤ} (hxy : L < lInfinityDist x y) :
    Λint.expect (fun ω ε ↦ (Λint.geometry ω).cutoff L x ε *
      (Λint.geometry ω).cutoff L y ε) = 0 := by
  apply Λint.expect_cutoff_mul_eq_zero_of_dist
  intro ω
  simpa only [hcoords, dist_integerToPlane] using hxy

end FiniteGeometryLaw

end

end SquareIce.Components
