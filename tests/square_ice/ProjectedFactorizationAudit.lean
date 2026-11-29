import SquareIce.TorusLimit.DKKLMOddSpinCompletionCount
import SquareIce.TorusLimit.DKKLMReveal
import SquareIce.TorusLimit.DKKLMTorusIsingFactors
import Lean

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

/-!
# Actual E8 projected even-spin and signed-edge weights

This private overlay identifies the component cardinality in `dualIsingWeight`
with the component cardinality in the literal E8 odd-spin completion count.
All sample spaces and graphs are the canonical torus objects.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume OddSpinCompletion SimpleGraph

variable {L : ℕ} [NeZero L]

private theorem zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- Constrained Ising colourings are exactly component-constant Boolean
fields for the closed-edge graph of a signed auxiliary configuration. -/
private noncomputable def torusConstantColouringEquiv (hL : Even L)
    (B : Finset (Vertex L)) (b : Vertex L → Bool)
    (hb : ∀ x, b x = false ↔ x ∉ B) :
    {ζ : OddTorusFace L → ZMod 2 // ∀ x, b x = false →
      ζ (torusOddDiagonal hL x).1 = ζ (torusOddDiagonal hL x).2} ≃
      ComponentSigns (oddOpenGraph B) where
  toFun ζ := componentSignsOfAdjacent (fun u => decide (ζ.1 u = 1)) (by
    intro u v huv
    change (oddOpenGraph B).Adj u v at huv
    rw [oddOpenGraph, SimpleGraph.fromRel_adj] at huv
    rcases huv with ⟨_hne, h | h⟩
    · obtain ⟨x, hx, hu, hv⟩ := h
      have hu' : u = (torusOddDiagonal hL x).1 := Subtype.ext hu
      have hv' : v = (torusOddDiagonal hL x).2 := Subtype.ext hv
      subst u
      subst v
      exact congrArg (fun z : ZMod 2 => decide (z = 1)) (ζ.2 x ((hb x).mpr hx))
    · obtain ⟨x, hx, hu, hv⟩ := h
      have hu' : v = (torusOddDiagonal hL x).1 := Subtype.ext hu
      have hv' : u = (torusOddDiagonal hL x).2 := Subtype.ext hv
      subst u
      subst v
      exact (congrArg (fun z : ZMod 2 => decide (z = 1))
        (ζ.2 x ((hb x).mpr hx))).symm)
  invFun s := ⟨fun u => if s.1 u then 1 else 0, by
    intro x hx
    have hBx : x ∉ B := (hb x).mp hx
    have hre := s.2 _ _ (oddOpenGraph_adj_of_square hL B x hBx).reachable
    have hu : (torusOddDiagonal hL x).1 =
        oddVertexOf hL (oddDiagonal (vertexRep L x)).1 (oddDiagonal_faces _).2.1 :=
      Subtype.ext rfl
    have hv : (torusOddDiagonal hL x).2 =
        oddVertexOf hL (oddDiagonal (vertexRep L x)).2 (oddDiagonal_faces _).2.2 :=
      Subtype.ext rfl
    change (if s.1 (torusOddDiagonal hL x).1 then (1 : ZMod 2) else 0) =
      if s.1 (torusOddDiagonal hL x).2 then 1 else 0
    rw [hu, hv, hre]
  ⟩
  left_inv ζ := by
    apply Subtype.ext
    funext u
    change (if decide (ζ.1 u = 1) then (1 : ZMod 2) else 0) = ζ.1 u
    rcases zmod_two_eq_zero_or_one (ζ.1 u) with h | h <;> simp [h]
  right_inv s := by
    apply Subtype.ext
    funext u
    change decide ((if s.1 u then (1 : ZMod 2) else 0) = 1) = s.1 u
    cases h : s.1 u <;> simp

/-- The literal number of admissible Ising colourings is two to the number
of connected components of the graph obtained by deleting the signed open
edges. -/
theorem constantSpinCount_torus_oddOpenGraph (hL : Even L)
    (B : Finset (Vertex L)) (b : Vertex L → Bool)
    (hb : ∀ x, b x = false ↔ x ∉ B) :
    constantSpinCount (fun x => (torusOddDiagonal hL x).1)
      (fun x => (torusOddDiagonal hL x).2) b =
      2 ^ Nat.card (oddOpenGraph B).ConnectedComponent := by
  classical
  rw [← card_componentSigns (oddOpenGraph B)]
  exact Nat.card_congr (torusConstantColouringEquiv hL B b hb)


/-- The two signed Ising colour counts are exactly twice the literal E8
odd-spin completion count. -/
theorem two_mul_oddSpinCompletionCount_torusSpin (hL : Even L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B) :
    2 * oddSpinCompletionCount (torusSpin a) B =
      constantSpinCount (fun x => (torusOddDiagonal hL x).1)
        (fun x => (torusOddDiagonal hL x).2)
        (fun x => decide (x ∈ openPlusEdges a B)) *
      constantSpinCount (fun x => (torusOddDiagonal hL x).1)
        (fun x => (torusOddDiagonal hL x).2)
        (fun x => decide (x ∈ openMinusEdges a B)) := by
  classical
  rw [oddSpinCompletionCount_torusSpin hL a hadm,
    constantSpinCount_torus_oddOpenGraph hL (openPlusEdges a B) _ (by simp),
    constantSpinCount_torus_oddOpenGraph hL (openMinusEdges a B) _ (by simp),
    ← pow_add]
  let _ : Nonempty (OddVertex L) := oddVertex_nonempty hL
  let _ := Fintype.ofFinite (oddPlusGraph (openPlusEdges a B)).ConnectedComponent
  let _ := Fintype.ofFinite (oddMinusGraph (openMinusEdges a B)).ConnectedComponent
  have hn₁ : 0 < Nat.card (oddPlusGraph (openPlusEdges a B)).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  have hn₂ : 0 < Nat.card (oddMinusGraph (openMinusEdges a B)).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  obtain ⟨k, hk⟩ : ∃ k, Nat.card (oddPlusGraph (openPlusEdges a B)).ConnectedComponent +
      Nat.card (oddMinusGraph (openMinusEdges a B)).ConnectedComponent = k + 1 :=
    ⟨Nat.card (oddPlusGraph (openPlusEdges a B)).ConnectedComponent +
      Nat.card (oddMinusGraph (openMinusEdges a B)).ConnectedComponent - 1, by omega⟩
  rw [hk]
  simp [pow_succ, mul_comm]

/-- Real-valued form of the exact one-half completion/colouring relation. -/
theorem oddSpinCompletionCount_torusSpin_eq_half_mul (hL : Even L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B) :
    (oddSpinCompletionCount (torusSpin a) B : ℝ) =
      (1 / 2 : ℝ) *
        (constantSpinCount (fun x => (torusOddDiagonal hL x).1)
          (fun x => (torusOddDiagonal hL x).2)
          (fun x => decide (x ∈ openPlusEdges a B)) : ℝ) *
        (constantSpinCount (fun x => (torusOddDiagonal hL x).1)
          (fun x => (torusOddDiagonal hL x).2)
          (fun x => decide (x ∈ openMinusEdges a B)) : ℝ) := by
  have h := two_mul_oddSpinCompletionCount_torusSpin hL a hadm
  have h' : (2 : ℝ) * (oddSpinCompletionCount (torusSpin a) B : ℝ) =
      (constantSpinCount (fun x => (torusOddDiagonal hL x).1)
        (fun x => (torusOddDiagonal hL x).2)
        (fun x => decide (x ∈ openPlusEdges a B)) : ℝ) *
      (constantSpinCount (fun x => (torusOddDiagonal hL x).1)
        (fun x => (torusOddDiagonal hL x).2)
        (fun x => decide (x ∈ openMinusEdges a B)) : ℝ) := by
    exact_mod_cast h
  linarith


/-- Explicit form of the canonical signed coupling, used for the local
source-versus-Ising calculation. -/
private noncomputable def explicitSignedCoupling (s : Bool) (Q Qs : Finset (Vertex L)) (r : ℝ)
    (σ : Vertex L → Bool) (x : Vertex L) : ℝ :=
  if x ∈ Qs then 1 else if x ∈ Q then 0 else
    if σ (spinEvenEndpoints L x).1 = s ∧ σ (spinEvenEndpoints L x).2 = s then r else 0

private lemma torusSignedCoupling_eq_explicit (s : Bool) (Q Qs : Finset (Vertex L))
    (r : ℝ) (σ : Vertex L → Bool) (x : Vertex L) :
    torusSignedCoupling s Q Qs r σ x = explicitSignedCoupling s Q Qs r σ x := by
  rfl

/-- The reveal-dependent scalar at one square in (262). -/
private noncomputable def revealScalarFactor (R : EvenSpinReveal L) (r : ℝ)
    (A : Finset (Vertex L)) (x : Vertex L) : ℝ :=
  (if x ∈ R.positiveEdges then r else 1) *
    ((if x ∈ R.negativeEdges then r else 1) *
      (if x ∈ R.closedEdges ∧ x ∈ A then 1 - r else 1))

/-- The auxiliary-edge part of the source weight at one square. -/
private def auxiliarySourceFactor (r : ℝ) (A B : Finset (Vertex L))
    (x : Vertex L) : ℝ :=
  if x ∈ B then r else if x ∈ A then 1 - r else 1

private lemma auxiliarySourceFactor_eq_reveal_mul_dual (hL : Even L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B)
    (R : EvenSpinReveal L) (r : ℝ)
    (hR : (torusSpin a, B) ∈ R.event) (x : Vertex L) :
    auxiliarySourceFactor r (evenAgreements a.1.1) B x =
      revealScalarFactor R r (evenAgreements a.1.1) x *
        isingEdgeFactor
          (torusSignedCoupling true R.edgeSupport R.positiveEdges r (torusSpin a) x)
          (decide (x ∈ openPlusEdges a B)) *
        isingEdgeFactor
          (torusSignedCoupling false R.edgeSupport R.negativeEdges r (torusSpin a) x)
          (decide (x ∈ openMinusEdges a B)) := by
  classical
  have hspin : Admissible (spinEvenAgreements (torusSpin a))
      (spinOddAgreements (torusSpin a)) B := by
    rwa [spinEvenAgreements_torusSpin hL, spinOddAgreements_torusSpin hL]
  have hp (hx : x ∈ R.edgeSupport) :
      x ∈ openPlusEdges a B ↔ x ∈ R.positiveEdges := by
    simpa only [EvenSpinReveal.signedOpen, mem_openPlusEdges, spinEvenEndpoints] using
      EvenSpinReveal.signedOpen_positive_iff hspin hR hx
  have hm (hx : x ∈ R.edgeSupport) :
      x ∈ openMinusEdges a B ↔ x ∈ R.negativeEdges := by
    simpa only [EvenSpinReveal.signedOpen, mem_openMinusEdges, spinEvenEndpoints] using
      EvenSpinReveal.signedOpen_negative_iff hspin hR hx
  have hc (hx : x ∈ R.closedEdges) :
      x ∉ openPlusEdges a B ∧ x ∉ openMinusEdges a B := by
    have hxQ := (EvenSpinReveal.mem_closedEdges.mp hx).1
    constructor
    · intro h
      apply EvenSpinReveal.not_signedOpen_of_mem_closed hR hx true
      simpa only [EvenSpinReveal.signedOpen, mem_openPlusEdges, spinEvenEndpoints] using h
    · intro h
      apply EvenSpinReveal.not_signedOpen_of_mem_closed hR hx false
      simpa only [EvenSpinReveal.signedOpen, mem_openMinusEdges, spinEvenEndpoints] using h
  by_cases hxp : x ∈ R.positiveEdges
  · have hxQ := (EvenSpinReveal.mem_positiveEdges.mp hxp).1
    have hxB : x ∈ openPlusEdges a B := (hp hxQ).mpr hxp
    have hxm : x ∉ R.negativeEdges := fun h =>
      Finset.disjoint_left.mp R.disjoint_positive_negative hxp h
    have hxc : x ∉ R.closedEdges := fun h =>
      Finset.disjoint_left.mp R.disjoint_positive_closed hxp h
    have hxBm : x ∉ openMinusEdges a B := fun h =>
      Finset.disjoint_left.mp (disjoint_openPlusEdges_openMinusEdges a B) hxB h
    have hxBmem : x ∈ B := openPlusEdges_subset a B hxB
    simp [auxiliarySourceFactor, revealScalarFactor, torusSignedCoupling_eq_explicit,
      explicitSignedCoupling, isingEdgeFactor, hxp, hxm, hxc, hxQ, hxB, hxBm,
      hxBmem]
  by_cases hxm : x ∈ R.negativeEdges
  · have hxQ := (EvenSpinReveal.mem_negativeEdges.mp hxm).1
    have hxB : x ∈ openMinusEdges a B := (hm hxQ).mpr hxm
    have hxc : x ∉ R.closedEdges := fun h =>
      Finset.disjoint_left.mp R.disjoint_negative_closed hxm h
    have hxBp : x ∉ openPlusEdges a B := fun h =>
      Finset.disjoint_left.mp (disjoint_openPlusEdges_openMinusEdges a B) h hxB
    have hxBmem : x ∈ B := openMinusEdges_subset a B hxB
    obtain ⟨_hxBB, hend1, hend2⟩ := (mem_openMinusEdges a B x).mp hxB
    simp [auxiliarySourceFactor, revealScalarFactor, torusSignedCoupling_eq_explicit,
      explicitSignedCoupling, isingEdgeFactor, hxp, hxm, hxc, hxQ, hxBmem, hxBp,
      hend1, hend2]
  by_cases hxc : x ∈ R.closedEdges
  · have hxQ := (EvenSpinReveal.mem_closedEdges.mp hxc).1
    obtain ⟨hxBp, hxBm⟩ := hc hxc
    have hxB : x ∉ B := by
      rw [← openPlusEdges_union_openMinusEdges hL a hadm.1]
      simp [hxBp, hxBm]
    simp [auxiliarySourceFactor, revealScalarFactor, torusSignedCoupling_eq_explicit,
      explicitSignedCoupling, isingEdgeFactor, hxp, hxm, hxc, hxQ, hxB, hxBp, hxBm]
  · have hxQ : x ∉ R.edgeSupport := by
      intro hx
      rcases EvenSpinReveal.mem_signed_partition hx with h | h | h
      · exact hxp h
      · exact hxm h
      · exact hxc h
    have hBu : openPlusEdges a B ∪ openMinusEdges a B = B :=
      openPlusEdges_union_openMinusEdges hL a hadm.1
    have hBmem : x ∈ B ↔ x ∈ openPlusEdges a B ∨ x ∈ openMinusEdges a B := by
      simpa only [Finset.mem_union] using (Finset.ext_iff.mp hBu x).symm
    have hAmem : x ∈ evenAgreements a.1.1 ↔
        torusSpin a (spinEvenEndpoints L x).1 = torusSpin a (spinEvenEndpoints L x).2 := by
      exact mem_evenAgreements_iff_torusSpin hL a x
    by_cases hxBp : x ∈ openPlusEdges a B
    · by_cases hxBm : x ∈ openMinusEdges a B
      · exact (Finset.disjoint_left.mp (disjoint_openPlusEdges_openMinusEdges a B)
          hxBp hxBm).elim
      · obtain ⟨hxB, hend1, hend2⟩ := (mem_openPlusEdges a B x).mp hxBp
        have hxA : x ∈ evenAgreements a.1.1 := hadm.1 hxB
        simp [auxiliarySourceFactor, revealScalarFactor, torusSignedCoupling_eq_explicit,
          explicitSignedCoupling, isingEdgeFactor, hxp, hxm, hxc, hxQ, hxBp, hxBm,
          hxB, hxA, spinEvenEndpoints, hend1, hend2]
    · by_cases hxBm : x ∈ openMinusEdges a B
      · obtain ⟨hxB, hend1, hend2⟩ := (mem_openMinusEdges a B x).mp hxBm
        have hxA : x ∈ evenAgreements a.1.1 := hadm.1 hxB
        simp [auxiliarySourceFactor, revealScalarFactor, torusSignedCoupling_eq_explicit,
          explicitSignedCoupling, isingEdgeFactor, hxp, hxm, hxc, hxQ, hxBp, hxBm,
          hxB, hxA, spinEvenEndpoints, hend1, hend2]
      · have hxB : x ∉ B := by
          intro h
          rcases hBmem.mp h with h | h
          · exact hxBp h
          · exact hxBm h
        cases h1 : torusSpin a (spinEvenEndpoints L x).1 <;>
          cases h2 : torusSpin a (spinEvenEndpoints L x).2 <;>
          simp [auxiliarySourceFactor, revealScalarFactor, torusSignedCoupling_eq_explicit,
            explicitSignedCoupling, isingEdgeFactor, hxp, hxm, hxc,
            hxQ, hxBp, hxBm, hxB, h1, h2, hAmem]


private lemma prod_auxiliarySourceFactor (r : ℝ) (A B : Finset (Vertex L)) :
    (∏ x, auxiliarySourceFactor r A B x) =
      r ^ B.card * (1 - r) ^ (A \ B).card := by
  classical
  have hB : Finset.univ.filter (fun x => x ∈ B) = B := by
    ext x
    simp
  have hAB : (Finset.univ.filter (fun x => x ∉ B)).filter (fun x => x ∈ A) = A \ B := by
    ext x
    simp [and_comm]
  simp only [auxiliarySourceFactor, Finset.prod_ite, Finset.prod_const, one_pow, mul_one,
    hB, hAB]

private lemma prod_revealScalarFactor (R : EvenSpinReveal L) (r : ℝ)
    (A : Finset (Vertex L)) :
    (∏ x, revealScalarFactor R r A x) =
      r ^ (R.positiveEdges.card + R.negativeEdges.card) *
        (1 - r) ^ (R.closedEdges ∩ A).card := by
  classical
  have hP : Finset.univ.filter (fun x => x ∈ R.positiveEdges) = R.positiveEdges := by
    ext x
    simp
  have hN : Finset.univ.filter (fun x => x ∈ R.negativeEdges) = R.negativeEdges := by
    ext x
    simp
  have hC : Finset.univ.filter (fun x => x ∈ R.closedEdges ∧ x ∈ A) =
      R.closedEdges ∩ A := by
    ext x
    simp
  simp only [revealScalarFactor, Finset.prod_mul_distrib, Finset.prod_ite,
    Finset.prod_const, one_pow, mul_one, hP, hN, hC, pow_add, mul_assoc]


private lemma auxiliaryWeight_eq_reveal_mul_dualProducts (hL : Even L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B)
    (R : EvenSpinReveal L) (r : ℝ)
    (hR : (torusSpin a, B) ∈ R.event) :
    r ^ B.card * (1 - r) ^ ((evenAgreements a.1.1) \ B).card =
      (r ^ (R.positiveEdges.card + R.negativeEdges.card) *
          (1 - r) ^ (R.closedEdges ∩ evenAgreements a.1.1).card) *
        (∏ x, isingEdgeFactor
          (torusSignedCoupling true R.edgeSupport R.positiveEdges r (torusSpin a) x)
          (decide (x ∈ openPlusEdges a B))) *
        (∏ x, isingEdgeFactor
          (torusSignedCoupling false R.edgeSupport R.negativeEdges r (torusSpin a) x)
          (decide (x ∈ openMinusEdges a B))) := by
  classical
  rw [← prod_auxiliarySourceFactor, ← prod_revealScalarFactor,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x _hx
  exact auxiliarySourceFactor_eq_reveal_mul_dual hL a hadm R r hR x

/-- Every member of the fixed even-spin/open-edge fibre lies in the reveal
when its canonical anchor does. -/
private lemma fixedEvenSpinEvent_subset_reveal (R : EvenSpinReveal L)
    (τ : Vertex L → Bool) (B : Finset (Vertex L))
    (hR : (τ, B) ∈ R.event) :
    FixedEvenSpinEvent τ B ⊆ R.event := by
  rintro s ⟨hs, rfl⟩
  constructor
  · intro x hx
    rw [← hs x (R.spin_even x hx)]
    exact hR.1 x hx
  · exact hR.2

private lemma evenSpinOpenWeight_cast (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (a : E8Environment L × Bool) (B : Finset (Vertex L)) :
    (evenSpinOpenWeight c (torusSpin a) B : ℝ) =
      (c : ℝ) ^ (evenAgreements a.1.1).card *
        ((c : ℝ)⁻¹ ^ B.card * (1 - (c : ℝ)⁻¹) ^ ((evenAgreements a.1.1) \ B).card) := by
  classical
  simp [evenSpinOpenWeight, mul_assoc,
    NNReal.coe_sub (inv_le_one_of_one_le₀ hc), spinEvenAgreements_torusSpin hL]

/-- Exact reveal-restricted fixed-fibre weight, with the literal E8
completion count consumed and both signed dual-Ising weights exposed. -/
theorem finEventWeight_reveal_fixedEvenSpinEvent_eq_factorized (hL : Even L)
    (c : ℝ≥0) (hc : 1 ≤ c) (a : E8Environment L × Bool)
    {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B)
    (R : EvenSpinReveal L) (hR : (torusSpin a, B) ∈ R.event) :
    (finEventWeight (spinStateWeight c)
        (R.event ∩ FixedEvenSpinEvent (torusSpin a) B) : ℝ) =
      (1 / 2 : ℝ) * (c : ℝ) ^ (evenAgreements a.1.1).card *
        ((c : ℝ)⁻¹ ^ (R.positiveEdges.card + R.negativeEdges.card) *
          (1 - (c : ℝ)⁻¹) ^ (R.closedEdges ∩ evenAgreements a.1.1).card) *
        dualIsingWeight (fun x => (torusOddDiagonal hL x).1)
          (fun x => (torusOddDiagonal hL x).2)
          (torusSignedCoupling true R.edgeSupport R.positiveEdges (c : ℝ)⁻¹ (torusSpin a))
          (fun x => decide (x ∈ openPlusEdges a B)) *
        dualIsingWeight (fun x => (torusOddDiagonal hL x).1)
          (fun x => (torusOddDiagonal hL x).2)
          (torusSignedCoupling false R.edgeSupport R.negativeEdges (c : ℝ)⁻¹ (torusSpin a))
          (fun x => decide (x ∈ openMinusEdges a B)) := by
  classical
  have hset : R.event ∩ FixedEvenSpinEvent (torusSpin a) B =
      FixedEvenSpinEvent (torusSpin a) B := by
    apply Set.inter_eq_right.mpr
    exact fixedEvenSpinEvent_subset_reveal R (torusSpin a) B hR
  rw [hset, finEventWeight_spinStateWeight_fixedEvenSpinEvent hL]
  rw [NNReal.coe_mul, NNReal.coe_natCast, evenSpinOpenWeight_cast hL c hc,
    oddSpinCompletionCount_torusSpin_eq_half_mul hL a hadm]
  have hproducts := auxiliaryWeight_eq_reveal_mul_dualProducts hL a hadm R (c : ℝ)⁻¹ hR
  unfold dualIsingWeight
  rw [hproducts]
  ring


/-- Restricting a finite raw-weight sum by a reveal is intersection with the
literal reveal event. -/
theorem finEventWeight_revealWeight (c : ℝ≥0) (R : EvenSpinReveal L)
    (E : Set (SpinState L)) :
    finEventWeight (revealWeight c R) E =
      finEventWeight (spinStateWeight c) (R.event ∩ E) := by
  classical
  unfold finEventWeight revealWeight
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext s
    simp [and_comm]
  · intro s _hs
    rfl

/-- Exact mass of a reveal-restricted fixed fibre under the unconditioned
actual E8 spin law. -/
theorem tsum_indicator_spinPMF_reveal_fixedEvenSpinEvent (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L) (τ : Vertex L → Bool) (B : Finset (Vertex L)) :
    (∑' s, (R.event ∩ FixedEvenSpinEvent τ B).indicator (spinPMF L c hc) s) =
      (finEventWeight (spinStateWeight c) (R.event ∩ FixedEvenSpinEvent τ B) : ℝ≥0∞) /
        (normalizer L c : ℝ≥0∞) := by
  exact tsum_indicator_of_apply_eq_weight (spinPMF L c hc) (spinStateWeight c)
    (normalizer L c) (spinPMF_apply_eq_weight L hL c hc)
    (R.event ∩ FixedEvenSpinEvent τ B)

/-- Exact mass of an even-spin/open-edge fibre after conditioning the actual
E8 spin law on the reveal. -/
theorem tsum_filter_revealEvent_fixedEvenSpinEvent (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (τ : Vertex L → Bool) (B : Finset (Vertex L)) :
    (∑' s, (FixedEvenSpinEvent τ B).indicator
      ((spinPMF L c hc).filter R.event h) s) =
      (finEventWeight (spinStateWeight c) (R.event ∩ FixedEvenSpinEvent τ B) : ℝ≥0∞) /
        (revealNormalizer L c R : ℝ≥0∞) := by
  have hZ : revealNormalizer L c R ≠ 0 :=
    ((exists_support_reveal_iff L hL c hc R).mp h).ne'
  rw [tsum_indicator_of_apply_eq_weight ((spinPMF L c hc).filter R.event h)
    (revealWeight c R) (revealNormalizer L c R)
    (filter_revealEvent_apply L hL c hc R h) (FixedEvenSpinEvent τ B),
    finEventWeight_revealWeight]

/-- Real normalized form of the reveal/fixed-fibre factorization. -/
theorem finEventWeight_reveal_fixedEvenSpinEvent_div_revealNormalizer (hL : Even L)
    (c : ℝ≥0) (hc : 1 ≤ c) (a : E8Environment L × Bool)
    {B : Finset (Vertex L)}
    (hadm : Admissible (evenAgreements a.1.1) (oddAgreements a.1.1) B)
    (R : EvenSpinReveal L) (hR : (torusSpin a, B) ∈ R.event) :
    (finEventWeight (spinStateWeight c)
        (R.event ∩ FixedEvenSpinEvent (torusSpin a) B) : ℝ) /
        (revealNormalizer L c R : ℝ) =
      ((1 / 2 : ℝ) * (c : ℝ) ^ (evenAgreements a.1.1).card *
        ((c : ℝ)⁻¹ ^ (R.positiveEdges.card + R.negativeEdges.card) *
          (1 - (c : ℝ)⁻¹) ^ (R.closedEdges ∩ evenAgreements a.1.1).card) *
        dualIsingWeight (fun x => (torusOddDiagonal hL x).1)
          (fun x => (torusOddDiagonal hL x).2)
          (torusSignedCoupling true R.edgeSupport R.positiveEdges (c : ℝ)⁻¹ (torusSpin a))
          (fun x => decide (x ∈ openPlusEdges a B)) *
        dualIsingWeight (fun x => (torusOddDiagonal hL x).1)
          (fun x => (torusOddDiagonal hL x).2)
          (torusSignedCoupling false R.edgeSupport R.negativeEdges (c : ℝ)⁻¹ (torusSpin a))
          (fun x => decide (x ∈ openMinusEdges a B))) /
        (revealNormalizer L c R : ℝ) := by
  rw [finEventWeight_reveal_fixedEvenSpinEvent_eq_factorized hL c hc a hadm R hR]

end SquareIce.TorusLimit.DKKLMAuxiliary

namespace SquareIce.TorusLimit.DKKLMAuxiliary

#check @zmod_two_eq_zero_or_one
#print axioms zmod_two_eq_zero_or_one
#check @torusConstantColouringEquiv
#print axioms torusConstantColouringEquiv
#check @constantSpinCount_torus_oddOpenGraph
#print axioms constantSpinCount_torus_oddOpenGraph
#check @two_mul_oddSpinCompletionCount_torusSpin
#print axioms two_mul_oddSpinCompletionCount_torusSpin
#check @oddSpinCompletionCount_torusSpin_eq_half_mul
#print axioms oddSpinCompletionCount_torusSpin_eq_half_mul
#check @explicitSignedCoupling
#print axioms explicitSignedCoupling
#check @torusSignedCoupling_eq_explicit
#print axioms torusSignedCoupling_eq_explicit
#check @revealScalarFactor
#print axioms revealScalarFactor
#check @auxiliarySourceFactor
#print axioms auxiliarySourceFactor
#check @auxiliarySourceFactor_eq_reveal_mul_dual
#print axioms auxiliarySourceFactor_eq_reveal_mul_dual
#check @prod_auxiliarySourceFactor
#print axioms prod_auxiliarySourceFactor
#check @prod_revealScalarFactor
#print axioms prod_revealScalarFactor
#check @auxiliaryWeight_eq_reveal_mul_dualProducts
#print axioms auxiliaryWeight_eq_reveal_mul_dualProducts
#check @fixedEvenSpinEvent_subset_reveal
#print axioms fixedEvenSpinEvent_subset_reveal
#check @evenSpinOpenWeight_cast
#print axioms evenSpinOpenWeight_cast
#check @finEventWeight_reveal_fixedEvenSpinEvent_eq_factorized
#print axioms finEventWeight_reveal_fixedEvenSpinEvent_eq_factorized
#check @finEventWeight_revealWeight
#print axioms finEventWeight_revealWeight
#check @tsum_indicator_spinPMF_reveal_fixedEvenSpinEvent
#print axioms tsum_indicator_spinPMF_reveal_fixedEvenSpinEvent
#check @tsum_filter_revealEvent_fixedEvenSpinEvent
#print axioms tsum_filter_revealEvent_fixedEvenSpinEvent
#check @finEventWeight_reveal_fixedEvenSpinEvent_div_revealNormalizer
#print axioms finEventWeight_reveal_fixedEvenSpinEvent_div_revealNormalizer

end SquareIce.TorusLimit.DKKLMAuxiliary
