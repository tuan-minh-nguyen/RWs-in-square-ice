import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import SquareIce.DKKLM.Spin.OddSpinCompletionCount
import SquareIce.DKKLM.Spin.TorusIsingFactors
import SquareIce.DKKLM.Spin.Reveal

/-!
# Conditional signed-edge laws on the E8 torus

This file identifies the component count in `dualIsingWeight` with the
component-sign count used by the exact E8 completion theorem.  It then
specializes the identification to the actual odd torus graph.  No probability
law is assumed as a premise.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws

open InfiniteVolume SimpleGraph
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.OddSpinCompletion

variable {V E : Type*}

/-- The constrained Ising colourings occurring in `constantSpinCount`. -/
abbrev ConstantZModFields (u v : E → V) (b : E → Bool) :=
  {σ : V → ZMod 2 // ∀ e, b e = false → σ (u e) = σ (v e)}

/-- The graph whose closed constrained edges join the two endpoint maps. -/
def dualConstraintGraph (u v : E → V) (b : E → Bool) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => ∃ e, b e = false ∧ u e = x ∧ v e = y

/-- Boolean value of a residue modulo two. -/
def zmodTwoToBool (x : ZMod 2) : Bool := decide (x = 1)

/-- The residue modulo two associated to a Boolean value. -/
def boolToZmodTwo : Bool → ZMod 2
  | false => 0
  | true => 1

@[simp] theorem boolToZmodTwo_zmodTwoToBool (x : ZMod 2) :
    boolToZmodTwo (zmodTwoToBool x) = x := by
  fin_cases x <;> rfl

@[simp] theorem zmodTwoToBool_boolToZmodTwo (b : Bool) :
    zmodTwoToBool (boolToZmodTwo b) = b := by
  cases b <;> rfl

/-- The canonical equivalence between residues modulo two and Booleans. -/
def zmodTwoBoolEquiv : ZMod 2 ≃ Bool where
  toFun := zmodTwoToBool
  invFun := boolToZmodTwo
  left_inv := boolToZmodTwo_zmodTwoToBool
  right_inv := zmodTwoToBool_boolToZmodTwo

/-- Constrained `ZMod 2` colourings are the same fields as component-constant
Boolean signs on the closed-edge graph. -/
def constantZModFieldsEquivComponentSigns (u v : E → V) (b : E → Bool) :
    ConstantZModFields u v b ≃ ComponentSigns (dualConstraintGraph u v b) where
  toFun σ := ⟨fun x => zmodTwoToBool (σ.1 x), by
    intro x y hxy
    obtain ⟨p⟩ := hxy
    induction p with
    | nil => rfl
    | cons h p ih =>
      rw [dualConstraintGraph, SimpleGraph.fromRel_adj] at h
      rcases h with ⟨_, h | h⟩
      · obtain ⟨e, he, rfl, rfl⟩ := h
        exact (congrArg zmodTwoToBool (σ.2 e he)).trans ih
      · obtain ⟨e, he, rfl, rfl⟩ := h
        exact (congrArg zmodTwoToBool (σ.2 e he).symm).trans ih⟩
  invFun ζ := ⟨fun x => boolToZmodTwo (ζ.1 x), by
    intro e he
    apply congrArg boolToZmodTwo
    apply ζ.2
    by_cases huv : u e = v e
    · rw [huv]
    · exact (show (dualConstraintGraph u v b).Adj (u e) (v e) from
        ⟨huv, Or.inl ⟨e, he, rfl, rfl⟩⟩).reachable⟩
  left_inv σ := by
    apply Subtype.ext
    funext x
    exact boolToZmodTwo_zmodTwoToBool (σ.1 x)
  right_inv ζ := by
    apply Subtype.ext
    funext x
    exact zmodTwoToBool_boolToZmodTwo (ζ.1 x)

/-- The Ising count is exactly the number of component-constant sign fields. -/
theorem constantSpinCount_eq_card_componentSigns [Fintype E]
    (u v : E → V) (b : E → Bool) :
    constantSpinCount u v b = Nat.card (ComponentSigns (dualConstraintGraph u v b)) := by
  exact Nat.card_congr (constantZModFieldsEquivComponentSigns u v b)

/-- Hence the Ising count is two to the number of closed-edge components. -/
theorem constantSpinCount_eq_two_pow_components [Fintype E] [Finite V]
    (u v : E → V) (b : E → Bool) :
    constantSpinCount u v b = 2 ^ Nat.card (dualConstraintGraph u v b).ConnectedComponent := by
  rw [constantSpinCount_eq_card_componentSigns, card_componentSigns]

variable {L : ℕ} [NeZero L]

/-- Membership in an auxiliary-edge set as a Boolean edge configuration. -/
def edgeState (B : Finset (Vertex L)) (x : Vertex L) : Bool := decide (x ∈ B)

@[simp] theorem torusOddDiagonal_fst_val (hL : Even L) (x : Vertex L) :
    ((torusOddDiagonal hL x).1 : Vertex L) =
      vertexMod L (oddDiagonal (vertexRep L x)).1 := rfl

@[simp] theorem torusOddDiagonal_snd_val (hL : Even L) (x : Vertex L) :
    ((torusOddDiagonal hL x).2 : Vertex L) =
      vertexMod L (oddDiagonal (vertexRep L x)).2 := rfl

/-- On the actual odd torus diagonals, the closed-constraint graph is exactly
the component graph used in the E8 completion count. -/
theorem dualConstraintGraph_torusOddDiagonal (hL : Even L)
    (B : Finset (Vertex L)) :
    dualConstraintGraph
      (fun x => (torusOddDiagonal hL x).1)
      (fun x => (torusOddDiagonal hL x).2) (edgeState B) = oddOpenGraph B := by
  ext u v
  simp [dualConstraintGraph, oddOpenGraph, edgeState,
    SimpleGraph.fromRel_adj, Subtype.ext_iff, eq_comm]

/-- The component factor for the literal signed open-edge set on the torus. -/
theorem constantSpinCount_torusOddDiagonal (hL : Even L)
    (B : Finset (Vertex L)) :
    constantSpinCount
      (fun x => (torusOddDiagonal hL x).1)
      (fun x => (torusOddDiagonal hL x).2) (edgeState B) =
      2 ^ Nat.card (oddOpenGraph B).ConnectedComponent := by
  rw [constantSpinCount_eq_two_pow_components, dualConstraintGraph_torusOddDiagonal]

/-- The fixed completion fibre depends only on the spins at even faces. -/
theorem oddSpinCompletionCount_congr {σ τ : Vertex L → Bool}
    (h : SameEvenSpins σ τ) (B : Finset (Vertex L)) :
    oddSpinCompletionCount σ B = oddSpinCompletionCount τ B := by
  classical
  have hE : FixedEvenSpinEvent σ B = FixedEvenSpinEvent τ B := by
    ext s
    constructor
    · rintro ⟨hs, hB⟩
      exact ⟨fun x hx => (h x hx).symm.trans (hs x hx), hB⟩
    · rintro ⟨hs, hB⟩
      exact ⟨fun x hx => (h x hx).trans (hs x hx), hB⟩
  unfold oddSpinCompletionCount
  rw [hE]

/-- The canonical inverse construction needs only inclusion of the open edges
in the even agreements.  Its constructed odd signs prove the cover half of
admissibility. -/
theorem componentSpinState_valid_of_subset (hL : Even L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hBA : B ⊆ evenAgreements a.1.1)
    (sp : ComponentSigns (oddPlusGraph (openPlusEdges a B)))
    (sm : ComponentSigns (oddMinusGraph (openMinusEdges a B))) :
    componentSpinState hL a B sp sm ∈ FixedEvenSpinEvent (torusSpin a) B ∧
      ValidOddSpinCompletion (componentSpinState hL a B sp sm) := by
  classical
  have hsame := sameEvenSpins_rawResidue hL a B sp sm
  have hA : spinEvenAgreements (completionSpinField (rawResidue hL a B sp sm)) =
      evenAgreements a.1.1 := by
    rw [spinEvenAgreements_eq_of_sameEvenSpins hL hsame, spinEvenAgreements_torusSpin hL a]
  refine ⟨⟨hsame, rfl⟩, isE8SpinField_rawResidue hL a B sp sm, ?_⟩
  constructor
  · change B ⊆ spinEvenAgreements (completionSpinField (rawResidue hL a B sp sm))
    rw [hA]
    exact hBA
  · apply Finset.eq_univ_iff_forall.mpr
    intro x
    by_cases hxB : x ∈ B
    · exact Finset.mem_union.mpr (Or.inl hxB)
    · apply Finset.mem_union.mpr
      right
      simp only [spinOddAgreements, Finset.mem_filter, Finset.mem_univ, true_and]
      have hxp : x ∉ openPlusEdges a B := fun hx => hxB (openPlusEdges_subset a B hx)
      have hxm : x ∉ openMinusEdges a B := fun hx => hxB (openMinusEdges_subset a B hx)
      exact completionSpinField_eq_of_notMem hL a B sp sm x hxp hxm

/-- Exact completion count for every signed-edge set included in the even
agreements.  No pre-existing admissible state with that particular `B` is
required. -/
theorem oddSpinCompletionCount_of_subset (hL : Even L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hBA : B ⊆ evenAgreements a.1.1) :
    oddSpinCompletionCount (torusSpin a) B =
      2 ^ (Nat.card (oddPlusGraph (openPlusEdges a B)).ConnectedComponent +
        Nat.card (oddMinusGraph (openMinusEdges a B)).ConnectedComponent - 1) := by
  classical
  let sp : ComponentSigns (oddPlusGraph (openPlusEdges a B)) :=
    ⟨fun _ => false, fun _ _ _ => rfl⟩
  let sm : ComponentSigns (oddMinusGraph (openMinusEdges a B)) :=
    ⟨fun _ => false, fun _ _ _ => rfl⟩
  let t : ValidFixedSpinFibre a B :=
    ⟨componentSpinState hL a B sp sm, componentSpinState_valid_of_subset hL a hBA sp sm⟩
  let b := e8OfValid hL a B t
  have hsame : SameEvenSpins (torusSpin a) (torusSpin b) := sameEvenSpins_e8OfValid hL a B t
  have hop : openPlusEdges a B = openPlusEdges b B :=
    openPlusEdges_eq_of_sameEvenSpins hL B hsame
  have hom : openMinusEdges a B = openMinusEdges b B :=
    openMinusEdges_eq_of_sameEvenSpins hL B hsame
  calc
    oddSpinCompletionCount (torusSpin a) B = oddSpinCompletionCount (torusSpin b) B :=
      oddSpinCompletionCount_congr hsame B
    _ = 2 ^ (Nat.card (oddPlusGraph (openPlusEdges a B)).ConnectedComponent +
        Nat.card (oddMinusGraph (openMinusEdges a B)).ConnectedComponent - 1) := by
      rw [oddSpinCompletionCount_torusSpin hL b (admissible_e8OfValid hL a B t), ← hop, ← hom]

/-- The E8 completion count is one half of the product of the two signed
Ising component counts. -/
theorem two_mul_oddSpinCompletionCount (hL : Even L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hBA : B ⊆ evenAgreements a.1.1) :
    2 * oddSpinCompletionCount (torusSpin a) B =
      constantSpinCount
        (fun x => (torusOddDiagonal hL x).1)
        (fun x => (torusOddDiagonal hL x).2) (edgeState (openPlusEdges a B)) *
      constantSpinCount
        (fun x => (torusOddDiagonal hL x).1)
        (fun x => (torusOddDiagonal hL x).2) (edgeState (openMinusEdges a B)) := by
  classical
  rw [oddSpinCompletionCount_of_subset hL a hBA,
    constantSpinCount_torusOddDiagonal, constantSpinCount_torusOddDiagonal, ← pow_add]
  let _ : Nonempty (OddVertex L) := oddVertex_nonempty hL
  have hp : 0 < Nat.card (oddOpenGraph (openPlusEdges a B)).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  have hm : 0 < Nat.card (oddOpenGraph (openMinusEdges a B)).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  obtain ⟨k, hk⟩ : ∃ k, Nat.card (oddOpenGraph (openPlusEdges a B)).ConnectedComponent +
      Nat.card (oddOpenGraph (openMinusEdges a B)).ConnectedComponent = k + 1 :=
    ⟨Nat.card (oddOpenGraph (openPlusEdges a B)).ConnectedComponent +
      Nat.card (oddOpenGraph (openMinusEdges a B)).ConnectedComponent - 1, by omega⟩
  simp only [hk, Nat.add_sub_cancel, pow_succ]
  omega

omit [NeZero L] in
/-- With no revealed edges, the signed coupling is nonzero exactly on free
agreements of the prescribed sign. -/
theorem torusSignedCoupling_empty (s : Bool) (r : ℝ) (σ : Vertex L → Bool)
    (x : Vertex L) :
    torusSignedCoupling s ∅ ∅ r σ x =
      if σ (vertexMod L (evenDiagonal (vertexRep L x)).1) = s ∧
          σ (vertexMod L (evenDiagonal (vertexRep L x)).2) = s then r else 0 := by
  simp [torusSignedCoupling]
  rfl

/-- The two Bernoulli edge factors recover the source open/closed agreement
weight on each square when no edges are revealed. -/
theorem signedEdgeFactorPair_empty (hL : Even L) (a : E8Environment L × Bool)
    {B : Finset (Vertex L)} (hBA : B ⊆ evenAgreements a.1.1) (r : ℝ)
    (x : Vertex L) :
    isingEdgeFactor
        (torusSignedCoupling true ∅ ∅ r (torusSpin a) x)
        (edgeState (openPlusEdges a B) x) *
      isingEdgeFactor
        (torusSignedCoupling false ∅ ∅ r (torusSpin a) x)
        (edgeState (openMinusEdges a B) x) =
      if x ∈ B then r else if x ∈ evenAgreements a.1.1 then 1 - r else 1 := by
  classical
  by_cases hxB : x ∈ B
  · have hxA := hBA hxB
    have heq := (mem_evenAgreements_iff_torusSpin hL a x).mp hxA
    cases hp : torusSpin a (vertexMod L (evenDiagonal (vertexRep L x)).1) <;>
      cases hq : torusSpin a (vertexMod L (evenDiagonal (vertexRep L x)).2) <;>
      simp_all [torusSignedCoupling_empty, edgeState, openPlusEdges, openMinusEdges,
        isingEdgeFactor, mem_evenAgreements_iff_torusSpin]
  · cases hp : torusSpin a (vertexMod L (evenDiagonal (vertexRep L x)).1) <;>
      cases hq : torusSpin a (vertexMod L (evenDiagonal (vertexRep L x)).2) <;>
      simp_all [torusSignedCoupling_empty, edgeState, openPlusEdges, openMinusEdges,
        isingEdgeFactor, mem_evenAgreements_iff_torusSpin]

/-- Finite-product bookkeeping for the unrestricted open and closed factors. -/
theorem prod_open_closed_factor {α : Type*} [Fintype α] [DecidableEq α]
    (B A : Finset α) (r : ℝ) :
    (∏ x : α, if x ∈ B then r else if x ∈ A then 1 - r else 1) =
      r ^ B.card * (1 - r) ^ (A \ B).card := by
  classical
  calc
    (∏ x : α, if x ∈ B then r else if x ∈ A then 1 - r else 1) =
        ∏ x : α, (if x ∈ B then r else 1) * (if x ∈ A \ B then 1 - r else 1) := by
      apply Finset.prod_congr rfl
      intro x _
      by_cases hxB : x ∈ B <;> by_cases hxA : x ∈ A <;> simp [hxB, hxA]
    _ = r ^ B.card * (1 - r) ^ (A \ B).card := by
      have hprod (S : Finset α) (t : ℝ) :
          (∏ x : α, if x ∈ S then t else 1) = t ^ S.card := by
        rw [Finset.prod_ite_mem]
        simp
      rw [Finset.prod_mul_distrib, hprod B r, hprod (A \ B) (1 - r)]

/-- The product of the Bernoulli parts of the two signed Ising weights is the
literal auxiliary-edge factor from the E8 spin weight. -/
theorem signedEdgeProduct_empty (hL : Even L) (a : E8Environment L × Bool)
    {B : Finset (Vertex L)} (hBA : B ⊆ evenAgreements a.1.1) (r : ℝ) :
    (∏ x : Vertex L, isingEdgeFactor
        (torusSignedCoupling true ∅ ∅ r (torusSpin a) x)
        (edgeState (openPlusEdges a B) x)) *
      (∏ x : Vertex L, isingEdgeFactor
        (torusSignedCoupling false ∅ ∅ r (torusSpin a) x)
        (edgeState (openMinusEdges a B) x)) =
      r ^ B.card * (1 - r) ^ ((evenAgreements a.1.1) \ B).card := by
  rw [← Finset.prod_mul_distrib]
  simp_rw [signedEdgeFactorPair_empty hL a hBA r]
  exact prod_open_closed_factor B (evenAgreements a.1.1) r

/-- Coercion of the canonical fixed-spin/open-edge source weight to the real
 scalar used by `dualIsingWeight`. -/
theorem coe_evenSpinOpenWeight (c : ℝ≥0) (hc : 1 ≤ c)
    (τ : Vertex L → Bool) (B : Finset (Vertex L)) :
    ((evenSpinOpenWeight c τ B : ℝ≥0) : ℝ) =
      (c : ℝ) ^ (spinEvenAgreements τ).card * (c : ℝ)⁻¹ ^ B.card *
        (1 - (c : ℝ)⁻¹) ^ ((spinEvenAgreements τ) \ B).card := by
  rw [evenSpinOpenWeight]
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv]
  rw [NNReal.coe_sub (inv_le_one_of_one_le₀ hc)]
  simp only [NNReal.coe_one, NNReal.coe_inv]

/-- The actual unnormalized fixed-even-spin/open-edge fibre is, after the
source `1/2` and `c ^ #A` factors, the product of the two canonical signed
Ising weights. -/
theorem coe_finEventWeight_fixedEvenSpin_eq_dualIsingWeight (hL : Even L)
    (c : ℝ≥0) (hc : 1 ≤ c) (a : E8Environment L × Bool)
    {B : Finset (Vertex L)} (hBA : B ⊆ evenAgreements a.1.1) :
    ((finEventWeight (spinStateWeight c) (FixedEvenSpinEvent (torusSpin a) B) : ℝ≥0) : ℝ) =
      (2 : ℝ)⁻¹ * (c : ℝ) ^ (evenAgreements a.1.1).card *
        dualIsingWeight
          (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
          (torusSignedCoupling true ∅ ∅ (c : ℝ)⁻¹ (torusSpin a))
          (edgeState (openPlusEdges a B)) *
        dualIsingWeight
          (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
          (torusSignedCoupling false ∅ ∅ (c : ℝ)⁻¹ (torusSpin a))
          (edgeState (openMinusEdges a B)) := by
  classical
  rw [finEventWeight_spinStateWeight_fixedEvenSpinEvent hL]
  rw [NNReal.coe_mul, coe_evenSpinOpenWeight c hc, spinEvenAgreements_torusSpin hL a]
  have hcountNat := two_mul_oddSpinCompletionCount hL a hBA
  have hcount : (2 : ℝ) * (oddSpinCompletionCount (torusSpin a) B : ℝ) =
      (constantSpinCount
        (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
        (edgeState (openPlusEdges a B)) : ℝ) *
      (constantSpinCount
        (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
        (edgeState (openMinusEdges a B)) : ℝ) := by
    exact_mod_cast hcountNat
  have hN : (oddSpinCompletionCount (torusSpin a) B : ℝ) =
      (2 : ℝ)⁻¹ *
        (constantSpinCount
          (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
          (edgeState (openPlusEdges a B)) : ℝ) *
        (constantSpinCount
          (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
          (edgeState (openMinusEdges a B)) : ℝ) := by
    nlinarith
  simp only [NNReal.coe_natCast]
  rw [hN]
  unfold dualIsingWeight
  let Cp : ℝ := constantSpinCount
    (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
    (edgeState (openPlusEdges a B))
  let Cm : ℝ := constantSpinCount
    (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
    (edgeState (openMinusEdges a B))
  let Pp : ℝ := ∏ x : Vertex L, isingEdgeFactor
    (torusSignedCoupling true ∅ ∅ (c : ℝ)⁻¹ (torusSpin a) x)
    (edgeState (openPlusEdges a B) x)
  let Pm : ℝ := ∏ x : Vertex L, isingEdgeFactor
    (torusSignedCoupling false ∅ ∅ (c : ℝ)⁻¹ (torusSpin a) x)
    (edgeState (openMinusEdges a B) x)
  have hp : Pp * Pm = (c : ℝ)⁻¹ ^ B.card *
      (1 - (c : ℝ)⁻¹) ^ ((evenAgreements a.1.1) \ B).card :=
    signedEdgeProduct_empty hL a hBA (c : ℝ)⁻¹
  change (c : ℝ) ^ (evenAgreements a.1.1).card * (c : ℝ)⁻¹ ^ B.card *
      (1 - (c : ℝ)⁻¹) ^ ((evenAgreements a.1.1) \ B).card * ((2 : ℝ)⁻¹ * Cp * Cm) =
    (2 : ℝ)⁻¹ * (c : ℝ) ^ (evenAgreements a.1.1).card * (Cp * Pp) * (Cm * Pm)
  calc
    _ = (c : ℝ) ^ (evenAgreements a.1.1).card * ((2 : ℝ)⁻¹ * Cp * Cm) * (Pp * Pm) := by
      rw [hp]
      ring
    _ = _ := by ring

/-- A revealed positive edge is forced into the actual positive open set by
 spin and edge compatibility alone. -/
theorem positiveEdges_subset_openPlusEdges_of_reveal (hL : Even L)
    (R : EvenSpinReveal L) (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hBA : B ⊆ evenAgreements a.1.1)
    (hspin : ∀ x ∈ R.spinSupport, torusSpin a x = R.spinValue x)
    (hQ : ∀ q ∈ R.edgeSupport, decide (q ∈ B) = R.edgeValue q) :
    R.positiveEdges ⊆ openPlusEdges a B := by
  classical
  intro q hq
  have hq' := EvenSpinReveal.mem_positiveEdges.mp hq
  have hopen : q ∈ B := by
    have h := hQ q hq'.1
    simpa [hq'.2.1] using h
  have heq := (mem_evenAgreements_iff_torusSpin hL a q).mp (hBA hopen)
  have hp := (hspin _ (R.endpoints_mem q hq'.1).1).trans hq'.2.2
  exact mem_openPlusEdges a B q |>.mpr ⟨hopen, hp, (hp.symm.trans heq).symm⟩

/-- The corresponding assertion for revealed negative edges. -/
theorem negativeEdges_subset_openMinusEdges_of_reveal (hL : Even L)
    (R : EvenSpinReveal L) (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hBA : B ⊆ evenAgreements a.1.1)
    (hspin : ∀ x ∈ R.spinSupport, torusSpin a x = R.spinValue x)
    (hQ : ∀ q ∈ R.edgeSupport, decide (q ∈ B) = R.edgeValue q) :
    R.negativeEdges ⊆ openMinusEdges a B := by
  classical
  intro q hq
  have hq' := EvenSpinReveal.mem_negativeEdges.mp hq
  have hopen : q ∈ B := by
    have h := hQ q hq'.1
    simpa [hq'.2.1] using h
  have heq := (mem_evenAgreements_iff_torusSpin hL a q).mp (hBA hopen)
  have hp := (hspin _ (R.endpoints_mem q hq'.1).1).trans hq'.2.2
  exact mem_openMinusEdges a B q |>.mpr ⟨hopen, hp, (hp.symm.trans heq).symm⟩

/-- Revealed closed edges are absent from the literal auxiliary-edge set. -/
theorem notMem_of_mem_closedEdges_of_reveal (R : EvenSpinReveal L)
    {B : Finset (Vertex L)}
    (hQ : ∀ q ∈ R.edgeSupport, decide (q ∈ B) = R.edgeValue q)
    {q : Vertex L} (hq : q ∈ R.closedEdges) : q ∉ B := by
  have hq' := EvenSpinReveal.mem_closedEdges.mp hq
  have h := hQ q hq'.1
  intro hmem
  simp [hmem, hq'.2] at h

omit [NeZero L] in
/-- Off the revealed support, a signed coupling agrees with the unrestricted
 coupling. -/
theorem torusSignedCoupling_of_notMem (s : Bool) (Q Qs : Finset (Vertex L))
    (r : ℝ) (σ : Vertex L → Bool) {x : Vertex L}
    (hxQ : x ∉ Q) (hxs : x ∉ Qs) :
    torusSignedCoupling s Q Qs r σ x = torusSignedCoupling s ∅ ∅ r σ x := by
  simp [torusSignedCoupling, hxQ, hxs]

/-- On a reveal-compatible fixed fibre, the two signed Bernoulli factors are
one on every revealed edge and reduce to the unrestricted factors elsewhere. -/
theorem signedEdgeFactorPair_reveal (hL : Even L) (R : EvenSpinReveal L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hBA : B ⊆ evenAgreements a.1.1)
    (hspin : ∀ x ∈ R.spinSupport, torusSpin a x = R.spinValue x)
    (hQ : ∀ q ∈ R.edgeSupport, decide (q ∈ B) = R.edgeValue q) (r : ℝ)
    (x : Vertex L) :
    isingEdgeFactor
        (torusSignedCoupling true R.edgeSupport R.positiveEdges r (torusSpin a) x)
        (edgeState (openPlusEdges a B) x) *
      isingEdgeFactor
        (torusSignedCoupling false R.edgeSupport R.negativeEdges r (torusSpin a) x)
        (edgeState (openMinusEdges a B) x) =
      if x ∈ R.edgeSupport then 1 else
        if x ∈ B then r else if x ∈ evenAgreements a.1.1 then 1 - r else 1 := by
  classical
  have hpSub := positiveEdges_subset_openPlusEdges_of_reveal hL R a hBA hspin hQ
  have hmSub := negativeEdges_subset_openMinusEdges_of_reveal hL R a hBA hspin hQ
  by_cases hxQ : x ∈ R.edgeSupport
  · rw [if_pos hxQ]
    rcases EvenSpinReveal.mem_signed_partition hxQ with hp | hm | h0
    · have hp' := hpSub hp
      have hm' : x ∉ openMinusEdges a B := fun hmem =>
        Finset.disjoint_left.mp (disjoint_openPlusEdges_openMinusEdges a B) hp' hmem
      have hmn : x ∉ R.negativeEdges := fun hmem =>
        Finset.disjoint_left.mp R.disjoint_positive_negative hp hmem
      simp [torusSignedCoupling, edgeState, isingEdgeFactor, hp, hmn, hxQ, hp', hm']
    · have hm' := hmSub hm
      have hp' : x ∉ openPlusEdges a B := fun hmem =>
        Finset.disjoint_left.mp (disjoint_openPlusEdges_openMinusEdges a B) hmem hm'
      have hpn : x ∉ R.positiveEdges := fun hmem =>
        Finset.disjoint_left.mp R.disjoint_positive_negative hmem hm
      simp [torusSignedCoupling, edgeState, isingEdgeFactor, hm, hpn, hxQ, hp', hm']
    · have h0B := notMem_of_mem_closedEdges_of_reveal R hQ h0
      have hp' : x ∉ openPlusEdges a B := fun hmem => h0B (openPlusEdges_subset a B hmem)
      have hm' : x ∉ openMinusEdges a B := fun hmem => h0B (openMinusEdges_subset a B hmem)
      have hpn : x ∉ R.positiveEdges := fun hmem =>
        Finset.disjoint_left.mp R.disjoint_positive_closed hmem h0
      have hmn : x ∉ R.negativeEdges := fun hmem =>
        Finset.disjoint_left.mp R.disjoint_negative_closed hmem h0
      simp [torusSignedCoupling, edgeState, isingEdgeFactor, hpn, hmn, hxQ, hp', hm']
  · rw [if_neg hxQ]
    have hpn : x ∉ R.positiveEdges := fun h => hxQ (EvenSpinReveal.mem_positiveEdges.mp h).1
    have hmn : x ∉ R.negativeEdges := fun h => hxQ (EvenSpinReveal.mem_negativeEdges.mp h).1
    rw [torusSignedCoupling_of_notMem true R.edgeSupport R.positiveEdges r _ hxQ hpn,
      torusSignedCoupling_of_notMem false R.edgeSupport R.negativeEdges r _ hxQ hmn]
    exact signedEdgeFactorPair_empty hL a hBA r x

/-- The source scalar carried by the revealed open and closed edges.  The
overall `1/2` is kept separately in the fibre formula. -/
noncomputable def revealSourceScalar (R : EvenSpinReveal L) (A : Finset (Vertex L)) (r : ℝ) : ℝ :=
  r ^ (R.positiveEdges.card + R.negativeEdges.card) *
    (1 - r) ^ ((R.closedEdges ∩ A).card)

/-- Product form of `revealSourceScalar`, using disjointness of the three
revealed edge classes. -/
theorem prod_revealSourceEdgeFactor (R : EvenSpinReveal L)
    (A : Finset (Vertex L)) (r : ℝ) :
    (∏ x : Vertex L, if x ∈ R.positiveEdges ∪ R.negativeEdges then r else
      if x ∈ R.closedEdges ∩ A then 1 - r else 1) = revealSourceScalar R A r := by
  classical
  let O := R.positiveEdges ∪ R.negativeEdges
  let Z := R.closedEdges ∩ A
  have hOZ : Disjoint O Z := by
    rw [Finset.disjoint_left]
    intro x hxO hxZ
    have hxZ' := (Finset.mem_inter.mp hxZ).1
    rcases Finset.mem_union.mp hxO with hp | hm
    · exact Finset.disjoint_left.mp R.disjoint_positive_closed hp hxZ'
    · exact Finset.disjoint_left.mp R.disjoint_negative_closed hm hxZ'
  have h := prod_open_closed_factor O Z r
  rw [Finset.card_union_of_disjoint R.disjoint_positive_negative,
    Finset.sdiff_eq_self_of_disjoint hOZ.symm] at h
  simpa only [O, Z, revealSourceScalar] using h

/-- The reveal scalar and the two reveal-conditioned Ising edge products
restore exactly the original source auxiliary weight. -/
theorem revealSourceScalar_mul_signedEdgeProduct (hL : Even L) (R : EvenSpinReveal L)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hBA : B ⊆ evenAgreements a.1.1)
    (hspin : ∀ x ∈ R.spinSupport, torusSpin a x = R.spinValue x)
    (hQ : ∀ q ∈ R.edgeSupport, decide (q ∈ B) = R.edgeValue q) (r : ℝ) :
    revealSourceScalar R (evenAgreements a.1.1) r *
      ((∏ x : Vertex L, isingEdgeFactor
          (torusSignedCoupling true R.edgeSupport R.positiveEdges r (torusSpin a) x)
          (edgeState (openPlusEdges a B) x)) *
        (∏ x : Vertex L, isingEdgeFactor
          (torusSignedCoupling false R.edgeSupport R.negativeEdges r (torusSpin a) x)
          (edgeState (openMinusEdges a B) x))) =
      r ^ B.card * (1 - r) ^ ((evenAgreements a.1.1) \ B).card := by
  classical
  have hpSub := positiveEdges_subset_openPlusEdges_of_reveal hL R a hBA hspin hQ
  have hmSub := negativeEdges_subset_openMinusEdges_of_reveal hL R a hBA hspin hQ
  have hpair :
      (∏ x : Vertex L, isingEdgeFactor
          (torusSignedCoupling true R.edgeSupport R.positiveEdges r (torusSpin a) x)
          (edgeState (openPlusEdges a B) x)) *
        (∏ x : Vertex L, isingEdgeFactor
          (torusSignedCoupling false R.edgeSupport R.negativeEdges r (torusSpin a) x)
          (edgeState (openMinusEdges a B) x)) =
      ∏ x : Vertex L, if x ∈ R.edgeSupport then 1 else
        if x ∈ B then r else if x ∈ evenAgreements a.1.1 then 1 - r else 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro x _
    exact signedEdgeFactorPair_reveal hL R a hBA hspin hQ r x
  rw [← prod_revealSourceEdgeFactor R (evenAgreements a.1.1) r, hpair,
    ← Finset.prod_mul_distrib]
  have hlocal (x : Vertex L) :
      (if x ∈ R.positiveEdges ∪ R.negativeEdges then r else
        if x ∈ R.closedEdges ∩ evenAgreements a.1.1 then 1 - r else 1) *
      (if x ∈ R.edgeSupport then 1 else
        if x ∈ B then r else if x ∈ evenAgreements a.1.1 then 1 - r else 1) =
      if x ∈ B then r else if x ∈ evenAgreements a.1.1 then 1 - r else 1 := by
    by_cases hxQ : x ∈ R.edgeSupport
    · rcases EvenSpinReveal.mem_signed_partition hxQ with hp | hm | h0
      · have hxB := openPlusEdges_subset a B (hpSub hp)
        have hmn : x ∉ R.negativeEdges := fun h =>
          Finset.disjoint_left.mp R.disjoint_positive_negative hp h
        simp [hxQ, hp, hmn, hxB]
      · have hxB := openMinusEdges_subset a B (hmSub hm)
        have hpn : x ∉ R.positiveEdges := fun h =>
          Finset.disjoint_left.mp R.disjoint_positive_negative h hm
        simp [hxQ, hm, hpn, hxB]
      · have hxB : x ∉ B := notMem_of_mem_closedEdges_of_reveal R hQ h0
        have hpn : x ∉ R.positiveEdges := fun h =>
          Finset.disjoint_left.mp R.disjoint_positive_closed h h0
        have hmn : x ∉ R.negativeEdges := fun h =>
          Finset.disjoint_left.mp R.disjoint_negative_closed h h0
        by_cases hxA : x ∈ evenAgreements a.1.1 <;> simp [hxQ, h0, hpn, hmn, hxB, hxA]
    · have hpn : x ∉ R.positiveEdges := fun h => hxQ (EvenSpinReveal.mem_positiveEdges.mp h).1
      have hmn : x ∉ R.negativeEdges := fun h => hxQ (EvenSpinReveal.mem_negativeEdges.mp h).1
      have h0 : x ∉ R.closedEdges := fun h => hxQ (EvenSpinReveal.mem_closedEdges.mp h).1
      simp [hxQ, hpn, hmn, h0]
  simp_rw [hlocal]
  exact prod_open_closed_factor B (evenAgreements a.1.1) r

/-- On a compatible fixed fibre every state lies in the exact reveal event,
so restricting the raw weight by that event changes nothing. -/
theorem finEventWeight_revealWeight_fixedEvenSpinEvent (R : EvenSpinReveal L)
    (c : ℝ≥0) (a : E8Environment L × Bool) (B : Finset (Vertex L))
    (hspin : ∀ x ∈ R.spinSupport, torusSpin a x = R.spinValue x)
    (hQ : ∀ q ∈ R.edgeSupport, decide (q ∈ B) = R.edgeValue q) :
    finEventWeight (revealWeight c R) (FixedEvenSpinEvent (torusSpin a) B) =
      finEventWeight (spinStateWeight c) (FixedEvenSpinEvent (torusSpin a) B) := by
  classical
  unfold finEventWeight
  apply Finset.sum_congr rfl
  intro s hs
  have hsE := (Finset.mem_filter.mp hs).2
  have hsR : s ∈ R.event := by
    constructor
    · intro x hx
      exact (hsE.1 x (R.spin_even x hx)).symm.trans (hspin x hx)
    · intro q hq
      simpa only [hsE.2] using hQ q hq
  simp [revealWeight, hsR]

/-- Actual reveal-restricted fixed fibre, with the source `1/2`, the explicit
revealed-edge scalar, and both canonical signed Ising weights. -/
theorem coe_finEventWeight_reveal_fixedEvenSpin_eq_dualIsingWeight (hL : Even L)
    (R : EvenSpinReveal L) (c : ℝ≥0) (hc : 1 ≤ c)
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hBA : B ⊆ evenAgreements a.1.1)
    (hspin : ∀ x ∈ R.spinSupport, torusSpin a x = R.spinValue x)
    (hQ : ∀ q ∈ R.edgeSupport, decide (q ∈ B) = R.edgeValue q) :
    ((finEventWeight (revealWeight c R) (FixedEvenSpinEvent (torusSpin a) B) : ℝ≥0) : ℝ) =
      (2 : ℝ)⁻¹ * (c : ℝ) ^ (evenAgreements a.1.1).card *
        revealSourceScalar R (evenAgreements a.1.1) (c : ℝ)⁻¹ *
        dualIsingWeight
          (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
          (torusSignedCoupling true R.edgeSupport R.positiveEdges (c : ℝ)⁻¹ (torusSpin a))
          (edgeState (openPlusEdges a B)) *
        dualIsingWeight
          (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
          (torusSignedCoupling false R.edgeSupport R.negativeEdges (c : ℝ)⁻¹ (torusSpin a))
          (edgeState (openMinusEdges a B)) := by
  classical
  rw [finEventWeight_revealWeight_fixedEvenSpinEvent R c a B hspin hQ,
    finEventWeight_spinStateWeight_fixedEvenSpinEvent hL]
  rw [NNReal.coe_mul, coe_evenSpinOpenWeight c hc, spinEvenAgreements_torusSpin hL a]
  have hcountNat := two_mul_oddSpinCompletionCount hL a hBA
  have hcount : (2 : ℝ) * (oddSpinCompletionCount (torusSpin a) B : ℝ) =
      (constantSpinCount
        (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
        (edgeState (openPlusEdges a B)) : ℝ) *
      (constantSpinCount
        (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
        (edgeState (openMinusEdges a B)) : ℝ) := by
    exact_mod_cast hcountNat
  have hN : (oddSpinCompletionCount (torusSpin a) B : ℝ) =
      (2 : ℝ)⁻¹ *
        (constantSpinCount
          (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
          (edgeState (openPlusEdges a B)) : ℝ) *
        (constantSpinCount
          (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
          (edgeState (openMinusEdges a B)) : ℝ) := by
    nlinarith
  simp only [NNReal.coe_natCast]
  rw [hN]
  unfold dualIsingWeight
  let Cp : ℝ := constantSpinCount
    (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
    (edgeState (openPlusEdges a B))
  let Cm : ℝ := constantSpinCount
    (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
    (edgeState (openMinusEdges a B))
  let Pp : ℝ := ∏ x : Vertex L, isingEdgeFactor
    (torusSignedCoupling true R.edgeSupport R.positiveEdges (c : ℝ)⁻¹ (torusSpin a) x)
    (edgeState (openPlusEdges a B) x)
  let Pm : ℝ := ∏ x : Vertex L, isingEdgeFactor
    (torusSignedCoupling false R.edgeSupport R.negativeEdges (c : ℝ)⁻¹ (torusSpin a) x)
    (edgeState (openMinusEdges a B) x)
  let S := revealSourceScalar R (evenAgreements a.1.1) (c : ℝ)⁻¹
  have hp : S * (Pp * Pm) = (c : ℝ)⁻¹ ^ B.card *
      (1 - (c : ℝ)⁻¹) ^ ((evenAgreements a.1.1) \ B).card :=
    revealSourceScalar_mul_signedEdgeProduct hL R a hBA hspin hQ (c : ℝ)⁻¹
  change (c : ℝ) ^ (evenAgreements a.1.1).card * (c : ℝ)⁻¹ ^ B.card *
      (1 - (c : ℝ)⁻¹) ^ ((evenAgreements a.1.1) \ B).card * ((2 : ℝ)⁻¹ * Cp * Cm) =
    (2 : ℝ)⁻¹ * (c : ℝ) ^ (evenAgreements a.1.1).card * S * (Cp * Pp) * (Cm * Pm)
  calc
    _ = (2 : ℝ)⁻¹ * (c : ℝ) ^ (evenAgreements a.1.1).card * (Cp * Cm) * (S * (Pp * Pm)) := by
      rw [hp]
      ring
    _ = _ := by ring

/-- Exact normalizing sum of a signed dual Ising law on the actual torus
odd-diagonal graph. -/
theorem sum_dualIsingWeight_torus (hL : Even L) (s : Bool)
    (Q Qs : Finset (Vertex L)) (r : ℝ) (σ : Vertex L → Bool) :
    (∑ b : Vertex L → Bool, dualIsingWeight
      (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
      (torusSignedCoupling s Q Qs r σ) b) = torusSignedIsingPartition hL s Q Qs r σ := by
  classical
  exact (isingPartition_eq_sum_dualIsingWeight
    (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
    (torusSignedCoupling s Q Qs r σ)).symm

/-- Positive association for either signed open-edge law, with its exact
Ising normalizing sum multiplied through. -/
theorem torusSignedDualWeight_fkg (hL : Even L) (s : Bool)
    (Q Qs : Finset (Vertex L)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (σ : Vertex L → Bool) {f g : (Vertex L → Bool) → ℝ}
    (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g) (hf : Monotone f) (hg : Monotone g) :
    (∑ b : Vertex L → Bool, dualIsingWeight
        (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
        (torusSignedCoupling s Q Qs r σ) b * f b) *
      (∑ b : Vertex L → Bool, dualIsingWeight
        (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
        (torusSignedCoupling s Q Qs r σ) b * g b) ≤
      torusSignedIsingPartition hL s Q Qs r σ *
        ∑ b : Vertex L → Bool, dualIsingWeight
          (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
          (torusSignedCoupling s Q Qs r σ) b * (f b * g b) := by
  classical
  have ha := torusSignedCoupling_mem_Icc s Q Qs r hr σ
  exact dualIsingWeight_fkg
    (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
    ha.1 ha.2 hf₀ hg₀ hf hg

omit [NeZero L] in
/-- Positive couplings are pointwise increasing in the even spins. -/
theorem torusPlusCoupling_monotone (Q Qs : Finset (Vertex L))
    {r : ℝ} (hr : 0 ≤ r) : Monotone (torusSignedCoupling true Q Qs r) := by
  intro σ τ hστ
  have h := torusPlusCoupling_lattice Q Qs r hr σ τ
  dsimp only at h
  rw [inf_eq_left.mpr hστ, sup_eq_right.mpr hστ] at h
  exact le_sup_left.trans h.2

omit [NeZero L] in
/-- Negative couplings are pointwise decreasing in the even spins: this is the
signed-order reversal in Lemma 15.5(vi). -/
theorem torusMinusCoupling_antitone (Q Qs : Finset (Vertex L))
    {r : ℝ} (hr : 0 ≤ r) : Antitone (torusSignedCoupling false Q Qs r) := by
  intro σ τ hστ
  have h := torusMinusCoupling_lattice Q Qs r hr σ τ
  dsimp only at h
  rw [inf_eq_left.mpr hστ, sup_eq_right.mpr hστ] at h
  exact le_sup_right.trans h.2

/-- The normalized positive signed-edge expectations increase with the even
spins. -/
theorem torusPlus_dualIsingExpectation_le (hL : Even L)
    (Q Qs : Finset (Vertex L)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {σ τ : Vertex L → Bool} (hστ : σ ≤ τ)
    {f : (Vertex L → Bool) → ℝ} (hf₀ : 0 ≤ f) (hf : Monotone f) :
    (∑ b : Vertex L → Bool, dualIsingWeight
        (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
        (torusSignedCoupling true Q Qs r σ) b * f b) /
        torusSignedIsingPartition hL true Q Qs r σ ≤
      (∑ b : Vertex L → Bool, dualIsingWeight
        (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
        (torusSignedCoupling true Q Qs r τ) b * f b) /
        torusSignedIsingPartition hL true Q Qs r τ := by
  classical
  have hσ := torusSignedCoupling_mem_Icc true Q Qs r hr σ
  have hτ := torusSignedCoupling_mem_Icc true Q Qs r hr τ
  exact dualIsingExpectation_le_of_le
    (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
    hσ.1 hτ.2 (torusPlusCoupling_monotone Q Qs hr.1 hστ) hf₀ hf

/-- The normalized negative signed-edge expectations decrease with the even
spins; equivalently, expectations of `-ω⁻` increase. -/
theorem torusMinus_dualIsingExpectation_le_reversed (hL : Even L)
    (Q Qs : Finset (Vertex L)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {σ τ : Vertex L → Bool} (hστ : σ ≤ τ)
    {f : (Vertex L → Bool) → ℝ} (hf₀ : 0 ≤ f) (hf : Monotone f) :
    (∑ b : Vertex L → Bool, dualIsingWeight
        (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
        (torusSignedCoupling false Q Qs r τ) b * f b) /
        torusSignedIsingPartition hL false Q Qs r τ ≤
      (∑ b : Vertex L → Bool, dualIsingWeight
        (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
        (torusSignedCoupling false Q Qs r σ) b * f b) /
        torusSignedIsingPartition hL false Q Qs r σ := by
  classical
  have hσ := torusSignedCoupling_mem_Icc false Q Qs r hr σ
  have hτ := torusSignedCoupling_mem_Icc false Q Qs r hr τ
  exact dualIsingExpectation_le_of_le
    (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
    hτ.1 hσ.2 (torusMinusCoupling_antitone Q Qs hr.1 hστ) hf₀ hf

/-- Normalized form of the actual reveal-fibre identity.  The denominator is
written out explicitly; no claim is made here that a global projected
marginal has already been summed. -/
theorem coe_finEventWeight_reveal_fixedEvenSpin_div (hL : Even L)
    (R : EvenSpinReveal L) (c : ℝ≥0) (hc : 1 ≤ c) (hc₀ : 0 < (c : ℝ))
    (a : E8Environment L × Bool) {B : Finset (Vertex L)}
    (hBA : B ⊆ evenAgreements a.1.1)
    (hspin : ∀ x ∈ R.spinSupport, torusSpin a x = R.spinValue x)
    (hQ : ∀ q ∈ R.edgeSupport, decide (q ∈ B) = R.edgeValue q)
    (hS : 0 < revealSourceScalar R (evenAgreements a.1.1) (c : ℝ)⁻¹) :
    ((finEventWeight (revealWeight c R) (FixedEvenSpinEvent (torusSpin a) B) : ℝ≥0) : ℝ) /
      ((2 : ℝ)⁻¹ * (c : ℝ) ^ (evenAgreements a.1.1).card *
        revealSourceScalar R (evenAgreements a.1.1) (c : ℝ)⁻¹ *
        torusSignedIsingPartition hL true R.edgeSupport R.positiveEdges (c : ℝ)⁻¹ (torusSpin a) *
        torusSignedIsingPartition hL false R.edgeSupport R.negativeEdges (c : ℝ)⁻¹ (torusSpin a)) =
      (dualIsingWeight
          (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
          (torusSignedCoupling true R.edgeSupport R.positiveEdges (c : ℝ)⁻¹ (torusSpin a))
          (edgeState (openPlusEdges a B)) /
        torusSignedIsingPartition hL true R.edgeSupport R.positiveEdges (c : ℝ)⁻¹ (torusSpin a)) *
      (dualIsingWeight
          (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
          (torusSignedCoupling false R.edgeSupport R.negativeEdges (c : ℝ)⁻¹ (torusSpin a))
          (edgeState (openMinusEdges a B)) /
        torusSignedIsingPartition hL false R.edgeSupport R.negativeEdges (c : ℝ)⁻¹ (torusSpin a)) := by
  classical
  rw [coe_finEventWeight_reveal_fixedEvenSpin_eq_dualIsingWeight hL R c hc a hBA hspin hQ]
  have hr : (c : ℝ)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr hc₀.le, inv_le_one_of_one_le₀ (by exact_mod_cast hc)⟩
  have hZp := isingPartition_pos
    (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
    (torusSignedCoupling_mem_Icc true R.edgeSupport R.positiveEdges (c : ℝ)⁻¹ hr (torusSpin a)).1
  have hZm := isingPartition_pos
    (fun x => (torusOddDiagonal hL x).1) (fun x => (torusOddDiagonal hL x).2)
    (torusSignedCoupling_mem_Icc false R.edgeSupport R.negativeEdges (c : ℝ)⁻¹ hr (torusSpin a)).1
  have hK : (2 : ℝ)⁻¹ * (c : ℝ) ^ (evenAgreements a.1.1).card *
      revealSourceScalar R (evenAgreements a.1.1) (c : ℝ)⁻¹ ≠ 0 := by
    positivity
  field_simp [torusSignedIsingPartition, hK, hS.ne', hZp.ne', hZm.ne']

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedEdgeLaws
