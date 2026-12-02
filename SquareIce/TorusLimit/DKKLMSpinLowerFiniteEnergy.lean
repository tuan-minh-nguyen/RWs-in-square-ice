import SquareIce.TorusLimit.DKKLMBothZeroExteriorFiniteEnergy
import SquareIce.TorusLimit.DKKLMSignedEdgeLaws

set_option warningAsError true

/-!
# Spin-lower finite energy on the signed E8 projection

This module develops a local mass comparison for setting selected even spins
negative.  The comparison is on the actual reveal-conditioned signed Ising
weight, not on a surrogate independent-spin model.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open GeometricPartialCircuit
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior

/-- The constrained colourings as a submodule.  This is definitionally the
same carrier as `ConstantZModFields`. -/
def constraintSubmodule {V E : Type*} (u v : E → V) (b : E → Bool) :
    Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {σ | ∀ e, b e = false → σ (u e) = σ (v e)}
  zero_mem' := by simp
  add_mem' := by
    intro σ τ hσ hτ e he
    change (σ + τ) (u e) = (σ + τ) (v e)
    simp only [Pi.add_apply, hσ e he, hτ e he]
  smul_mem' := by
    intro a σ hσ e he
    change (a • σ) (u e) = (a • σ) (v e)
    simp only [Pi.smul_apply, hσ e he]

/-- The two public descriptions of the constrained carrier coincide. -/
def constraintSubmoduleEquivFields {V E : Type*} (u v : E → V) (b : E → Bool) :
    constraintSubmodule u v b ≃ ConstantZModFields u v b := Equiv.refl _

/-- Evaluation of the difference across one distinguished edge. -/
def constraintDifference {V E : Type*} (u v : E → V) (b : E → Bool) (e : E) :
    constraintSubmodule u v b →ₗ[ZMod 2] ZMod 2 where
  toFun σ := σ.1 (u e) - σ.1 (v e)
  map_add' σ τ := by
    change (σ.1 + τ.1) (u e) - (σ.1 + τ.1) (v e) = _
    simp only [Pi.add_apply]
    abel
  map_smul' a σ := by
    change a * σ.1 (u e) - a * σ.1 (v e) =
      a * (σ.1 (u e) - σ.1 (v e))
    rw [mul_sub]

/-- The kernel of the new equality constraint is precisely the updated
constrained carrier. -/
def kernelUpdateFalseEquiv {V E : Type*} [DecidableEq E]
    (u v : E → V) (b : E → Bool) (e : E) (he : b e = true) :
    LinearMap.ker (constraintDifference u v b e) ≃
      ConstantZModFields u v (Function.update b e false) where
  toFun σ := ⟨σ.1.1, by
    intro x hx
    by_cases hxe : x = e
    · subst x
      have hk := LinearMap.mem_ker.mp σ.2
      change σ.1.1 (u e) - σ.1.1 (v e) = 0 at hk
      exact sub_eq_zero.mp hk
    · apply σ.1.2 x
      simpa [Function.update_of_ne hxe] using hx⟩
  invFun σ := ⟨⟨σ.1, by
    intro x hx
    by_cases hxe : x = e
    · subst x
      rw [he] at hx
      contradiction
    · apply σ.2 x
      simp [Function.update_of_ne hxe, hx]⟩, by
      apply LinearMap.mem_ker.mpr
      change σ.1 (u e) - σ.1 (v e) = 0
      rw [sub_eq_zero]
      exact σ.2 e (by simp)⟩
  left_inv σ := rfl
  right_inv σ := rfl

/-- `constantSpinCount` as the cardinality of the public constrained carrier. -/
lemma constantSpinCount_eq_card_fields {V E : Type*} [Fintype E] (u v : E → V) (b : E → Bool) :
    constantSpinCount u v b = Nat.card (ConstantZModFields u v b) := by
  rw [constantSpinCount_eq_card_componentSigns]
  exact (Nat.card_congr (constantZModFieldsEquivComponentSigns u v b)).symm

/-- Adding one closed constraint reduces the compatible-colouring count by at
most a factor two.  This is the rank-one kernel estimate, independent of the
number of vertices and edges. -/
theorem constantSpinCount_le_two_mul_update_false {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq E] (u v : E → V) (b : E → Bool) (e : E) (he : b e = true) :
    constantSpinCount u v b ≤ 2 * constantSpinCount u v (Function.update b e false) := by
  classical
  let _ := Fintype.ofFinite V
  let W := constraintSubmodule u v b
  let F := constraintDifference u v b e
  have hW : constantSpinCount u v b = 2 ^ Module.finrank (ZMod 2) W := by
    calc
      constantSpinCount u v b = Nat.card (ConstantZModFields u v b) :=
        constantSpinCount_eq_card_fields u v b
      _ = Fintype.card (ConstantZModFields u v b) := Nat.card_eq_fintype_card
      _ = Fintype.card W := Fintype.card_congr (constraintSubmoduleEquivFields u v b)
      _ = _ := by simpa only [ZMod.card] using
        (Module.card_eq_pow_finrank (K := ZMod 2) (V := W))
  have hK : constantSpinCount u v (Function.update b e false) =
      2 ^ Module.finrank (ZMod 2) F.ker := by
    calc
      constantSpinCount u v (Function.update b e false) =
          Nat.card (ConstantZModFields u v (Function.update b e false)) :=
        constantSpinCount_eq_card_fields u v _
      _ = Fintype.card (ConstantZModFields u v (Function.update b e false)) :=
        Nat.card_eq_fintype_card
      _ = Fintype.card F.ker := Fintype.card_congr (kernelUpdateFalseEquiv u v b e he).symm
      _ = _ := by simpa only [ZMod.card] using
        (Module.card_eq_pow_finrank (K := ZMod 2) (V := F.ker))
  have hRcard : Nat.card F.range ≤ 2 := by
    have h := Nat.card_le_card_of_injective
      (fun x : F.range => (x : ZMod 2)) Subtype.val_injective
    simpa [Nat.card_eq_fintype_card, ZMod.card] using h
  have hR : 2 ^ Module.finrank (ZMod 2) F.range ≤ 2 := by
    have hcard : Fintype.card F.range = 2 ^ Module.finrank (ZMod 2) F.range := by
      simpa only [ZMod.card] using
        (Module.card_eq_pow_finrank (K := ZMod 2) (V := F.range))
    rw [← hcard, ← Nat.card_eq_fintype_card]
    exact hRcard
  have hrank := LinearMap.finrank_range_add_finrank_ker F
  rw [hW, hK, ← hrank, pow_add]
  exact Nat.mul_le_mul_right _ hR

/-- Updating the distinguished coordinate gives a two-to-one parametrization
of Boolean fields by a Boolean and a field closed at that coordinate. -/
def boolUpdateEquiv {E : Type*} [DecidableEq E] (e : E) :
    (Bool × {b : E → Bool // b e = false}) ≃ (E → Bool) where
  toFun x := Function.update x.2.1 e x.1
  invFun b := (b e, ⟨Function.update b e false, by simp⟩)
  left_inv x := by
    apply Prod.ext
    · simp
    · apply Subtype.ext
      funext y
      by_cases hy : y = e
      · subst y
        simpa using x.2.2
      · simp [Function.update_of_ne hy]
  right_inv b := by
    funext y
    by_cases hy : y = e
    · subst y
      simp
    · simp [Function.update_of_ne hy]

/-- The edge product away from a distinguished coordinate. -/
noncomputable def restEdgeProduct {E : Type*} [Fintype E] [DecidableEq E]
    (a : E → ℝ) (b : E → Bool) (e : E) : ℝ :=
  ∏ x ∈ Finset.univ.erase e, isingEdgeFactor (a x) (b x)

lemma restEdgeProduct_update {E : Type*} [Fintype E] [DecidableEq E]
    (a : E → ℝ) (b : E → Bool) (e : E) (t : Bool) :
    restEdgeProduct a (Function.update b e t) e =
      restEdgeProduct a b e := by
  classical
  unfold restEdgeProduct
  apply Finset.prod_congr rfl
  intro x hx
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

lemma dualIsingWeight_update {V E : Type*} [Fintype E] [DecidableEq E]
    (u v : E → V) (a : E → ℝ) (b : E → Bool) (e : E) (t : ℝ)
    (s : Bool) :
    dualIsingWeight u v (Function.update a e t) (Function.update b e s) =
      isingEdgeFactor t s * (constantSpinCount u v (Function.update b e s) : ℝ) *
        restEdgeProduct a b e := by
  classical
  unfold dualIsingWeight restEdgeProduct
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
  have hprod : isingEdgeFactor (Function.update a e t e) (Function.update b e s e) *
      (∏ x ∈ Finset.univ.erase e,
        isingEdgeFactor (Function.update a e t x) (Function.update b e s x)) =
      isingEdgeFactor t s * ∏ x ∈ Finset.univ.erase e, isingEdgeFactor (a x) (b x) := by
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro x hx
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  change (constantSpinCount u v (Function.update b e s) : ℝ) * _ = _
  rw [hprod]
  ring

lemma isingEdgeFactor_nonneg_of_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ isingEdgeFactor p b := by
  cases b <;> simp [isingEdgeFactor, hp0, hp1]

lemma restEdgeProduct_nonneg {E : Type*} [Fintype E] [DecidableEq E]
    {a : E → ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (b : E → Bool) (e : E) :
    0 ≤ restEdgeProduct a b e := by
  unfold restEdgeProduct
  exact Finset.prod_nonneg fun x _ => isingEdgeFactor_nonneg_of_mem (ha0 x) (ha1 x) _

/-- The sharp domain-independent local comparison: setting one coupling to
zero reduces the Ising partition sum by at most a factor two. -/
theorem isingPartition_le_two_mul_update_zero {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V)
    {a : E → ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (e : E) :
    isingPartition u v a ≤
      2 * isingPartition u v (Function.update a e 0) := by
  classical
  rw [isingPartition_eq_sum_dualIsingWeight, isingPartition_eq_sum_dualIsingWeight]
  let eu := boolUpdateEquiv e
  rw [← Equiv.sum_comp eu (dualIsingWeight u v a),
    ← Equiv.sum_comp eu (dualIsingWeight u v (Function.update a e 0))]
  simp only [eu, boolUpdateEquiv]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _hb
  change dualIsingWeight u v a (Function.update b.1 e true) +
      dualIsingWeight u v a (Function.update b.1 e false) ≤
    2 * (dualIsingWeight u v (Function.update a e 0) (Function.update b.1 e true) +
      dualIsingWeight u v (Function.update a e 0) (Function.update b.1 e false))
  have htruezero : dualIsingWeight u v (Function.update a e 0)
      (Function.update b.1 e true) = 0 := by
    rw [dualIsingWeight_update]
    simp [isingEdgeFactor]
  rw [htruezero, zero_add,
    add_comm (dualIsingWeight u v a (Function.update b.1 e true))]
  have hAfalse := dualIsingWeight_update u v a b.1 e
      (a e) false
  have hAtrue := dualIsingWeight_update u v a b.1 e
      (a e) true
  have hZfalse := dualIsingWeight_update u v a b.1 e 0 false
  have ha : Function.update a e (a e) = a := Function.update_eq_self _ _
  have hb : Function.update b.1 e false = b.1 := Function.update_eq_self_iff.mpr b.2.symm
  simp only [ha, hb] at hAfalse hAtrue hZfalse
  have hcount : (constantSpinCount u v (Function.update b.1 e true) : ℝ) ≤
      2 * (constantSpinCount u v b.1 : ℝ) := by
    have h := constantSpinCount_le_two_mul_update_false u v
      (Function.update b.1 e true) e (by simp)
    simp only [Function.update_idem, hb] at h
    exact_mod_cast h
  have hx : 0 ≤ (constantSpinCount u v b.1 : ℝ) := Nat.cast_nonneg _
  have hP : 0 ≤ restEdgeProduct a b.1 e :=
    restEdgeProduct_nonneg ha0 ha1 b.1 e
  have hmain : (1 - a e) * (constantSpinCount u v b.1 : ℝ) +
      a e * (constantSpinCount u v (Function.update b.1 e true) : ℝ) ≤
        2 * (constantSpinCount u v b.1 : ℝ) := by
    have hfactor : 0 ≤ (1 - a e) * (constantSpinCount u v b.1 : ℝ) +
        a e * (2 * (constantSpinCount u v b.1 : ℝ) -
          (constantSpinCount u v (Function.update b.1 e true) : ℝ)) := by
      apply add_nonneg
      · exact mul_nonneg (sub_nonneg.mpr (ha1 e)) hx
      · exact mul_nonneg (ha0 e) (by linarith)
    nlinarith
  rw [hb]
  calc
    dualIsingWeight u v a b.1 +
        dualIsingWeight u v a (Function.update b.1 e true) =
      ((1 - a e) * (constantSpinCount u v b.1 : ℝ) +
        a e * (constantSpinCount u v (Function.update b.1 e true) : ℝ)) *
          restEdgeProduct a b.1 e := by
        rw [hAfalse, hAtrue]
        simp only [isingEdgeFactor, Bool.false_eq_true, ↓reduceIte]
        ring
    _ ≤ (2 * (constantSpinCount u v b.1 : ℝ)) * restEdgeProduct a b.1 e :=
      mul_le_mul_of_nonneg_right hmain hP
    _ = 2 * dualIsingWeight u v (Function.update a e 0) b.1 := by
      rw [hZfalse]
      simp only [isingEdgeFactor, Bool.false_eq_true, ↓reduceIte, sub_zero]
      ring

/-- Many-coordinate comparison using the two alternatives encountered when a
signed coupling is lowered: either it is already zero on the target, or it
increases to the target. -/
theorem isingPartition_le_two_pow_card_mul_of_changes {V E : Type*} [Fintype V]
    [Fintype E] [DecidableEq V] [DecidableEq E] (u v : E → V)
    {a b : E → ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (S : Finset E) (hout : ∀ e ∉ S, a e = b e)
    (hchange : ∀ e ∈ S, b e = 0 ∨ a e ≤ b e) :
    isingPartition u v a ≤ (2 : ℝ) ^ S.card * isingPartition u v b := by
  classical
  induction S using Finset.induction_on generalizing a with
  | empty =>
      have hab : a = b := by
        funext e
        exact hout e (by simp)
      simp [hab]
  | @insert e S heS ih =>
      let a' := Function.update a e (b e)
      have ha'0 : 0 ≤ a' := by
        intro x
        by_cases hx : x = e
        · subst x
          simpa [a'] using hb0 e
        · simpa [a', Function.update_of_ne hx] using ha0 x
      have ha'1 : a' ≤ 1 := by
        intro x
        by_cases hx : x = e
        · subst x
          simpa [a'] using hb1 e
        · simpa [a', Function.update_of_ne hx] using ha1 x
      have hout' : ∀ x ∉ S, a' x = b x := by
        intro x hx
        by_cases hxe : x = e
        · subst x
          simp [a']
        · rw [show a' x = a x from by simp [a', Function.update_of_ne hxe]]
          apply hout x
          simp [hx, hxe]
      have hchange' : ∀ x ∈ S, b x = 0 ∨ a' x ≤ b x := by
        intro x hx
        have hxe : x ≠ e := by
          intro h
          subst x
          exact heS hx
        rw [show a' x = a x from by simp [a', Function.update_of_ne hxe]]
        apply hchange x
        simp [hx]
      have hind := ih ha'0 ha'1 hout' hchange'
      have hstep : isingPartition u v a ≤ 2 * isingPartition u v a' := by
        rcases hchange e (Finset.mem_insert_self _ _) with hb | hab
        · have hz := isingPartition_le_two_mul_update_zero u v ha0 ha1 e
          simpa only [a', hb] using hz
        · have hmono : isingPartition u v a ≤ isingPartition u v a' := by
            apply isingPartition_le_of_le u v ha0
            intro x
            by_cases hx : x = e
            · subst x
              simpa only [a', Function.update_self] using hab
            · simp [a', Function.update_of_ne hx]
          have hpos : 0 ≤ isingPartition u v a' := (isingPartition_pos u v ha'0).le
          nlinarith
      have hpos : 0 ≤ isingPartition u v b := (isingPartition_pos u v hb0).le
      calc
        isingPartition u v a ≤ 2 * isingPartition u v a' := hstep
        _ ≤ 2 * ((2 : ℝ) ^ S.card * isingPartition u v b) :=
          mul_le_mul_of_nonneg_left hind (by norm_num)
        _ = (2 : ℝ) ^ (insert e S).card * isingPartition u v b := by
          rw [Finset.card_insert_of_notMem heS, pow_succ]
          ring

/-- Set one even spin to its negative (`false`) value. -/
def lowerOne {L : ℕ} (u : Vertex L) (σ : Vertex L → Bool) : Vertex L → Bool :=
  Function.update σ u false

lemma lowerOne_le {L : ℕ} (u : Vertex L) (σ : Vertex L → Bool) :
    lowerOne u σ ≤ σ := by
  intro x
  by_cases hx : x = u
  · subst x
    simp [lowerOne]
  · simp [lowerOne, Function.update_of_ne hx]

lemma lowerOne_apply_of_ne {L : ℕ} {σ : Vertex L → Bool} {u x : Vertex L}
    (hx : x ≠ u) : lowerOne u σ x = σ x := by
  simp [lowerOne, Function.update_of_ne hx]

/-- The four square indices whose even diagonal can contain a given vertex. -/
noncomputable def incidentSquareIndices {L : ℕ} [NeZero L] (u : Vertex L) :
    Finset (Vertex L) := by
  classical
  let x := vertexRep L u
  exact {vertexMod L x, vertexMod L (x - (1, 1)),
    vertexMod L (x - (1, 0)), vertexMod L (x - (0, 1))}

lemma incidentSquareIndices_card_le {L : ℕ} [NeZero L] (u : Vertex L) :
    (incidentSquareIndices u).card ≤ 4 := by
  classical
  exact Finset.card_le_four

lemma mem_incidentSquareIndices_of_endpoint {L : ℕ} [NeZero L]
    {u q : Vertex L} (hmem :
      u = (spinEvenEndpoints L q).1 ∨ u = (spinEvenEndpoints L q).2) :
    q ∈ incidentSquareIndices u := by
  classical
  let x := vertexRep L u
  have hx : vertexMod L x = u := vertexMod_vertexRep L u
  have hrep : vertexMod L (vertexRep L q) = q := vertexMod_vertexRep L q
  by_cases hy : EvenFace (vertexRep L q)
  · simp only [spinEvenEndpoints, evenDiagonal, if_pos hy] at hmem
    rcases hmem with hmem | hmem
    · have hq : vertexMod L x = q := hx.trans (hmem.trans hrep)
      rw [← hq]
      simp [incidentSquareIndices, x]
    · have hq : vertexMod L (x - (1, 1)) = q := by
        calc
          vertexMod L (x - (1, 1)) = u - vertexMod L (1, 1) := by
            rw [vertexMod_sub, hx]
          _ = vertexMod L (vertexRep L q + (1, 1)) - vertexMod L (1, 1) := by rw [← hmem]
          _ = vertexMod L (vertexRep L q) := by
            rw [vertexMod_add, add_sub_cancel_right]
          _ = q := hrep
      rw [← hq]
      simp [incidentSquareIndices, x]
  · simp only [spinEvenEndpoints, evenDiagonal, if_neg hy] at hmem
    rcases hmem with hmem | hmem
    · have hq : vertexMod L (x - (1, 0)) = q := by
        calc
          vertexMod L (x - (1, 0)) = u - vertexMod L (1, 0) := by
            rw [vertexMod_sub, hx]
          _ = vertexMod L (vertexRep L q + (1, 0)) - vertexMod L (1, 0) := by rw [← hmem]
          _ = vertexMod L (vertexRep L q) := by
            rw [vertexMod_add, add_sub_cancel_right]
          _ = q := hrep
      rw [← hq]
      simp [incidentSquareIndices, x]
    · have hq : vertexMod L (x - (0, 1)) = q := by
        calc
          vertexMod L (x - (0, 1)) = u - vertexMod L (0, 1) := by
            rw [vertexMod_sub, hx]
          _ = vertexMod L (vertexRep L q + (0, 1)) - vertexMod L (0, 1) := by rw [← hmem]
          _ = vertexMod L (vertexRep L q) := by
            rw [vertexMod_add, add_sub_cancel_right]
          _ = q := hrep
      rw [← hq]
      simp [incidentSquareIndices, x]

lemma spinEvenEndpoints_ne_of_notMem_incident {L : ℕ} [NeZero L]
    {u q : Vertex L} (hq : q ∉ incidentSquareIndices u) :
    (spinEvenEndpoints L q).1 ≠ u ∧ (spinEvenEndpoints L q).2 ≠ u := by
  constructor
  · intro he
    exact hq (mem_incidentSquareIndices_of_endpoint (Or.inl he.symm))
  · intro he
    exact hq (mem_incidentSquareIndices_of_endpoint (Or.inr he.symm))

lemma mem_spinEvenAgreements_lowerOne_iff_of_notMem_incident {L : ℕ} [NeZero L]
    {u q : Vertex L} (σ : Vertex L → Bool) (hq : q ∉ incidentSquareIndices u) :
    q ∈ spinEvenAgreements (lowerOne u σ) ↔ q ∈ spinEvenAgreements σ := by
  classical
  have he := spinEvenEndpoints_ne_of_notMem_incident hq
  simp only [spinEvenAgreements, Finset.mem_filter, Finset.mem_univ, true_and]
  change (lowerOne u σ (spinEvenEndpoints L q).1 =
      lowerOne u σ (spinEvenEndpoints L q).2) ↔
    σ (spinEvenEndpoints L q).1 = σ (spinEvenEndpoints L q).2
  rw [lowerOne_apply_of_ne he.1, lowerOne_apply_of_ne he.2]

lemma spinEvenAgreements_lowerOne_subset_union {L : ℕ} [NeZero L]
    (u : Vertex L) (σ : Vertex L → Bool) :
    spinEvenAgreements σ ⊆
      spinEvenAgreements (lowerOne u σ) ∪ incidentSquareIndices u := by
  classical
  intro q hq
  by_cases hqL : q ∈ spinEvenAgreements (lowerOne u σ)
  · exact Finset.mem_union_left _ hqL
  · apply Finset.mem_union_right
    by_contra hqI
    exact hqL ((mem_spinEvenAgreements_lowerOne_iff_of_notMem_incident σ hqI).mpr hq)

lemma card_spinEvenAgreements_lowerOne_le {L : ℕ} [NeZero L]
    (u : Vertex L) (σ : Vertex L → Bool) :
    (spinEvenAgreements σ).card ≤
      (spinEvenAgreements (lowerOne u σ)).card + (incidentSquareIndices u).card := by
  classical
  calc
    (spinEvenAgreements σ).card ≤
        (spinEvenAgreements (lowerOne u σ) ∪ incidentSquareIndices u).card :=
      Finset.card_le_card (spinEvenAgreements_lowerOne_subset_union u σ)
    _ ≤ _ := Finset.card_union_le _ _

lemma card_spinEvenAgreements_lowerOne_le_add_four {L : ℕ} [NeZero L]
    (u : Vertex L) (σ : Vertex L → Bool) :
    (spinEvenAgreements σ).card ≤
      (spinEvenAgreements (lowerOne u σ)).card + 4 := by
  exact (card_spinEvenAgreements_lowerOne_le u σ).trans
    (Nat.add_le_add_left (incidentSquareIndices_card_le u) _)

lemma torusSignedCoupling_eq_empty_of_notMem {L : ℕ} [NeZero L]
    (s : Bool) {Q Qs : Finset (Vertex L)} {q : Vertex L}
    (hqQ : q ∉ Q) (hqQs : q ∉ Qs) (r : ℝ) (σ : Vertex L → Bool) :
    torusSignedCoupling s Q Qs r σ q =
      if σ (spinEvenEndpoints L q).1 = s ∧ σ (spinEvenEndpoints L q).2 = s then r else 0 := by
  calc
    torusSignedCoupling s Q Qs r σ q = torusSignedCoupling s ∅ ∅ r σ q := by
      simp [torusSignedCoupling, hqQ, hqQs]
    _ = _ := torusSignedCoupling_empty s r σ q

lemma torusSignedCoupling_lowerOne_apply_of_notMem_incident {L : ℕ} [NeZero L]
    {u q : Vertex L} (s : Bool) (Q Qs : Finset (Vertex L)) (r : ℝ)
    (σ : Vertex L → Bool) (hq : q ∉ incidentSquareIndices u) :
    torusSignedCoupling s Q Qs r (lowerOne u σ) q = torusSignedCoupling s Q Qs r σ q := by
  have he := spinEvenEndpoints_ne_of_notMem_incident hq
  unfold torusSignedCoupling
  have he1 : vertexMod L (evenDiagonal (vertexRep L q)).1 ≠ u := by
    simpa only [spinEvenEndpoints] using he.1
  have he2 : vertexMod L (evenDiagonal (vertexRep L q)).2 ≠ u := by
    simpa only [spinEvenEndpoints] using he.2
  rw [lowerOne_apply_of_ne he1, lowerOne_apply_of_ne he2]

lemma torusSignedCoupling_true_lowerOne_changes {L : ℕ} [NeZero L]
    (Q Qs : Finset (Vertex L)) {r : ℝ} (hr : 0 ≤ r)
    (u : Vertex L) (σ : Vertex L → Bool) (q : Vertex L) :
    torusSignedCoupling true Q Qs r (lowerOne u σ) q = 0 ∨
      torusSignedCoupling true Q Qs r σ q ≤
        torusSignedCoupling true Q Qs r (lowerOne u σ) q := by
  by_cases hqQs : q ∈ Qs
  · right
    simp [torusSignedCoupling, hqQs]
  by_cases hqQ : q ∈ Q
  · left
    simp [torusSignedCoupling, hqQ, hqQs]
  rw [torusSignedCoupling_eq_empty_of_notMem true hqQ hqQs,
    torusSignedCoupling_eq_empty_of_notMem true hqQ hqQs]
  by_cases hb : (if lowerOne u σ (spinEvenEndpoints L q).1 = true ∧
      lowerOne u σ (spinEvenEndpoints L q).2 = true then r else 0) = 0
  · exact Or.inl hb
  · right
    cases h1 : σ (spinEvenEndpoints L q).1 <;>
      cases h2 : σ (spinEvenEndpoints L q).2 <;>
      cases g1 : lowerOne u σ (spinEvenEndpoints L q).1 <;>
      cases g2 : lowerOne u σ (spinEvenEndpoints L q).2 <;>
      simp_all


/-- The negative signed partition function increases after lowering spins. -/
lemma torusSignedIsingPartition_false_le_lowerOne {L : ℕ} [NeZero L]
    (hL : Even L) (Q Qminus : Finset (Vertex L)) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (u : Vertex L) (σ : Vertex L → Bool) :
    torusSignedIsingPartition hL false Q Qminus r σ ≤
      torusSignedIsingPartition hL false Q Qminus r (lowerOne u σ) := by
  let uo := fun x => (torusOddDiagonal hL x).1
  let vo := fun x => (torusOddDiagonal hL x).2
  have ha0 : 0 ≤ torusSignedCoupling false Q Qminus r σ :=
    (torusSignedCoupling_mem_Icc false Q Qminus r ⟨hr, hr1⟩ σ).1
  have hmono : torusSignedCoupling false Q Qminus r σ ≤
      torusSignedCoupling false Q Qminus r (lowerOne u σ) :=
    torusMinusCoupling_antitone Q Qminus hr (lowerOne_le u σ)
  exact isingPartition_le_of_le uo vo ha0 hmono

/-- The positive signed partition function has a four-edge local ratio after
lowering one even spin. -/
lemma torusSignedIsingPartition_true_le_sixteen_mul_lowerOne {L : ℕ} [NeZero L]
    (hL : Even L) (Q Qplus : Finset (Vertex L)) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (u : Vertex L) (σ : Vertex L → Bool) :
    torusSignedIsingPartition hL true Q Qplus r σ ≤
      16 * torusSignedIsingPartition hL true Q Qplus r (lowerOne u σ) := by
  let uo := fun x => (torusOddDiagonal hL x).1
  let vo := fun x => (torusOddDiagonal hL x).2
  let a := torusSignedCoupling true Q Qplus r σ
  let d := torusSignedCoupling true Q Qplus r (lowerOne u σ)
  have ha0 : 0 ≤ a := (torusSignedCoupling_mem_Icc true Q Qplus r ⟨hr, hr1⟩ σ).1
  have ha1 : a ≤ 1 := (torusSignedCoupling_mem_Icc true Q Qplus r ⟨hr, hr1⟩ σ).2
  have hd0 : 0 ≤ d :=
    (torusSignedCoupling_mem_Icc true Q Qplus r ⟨hr, hr1⟩ (lowerOne u σ)).1
  have hd1 : d ≤ 1 :=
    (torusSignedCoupling_mem_Icc true Q Qplus r ⟨hr, hr1⟩ (lowerOne u σ)).2
  have hout : ∀ q ∉ incidentSquareIndices u, a q = d q := by
    intro q hq
    exact (torusSignedCoupling_lowerOne_apply_of_notMem_incident true Q Qplus r σ hq).symm
  have hchange : ∀ q ∈ incidentSquareIndices u, d q = 0 ∨ a q ≤ d q := by
    intro q _hq
    exact torusSignedCoupling_true_lowerOne_changes Q Qplus hr u σ q
  have hmain := isingPartition_le_two_pow_card_mul_of_changes uo vo
    ha0 ha1 hd0 hd1 (incidentSquareIndices u) hout hchange
  have hcard : (2 : ℝ) ^ (incidentSquareIndices u).card *
        isingPartition uo vo d ≤ 16 * isingPartition uo vo d := by
    have hp : (2 : ℝ) ^ (incidentSquareIndices u).card ≤ (2 : ℝ) ^ 4 := by
      exact pow_le_pow_right₀ (by norm_num) (incidentSquareIndices_card_le u)
    have hpos : 0 ≤ isingPartition uo vo d := (isingPartition_pos uo vo hd0).le
    norm_num at hp ⊢
    exact mul_le_mul_of_nonneg_right hp hpos
  exact hmain.trans hcard

/-- One-step finite energy on the actual factorized even-spin weight.  The
constant is independent of the torus period and the reveal. -/
theorem torusFactorizedEvenSpinWeight_le_mul_lowerOne {L : ℕ} [NeZero L]
    (hL : Even L) {c : ℝ} (hc : 1 ≤ c) (R Q Qplus Qminus : Finset (Vertex L))
    (ξ σ : Vertex L → Bool) {u : Vertex L} (hu : u ∉ R) :
    torusFactorizedEvenSpinWeight hL c R Q Qplus Qminus ξ σ ≤
      (16 * c ^ 4) * torusFactorizedEvenSpinWeight hL c R Q Qplus Qminus ξ
        (lowerOne u σ) := by
  classical
  by_cases hfix : ∀ x ∈ R, σ x = ξ x
  · have hfixL : ∀ x ∈ R, lowerOne u σ x = ξ x := by
      intro x hx
      have hxu : x ≠ u := by
        intro hxu
        subst x
        exact hu hx
      rw [lowerOne_apply_of_ne hxu]
      exact hfix x hx
    simp only [torusFactorizedEvenSpinWeight, if_pos hfix, if_pos hfixL]
    have hA : c ^ (spinEvenAgreements σ).card ≤
        c ^ 4 * c ^ (spinEvenAgreements (lowerOne u σ)).card := by
      calc
        c ^ (spinEvenAgreements σ).card ≤
            c ^ ((spinEvenAgreements (lowerOne u σ)).card + 4) :=
          pow_le_pow_right₀ hc (card_spinEvenAgreements_lowerOne_le_add_four u σ)
        _ = c ^ 4 * c ^ (spinEvenAgreements (lowerOne u σ)).card := by
          rw [pow_add]
          ring
    have hr : (0 : ℝ) ≤ c⁻¹ := inv_nonneg.mpr (zero_le_one.trans hc)
    have hr1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
    have hP := torusSignedIsingPartition_true_le_sixteen_mul_lowerOne
      hL Q Qplus hr hr1 u σ
    have hM := torusSignedIsingPartition_false_le_lowerOne hL Q Qminus hr hr1 u σ
    have hP0 : 0 ≤ torusSignedIsingPartition hL true Q Qplus c⁻¹ (lowerOne u σ) :=
      (isingPartition_pos _ _ (torusSignedCoupling_mem_Icc true Q Qplus c⁻¹
        ⟨hr, hr1⟩ (lowerOne u σ)).1).le
    have hM0 : 0 ≤ torusSignedIsingPartition hL false Q Qminus c⁻¹ σ :=
      (isingPartition_pos _ _ (torusSignedCoupling_mem_Icc false Q Qminus c⁻¹
        ⟨hr, hr1⟩ σ).1).le
    have hprod : torusSignedIsingPartition hL true Q Qplus c⁻¹ σ *
          torusSignedIsingPartition hL false Q Qminus c⁻¹ σ ≤
        (16 * torusSignedIsingPartition hL true Q Qplus c⁻¹ (lowerOne u σ)) *
          torusSignedIsingPartition hL false Q Qminus c⁻¹ (lowerOne u σ) := by
      exact mul_le_mul hP hM hM0 (by positivity)
    have hAp0 : 0 ≤ c ^ 4 * c ^ (spinEvenAgreements (lowerOne u σ)).card := by
      positivity
    have hleft0 : 0 ≤ torusSignedIsingPartition hL true Q Qplus c⁻¹ σ *
        torusSignedIsingPartition hL false Q Qminus c⁻¹ σ :=
      mul_nonneg (isingPartition_pos _ _ (torusSignedCoupling_mem_Icc true Q Qplus c⁻¹
        ⟨hr, hr1⟩ σ).1).le hM0
    calc
      c ^ (spinEvenAgreements σ).card * torusSignedIsingPartition hL true Q Qplus c⁻¹ σ *
          torusSignedIsingPartition hL false Q Qminus c⁻¹ σ ≤
        (c ^ 4 * c ^ (spinEvenAgreements (lowerOne u σ)).card) *
          (torusSignedIsingPartition hL true Q Qplus c⁻¹ σ *
            torusSignedIsingPartition hL false Q Qminus c⁻¹ σ) :=
          by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hA hleft0
      _ ≤ (c ^ 4 * c ^ (spinEvenAgreements (lowerOne u σ)).card) *
          ((16 * torusSignedIsingPartition hL true Q Qplus c⁻¹ (lowerOne u σ)) *
            torusSignedIsingPartition hL false Q Qminus c⁻¹ (lowerOne u σ)) :=
          mul_le_mul_of_nonneg_left hprod hAp0
      _ = (16 * c ^ 4) * (c ^ (spinEvenAgreements (lowerOne u σ)).card *
          torusSignedIsingPartition hL true Q Qplus c⁻¹ (lowerOne u σ) *
            torusSignedIsingPartition hL false Q Qminus c⁻¹ (lowerOne u σ)) := by ring
  · have hfixL : ¬∀ x ∈ R, lowerOne u σ x = ξ x := by
      intro h
      apply hfix
      intro x hx
      have hxu : x ≠ u := by
        intro hxu
        subst x
        exact hu hx
      have hval := h x hx
      rw [lowerOne_apply_of_ne hxu] at hval
      exact hval
    unfold torusFactorizedEvenSpinWeight
    rw [if_neg hfix, if_neg hfixL]
    simp

/-- The same comparison on the actual complete signed-edge fibre. -/
theorem fibreMass_torusSignedJointWeight_le_mul_lowerOne {L : ℕ} [NeZero L]
    (hL : Even L) {c : ℝ} (hc : 1 ≤ c) (R Q Qplus Qminus : Finset (Vertex L))
    (ξ σ : Vertex L → Bool) {u : Vertex L} (hu : u ∉ R) :
    fibreMass (torusSignedJointWeight hL c R Q Qplus Qminus ξ) σ ≤
      (16 * c ^ 4) * fibreMass (torusSignedJointWeight hL c R Q Qplus Qminus ξ)
        (lowerOne u σ) := by
  simpa only [fibreMass_torusSignedJointWeight] using
    torusFactorizedEvenSpinWeight_le_mul_lowerOne hL hc R Q Qplus Qminus ξ σ hu

/-- Set every spin in a finite set negative, retaining all other spins. -/
def lowerSet {L : ℕ} (S : Finset (Vertex L)) (σ : Vertex L → Bool) : Vertex L → Bool :=
  fun x => if x ∈ S then false else σ x

@[simp] lemma lowerSet_empty {L : ℕ} (σ : Vertex L → Bool) : lowerSet ∅ σ = σ := by
  funext x
  simp [lowerSet]

lemma lowerSet_insert {L : ℕ} (S : Finset (Vertex L)) (u : Vertex L)
    (σ : Vertex L → Bool) :
    lowerSet (insert u S) σ = lowerOne u (lowerSet S σ) := by
  classical
  funext x
  by_cases hx : x = u
  · subst x
    simp [lowerSet, lowerOne]
  · by_cases hxS : x ∈ S
    · simp [lowerSet, lowerOne, hx, hxS]
    · simp [lowerSet, lowerOne, hx, hxS]

lemma lowerSet_singleton {L : ℕ} (u : Vertex L) (σ : Vertex L → Bool) :
    lowerSet {u} σ = lowerOne u σ := by
  rw [show ({u} : Finset (Vertex L)) = insert u ∅ from rfl, lowerSet_insert, lowerSet_empty]

lemma lowerSet_mem_negativeSet {L : ℕ} (S : Finset (Vertex L)) (σ : Vertex L → Bool) :
    ∀ x ∈ S, lowerSet S σ x = false := by
  intro x hx
  simp [lowerSet, hx]

lemma lowerSet_idempotent {L : ℕ} (S : Finset (Vertex L)) (σ : Vertex L → Bool) :
    lowerSet S (lowerSet S σ) = lowerSet S σ := by
  classical
  funext x
  by_cases hx : x ∈ S <;> simp [lowerSet, hx]

lemma fibreMass_le_mul_lowerSet {L : ℕ} [NeZero L]
    (hL : Even L) {c : ℝ} (hc : 1 ≤ c) (R Q Qplus Qminus : Finset (Vertex L))
    (ξ σ : Vertex L → Bool) (S : Finset (Vertex L)) (hSR : ∀ x ∈ S, x ∉ R) :
    fibreMass (torusSignedJointWeight hL c R Q Qplus Qminus ξ) σ ≤
      (16 * c ^ 4) ^ S.card * fibreMass (torusSignedJointWeight hL c R Q Qplus Qminus ξ)
        (lowerSet S σ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert u S huS ih =>
      have huR : u ∉ R := hSR u (Finset.mem_insert_self _ _)
      have hSR' : ∀ x ∈ S, x ∉ R := by
        intro x hx
        exact hSR x (Finset.mem_insert_of_mem hx)
      have hstep := fibreMass_torusSignedJointWeight_le_mul_lowerOne
        hL hc R Q Qplus Qminus ξ (lowerSet S σ) huR
      have hind := ih hSR'
      have hfactor : 0 ≤ (16 * c ^ 4 : ℝ) := by positivity
      calc
        fibreMass (torusSignedJointWeight hL c R Q Qplus Qminus ξ) σ ≤
            (16 * c ^ 4) ^ S.card * fibreMass
              (torusSignedJointWeight hL c R Q Qplus Qminus ξ) (lowerSet S σ) := hind
        _ ≤ (16 * c ^ 4) ^ S.card * ((16 * c ^ 4) * fibreMass
              (torusSignedJointWeight hL c R Q Qplus Qminus ξ)
                (lowerOne u (lowerSet S σ))) := by
          exact mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (16 * c ^ 4) ^ (insert u S).card * fibreMass
              (torusSignedJointWeight hL c R Q Qplus Qminus ξ)
                (lowerSet (insert u S) σ) := by
          rw [lowerSet_insert, Finset.card_insert_of_notMem huS, pow_succ]
          ring

/-- The spins on a finite set are all negative. -/
def negativeSetEvent {α : Type*} (S : Finset α) : Set (α → Bool) :=
  {σ | ∀ x ∈ S, σ x = false}

/-- A weighted event bound from any comparison with the lowered fields.  The
second power of two accounts for the at-most-binary unrecorded spins in each
lowering fibre. -/
theorem total_le_mul_negativeSet_of_lowerSet {α : Type*} [Fintype α] [DecidableEq α]
    (lower : (Finset α → (α → Bool) → α → Bool))
    (hmem : ∀ S σ x, x ∈ S → lower S σ x = false)
    (hout : ∀ S σ x, x ∉ S → lower S σ x = σ x)
    {A : (α → Bool) → ℝ} (hA : 0 ≤ A) {C : ℝ} (hC : 0 ≤ C)
    (S : Finset α) (hcomp : ∀ σ, A σ ≤ C * A (lower S σ)) :
    (∑ σ, A σ) ≤ C * (2 : ℝ) ^ S.card *
      ∑ σ, (negativeSetEvent S).indicator A σ := by
  classical
  have hfirst : (∑ σ, A σ) ≤ C * ∑ σ, A (lower S σ) := by
    calc
      (∑ σ, A σ) ≤ ∑ σ, C * A (lower S σ) :=
        Finset.sum_le_sum fun σ _ => hcomp σ
      _ = C * ∑ σ, A (lower S σ) := by rw [Finset.mul_sum]
  have hcard (j : α → Bool) :
      Fintype.card {σ : α → Bool // lower S σ = j} ≤ 2 ^ S.card := by
    let F : {σ : α → Bool // lower S σ = j} → (S → Bool) :=
      fun σ x => σ.1 x.1
    have hF : Function.Injective F := by
      intro σ τ hστ
      apply Subtype.ext
      funext x
      by_cases hx : x ∈ S
      · exact congrFun hστ ⟨x, hx⟩
      · have hσ := congrFun σ.2 x
        have hτ := congrFun τ.2 x
        have hσx : σ.1 x = j x := by
          rw [hout S σ.1 x hx] at hσ
          exact hσ
        have hτx : τ.1 x = j x := by
          rw [hout S τ.1 x hx] at hτ
          exact hτ
        exact hσx.trans hτx.symm
    calc
      Fintype.card {σ : α → Bool // lower S σ = j} ≤ Fintype.card (S → Bool) :=
        Fintype.card_le_of_injective F hF
      _ = 2 ^ S.card := by simp
  have hsecond : (∑ σ, A (lower S σ)) ≤ (2 : ℝ) ^ S.card *
      ∑ σ, (negativeSetEvent S).indicator A σ := by
    rw [← Fintype.sum_fiberwise (lower S) (fun σ => A (lower S σ))]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _hj
    have hconst (σ : {σ : α → Bool // lower S σ = j}) : A (lower S σ.1) = A j := by
      rw [σ.2]
    simp_rw [hconst]
    rw [Finset.sum_const, nsmul_eq_mul]
    by_cases hj : j ∈ negativeSetEvent S
    · rw [Set.indicator_of_mem hj]
      have hc : ((Fintype.card {σ : α → Bool // lower S σ = j} : ℕ) : ℝ) ≤
          (2 : ℝ) ^ S.card := by
        exact_mod_cast hcard j
      exact mul_le_mul_of_nonneg_right hc (hA j)
    · rw [Set.indicator_of_notMem hj, mul_zero]
      have hempty : IsEmpty {σ : α → Bool // lower S σ = j} := by
        apply isEmpty_iff.mpr
        intro σ
        apply hj
        rw [← σ.2]
        intro x hx
        exact hmem S σ.1 x hx
      let _ := hempty
      simp
  calc
    (∑ σ, A σ) ≤ C * ∑ σ, A (lower S σ) := hfirst
    _ ≤ C * ((2 : ℝ) ^ S.card * ∑ σ, (negativeSetEvent S).indicator A σ) :=
      mul_le_mul_of_nonneg_left hsecond hC
    _ = C * (2 : ℝ) ^ S.card * ∑ σ, (negativeSetEvent S).indicator A σ := by ring

/-- On the projected weight, a non-normalized even-spin fibre has zero mass. -/
lemma fibreMass_projectedTorusSignedJointWeight {L : ℕ} [NeZero L]
    (hL : Even L) (c : ℝ) (R : EvenSpinReveal L)
    (σ : Vertex L → Bool) :
    fibreMass (projectedTorusSignedJointWeight hL c R) σ =
      if evenSpinRepresentative σ = σ then
        fibreMass (torusSignedJointWeight hL c R.spinSupport R.edgeSupport
          R.positiveEdges R.negativeEdges R.spinValue) σ else 0 := by
  classical
  by_cases hσ : evenSpinRepresentative σ = σ
  · simp [fibreMass, fibreMoment, projectedTorusSignedJointWeight, hσ]
  · simp [fibreMass, fibreMoment, projectedTorusSignedJointWeight, hσ]

lemma evenSpinRepresentative_lowerSet {L : ℕ} [NeZero L]
    {S : Finset (Vertex L)} (hS : ∀ x ∈ S, EvenFace (vertexRep L x))
    {σ : Vertex L → Bool} (hσ : evenSpinRepresentative σ = σ) :
    evenSpinRepresentative (lowerSet S σ) = lowerSet S σ := by
  classical
  funext x
  by_cases hx : EvenFace (vertexRep L x)
  · simp [evenSpinRepresentative, hx]
  · have hxS : x ∉ S := by
      intro hm
      exact hx (hS x hm)
    have htrue : σ x = true := by
      have h := congrFun hσ x
      simpa [evenSpinRepresentative, hx] using h
    simp [evenSpinRepresentative, hx, lowerSet, hxS, htrue]

lemma fibreMass_projected_le_mul_lowerSet {L : ℕ} [NeZero L]
    (hL : Even L) {c : ℝ} (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (S : Finset (Vertex L)) (hSR : ∀ x ∈ S, x ∉ R.spinSupport)
    (hSE : ∀ x ∈ S, EvenFace (vertexRep L x)) (σ : Vertex L → Bool) :
    fibreMass (projectedTorusSignedJointWeight hL (c : ℝ) R) σ ≤
      (16 * (c : ℝ) ^ 4) ^ S.card *
        fibreMass (projectedTorusSignedJointWeight hL (c : ℝ) R) (lowerSet S σ) := by
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  rw [fibreMass_projectedTorusSignedJointWeight,
    fibreMass_projectedTorusSignedJointWeight]
  by_cases hσ : evenSpinRepresentative σ = σ
  · rw [if_pos hσ, if_pos (evenSpinRepresentative_lowerSet hSE hσ)]
    exact fibreMass_le_mul_lowerSet hL hc' R.spinSupport R.edgeSupport
      R.positiveEdges R.negativeEdges R.spinValue σ S hSR
  · rw [if_neg hσ]
    by_cases hlow : evenSpinRepresentative (lowerSet S σ) = lowerSet S σ
    · rw [if_pos hlow]
      exact mul_nonneg (by positivity)
        (fibreMass_nonneg (torusSignedJointWeight_nonneg hL hc' R.spinSupport
          R.edgeSupport R.positiveEdges R.negativeEdges R.spinValue) _)
    · simp [hlow]

/-- Exact normalization of a real event mass on the actual projected law. -/
theorem normalizedProjected_measureReal_eq_totalMoment {L : ℕ} [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (A : Set (TorusSignedState L)) :
    (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real A =
      totalMoment (projectedTorusSignedJointWeight hL (c : ℝ) R) (A.indicator 1) /
        totalMass (projectedTorusSignedJointWeight hL (c : ℝ) R) := by
  classical
  let μ := normalizedProjectedTorusSignedPMF L hL c hc R h
  let W := projectedTorusSignedJointWeight hL (c : ℝ) R
  have hmeasure : μ.toMeasure.real A = (μ.toOuterMeasure A).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (Set.toFinite _).measurableSet]
  rw [hmeasure, PMF.toOuterMeasure_apply_fintype]
  have hne (z : TorusSignedState L) (_ : z ∈ (Finset.univ : Finset (TorusSignedState L))) :
      (A.indicator μ z) ≠ ∞ := by
    by_cases hz : z ∈ A <;>
      simp [hz, PMF.apply_ne_top]
  rw [ENNReal.toReal_sum hne]
  dsimp only [μ, W]
  simp only [Set.indicator_apply, apply_ite, normalizedProjected_apply_toReal hL c hc R h,
    ENNReal.toReal_zero]
  rw [totalMoment, totalMass_eq_sum_weight, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _hz
  by_cases hz : z ∈ A <;> simp [hz]

/-- Negative spins on a finite set, lifted to the signed-state carrier. -/
def signedNegativeSetEvent {L : ℕ} (S : Finset (Vertex L)) :
    Set (TorusSignedState L) := {z | z.1 ∈ negativeSetEvent S}

lemma totalMoment_fibre_negativeSetEvent {L : ℕ} [NeZero L]
    (w : TorusSignedState L → ℝ) (S : Finset (Vertex L)) :
    totalMoment w ((signedNegativeSetEvent S).indicator 1) =
      ∑ σ, (negativeSetEvent S).indicator (fun σ => fibreMass w σ) σ := by
  classical
  rw [totalMoment, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _hσ
  by_cases hσ : σ ∈ negativeSetEvent S
  · have hlift : ∀ z : (Vertex L → Bool) × OrderDual (Vertex L → Bool),
        (σ, z) ∈ signedNegativeSetEvent S := by
      intro z
      exact hσ
    rw [Set.indicator_of_mem hσ]
    calc
      (∑ z : (Vertex L → Bool) × OrderDual (Vertex L → Bool),
          w (σ, z) * (signedNegativeSetEvent S).indicator 1 (σ, z)) =
          ∑ z : (Vertex L → Bool) × OrderDual (Vertex L → Bool), w (σ, z) := by
        apply Finset.sum_congr rfl
        intro z _hz
        rw [Set.indicator_of_mem (hlift z)]
        simp only [Pi.one_apply, mul_one]
      _ = fibreMass w σ := by simp [fibreMass, fibreMoment]
  · have hlift : ∀ z : (Vertex L → Bool) × OrderDual (Vertex L → Bool),
        (σ, z) ∉ signedNegativeSetEvent S := by
      intro z
      exact hσ
    rw [Set.indicator_of_notMem hσ]
    calc
      (∑ z : (Vertex L → Bool) × OrderDual (Vertex L → Bool),
          w (σ, z) * (signedNegativeSetEvent S).indicator 1 (σ, z)) = 0 := by
        apply Finset.sum_eq_zero
        intro z _hz
        rw [Set.indicator_of_notMem (hlift z), mul_zero]


/-- The reveal-conditioned projected law gives a scale-independent-per-site
lower bound to any prescribed finite negative-spin event. -/
theorem inv_mul_le_normalizedProjected_measureReal_negativeSetEvent {L : ℕ} [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c) (R : EvenSpinReveal L)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    (S : Finset (Vertex L)) (hSR : ∀ x ∈ S, x ∉ R.spinSupport)
    (hSE : ∀ x ∈ S, EvenFace (vertexRep L x)) :
    ((32 * (c : ℝ) ^ 4) ^ S.card)⁻¹ ≤
      (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
        (signedNegativeSetEvent S) := by
  classical
  let W := projectedTorusSignedJointWeight hL (c : ℝ) R
  let A : (Vertex L → Bool) → ℝ := fun σ => fibreMass W σ
  have hc' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hA : 0 ≤ A := fun σ =>
    fibreMass_nonneg (projectedTorusSignedJointWeight_nonneg hL hc' R) σ
  have hcomp (σ : Vertex L → Bool) : A σ ≤ (16 * (c : ℝ) ^ 4) ^ S.card *
      A (lowerSet S σ) := fibreMass_projected_le_mul_lowerSet hL hc R S hSR hSE σ
  have hmain := total_le_mul_negativeSet_of_lowerSet lowerSet
    (fun S σ x hx => lowerSet_mem_negativeSet S σ x hx)
    (fun S σ x hx => by simp [lowerSet, hx])
    hA (by positivity : (0 : ℝ) ≤ (16 * (c : ℝ) ^ 4) ^ S.card) S hcomp
  have htotal : 0 < totalMass W := totalMass_projectedTorusSignedJointWeight_pos L hL c hc R h
  have hK : 0 < (32 * (c : ℝ) ^ 4) ^ S.card := by positivity
  have htotal' : totalMass W ≤ ((32 * (c : ℝ) ^ 4) ^ S.card) *
      ∑ σ, (negativeSetEvent S).indicator A σ := by
    rw [show (32 * (c : ℝ) ^ 4) ^ S.card =
      (16 * (c : ℝ) ^ 4) ^ S.card * (2 : ℝ) ^ S.card by
        rw [← mul_pow]
        ring]
    exact hmain
  rw [normalizedProjected_measureReal_eq_totalMoment hL c hc R h,
    totalMoment_fibre_negativeSetEvent]
  rw [← one_div ((32 * (c : ℝ) ^ 4) ^ S.card)]
  rw [div_le_div_iff₀ hK htotal]
  simpa only [one_mul, mul_comm] using htotal'

/-- Torus residues of the prescribed observation-circuit vertices. -/
noncomputable def negativeSpinSet {L : ℕ} [NeZero L] (γ : List Lattice) : Finset (Vertex L) := by
  classical
  exact γ.toFinset.image (vertexMod L)

lemma negativeSpinSet_even {L : ℕ} [NeZero L] (hL : Even L) {γ : List Lattice}
    (C : ObservationCircuitShape γ) :
    ∀ x ∈ negativeSpinSet (L := L) γ, EvenFace (vertexRep L x) := by
  classical
  intro x hx
  simp only [negativeSpinSet, Finset.mem_image, List.mem_toFinset] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  exact (evenFace_vertexMod_iff hL (vertexMod_vertexRep L (vertexMod L u)).symm).mp
    (List.forall_iff_forall_mem.mp C.1 u hu)

lemma negativeSpinSet_notMem_spinSupport {L : ℕ} [NeZero L]
    {D : PolarDomain L} {R : EvenSpinReveal L} (hR : IsHomogeneousOpenReveal D R)
    {γ : List Lattice} (hsupp : InteriorObservationCircuitSupport D γ) :
    ∀ x ∈ negativeSpinSet (L := L) γ, x ∉ R.spinSupport := by
  classical
  intro x hx hxR
  simp only [negativeSpinSet, Finset.mem_image, List.mem_toFinset] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  have hb : D.boundarySign (vertexMod L u) ≠ none := (hR.marked _).mp hxR
  exact D.boundary_outside u hb (hsupp.1 u hu)

lemma signedNegativeSetEvent_negativeSpinSet {L : ℕ} [NeZero L] (γ : List Lattice) :
    signedNegativeSetEvent (negativeSpinSet (L := L) γ) = negativeSpinEvent γ := by
  classical
  ext z
  change (∀ x ∈ negativeSpinSet (L := L) γ, z.1 x = false) ↔
    ∀ u ∈ γ, z.1 (vertexMod L u) = false
  constructor
  · intro hz u hu
    exact hz (vertexMod L u) (Finset.mem_image.mpr
      ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  · intro hz x hx
    simp only [negativeSpinSet, Finset.mem_image, List.mem_toFinset] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    exact hz u hu

lemma negativeSpinSet_card_le {L : ℕ} [NeZero L] (γ : List Lattice) :
    (negativeSpinSet (L := L) γ).card ≤ γ.length := by
  classical
  exact (Finset.card_image_le.trans (List.toFinset_card_le γ))

lemma negativeFullOpenCircuitEvent_subset_negativeSpinEvent {L : ℕ} [NeZero L]
    (γ : List Lattice) :
    negativeFullOpenCircuitEvent (L := L) γ ⊆ negativeSpinEvent γ := by
  intro z hz
  exact hz.2.1

/-- A positive lower bound for a prescribed negative open circuit under the
actual reveal-conditioned projected law.  There is no conditioning on the
circuit's spins: the spin factor is supplied by lowering all of its vertices. -/
theorem inv_mul_pow_le_normalizedProjected_negativeFullOpenCircuit {L : ℕ} [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) {R : EvenSpinReveal L}
    (hR : IsHomogeneousOpenReveal D R) (c : ℝ≥0) (hc : 1 ≤ c)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    {γ : List Lattice} (C : ObservationCircuitShape γ)
    (hsupp : InteriorObservationCircuitSupport D γ)
    (hfree : ∀ q ∈ circuitSquareIndices γ, q ∉ R.edgeSupport) :
    ((32 * (c : ℝ) ^ 4) ^ (negativeSpinSet (L := L) γ).card)⁻¹ *
        ((c : ℝ)⁻¹) ^ (circuitSquareIndices (L := L) γ).card ≤
      (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
        (negativeFullOpenCircuitEvent γ) := by
  classical
  let S := negativeSpinSet (L := L) γ
  let V := negativeSpinEvent (L := L) γ
  let U := negativeFullOpenCircuitEvent (L := L) γ
  let μ := normalizedProjectedTorusSignedPMF L hL c hc R h
  have hspin := inv_mul_le_normalizedProjected_measureReal_negativeSetEvent
    hL c hc R h S (negativeSpinSet_notMem_spinSupport hR hsupp)
      (negativeSpinSet_even hL C)
  have hVE : signedNegativeSetEvent S = V := signedNegativeSetEvent_negativeSpinSet γ
  rw [hVE] at hspin
  have hposS : 0 < ((32 * (c : ℝ) ^ 4) ^ S.card)⁻¹ := by positivity
  have hQ : 0 < μ.toMeasure.real V := hposS.trans_le hspin
  have hQext : 0 < μ.toMeasure.real
      (exteriorOpenEvent (negativeCircuitExterior Set.univ γ) ∅) := by
    rw [exteriorOpenEvent_univ_empty_eq_negativeSpinEvent]
    exact hQ
  have hopen := pow_card_le_normalizedProjected_negativeCircuitConditionalProbability
    hL c hc R h C Set.univ hfree hQext
  rw [exteriorOpenEvent_univ_empty_eq_negativeSpinEvent] at hopen
  have hnum : ((c : ℝ)⁻¹) ^ (circuitSquareIndices (L := L) γ).card * μ.toMeasure.real V ≤
      μ.toMeasure.real (U ∩ V) := (le_div_iff₀ hQ).mp hopen
  have hleft : ((32 * (c : ℝ) ^ 4) ^ S.card)⁻¹ *
        ((c : ℝ)⁻¹) ^ (circuitSquareIndices (L := L) γ).card ≤ μ.toMeasure.real (U ∩ V) := by
    calc
      ((32 * (c : ℝ) ^ 4) ^ S.card)⁻¹ *
          ((c : ℝ)⁻¹) ^ (circuitSquareIndices (L := L) γ).card ≤
        μ.toMeasure.real V * ((c : ℝ)⁻¹) ^ (circuitSquareIndices (L := L) γ).card :=
        mul_le_mul_of_nonneg_right hspin (by positivity)
      _ = ((c : ℝ)⁻¹) ^ (circuitSquareIndices (L := L) γ).card * μ.toMeasure.real V := by ring
      _ ≤ μ.toMeasure.real (U ∩ V) := hnum
  have hUV : U ∩ V = U := Set.inter_eq_left.mpr
    (negativeFullOpenCircuitEvent_subset_negativeSpinEvent γ)
  rw [hUV] at hleft
  exact hleft

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower
