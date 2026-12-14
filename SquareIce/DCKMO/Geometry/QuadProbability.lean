import SquareIce.DCKMO.Geometry.QuadCrossings
import SquareIce.DCKMO.Strip.Comparison

set_option warningAsError true

/-!
# The symmetric-quad estimate for the exact finite uniform law

We combine the complementary crossing with signed boundary comparison and
the spatial symmetry composed with height negation. The weights are
uniform, as at square ice. The height constraints are imposed on the
generated source graph. This is the argument of DCKMO Lemma 3.3
(DOI 10.4171/JEMS/1436).
-/

open scoped BigOperators
open SquareIce Environment InfiniteVolume
open SimpleGraph
open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

/-- The unit-step, parity and exact-boundary constraints on a height. -/
def ExactHeightCondition {X : Type*} (G : SimpleGraph X) (parity : X → ℤ)
    (B : Set X) (ξ h : X → ℤ) : Prop :=
  (∀ x y, G.Adj x y → |h x - h y| = 1) ∧
    (∀ x, h x % 2 = parity x % 2) ∧ ∀ x ∈ B, h x = ξ x

/-- Heights with a prescribed parity and exact boundary trace. -/
abbrev ExactBoundaryHeight {X : Type*} (G : SimpleGraph X) (parity : X → ℤ)
    (B : Set X) (ξ : X → ℤ) :=
  Subtype (ExactHeightCondition G parity B ξ)

/-- The minimum and maximum of two unit-step pairs with matching
parities are again unit-step pairs. -/
theorem unitSteps_min_max {a b c d : ℤ}
    (hab : |a - b| = 1) (hcd : |c - d| = 1) (hac : a % 2 = c % 2) (hbd : b % 2 = d % 2) :
    |min a c - min b d| = 1 ∧ |max a c - max b d| = 1 := by
  simp only [abs_eq (show (0 : ℤ) ≤ 1 by norm_num), min_def, max_def] at *
  split_ifs <;> omega

private theorem exactBoundaryHeight_inf_sup {X : Type*} (G : SimpleGraph X) (parity : X → ℤ)
    (B : Set X) {ξ η : X → ℤ} (hξη : ∀ x ∈ B, ξ x ≤ η x)
    (f : ExactBoundaryHeight G parity B ξ) (g : ExactBoundaryHeight G parity B η) :
    ExactHeightCondition G parity B ξ (f.1 ⊓ g.1) ∧
      ExactHeightCondition G parity B η (f.1 ⊔ g.1) := by
  have hunit (x y : X) (hxy : G.Adj x y) :=
    unitSteps_min_max (f.2.1 x y hxy) (g.2.1 x y hxy)
      ((f.2.2.1 x).trans (g.2.2.1 x).symm) ((f.2.2.1 y).trans (g.2.2.1 y).symm)
  constructor
  · refine ⟨fun x y hxy => (hunit x y hxy).1, fun x => ?_, fun x hx => ?_⟩
    · change min (f.1 x) (g.1 x) % 2 = parity x % 2
      rw [min_def]
      split
      · exact f.2.2.1 x
      · exact g.2.2.1 x
    · change min (f.1 x) (g.1 x) = ξ x
      rw [f.2.2.2 x hx, g.2.2.2 x hx, min_eq_left (hξη x hx)]
  · refine ⟨fun x y hxy => (hunit x y hxy).2, fun x => ?_, fun x hx => ?_⟩
    · change max (f.1 x) (g.1 x) % 2 = parity x % 2
      rw [max_def]
      split
      · exact g.2.2.1 x
      · exact f.2.2.1 x
    · change max (f.1 x) (g.1 x) = η x
      rw [f.2.2.2 x hx, g.2.2.2 x hx, max_eq_right (hξη x hx)]

private theorem sum_indicator_eq_card {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    (∑ x, if P x then (1 : ℝ) else 0) = (Nat.card {x // P x} : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Fintype.card_subtype P).symm.trans Fintype.card_eq_nat_card

/-- Increasing events have increasing probability under ordered exact
boundary values. The comparison uses the actual set of graph heights. -/
theorem exactBoundaryHeight_cbc {X : Type*} (G : SimpleGraph X) (parity : X → ℤ)
    (B : Set X) (ξ η : X → ℤ)
    [Finite (ExactBoundaryHeight G parity B ξ)] [Nonempty (ExactBoundaryHeight G parity B ξ)]
    [Finite (ExactBoundaryHeight G parity B η)] [Nonempty (ExactBoundaryHeight G parity B η)]
    (hξη : ∀ x ∈ B, ξ x ≤ η x) (P : (X → ℤ) → Prop)
    (hP : ∀ f g, f ≤ g → P f → P g) :
    finiteUniformMass (fun f : ExactBoundaryHeight G parity B ξ => P f.1) ≤
      finiteUniformMass (fun g : ExactBoundaryHeight G parity B η => P g.1) := by
  classical
  let A := ExactBoundaryHeight G parity B ξ
  let C := ExactBoundaryHeight G parity B η
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype C := Fintype.ofFinite C
  let F (h : X → ℤ) : ℝ := if P h then 1 else 0
  have hF : Monotone F := by
    intro f g hfg
    by_cases hf : P f
    · simp [F, hf, hP f g hfg hf]
    · simp [F, hf]; split <;> norm_num
  have hA : 0 < ∑ _ : A, (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  have hC : 0 < ∑ _ : C, (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  have hcomp := normalized_sum_le_of_cross_holley
    (ExactHeightCondition G parity B ξ) (ExactHeightCondition G parity B η)
    (fun ha hb => exactBoundaryHeight_inf_sup G parity B (fun _ _ => le_rfl) ⟨_, ha⟩ ⟨_, hb⟩)
    (fun ha hb => exactBoundaryHeight_inf_sup G parity B (fun _ _ => le_rfl) ⟨_, ha⟩ ⟨_, hb⟩)
    (fun ha hb => exactBoundaryHeight_inf_sup G parity B hξη ⟨_, ha⟩ ⟨_, hb⟩)
    (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun _ => zero_le_one) (fun _ _ => le_rfl)
    F hF hA hC
  change (∑ f : A, 1 * F f.1) / (∑ _ : A, 1) ≤
    (∑ g : C, 1 * F g.1) / (∑ _ : C, 1) at hcomp
  simpa only [finiteUniformMass, F, one_mul, sum_indicator_eq_card, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_eq_nat_card] using hcomp

private theorem finiteUniformMass_mono {α : Type*} [Finite α] [Nonempty α] {P Q : α → Prop}
    (h : ∀ x, P x → Q x) : finiteUniformMass P ≤ finiteUniformMass Q := by
  have hcard := Nat.card_le_card_of_injective
    (fun x : Subtype P => (⟨x.1, h x.1 x.2⟩ : Subtype Q))
    (fun _ _ he => Subtype.ext (congrArg (fun q : Subtype Q => q.1) he))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

private theorem finiteUniformMass_compl {α : Type*} [Finite α] [Nonempty α] (P : α → Prop) :
    finiteUniformMass (fun x => ¬ P x) = 1 - finiteUniformMass P := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype (Subtype P) := Fintype.ofFinite _
  let _ : Fintype {x : α // ¬ P x} := Fintype.ofFinite _
  have hcompl : Nat.card {x : α // ¬ P x} = Nat.card α - Nat.card (Subtype P) := by
    simpa only [Fintype.card_eq_nat_card] using Fintype.card_subtype_compl P
  have hle := Nat.card_le_card_of_injective (f := (Subtype.val : Subtype P → α)) Subtype.val_injective
  have hne : (Nat.card α : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := α)).ne'
  unfold finiteUniformMass
  rw [hcompl, Nat.cast_sub hle, sub_div, div_self hne]

private theorem finiteUniformMass_equiv {α β : Type*} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (e : α ≃ β) (P : β → Prop) :
    finiteUniformMass (fun x => P (e x)) = finiteUniformMass P := by
  unfold finiteUniformMass
  rw [Nat.card_congr (e.subtypeEquivOfSubtype (p := P)), Nat.card_congr e]

/-- Decreasing events are positively associated under the uniform exact
boundary law. The pointwise minimum and maximum preserve the height
constraints, so the finite FKG inequality applies on the order dual. -/
theorem exactBoundaryHeight_antitone_fkg {X : Type*} (G : SimpleGraph X) (parity : X → ℤ)
    (B : Set X) (ξ : X → ℤ) [Finite (ExactBoundaryHeight G parity B ξ)]
    [Nonempty (ExactBoundaryHeight G parity B ξ)]
    (P Q : (X → ℤ) → Prop)
    (hP : ∀ f g, f ≤ g → P g → P f) (hQ : ∀ f g, f ≤ g → Q g → Q f) :
    finiteUniformMass (fun f : ExactBoundaryHeight G parity B ξ => P f.1) *
      finiteUniformMass (fun f : ExactBoundaryHeight G parity B ξ => Q f.1) ≤
      finiteUniformMass (fun f : ExactBoundaryHeight G parity B ξ => P f.1 ∧ Q f.1) := by
  classical
  let A := ExactBoundaryHeight G parity B ξ
  let _ : DistribLattice A := Subtype.distribLattice
    (fun {a b} ha hb => (exactBoundaryHeight_inf_sup G parity B (fun _ _ => le_rfl) ⟨a, ha⟩ ⟨b, hb⟩).2)
    (fun {a b} ha hb => (exactBoundaryHeight_inf_sup G parity B (fun _ _ => le_rfl) ⟨a, ha⟩ ⟨b, hb⟩).1)
  let _ : Fintype A := Fintype.ofFinite A
  let F (f : Aᵒᵈ) : ℝ := if P (OrderDual.ofDual f).1 then 1 else 0
  let K (f : Aᵒᵈ) : ℝ := if Q (OrderDual.ofDual f).1 then 1 else 0
  have hmono (S : (X → ℤ) → Prop) (hS : ∀ f g, f ≤ g → S g → S f) :
      Monotone (fun f : Aᵒᵈ => if S (OrderDual.ofDual f).1 then (1 : ℝ) else 0) := by
    intro f g hfg
    by_cases hf : S (OrderDual.ofDual f).1
    · have hg : S (OrderDual.ofDual g).1 := hS _ _ hfg hf
      simp [hf, hg]
    · simp [hf]; split <;> norm_num
  have hF : 0 ≤ F := fun f => by dsimp [F]; split <;> norm_num
  have hK : 0 ≤ K := fun f => by dsimp [K]; split <;> norm_num
  have h := fkg F K (fun _ => (1 : ℝ)) (fun _ => zero_le_one) hF hK (hmono P hP) (hmono Q hQ)
    (fun _ _ => by norm_num)
  have hprod (f : Aᵒᵈ) : F f * K f = if P (OrderDual.ofDual f).1 ∧ Q (OrderDual.ofDual f).1 then 1 else 0 := by
    by_cases hf : P (OrderDual.ofDual f).1 <;> by_cases hg : Q (OrderDual.ofDual f).1 <;>
      simp [F, K, hf, hg]
  have hcount :
      (Nat.card {f : A // P f.1} : ℝ) * Nat.card {f : A // Q f.1} ≤
        (Nat.card A : ℝ) * Nat.card {f : A // P f.1 ∧ Q f.1} := by
    simp only [one_mul, hprod, F, K, sum_indicator_eq_card, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_eq_nat_card] at h
    exact h
  have hn : (0 : ℝ) < Nat.card A := by exact_mod_cast (Nat.card_pos (α := A))
  rw [finiteUniformMass, finiteUniformMass, finiteUniformMass, div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hn hn) hn).mpr
  exact (mul_le_mul_of_nonneg_right hcount hn.le).trans_eq (by ring)

/-- Pullback by a graph symmetry followed by height negation. -/
def exactBoundaryHeight_negEquiv {X : Type*} {G : SimpleGraph X}
    (e : G ≃g G) (parity : X → ℤ) (B : Set X) (ξ : X → ℤ)
    (hparity : ∀ x, parity (e x) % 2 = parity x % 2)
    (hB : ∀ x, e x ∈ B ↔ x ∈ B) :
    ExactBoundaryHeight G parity B ξ ≃ ExactBoundaryHeight G parity B (fun x => -ξ (e x)) where
  toFun f := ⟨fun x => -f.1 (e x),
    fun x y hxy => by
      rw [neg_sub_neg, abs_sub_comm]
      exact f.2.1 _ _ (e.map_rel_iff.mpr hxy),
    fun x => by
      have hp := (f.2.2.1 (e x)).trans (hparity x)
      change (-f.1 (e x)) % 2 = parity x % 2
      omega,
    fun x hx => by
      change -f.1 (e x) = -ξ (e x)
      rw [f.2.2.2 (e x) ((hB x).mpr hx)]⟩
  invFun g := ⟨fun x => -g.1 (e.symm x),
    fun x y hxy => by
      rw [neg_sub_neg, abs_sub_comm]
      exact g.2.1 _ _ (e.symm.map_rel_iff.mpr hxy),
    fun x => by
      have he := hparity (e.symm x)
      rw [e.apply_symm_apply] at he
      have hp := (g.2.2.1 (e.symm x)).trans he.symm
      change (-g.1 (e.symm x)) % 2 = parity x % 2
      omega,
    fun x hx => by
      have he := hB (e.symm x)
      rw [e.apply_symm_apply] at he
      change -g.1 (e.symm x) = ξ x
      rw [g.2.2.2 (e.symm x) (he.mp hx)]
      simp⟩
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp

private theorem crossing_neg_pullback_iff {X : Type*} {G : SimpleGraph X}
    (e : G ≃g G) (a b a' b' : List X) (h : X → ℤ)
    (ha : ∀ x, e x ∈ a' ↔ x ∈ a) (hb : ∀ x, e x ∈ b' ↔ x ∈ b) :
    Crossing Set.univ {x | x ∈ a} {x | x ∈ b} G.Adj (fun x => 0 ≤ -h (e x)) ↔
      Crossing Set.univ {x | x ∈ a'} {x | x ∈ b'} G.Adj (fun x => h x ≤ 0) := by
  rw [crossing_iff_walk, crossing_iff_walk]
  constructor
  · rintro ⟨x, hx, y, hy, p, hp⟩
    refine ⟨e x, (ha x).mpr hx, e y, (hb y).mpr hy, p.map e.toHom, ?_⟩
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    exact neg_nonneg.mp (hp v hv)
  · rintro ⟨x, hx, y, hy, p, hp⟩
    refine ⟨e.symm x, (ha (e.symm x)).mp (by simpa using hx),
      e.symm y, (hb (e.symm y)).mp (by simpa using hy), p.map e.symm.toHom, ?_⟩
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    change 0 ≤ -h (e (e.symm v))
    rw [e.apply_symm_apply]
    exact neg_nonneg.mpr (hp v hv)

section

variable {V : Set Lattice} [Fintype V]
variable {a b c d : generatedFaceDomain V}

/-- **DCKMO Lemma 3.3 at square ice.** The normalized count of ordinary
nonnegative crossings is at least one half for the given simple symmetric
quad and ordered exact boundary values. -/
theorem generatedFaceQuad_one_half_le_nonnegative_crossing
    (ab : (generatedFaceGraph V).Walk a b) (bc : (generatedFaceGraph V).Walk b c)
    (cd : (generatedFaceGraph V).Walk c d) (da : (generatedFaceGraph V).Walk d a)
    (had : a ≠ d) (hcb : c ≠ b)
    (hcycle : (ab.append (bc.append (cd.append da))).IsCycle)
    (hboundary : (ab.append (bc.append (cd.append da))).edges.toFinset =
      generatedFaceBoundaryEdges V)
    (e : generatedFaceGraph V ≃g generatedFaceGraph V)
    (hab : ∀ x, e x ∈ bc.support ↔ x ∈ ab.support)
    (hcd : ∀ x, e x ∈ da.support ↔ x ∈ cd.support)
    (B : Set (generatedFaceDomain V)) (ξ p : generatedFaceDomain V → ℤ)
    (hparity : ∀ x, p (e x) % 2 = p x % 2)
    (hB : ∀ x, e x ∈ B ↔ x ∈ B) (hξ : ∀ x ∈ B, -ξ (e x) ≤ ξ x)
    [Finite (ExactBoundaryHeight (generatedFaceGraph V) p B ξ)]
    [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) p B ξ)] :
    (1 / 2 : ℝ) ≤ finiteUniformMass
      (fun h : ExactBoundaryHeight (generatedFaceGraph V) p B ξ =>
        Crossing Set.univ {x | x ∈ ab.support} {x | x ∈ cd.support}
          (generatedFaceGraph V).Adj (fun x => 0 ≤ h.1 x)) := by
  let G := generatedFaceGraph V
  let A := ExactBoundaryHeight G p B ξ
  let η := fun x => -ξ (e x)
  let C := ExactBoundaryHeight G p B η
  let E : A ≃ C := exactBoundaryHeight_negEquiv e p B ξ hparity hB
  let _ : Finite C := Finite.of_equiv A E
  let _ : Nonempty C := Nonempty.map E inferInstance
  let High (h : generatedFaceDomain V → ℤ) := Crossing Set.univ
    {x | x ∈ ab.support} {x | x ∈ cd.support} G.Adj (fun x => 0 ≤ h x)
  let Low (h : generatedFaceDomain V → ℤ) := Crossing Set.univ
    {x | x ∈ bc.support} {x | x ∈ da.support} G.Adj (fun x => h x ≤ 0)
  have hcomp : (1 : ℝ) - finiteUniformMass (fun h : A => High h.1) ≤
      finiteUniformMass (fun h : A => Low h.1) := by
    rw [← finiteUniformMass_compl]
    exact finiteUniformMass_mono (fun h hh =>
      generatedFaceQuad_low_ordinary_crossing ab bc cd da had hcb hcycle hboundary h.1 0 h.2.1 hh)
  have hsym : finiteUniformMass (fun h : A => Low h.1) =
      finiteUniformMass (fun g : C => High g.1) := by
    rw [← finiteUniformMass_equiv E]
    congr 1
    funext h
    exact propext (crossing_neg_pullback_iff e _ _ _ _ h.1 hab hcd).symm
  have hcbc := exactBoundaryHeight_cbc G p B η ξ hξ High (fun f g hfg hf => by
    obtain ⟨γ, hn, ha, hb, hmem, hchain⟩ := hf
    exact ⟨γ, hn, ha, hb, fun x hx => ⟨(hmem x hx).1, (hmem x hx).2.trans (hfg x)⟩, hchain⟩)
  rw [hsym] at hcomp
  change (1 / 2 : ℝ) ≤ finiteUniformMass (fun h : A => High h.1)
  linarith

end

end
end SquareIce.RaySpinka.DCKMOBoundaryPushing

