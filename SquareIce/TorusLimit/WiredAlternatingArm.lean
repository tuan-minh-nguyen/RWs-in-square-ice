import SquareIce.TorusLimit.WiredRadiusSignProjectivity
import SquareIce.Components.ComponentTranslation

/-!
# Cut-certified alternating arms for actual square-ice radii

This module develops the deterministic part of the radius-tail argument on the
literal agreement-component construction. An escape path is an arbitrary path
of odd diagonal steps. A circuit separator forces every such path leaving a
centred coordinate box to meet a circuit diagonal. Actual open component steps
cannot meet an agreement circuit: the two diagonals of the same unit square
have the same midpoint, but their selected spins have opposite comparison
outcomes.

The separation certificate is deliberately graph-theoretic. Identifying it
with the usual Jordan-interior formulation of DKKLM's `AltCircuit` event is a
separate geometric task, not an assumption made in this file. The finite
wired law formula below is for this precisely defined cut-certified counter.
No probabilistic DKKLM tail is assumed or proved.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce

open Components TorusLimit Environment.Torus ComponentBandBridge

noncomputable section

local instance armPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Coordinate form of a diagonal step. -/
lemma diagonalAdjacent_iff_coords {u v : ℤ × ℤ} :
    DiagonalAdjacent u v ↔
      (v.1 = u.1 + 1 ∧ v.2 = u.2 + 1) ∨
      (v.1 = u.1 - 1 ∧ v.2 = u.2 - 1) ∨
      (v.1 = u.1 + 1 ∧ v.2 = u.2 - 1) ∨
      (v.1 = u.1 - 1 ∧ v.2 = u.2 + 1) := by
  simp only [DiagonalAdjacent, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub]
  omega

/-- Coordinate form of an ordinary nearest-neighbour step. -/
lemma adjacent_iff_coords {u v : ℤ × ℤ} :
    Adjacent u v ↔
      (v.1 = u.1 + 1 ∧ v.2 = u.2) ∨
      (u.1 = v.1 + 1 ∧ u.2 = v.2) ∨
      (v.1 = u.1 ∧ v.2 = u.2 + 1) ∨
      (u.1 = v.1 ∧ u.2 = v.2 + 1) := by
  simp only [Adjacent, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  omega

/-- The other two corners of the unit square around an odd diagonal form the
other diagonal, with the same midpoint. -/
lemma common_neighbours_diagonal {v w u z : ℤ × ℤ}
    (hvw : DiagonalAdjacent v w)
    (huv : Adjacent u v) (huw : Adjacent u w)
    (hzv : Adjacent z v) (hzw : Adjacent z w) (hne : u ≠ z) :
    DiagonalAdjacent u z ∧ u + z = v + w := by
  have hne' : ¬ (u.1 = z.1 ∧ u.2 = z.2) := by
    intro h
    exact hne (Prod.ext h.1 h.2)
  rw [diagonalAdjacent_iff_coords] at hvw
  rw [adjacent_iff_coords] at huv huw hzv hzw
  rcases hvw with ⟨hvw1, hvw2⟩ | ⟨hvw1, hvw2⟩ | ⟨hvw1, hvw2⟩ | ⟨hvw1, hvw2⟩ <;>
    rcases huv with ⟨huv1, huv2⟩ | ⟨huv1, huv2⟩ | ⟨huv1, huv2⟩ | ⟨huv1, huv2⟩ <;>
    rcases huw with ⟨huw1, huw2⟩ | ⟨huw1, huw2⟩ | ⟨huw1, huw2⟩ | ⟨huw1, huw2⟩ <;>
    rcases hzv with ⟨hzv1, hzv2⟩ | ⟨hzv1, hzv2⟩ | ⟨hzv1, hzv2⟩ | ⟨hzv1, hzv2⟩ <;>
    rcases hzw with ⟨hzw1, hzw2⟩ | ⟨hzw1, hzw2⟩ | ⟨hzw1, hzw2⟩ | ⟨hzw1, hzw2⟩
  all_goals
    have hd : DiagonalAdjacent u z := by
      rw [diagonalAdjacent_iff_coords]
      omega
    refine ⟨hd, ?_⟩
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

/-- Two same-parity diagonals in a unit square with the same midpoint are the
same unoriented diagonal. -/
lemma eq_or_swap_of_diagonal_midpoint {u z u' z' : ℤ × ℤ}
    (huz : DiagonalAdjacent u z) (huz' : DiagonalAdjacent u' z')
    (hu : EvenFace u) (hu' : EvenFace u')
    (hmid : u + z = u' + z') :
    (u = u' ∧ z = z') ∨ (u = z' ∧ z = u') := by
  rw [diagonalAdjacent_iff_coords] at huz huz'
  obtain ⟨a, ha⟩ := hu
  obtain ⟨a', ha'⟩ := hu'
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hmid
  rcases hmid with ⟨hmid1, hmid2⟩
  have hu1 : u.1 = u'.1 ∧ u.2 = u'.2 ∨ u.1 = z'.1 ∧ u.2 = z'.2 := by
    omega
  have hz1 : z.1 = z'.1 ∧ z.2 = z'.2 ∨ z.1 = u'.1 ∧ z.2 = u'.2 := by
    omega
  rcases hu1 with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;>
    rcases hz1 with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
  · exact Or.inl ⟨Prod.ext hu1 hu2, Prod.ext hz1 hz2⟩
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr ⟨Prod.ext hu1 hu2, Prod.ext hz1 hz2⟩


/-- An oriented pair occurring consecutively in a list. -/
def ConsecutivePair (γ : List (ℤ × ℤ)) (u z : ℤ × ℤ) : Prop :=
  ∃ pre post : List (ℤ × ℤ), γ = pre ++ u :: z :: post

/-- An unoriented diagonal of an actual signed circuit. -/
def CircuitDiagonal (h : ℤ × ℤ → ℤ) (γ : List (ℤ × ℤ))
    (u z : ℤ × ℤ) : Prop :=
  AgreementDiagonal h u z ∧
    (ConsecutivePair γ u z ∨ ConsecutivePair γ z u)

lemma agreementDiagonal_torusHeightAbs_iff {n : ℕ} (h : TorusHeight n)
    (u z : ℤ × ℤ) :
    AgreementDiagonal (torusHeightAbs h).1.1 u z ↔ AgreementDiagonal h.1.1 u z := by
  constructor
  · rintro ⟨hd, hu, hs⟩
    refine ⟨hd, hu, ?_⟩
    have hz : EvenFace z := evenFace_of_diagonal hd hu
    rwa [evenSpin_torusHeightAbs h hu, evenSpin_torusHeightAbs h hz] at hs
  · rintro ⟨hd, hu, hs⟩
    refine ⟨hd, hu, ?_⟩
    have hz : EvenFace z := evenFace_of_diagonal hd hu
    rwa [evenSpin_torusHeightAbs h hu, evenSpin_torusHeightAbs h hz]

/-- A circuit diagonal crossing an odd diagonal, detected by equality of the
two edge midpoints (twice the midpoint, in integer coordinates). -/
def CrossesCircuit (h : ℤ × ℤ → ℤ) (γ : List (ℤ × ℤ))
    (v w : ℤ × ℤ) : Prop :=
  ∃ u z : ℤ × ℤ, CircuitDiagonal h γ u z ∧ u + z = v + w

lemma crossesCircuit_symm {h : ℤ × ℤ → ℤ} {γ : List (ℤ × ℤ)} {v w : ℤ × ℤ}
    (hc : CrossesCircuit h γ v w) : CrossesCircuit h γ w v := by
  obtain ⟨u, z, hu, hm⟩ := hc
  exact ⟨u, z, hu, hm.trans (add_comm v w)⟩

/-- An arbitrary odd diagonal step which does not cross a fixed agreement
circuit. Unlike `OddOpenStep`, this relation also contains blocked steps. -/
def AvoidingOddStep (h : ℤ × ℤ → ℤ) (γ : List (ℤ × ℤ))
    (v w : ℤ × ℤ) : Prop :=
  (DiagonalAdjacent v w ∧ OddFace v) ∧ ¬ CrossesCircuit h γ v w

lemma avoidingOddStep_symm {h : ℤ × ℤ → ℤ} {γ : List (ℤ × ℤ)} {v w : ℤ × ℤ}
    (hs : AvoidingOddStep h γ v w) : AvoidingOddStep h γ w v :=
  ⟨⟨diagonalAdjacent_symm hs.1.1, oddFace_of_diagonal hs.1.1 hs.1.2⟩,
    fun hc => hs.2 (crossesCircuit_symm hc)⟩

/-- Every actual open component step avoids every actual agreement circuit. -/
theorem avoidingOddStep_of_openStep {h : ℤ × ℤ → ℤ} {γ : List (ℤ × ℤ)}
    {v w : ℤ × ℤ} (hs : OddOpenStep h v w) : AvoidingOddStep h γ v w := by
  obtain ⟨hd, hv, u', z', hu', hz', huv, huw, hzv, hzw, hspin⟩ := hs
  have hne : u' ≠ z' := by
    intro heq
    subst z'
    exact hspin rfl
  have hsquare := common_neighbours_diagonal hd huv huw hzv hzw hne
  refine ⟨⟨hd, hv⟩, ?_⟩
  rintro ⟨u, z, ⟨hagree, hpair⟩, hmid⟩
  have hpairs := eq_or_swap_of_diagonal_midpoint hagree.1 hsquare.1
    hagree.2.1 hu' (hmid.trans hsquare.2.symm)
  rcases hpairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hspin hagree.2.2
  · exact hspin hagree.2.2.symm

lemma circuitDiagonal_torusHeightAbs_iff {n : ℕ} (h : TorusHeight n)
    (γ : List (ℤ × ℤ)) (u z : ℤ × ℤ) :
    CircuitDiagonal (torusHeightAbs h).1.1 γ u z ↔ CircuitDiagonal h.1.1 γ u z := by
  rw [CircuitDiagonal, CircuitDiagonal, agreementDiagonal_torusHeightAbs_iff]

lemma crossesCircuit_torusHeightAbs_iff {n : ℕ} (h : TorusHeight n)
    (γ : List (ℤ × ℤ)) (v w : ℤ × ℤ) :
    CrossesCircuit (torusHeightAbs h).1.1 γ v w ↔ CrossesCircuit h.1.1 γ v w := by
  simp only [CrossesCircuit, circuitDiagonal_torusHeightAbs_iff]

lemma avoidingOddStep_torusHeightAbs_iff {n : ℕ} (h : TorusHeight n)
    (γ : List (ℤ × ℤ)) (v w : ℤ × ℤ) :
    AvoidingOddStep (torusHeightAbs h).1.1 γ v w ↔ AvoidingOddStep h.1.1 γ v w := by
  rw [AvoidingOddStep, AvoidingOddStep, crossesCircuit_torusHeightAbs_iff]

/-- Transport an equivalence-generated path along an implication of relations. -/
lemma eqvGen_map {α : Type*} {r s : α → α → Prop}
    (hrs : ∀ a b, r a b → s a b) {a b : α}
    (hab : Relation.EqvGen r a b) : Relation.EqvGen s a b := by
  induction hab with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (hrs _ _ hxy)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ixy iyz => exact Relation.EqvGen.trans _ _ _ ixy iyz

/-- A graph-theoretic circuit separator: no odd diagonal escape path avoiding
the circuit joins the seed to a face outside the centred radius-`R` box. -/
def CircuitSeparates (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (γ : List (ℤ × ℤ)) (R : ℕ) : Prop :=
  ∀ z : ℤ × ℤ, z ∉ centeredFaceBox seed R →
    ¬ Relation.EqvGen (AvoidingOddStep h γ) seed z

lemma circuitSeparates_torusHeightAbs_iff {n : ℕ} (h : TorusHeight n)
    (seed : ℤ × ℤ) (γ : List (ℤ × ℤ)) (R : ℕ) :
    CircuitSeparates (torusHeightAbs h).1.1 seed γ R ↔
      CircuitSeparates h.1.1 seed γ R := by
  constructor <;> intro hs z hz hp
  · apply hs z hz
    exact eqvGen_map (fun a b hab => (avoidingOddStep_torusHeightAbs_iff h γ a b).mpr hab) hp
  · apply hs z hz
    exact eqvGen_map (fun a b hab => (avoidingOddStep_torusHeightAbs_iff h γ a b).mp hab) hp

/-- A separating circuit confines the literal complementary component to its
centred box. Finiteness is a conclusion, not part of the separator. -/
theorem complementComponent_subset_centeredFaceBox_of_circuitSeparates
    {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ} {γ : List (ℤ × ℤ)} {R : ℕ}
    (hs : CircuitSeparates h seed γ R) :
    complementComponent h seed ⊆ centeredFaceBox seed R := by
  intro z hz
  by_contra hout
  apply hs z hout
  exact eqvGen_map (fun _ _ => avoidingOddStep_of_openStep) hz

/-- In particular the actual component is finite. -/
theorem finite_complementComponent_of_circuitSeparates
    {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ} {γ : List (ℤ × ℤ)} {R : ℕ}
    (hs : CircuitSeparates h seed γ R) :
    (complementComponent h seed).Finite :=
  (centeredFaceBox seed R).finite_toSet.subset
    (complementComponent_subset_centeredFaceBox_of_circuitSeparates hs)


/-- The dual fill is contained in the excluded set of any exterior geometry
for the same component form. The two canonical anchors need not be equal;
they are joined through a face outside both finite excluded sets. -/
lemma dualFill_subset_exteriorGeometry {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    (hC : (complementComponent h seed).Finite)
    (G : ExteriorGeometry
      (componentForm 1 (evenSpin h) (complementComponent h seed))) :
    dualFill h seed hC ⊆ (G.excluded : Set (ℤ × ℤ)) := by
  intro z hz
  by_contra hzg
  apply hz
  have ha := ComponentTranslation.zeroConnected_exterior_anchors
    (componentForm_skew 1 (evenSpin h) (complementComponent h seed))
    (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC) G
  exact (G.path z hzg).trans
    (zeroConnected_symm (componentForm_skew 1 (evenSpin h)
      (complementComponent h seed)) ha)

/-- Strictly outside a centred coordinate box. -/
def OutsideCenteredBox (seed : ℤ × ℤ) (R : ℕ) (z : ℤ × ℤ) : Prop :=
  (R : ℤ) < |z.1 - seed.1| ∨ (R : ℤ) < |z.2 - seed.2|

lemma outsideCenteredBox_of_not_mem {seed z : ℤ × ℤ} {R : ℕ}
    (hz : z ∉ centeredFaceBox seed R) : OutsideCenteredBox seed R z := by
  rw [mem_centeredFaceBox] at hz
  rw [OutsideCenteredBox]
  by_contra hn
  have hx : |z.1 - seed.1| ≤ (R : ℤ) :=
    le_of_not_gt (fun h => hn (Or.inl h))
  have hy : |z.2 - seed.2| ≤ (R : ℤ) :=
    le_of_not_gt (fun h => hn (Or.inr h))
  rw [abs_le] at hx hy
  exact hz ⟨⟨hx.1, hx.2⟩, ⟨hy.1, hy.2⟩⟩

lemma not_mem_centeredFaceBox_of_outside {seed z : ℤ × ℤ} {R : ℕ}
    (hz : OutsideCenteredBox seed R z) : z ∉ centeredFaceBox seed R := by
  intro hmem
  rw [mem_centeredFaceBox] at hmem
  have h1 : |z.1 - seed.1| ≤ (R : ℤ) := (abs_le).mpr ⟨hmem.1.1, hmem.1.2⟩
  have h2 : |z.2 - seed.2| ≤ (R : ℤ) := (abs_le).mpr ⟨hmem.2.1, hmem.2.2⟩
  rcases hz with hz | hz <;> omega

/-- A component contained in a centred coordinate box. -/
def CenteredContained (seed : ℤ × ℤ) (R : ℕ) (C : Set (ℤ × ℤ)) : Prop :=
  ∀ z ∈ C, |z.1 - seed.1| ≤ (R : ℤ) ∧ |z.2 - seed.2| ≤ (R : ℤ)

lemma centeredContained_of_subset_centeredFaceBox {seed : ℤ × ℤ} {R : ℕ}
    {C : Set (ℤ × ℤ)} (hC : C ⊆ centeredFaceBox seed R) :
    CenteredContained seed R C := by
  intro z hz
  have hb := hC hz
  change z ∈ centeredFaceBox seed R at hb
  rw [mem_centeredFaceBox] at hb
  exact ⟨abs_le.mpr ⟨hb.1.1, hb.1.2⟩, abs_le.mpr ⟨hb.2.1, hb.2.2⟩⟩

lemma componentForm_eq_zero_of_outsideCentered {seed : ℤ × ℤ} {R : ℕ}
    {C : Set (ℤ × ℤ)} (hC : CenteredContained seed R C)
    {s : ℤ} {sigma : ℤ × ℤ → ℤ} {u v : ℤ × ℤ}
    (hu : OutsideCenteredBox seed R u) (hv : OutsideCenteredBox seed R v) :
    componentForm s sigma C u v = 0 := by
  have huC : u ∉ C := by
    intro hc
    have hb := hC u hc
    rcases hu with hu | hu <;> omega
  have hvC : v ∉ C := by
    intro hc
    have hb := hC v hc
    rcases hv with hv | hv <;> omega
  by_cases hEu : EvenFace u
  · simp [componentForm, hEu, hvC]
  · by_cases hEv : EvenFace v
    · simp [componentForm, hEu, hEv, huC]
    · simp [componentForm, hEu, hEv]

lemma horizontal_zeroStep_of_outsideCentered {seed : ℤ × ℤ} {R : ℕ}
    {C : Set (ℤ × ℤ)} (hC : CenteredContained seed R C)
    {s : ℤ} {sigma : ℤ × ℤ → ℤ} {y : ℤ}
    (hy : (R : ℤ) < |y - seed.2|) (x : ℤ) :
    ZeroStep (componentForm s sigma C) (x, y) (x + 1, y) := by
  refine ⟨Or.inl (by ext <;> simp), ?_⟩
  apply componentForm_eq_zero_of_outsideCentered hC
  · exact Or.inr (by simpa using hy)
  · exact Or.inr (by simpa using hy)

lemma vertical_zeroStep_of_outsideCentered {seed : ℤ × ℤ} {R : ℕ}
    {C : Set (ℤ × ℤ)} (hC : CenteredContained seed R C)
    {s : ℤ} {sigma : ℤ × ℤ → ℤ} {x : ℤ}
    (hx : (R : ℤ) < |x - seed.1|) (y : ℤ) :
    ZeroStep (componentForm s sigma C) (x, y) (x, y + 1) := by
  refine ⟨Or.inr (Or.inr (Or.inl (by ext <;> simp))), ?_⟩
  apply componentForm_eq_zero_of_outsideCentered hC
  · exact Or.inl (by simpa using hx)
  · exact Or.inl (by simpa using hx)

lemma horizontal_zeroConnected_of_outsideCentered {seed : ℤ × ℤ} {R : ℕ}
    {C : Set (ℤ × ℤ)} (hC : CenteredContained seed R C)
    {s : ℤ} {sigma : ℤ × ℤ → ℤ} {y : ℤ}
    (hy : (R : ℤ) < |y - seed.2|) (x n : ℤ) :
    ZeroConnected (componentForm s sigma C) (x, y) (x + n, y) := by
  have hp := zeroConnected_int_map (componentForm_skew s sigma C)
    (fun k : ℤ => (k, y))
    (fun k => horizontal_zeroStep_of_outsideCentered hC hy k) x n
  simpa only [Prod.mk.injEq, true_and] using hp

lemma vertical_zeroConnected_of_outsideCentered {seed : ℤ × ℤ} {R : ℕ}
    {C : Set (ℤ × ℤ)} (hC : CenteredContained seed R C)
    {s : ℤ} {sigma : ℤ × ℤ → ℤ} {x : ℤ}
    (hx : (R : ℤ) < |x - seed.1|) (y n : ℤ) :
    ZeroConnected (componentForm s sigma C) (x, y) (x, y + n) := by
  have hp := zeroConnected_int_map (componentForm_skew s sigma C)
    (fun k : ℤ => (x, k))
    (fun k => vertical_zeroStep_of_outsideCentered hC hx k) y n
  simpa only [Prod.mk.injEq, and_true] using hp

/-- Canonical north-east anchor of a centred box. -/
def centeredExteriorAnchor (seed : ℤ × ℤ) (R : ℕ) : ℤ × ℤ :=
  (seed.1 + (R : ℤ) + 1, seed.2 + (R : ℤ) + 1)

lemma centeredExteriorAnchor_first (seed : ℤ × ℤ) (R : ℕ) :
    (R : ℤ) < |(centeredExteriorAnchor seed R).1 - seed.1| := by
  rw [centeredExteriorAnchor]
  rw [show seed.1 + (R : ℤ) + 1 - seed.1 = (R : ℤ) + 1 by ring,
    abs_of_nonneg (by omega : (0 : ℤ) ≤ (R : ℤ) + 1)]
  omega

lemma centeredExteriorAnchor_second (seed : ℤ × ℤ) (R : ℕ) :
    (R : ℤ) < |(centeredExteriorAnchor seed R).2 - seed.2| := by
  rw [centeredExteriorAnchor]
  rw [show seed.2 + (R : ℤ) + 1 - seed.2 = (R : ℤ) + 1 by ring,
    abs_of_nonneg (by omega : (0 : ℤ) ≤ (R : ℤ) + 1)]
  omega

/-- Explicit three-leg exterior paths in a centred coordinate box. -/
theorem zeroConnected_to_centeredExteriorAnchor {seed : ℤ × ℤ} {R : ℕ}
    {C : Set (ℤ × ℤ)} (hC : CenteredContained seed R C)
    {s : ℤ} {sigma : ℤ × ℤ → ℤ} {z : ℤ × ℤ}
    (hz : OutsideCenteredBox seed R z) :
    ZeroConnected (componentForm s sigma C) z (centeredExteriorAnchor seed R) := by
  let Y : ℤ := if (R : ℤ) < |z.2 - seed.2| then z.2 else seed.2 + (R : ℤ) + 1
  have hY : (R : ℤ) < |Y - seed.2| := by
    by_cases hy : (R : ℤ) < |z.2 - seed.2|
    · simp [Y, hy]
    · simp only [Y, if_neg hy]
      rw [show seed.2 + (R : ℤ) + 1 - seed.2 = (R : ℤ) + 1 by ring,
        abs_of_nonneg (by omega : (0 : ℤ) ≤ (R : ℤ) + 1)]
      omega
  have hfirst : ZeroConnected (componentForm s sigma C) z (z.1, Y) := by
    by_cases hy : (R : ℤ) < |z.2 - seed.2|
    · simp only [Y, if_pos hy]
      exact Relation.ReflTransGen.refl
    · have hx : (R : ℤ) < |z.1 - seed.1| := hz.resolve_right hy
      have hp := vertical_zeroConnected_of_outsideCentered (s := s) (sigma := sigma)
        hC (by simpa using hx) z.2 (Y - z.2)
      rw [show z.2 + (Y - z.2) = Y by omega] at hp
      simpa using hp
  have hsecond : ZeroConnected (componentForm s sigma C) (z.1, Y)
      ((centeredExteriorAnchor seed R).1, Y) := by
    have hp := horizontal_zeroConnected_of_outsideCentered (s := s) (sigma := sigma)
      hC hY z.1 ((centeredExteriorAnchor seed R).1 - z.1)
    rw [show z.1 + ((centeredExteriorAnchor seed R).1 - z.1) =
      (centeredExteriorAnchor seed R).1 by omega] at hp
    exact hp
  have hthird : ZeroConnected (componentForm s sigma C)
      ((centeredExteriorAnchor seed R).1, Y) (centeredExteriorAnchor seed R) := by
    have hx : (R : ℤ) < |(centeredExteriorAnchor seed R).1 - seed.1| :=
      centeredExteriorAnchor_first seed R
    have hp := vertical_zeroConnected_of_outsideCentered (s := s) (sigma := sigma)
      hC (by simpa using hx) Y ((centeredExteriorAnchor seed R).2 - Y)
    rw [show Y + ((centeredExteriorAnchor seed R).2 - Y) =
      (centeredExteriorAnchor seed R).2 by omega] at hp
    exact hp
  exact (hfirst.trans hsecond).trans hthird

/-- A finite exterior geometry whose excluded face set is exactly a centred
coordinate box. -/
noncomputable def centeredExteriorGeometry {seed : ℤ × ℤ} {R : ℕ}
    {C : Set (ℤ × ℤ)} (hC : CenteredContained seed R C)
    {s : ℤ} {sigma : ℤ × ℤ → ℤ} : ExteriorGeometry (componentForm s sigma C) where
  excluded := centeredFaceBox seed R
  anchor := centeredExteriorAnchor seed R
  path _z hz := zeroConnected_to_centeredExteriorAnchor hC
    (outsideCenteredBox_of_not_mem hz)

/-- The full dual fill, not only its odd component, is trapped in the same
centred box. -/
theorem dualFill_subset_centeredFaceBox {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    (hC : (complementComponent h seed).Finite) {R : ℕ}
    (hsub : complementComponent h seed ⊆ centeredFaceBox seed R) :
    dualFill h seed hC ⊆ centeredFaceBox seed R := by
  let G := centeredExteriorGeometry (s := 1) (sigma := evenSpin h)
    (centeredContained_of_subset_centeredFaceBox hsub)
  exact dualFill_subset_exteriorGeometry hC G

/-- Continuum form of centred-box trapping for the literal plane fill. -/
theorem planeFill_subset_closedBall_of_complement_subset
    {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    (hC : (complementComponent h seed).Finite) {R : ℕ}
    (hsub : complementComponent h seed ⊆ centeredFaceBox seed R) :
    planeFill h seed hC ⊆ Metric.closedBall (integerToPlane seed) (R : ℝ) := by
  rintro p ⟨z, hz, rfl⟩
  have hb := dualFill_subset_centeredFaceBox hC hsub hz
  change z ∈ centeredFaceBox seed R at hb
  rw [mem_centeredFaceBox] at hb
  rw [Metric.mem_closedBall, dist_integerToPlane, lInfinityDist]
  have h1 : |(z.1 - seed.1 : ℤ)| ≤ (R : ℤ) := (abs_le).mpr ⟨hb.1.1, hb.1.2⟩
  have h2 : |(z.2 - seed.2 : ℤ)| ≤ (R : ℤ) := (abs_le).mpr ⟨hb.2.1, hb.2.2⟩
  have h1r : (|(z.1 - seed.1 : ℤ)| : ℝ) ≤ (R : ℝ) := by exact_mod_cast h1
  have h2r : (|(z.2 - seed.2 : ℤ)| : ℝ) ≤ (R : ℝ) := by exact_mod_cast h2
  exact max_le h1r h2r


/-- Exact source-scale trapping: a separator at `floor (L/8)` bounds the
literal top-valued component radius by `L`. -/
theorem componentRadiusTop_le_of_circuitSeparates {h : ℤ × ℤ → ℤ}
    {seed : ℤ × ℤ} {γ : List (ℤ × ℤ)} {L : ℝ} (hL : 64 ≤ L)
    (hs : CircuitSeparates h seed γ ⌊L / 8⌋₊) :
    componentRadiusTop h seed ≤ ENNReal.ofReal L := by
  let hC : (complementComponent h seed).Finite :=
    finite_complementComponent_of_circuitSeparates hs
  have hsub := complementComponent_subset_centeredFaceBox_of_circuitSeparates hs
  have hfill : planeFill h seed hC ⊆ Metric.closedBall (integerToPlane seed)
      ((⌊L / 8⌋₊ : ℕ) : ℝ) :=
    planeFill_subset_closedBall_of_complement_subset hC hsub
  have hR : ((⌊L / 8⌋₊ : ℕ) : ℝ) ≤ L / 8 :=
    Nat.floor_le (div_nonneg (by linarith) (by norm_num))
  have hfill' : planeFill h seed hC ⊆ Metric.closedBall (integerToPlane seed)
      (L / 8) := hfill.trans (Metric.closedBall_subset_closedBall hR)
  rw [componentRadiusTop_of_finite hC]
  exact ENNReal.ofReal_le_ofReal
    (dualRadius_le_of_planeFill_subset_closedBall hC (by linarith) hfill')


/-- Selected-face `ℓ∞` radius as a natural number. -/
def latticeRadius (seed z : ℤ × ℤ) : ℕ :=
  max (z.1 - seed.1).natAbs (z.2 - seed.2).natAbs

lemma mem_centeredFaceBox_of_latticeRadius_le {seed z : ℤ × ℤ} {R : ℕ}
    (hz : latticeRadius seed z ≤ R) : z ∈ centeredFaceBox seed R := by
  rw [mem_centeredFaceBox]
  have h1 : (z.1 - seed.1).natAbs ≤ R :=
    (le_max_left _ _).trans hz
  have h2 : (z.2 - seed.2).natAbs ≤ R :=
    (le_max_right _ _).trans hz
  have h1' : |z.1 - seed.1| ≤ (R : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  have h2' : |z.2 - seed.2| ≤ (R : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h2
  exact (abs_le.mp h1') |> fun a => (abs_le.mp h2') |> fun b => ⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩⟩

/-- A signed self-avoiding agreement arm with explicitly named endpoints. -/
structure SignedAgreementArm (h : ℤ × ℤ → ℤ) (κ : ℤ) (seed : ℤ × ℤ)
    (r R : ℕ) where
  firstVertex : ℤ × ℤ
  lastVertex : ℤ × ℤ
  vertices : List (ℤ × ℤ)
  path : SignedAgreementPath h κ vertices
  nodup : vertices.Nodup
  head_eq : vertices.head? = some firstVertex
  last_eq : vertices.getLast? = some lastVertex
  inner_radius : latticeRadius seed firstVertex = r
  outer_radius : latticeRadius seed lastVertex = R
  support : ∀ z ∈ vertices, z ∈ centeredFaceBox seed R ∧ r ≤ latticeRadius seed z

lemma start_mem_signedAgreementArm_vertices {h : ℤ × ℤ → ℤ} {κ : ℤ}
    {seed : ℤ × ℤ} {r R : ℕ} (A : SignedAgreementArm h κ seed r R) :
    A.firstVertex ∈ A.vertices := by
  have hh := A.head_eq
  cases hv : A.vertices with
  | nil => simp [hv] at hh
  | cons v vs =>
      simp only [hv, List.head?_cons, Option.some.injEq] at hh
      subst v
      exact List.mem_cons_self

/-- An indexed family of signed arms, with the signs and angular endpoint
order retaining the source's alternating cyclic-order convention. -/
def AgreementArmFamily (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ) (r R : ℕ) (k : ℕ) :=
  Fin k → Σ κ : ℤ, SignedAgreementArm h κ seed r R

/-- Angle of an arm's firstVertex endpoint in the plane centred at `seed`. -/
noncomputable def armAngle (seed z : ℤ × ℤ) : ℝ :=
  Complex.arg (((z.1 - seed.1 : ℤ) : ℝ) + ((z.2 - seed.2 : ℤ) : ℝ) * Complex.I)

/-- Alternating `±` signs in index order. -/
def alternatingSign (i : ℕ) : ℤ := if Even i then 1 else -1

/-- Existence of `2m` pairwise vertex-disjoint alternating arms. The strict
angle ordering is the canonical (cut-open) representative of cyclic order. -/
def AlternatingArms (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (r R m : ℕ) : Prop :=
  ∃ A : AgreementArmFamily h seed r R (2 * m),
    (∀ i, (A i).1 = alternatingSign i.1) ∧
    (∀ {i j}, i ≠ j → (A i).2.vertices.Disjoint (A j).2.vertices) ∧
    StrictMono (fun i => armAngle seed (A i).2.firstVertex)

lemma start_injective_of_alternatingArms {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    {r R m : ℕ} (hs : AlternatingArms h seed r R m) :
    ∃ A : AgreementArmFamily h seed r R (2 * m),
      Function.Injective (fun i => (A i).2.firstVertex) := by
  obtain ⟨A, hsign, hdisj, hang⟩ := hs
  refine ⟨A, ?_⟩
  intro i j hij
  by_contra hne
  have hd := List.disjoint_left.mp (hdisj hne)
  exact hd (start_mem_signedAgreementArm_vertices (A i).2)
    (by simpa [hij] using start_mem_signedAgreementArm_vertices (A j).2)

/-- The firstVertex boundary endpoints bound an alternating family by the literal
number of faces in the firstVertex box, without any independence assumption. -/
theorem two_mul_le_innerBox_of_alternatingArms {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    {r R m : ℕ} (hs : AlternatingArms h seed r R m) :
    2 * m ≤ (centeredFaceBox seed r).card := by
  obtain ⟨A, hinj⟩ := start_injective_of_alternatingArms hs
  let f : Fin (2 * m) → {z : ℤ × ℤ // z ∈ centeredFaceBox seed r} := fun i =>
    ⟨(A i).2.firstVertex, mem_centeredFaceBox_of_latticeRadius_le
      (le_of_eq (A i).2.inner_radius)⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply hinj
    exact congrArg Subtype.val hij
  have hc := Fintype.card_le_of_injective f hf
  simpa using hc

/-- Maximum even arm count. The bound is certified by the preceding lemma;
zero includes the no-arm case, matching the source's even count convention. -/
noncomputable def alternatingArmNumber (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (r R : ℕ) : ℕ :=
  2 * Nat.findGreatest (fun m => AlternatingArms h seed r R m)
    (centeredFaceBox seed r).card

/-- Every realizable even arm count is bounded by the defined maximum. -/
theorem alternatingArmNumber_ge_of_alternatingArms {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    {r R m : ℕ} (hs : AlternatingArms h seed r R m) :
    2 * m ≤ alternatingArmNumber h seed r R := by
  have hb := two_mul_le_innerBox_of_alternatingArms hs
  have hm : m ≤ (centeredFaceBox seed r).card := by omega
  have hg := Nat.le_findGreatest (P := fun j => AlternatingArms h seed r R j) hm hs
  unfold alternatingArmNumber
  omega

lemma signedAgreementPath_torusHeightAbs_iff {n : ℕ} (h : TorusHeight n)
    (κ : ℤ) (γ : List (ℤ × ℤ)) :
    SignedAgreementPath (torusHeightAbs h).1.1 κ γ ↔ SignedAgreementPath h.1.1 κ γ := by
  constructor
  · rintro ⟨hf, hc⟩
    refine ⟨?_, hc.imp fun a b hab => (agreementDiagonal_torusHeightAbs_iff h a b).mp hab⟩
    exact hf.imp fun u hu => ⟨hu.1, by
      rw [evenSpin_torusHeightAbs h hu.1] at hu
      exact hu.2⟩
  · rintro ⟨hf, hc⟩
    refine ⟨?_, hc.imp fun a b hab => (agreementDiagonal_torusHeightAbs_iff h a b).mpr hab⟩
    exact hf.imp fun u hu => ⟨hu.1, by
      rw [evenSpin_torusHeightAbs h hu.1]
      exact hu.2⟩

/-- Map an actual arm to its absolute torus height, preserving every datum. -/
def signedAgreementArmAbs {n : ℕ} (h : TorusHeight n) {κ : ℤ}
    {seed : ℤ × ℤ} {r R : ℕ} (A : SignedAgreementArm h.1.1 κ seed r R) :
    SignedAgreementArm (torusHeightAbs h).1.1 κ seed r R where
  firstVertex := A.firstVertex
  lastVertex := A.lastVertex
  vertices := A.vertices
  path := (signedAgreementPath_torusHeightAbs_iff h κ A.vertices).mpr A.path
  nodup := A.nodup
  head_eq := A.head_eq
  last_eq := A.last_eq
  inner_radius := A.inner_radius
  outer_radius := A.outer_radius
  support := A.support

/-- The inverse sign-fiber map for an arm. -/
def signedAgreementArmOfAbs {n : ℕ} (h : TorusHeight n) {κ : ℤ}
    {seed : ℤ × ℤ} {r R : ℕ}
    (A : SignedAgreementArm (torusHeightAbs h).1.1 κ seed r R) :
    SignedAgreementArm h.1.1 κ seed r R where
  firstVertex := A.firstVertex
  lastVertex := A.lastVertex
  vertices := A.vertices
  path := (signedAgreementPath_torusHeightAbs_iff h κ A.vertices).mp A.path
  nodup := A.nodup
  head_eq := A.head_eq
  last_eq := A.last_eq
  inner_radius := A.inner_radius
  outer_radius := A.outer_radius
  support := A.support

lemma alternatingArms_torusHeightAbs_iff {n : ℕ} (h : TorusHeight n)
    (seed : ℤ × ℤ) (r R m : ℕ) :
    AlternatingArms (torusHeightAbs h).1.1 seed r R m ↔
      AlternatingArms h.1.1 seed r R m := by
  constructor
  · rintro ⟨A, hsign, hdisj, hang⟩
    let B : AgreementArmFamily h.1.1 seed r R (2 * m) := fun i =>
      ⟨(A i).1, signedAgreementArmOfAbs h (A i).2⟩
    refine ⟨B, hsign, hdisj, hang⟩
  · rintro ⟨A, hsign, hdisj, hang⟩
    let B : AgreementArmFamily (torusHeightAbs h).1.1 seed r R (2 * m) := fun i =>
      ⟨(A i).1, signedAgreementArmAbs h (A i).2⟩
    refine ⟨B, hsign, hdisj, hang⟩

lemma alternatingArmNumber_torusHeightAbs {n : ℕ} (h : TorusHeight n)
    (seed : ℤ × ℤ) (r R : ℕ) :
    alternatingArmNumber (torusHeightAbs h).1.1 seed r R =
      alternatingArmNumber h.1.1 seed r R := by
  unfold alternatingArmNumber
  simp only [alternatingArms_torusHeightAbs_iff h]


lemma signedAgreementCircuit_torusHeightAbs_iff {n : ℕ} (h : TorusHeight n)
    (κ : ℤ) (γ : List (ℤ × ℤ)) :
    SignedAgreementCircuit (torusHeightAbs h).1.1 κ γ ↔
      SignedAgreementCircuit h.1.1 κ γ := by
  rw [SignedAgreementCircuit, SignedAgreementCircuit,
    signedAgreementPath_torusHeightAbs_iff]

/-- All circuit vertices lie in the outer box and outside the open inner box. -/
def CircuitInAnnulus (seed : ℤ × ℤ) (r R : ℕ) (γ : List (ℤ × ℤ)) : Prop :=
  γ.Forall (fun z => z ∈ centeredFaceBox seed R ∧ r ≤ latticeRadius seed z)

/-- Two disjoint signed circuits in an annulus, each accompanied by an escape
separation certificate. The negative circuit is the inner/trapping witness in
the radius theorem. A Jordan/nesting characterization of this cut-certified
pair is intentionally not asserted here. -/
def AlternatingCutCircuits (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (r R : ℕ) : Prop :=
  ∃ γ δ : List (ℤ × ℤ),
    CircuitInAnnulus seed r R γ ∧ CircuitInAnnulus seed r R δ ∧
    SignedAgreementCircuit h 1 γ ∧ SignedAgreementCircuit h (-1) δ ∧
    γ.Disjoint δ ∧ CircuitSeparates h seed γ R ∧ CircuitSeparates h seed δ R

lemma alternatingCutCircuits_torusHeightAbs_iff {n : ℕ} (h : TorusHeight n)
    (seed : ℤ × ℤ) (r R : ℕ) :
    AlternatingCutCircuits (torusHeightAbs h).1.1 seed r R ↔
      AlternatingCutCircuits h.1.1 seed r R := by
  simp only [AlternatingCutCircuits, signedAgreementCircuit_torusHeightAbs_iff,
    circuitSeparates_torusHeightAbs_iff]

/-- The finite alternating-circuit/arm counter. As in source equation
`def.K`, the arm annulus is shifted inward by one at both ends and absence of
the alternating circuit pair contributes defect one. -/
noncomputable def cutArmCounter (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (r R : ℕ) : ℕ :=
  max (if AlternatingCutCircuits h seed r R then 0 else 1)
    (alternatingArmNumber h seed (r + 1) (R - 1))

/-- Real-scale wrapper: integer path geometry uses the natural floor/ceiling
convention explicitly rather than silently rounding the source scales. -/
noncomputable def scaledCutArmCounter (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (R r : ℝ) : ℕ :=
  cutArmCounter h seed ⌈r⌉₊ ⌊R⌋₊

lemma alternatingCutCircuits_of_cutArmCounter_eq_zero {h : ℤ × ℤ → ℤ}
    {seed : ℤ × ℤ} {r R : ℕ} (hK : cutArmCounter h seed r R = 0) :
    AlternatingCutCircuits h seed r R := by
  by_contra hn
  have hm := Nat.le_max_left 1 (alternatingArmNumber h seed (r + 1) (R - 1))
  rw [cutArmCounter, if_neg hn] at hK
  omega

/-- The deterministic geometric trapping implication for the actual
`componentRadiusTop`, with the source's `r = 4`, `R = L/8` conventions. -/
theorem componentRadiusTop_le_of_cutArmCounter_eq_zero {h : ℤ × ℤ → ℤ}
    {seed : ℤ × ℤ} {L : ℝ} (hL : 64 ≤ L)
    (hK : cutArmCounter h seed 4 ⌊L / 8⌋₊ = 0) :
    componentRadiusTop h seed ≤ ENNReal.ofReal L := by
  obtain ⟨γ, δ, hγann, hδann, hγ, hδ, hdisj, hγsep, hδsep⟩ :=
    alternatingCutCircuits_of_cutArmCounter_eq_zero hK
  exact componentRadiusTop_le_of_circuitSeparates hL hδsep

/-- Integer-ceiling normalization disappears at the source's literal inner
radius four. -/
theorem componentRadiusTop_le_of_scaledCutArmCounter_eq_zero {h : ℤ × ℤ → ℤ}
    {seed : ℤ × ℤ} {L : ℝ} (hL : 64 ≤ L)
    (hK : scaledCutArmCounter h seed (L / 8) 4 = 0) :
    componentRadiusTop h seed ≤ ENNReal.ofReal L := by
  apply componentRadiusTop_le_of_cutArmCounter_eq_zero hL
  simpa [scaledCutArmCounter] using hK

lemma cutArmCounter_torusHeightAbs {n : ℕ} (h : TorusHeight n)
    (seed : ℤ × ℤ) (r R : ℕ) :
    cutArmCounter (torusHeightAbs h).1.1 seed r R = cutArmCounter h.1.1 seed r R := by
  simp only [cutArmCounter, alternatingCutCircuits_torusHeightAbs_iff,
    alternatingArmNumber_torusHeightAbs]

lemma scaledCutArmCounter_torusHeightAbs {n : ℕ} (h : TorusHeight n)
    (seed : ℤ × ℤ) (R r : ℝ) :
    scaledCutArmCounter (torusHeightAbs h).1.1 seed R r =
      scaledCutArmCounter h.1.1 seed R r := by
  simp only [scaledCutArmCounter, cutArmCounter_torusHeightAbs]

end
end SquareIce

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

local instance wiredArmPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- The `m`-defect event of the actual scaled counter on a nonnegative
absolute profile. -/
def AbsoluteCutArmTail {n : ℕ} (seed : Lattice) (R r : ℝ) (m : ℕ) :
    NonnegativeTorusHeight n → Prop := fun ξ =>
  m ≤ scaledCutArmCounter ξ.1.1.1 seed R r

lemma scaledCutArmCounter_zeroWinding_eq_absolute {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (ω : PositiveBoundaryZeroWindingEnvironment n B)
    (seed : Lattice) (R r : ℝ) :
    scaledCutArmCounter (zeroWindingHeight ω.1).1.1 seed R r =
      scaledCutArmCounter (positiveBoundaryAbsoluteHeight ω).1.1.1 seed R r := by
  exact (scaledCutArmCounter_torusHeightAbs (zeroWindingHeight ω.1) seed R r).symm

/-- **Exact normalized finite-wired arm law.** Every defect level has the
literal `2 ^ card FreeComponent` numerator; profiles and signs are not mixed
or flattened. No arm-tail inequality is assumed. -/
theorem integral_positiveBoundaryZeroWinding_scaledCutArmTail
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (R r : ℝ) (m : ℕ) :
    (∫ ω, (if m ≤ scaledCutArmCounter (zeroWindingHeight ω.1).1.1 seed R r
        then (1 : ℝ) else 0) ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B,
        positiveBoundaryEventWeight (AbsoluteCutArmTail seed R r m) ξ) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  have heq : (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
      if m ≤ scaledCutArmCounter (zeroWindingHeight ω.1).1.1 seed R r
        then (1 : ℝ) else 0) =
      (fun ω => if AbsoluteCutArmTail seed R r m (positiveBoundaryAbsoluteHeight ω)
        then (1 : ℝ) else 0) := by
    funext ω
    rw [scaledCutArmCounter_zeroWinding_eq_absolute]
    by_cases hm : m ≤ scaledCutArmCounter
      (positiveBoundaryAbsoluteHeight ω).1.1.1 seed R r <;>
      simp [AbsoluteCutArmTail, hm]
  rw [heq]
  exact integral_positiveBoundaryZeroWinding_event n B (AbsoluteCutArmTail seed R r m)

lemma integrable_wiredPropIndicator {n : ℕ} [NeZero n] {B : Set (Vertex n)}
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (P : PositiveBoundaryZeroWindingEnvironment n B → Prop) :
    Integrable (fun ω => if P ω then (1 : ℝ) else 0)
      (positiveBoundaryZeroWindingMeasure n B) := by
  apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
  filter_upwards [] with ω
  by_cases hω : P ω <;> simp [hω]

/-- Pointwise radius tails are controlled by the first counter defect, on the
actual absolute heights used by the finite wired law. -/
theorem integral_absoluteRadiusTail_le_scaledCutArmTail
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) {L : ℝ} (hL : 64 ≤ L) :
    (∫ ω, (if AbsoluteComponentRadiusGt seed L (positiveBoundaryAbsoluteHeight ω)
        then (1 : ℝ) else 0) ∂positiveBoundaryZeroWindingMeasure n B) ≤
      ∫ ω, (if AbsoluteCutArmTail seed (L / 8) 4 1 (positiveBoundaryAbsoluteHeight ω)
        then (1 : ℝ) else 0) ∂positiveBoundaryZeroWindingMeasure n B := by
  apply integral_mono_ae (integrable_wiredPropIndicator _) (integrable_wiredPropIndicator _)
  filter_upwards [] with ω
  by_cases hr : AbsoluteComponentRadiusGt seed L (positiveBoundaryAbsoluteHeight ω)
  · have hK : AbsoluteCutArmTail seed (L / 8) 4 1 (positiveBoundaryAbsoluteHeight ω) := by
      by_contra hn
      have hzero : scaledCutArmCounter
          (positiveBoundaryAbsoluteHeight ω).1.1.1 seed (L / 8) 4 = 0 :=
        Nat.eq_zero_of_not_pos hn
      exact (not_lt_of_ge (componentRadiusTop_le_of_scaledCutArmCounter_eq_zero hL hzero)) hr
    simp [hr, hK]
  · by_cases hK : AbsoluteCutArmTail seed (L / 8) 4 1
      (positiveBoundaryAbsoluteHeight ω) <;> simp [hr, hK]

/-- Explicit weighted normalized form of the radius-tail/arm-defect
comparison. The right side is an exact arm event, not an asserted DKKLM
polynomial estimate. -/
theorem positiveBoundaryWeight_radiusTail_le_cutArmTail
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) {L : ℝ} (hL : 64 ≤ L) :
    (∑ ξ : PositiveBoundaryProfile n B,
        positiveBoundaryEventWeight (AbsoluteComponentRadiusGt seed L) ξ) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ ≤
      (∑ ξ : PositiveBoundaryProfile n B,
        positiveBoundaryEventWeight (AbsoluteCutArmTail seed (L / 8) 4 1) ξ) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  rw [← integral_positiveBoundaryZeroWinding_event n B (AbsoluteComponentRadiusGt seed L),
    ← integral_positiveBoundaryZeroWinding_event n B
      (AbsoluteCutArmTail seed (L / 8) 4 1)]
  exact integral_absoluteRadiusTail_le_scaledCutArmTail n B seed hL

end
end SquareIce.TorusLimit
