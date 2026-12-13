import SquareIce.SixVertex.Cylinder.AlternatingCrossings
import SquareIce.SixVertex.Cylinder.DomainProduct

/-!
# The unexplored domains of the alternating cylinder event

We reveal the sublevel components of the prescribed zero starts and their
heights. We choose an observation whose conditional alternating-crossing
probability is at least the original probability. We preserve the zero
crossings and express each high crossing in its unrevealed component.
The product law for the component heights then gives the exact conditional
probability as a product. This proves the conditioning step in Duminil-Copin,
Karrila, Manolescu and Oulamara, DOI 10.4171/JEMS/1436, Section 4.2, (4.3).
-/

set_option autoImplicit false
set_option warningAsError true

open Finset
open SquareIce.Environment.Torus.SixVertexBridge

namespace SquareIce.Environment.Torus.SixVertexRowTrace

open CylinderHalfEdge
open scoped Classical

noncomputable section
variable {N m k : ℕ}

/-- The starting faces of the zero crossings in a prescribed alternating family. -/
def cylinderAlternatingZeroStarts {n : ℕ} (S : Fin (2 * n) → Fin (N + 1)) :
    Finset (Fin (N + 1) × Fin (m + 2)) :=
  (univ.filter fun i => i.val % 2 = 0).image fun i => (S i, 0)

private theorem cylinderAlternatingZeroStarts_height
    {n : ℕ} {S : Fin (2 * n) → Fin (N + 1)} {K : ℤ} {f : Fin (N + 1) → Fin (m + 2) → ℤ}
    (h : HasCylinderAlternatingCrossingsAt f K n S) :
    ∀ v ∈ cylinderAlternatingZeroStarts (m := m) S, f v.1 v.2 = 0 := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
  have he := (Finset.mem_filter.mp hi).2
  have hh := (Exists.choose_spec h).2.2.2 i
  rw [if_pos he] at hh
  exact hh.height_bottom

/-- Counts in a realized observation can be compared by a finite weighted average. -/
private theorem exists_fibre_card_mul_le {α β : Type*} [DecidableEq β] (E A : Finset α)
    (hAE : A ⊆ E) (hA : A.Nonempty) (g : α → β) :
    ∃ ξ ∈ A, A.card * (E.filter (fun f => g f = g ξ)).card ≤
      (A.filter (fun f => g f = g ξ)).card * E.card := by
  let I := E.image g
  let a (b : β) := (A.filter (fun f => g f = b)).card
  let e (b : β) := (E.filter (fun f => g f = b)).card
  by_contra hnone
  have hlt (b : β) (hpos : 0 < a b) : a b * E.card < A.card * e b := by
    obtain ⟨ξ, hξ⟩ := Finset.card_pos.mp hpos
    obtain ⟨hξA, hξb⟩ := Finset.mem_filter.mp hξ
    exact lt_of_not_ge (fun hb => hnone ⟨ξ, hξA, by simpa only [hξb] using hb⟩)
  have hle (b : β) : a b * E.card ≤ A.card * e b := by
    by_cases hp : 0 < a b
    · exact (hlt b hp).le
    · rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hp), zero_mul]
      exact Nat.zero_le _
  obtain ⟨ξ, hξ⟩ := hA
  have hξI : g ξ ∈ I := Finset.mem_image_of_mem _ (hAE hξ)
  have hpξ : 0 < a (g ξ) := Finset.card_pos.mpr ⟨ξ, Finset.mem_filter.mpr ⟨hξ, rfl⟩⟩
  have hsum := Finset.sum_lt_sum (s := I) (f := fun b => a b * E.card)
    (g := fun b => A.card * e b) (fun b _ => hle b) ⟨g ξ, hξI, hlt (g ξ) hpξ⟩
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum
  have ha : A.card = ∑ b ∈ I, a b :=
    Finset.card_eq_sum_card_fiberwise (fun ξ hξ => Finset.mem_image_of_mem _ (hAE hξ))
  have he : E.card = ∑ b ∈ I, e b := Finset.card_eq_sum_card_image g E
  rw [← ha, ← he] at hsum
  exact (lt_irrefl _ hsum)

private theorem exists_fibre_probability_ge {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E A : Finset α)
    (hAE : A ⊆ E) (hA : A.Nonempty) (g : α → β) (B : α → Finset α)
    (hB : ∀ ξ ∈ A, E.filter (fun f => g f = g ξ) = B ξ) :
    ∃ ξ ∈ A, 0 < (B ξ).card ∧ (A.card : ℝ) / E.card ≤
      (((B ξ) ∩ A).card : ℝ) / (B ξ).card := by
  obtain ⟨ξ, hξ, h⟩ := exists_fibre_card_mul_le E A hAE hA g
  have hE0 : 0 < E.card := Finset.card_pos.mpr ⟨ξ, hAE hξ⟩
  have hB0 : 0 < (B ξ).card := by
    rw [← hB ξ hξ]
    exact Finset.card_pos.mpr ⟨ξ, Finset.mem_filter.mpr ⟨hAE hξ, rfl⟩⟩
  have hBA : A.filter (fun f => g f = g ξ) = B ξ ∩ A := by
    rw [← hB ξ hξ]
    ext f
    simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun hh => ⟨⟨hAE hh.1, hh.2⟩, hh.1⟩, fun hh => ⟨hh.2, hh.1.2⟩⟩
  rw [hB ξ hξ, hBA] at h
  refine ⟨ξ, hξ, hB0, (div_le_div_iff₀ (by exact_mod_cast hE0) (by exact_mod_cast hB0)).mpr ?_⟩
  exact_mod_cast h

private def cylinderClusterObservation (t : ℤ) (R : Finset (Fin (N + 1) × Fin (m + 2)))
    (f : Fin (N + 1) → Fin (m + 2) → ℤ) :
    Finset (Fin (N + 1) × Fin (m + 2)) × (Fin (N + 1) → Fin (m + 2) → ℤ) :=
  (cylinderLowerCluster f t R, fun i j => if (i, j) ∈ cylinderLowerCluster f t R then f i j else 0)

private theorem cylinderClusterObservation_eq_iff (t : ℤ)
    (R : Finset (Fin (N + 1) × Fin (m + 2))) (f ξ : Fin (N + 1) → Fin (m + 2) → ℤ) :
    cylinderClusterObservation t R f = cylinderClusterObservation t R ξ ↔
      cylinderLowerCluster f t R = cylinderLowerCluster ξ t R ∧
        ∀ v ∈ cylinderLowerCluster ξ t R, f v.1 v.2 = ξ v.1 v.2 := by
  constructor
  · intro h
    have hX := congrArg Prod.fst h
    change cylinderLowerCluster f t R = cylinderLowerCluster ξ t R at hX
    refine ⟨hX, ?_⟩
    intro v hv
    have hval := congrFun (congrFun (congrArg Prod.snd h) v.1) v.2
    simpa only [cylinderClusterObservation, hX, Prod.eta, if_pos hv] using hval
  · rintro ⟨hX, hag⟩
    apply Prod.ext hX
    funext i j
    simp only [cylinderClusterObservation, hX]
    split
    · rename_i h
      exact hag (i, j) h
    · rfl

/-- We choose a realized low-cluster observation on the alternating event
whose conditional probability of that event is at least the original probability. -/
theorem exists_alternating_cluster_revelation_probability_ge
    {n : ℕ} (S : Fin (2 * n) → Fin (N + 1)) (K : ℤ)
    (hpos : ∃ f ∈ cylinderHeightFinset N (m + 1) k 0, HasCylinderAlternatingCrossingsAt f K n S) :
    let E := cylinderHeightFinset N (m + 1) k 0
    let A := E.filter fun f => HasCylinderAlternatingCrossingsAt f K n S
    ∃ ξ ∈ A, let B := cylinderClusterRevelation N (m + 1) k ξ 1 (cylinderAlternatingZeroStarts S)
      0 < B.card ∧ (A.card : ℝ) / E.card ≤
        ((B.filter (fun f => HasCylinderAlternatingCrossingsAt f K n S)).card : ℝ) / B.card := by
  let E := cylinderHeightFinset N (m + 1) k 0
  let P (f : Fin (N + 1) → Fin (m + 2) → ℤ) := HasCylinderAlternatingCrossingsAt f K n S
  let A := E.filter P
  let R := cylinderAlternatingZeroStarts (m := m) S
  let g := cylinderClusterObservation 1 R
  have hAE : A ⊆ E := Finset.filter_subset _ _
  have hA : A.Nonempty := by
    obtain ⟨f, hf, hP⟩ := hpos
    exact ⟨f, Finset.mem_filter.mpr ⟨hf, hP⟩⟩
  let B (ξ : Fin (N + 1) → Fin (m + 2) → ℤ) :=
    cylinderClusterRevelation N (m + 1) k ξ 1 R
  have hB (ξ : Fin (N + 1) → Fin (m + 2) → ℤ) :
      E.filter (fun f => g f = g ξ) = B ξ := by
    ext f
    simp only [E, g, B, cylinderClusterRevelation, Finset.mem_filter, cylinderClusterObservation_eq_iff]
  obtain ⟨ξ, hξ, hB0, hprob⟩ := exists_fibre_probability_ge E A hAE hA g B (fun ξ _ => hB ξ)
  have hBA : B ξ ∩ A = (B ξ).filter P := by
    ext f
    simp only [A, Finset.mem_inter, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, (Finset.mem_filter.mp h.1).1, h.2⟩
  refine ⟨ξ, hξ, hB0, ?_⟩
  rw [hBA] at hprob
  exact hprob


/-- Faces meeting at a corner admit a horizontal step followed by a
vertical step, with a step omitted when the corresponding entries agree. -/
theorem meetAtVertex_horizontal_vertical {u v : Fin (N + 1) × Fin (m + 2)}
    (hm : meetAtVertex u v) :
    let w := (v.1, u.2)
    (u = w ∨ CylinderFaceAdjacent u w) ∧ (w = v ∨ CylinderFaceAdjacent w v) := by
  let w := (v.1, u.2)
  refine ⟨?_, ?_⟩
  · change u = w ∨ CylinderFaceAdjacent u w
    rcases hm.1 with hcol | hcol | hcol
    · exact Or.inl (Prod.ext hcol rfl)
    · exact Or.inr (Or.inl ⟨rfl, Or.inr hcol.symm⟩)
    · exact Or.inr (Or.inl ⟨rfl, Or.inl hcol.symm⟩)
  · change w = v ∨ CylinderFaceAdjacent w v
    by_cases hr : u.2 = v.2
    · exact Or.inl (Prod.ext rfl hr)
    · have hn : u.2.val ≠ v.2.val := fun h => hr (Fin.ext h)
      obtain ⟨_, h₁, h₂⟩ := hm
      exact Or.inr (Or.inr ⟨rfl, by
        change u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val
        omega⟩)

/-- A revealed face meeting an unrevealed face at a corner is at the
exploration level or one above it. If it lies in the low cluster itself,
the intervening face is fixed at the upper of these two levels. -/
theorem cylinderClosedLowerCluster_corner_height
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} (hf : IsCylinderHeight f) (t : ℤ)
    (R : Finset (Fin (N + 1) × Fin (m + 2))) {u v : Fin (N + 1) × Fin (m + 2)}
    (hu : u ∉ cylinderClosedLowerCluster f t R) (hv : v ∈ cylinderClosedLowerCluster f t R)
    (huv : meetAtVertex u v) :
    (v ∈ cylinderLowerCluster f t R ∧ f v.1 v.2 = t ∧
      f v.1 u.2 = t + 1) ∨
    (v ∉ cylinderLowerCluster f t R ∧ f v.1 v.2 = t + 1) := by
  by_cases hlow : v ∈ cylinderLowerCluster f t R
  · let w := (v.1, u.2)
    obtain ⟨huw, hwv⟩ := meetAtVertex_horizontal_vertical huv
    have hnot (h : u = v ∨ CylinderFaceAdjacent u v) : False := by
      rcases h with rfl | h
      · exact hu hv
      · exact hu (cylinderClosedLowerCluster_of_adjacent hlow (cylinderFaceAdjacent_symm h))
    have hl : CylinderFaceAdjacent u w := huw.resolve_left (fun h => hnot (h ▸ hwv))
    have hr : CylinderFaceAdjacent w v := hwv.resolve_left (fun h => hnot (h ▸ huw))
    have hw := cylinderClosedLowerCluster_of_adjacent hlow (cylinderFaceAdjacent_symm hr)
    have hval := cylinderClosedLowerCluster_exterior_height hf t R hw hu (cylinderFaceAdjacent_symm hl)
    have hvt := cylinderLowerCluster_height_le hlow
    have hunit := cylinderHeight_adjacent_unit hf hr
    change f v.1 u.2 = t + 1 at hval
    change |f v.1 u.2 - f v.1 v.2| = 1 at hunit
    have heq : f v.1 v.2 = t := by
      rw [abs_of_nonneg (by omega)] at hunit
      omega
    exact Or.inl ⟨hlow, heq, hval⟩
  · exact Or.inr ⟨hlow, cylinderClosedLowerCluster_boundary_height hf t R hv hlow⟩

/-- A high face and a corner neighbour in the unrevealed set can be
joined by two edges within that set. The intermediate face stays on
the row of the high face. -/
theorem exists_intermediate_unrevealed_face
    {D : Finset (Fin (N + 1) × Fin (m + 2))}
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} (hf : IsCylinderHeight f)
    (hbound : ∀ v : Fin (N + 1) × Fin (m + 2), v ∉ D → f v.1 v.2 ≤ 2)
    {u v : D} (hu : 3 < f u.1.1 u.1.2)
    (hm : meetAtVertex u.1 v.1) :
    ∃ w : D, w.1 = (v.1.1, u.1.2) ∧
      (u.1 = w.1 ∨ CylinderFaceAdjacent u.1 w.1) ∧
      (w.1 = v.1 ∨ CylinderFaceAdjacent w.1 v.1) := by
  let w := (v.1.1, u.1.2)
  have hleft : u.1 = w ∨ CylinderFaceAdjacent u.1 w := (meetAtVertex_horizontal_vertical hm).1
  have hright : w = v.1 ∨ CylinderFaceAdjacent w v.1 := (meetAtVertex_horizontal_vertical hm).2
  have hw : w ∈ D := by
    rcases hleft with h | h
    · rw [← h]
      exact u.2
    · by_contra hnot
      have hm := cylinderHeight_adjacent_unit hf h
      have hb := hbound w hnot
      rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hm with h | h <;> omega
  exact ⟨⟨w, hw⟩, rfl, hleft, hright⟩

private theorem component_eq_of_meeting_high_faces
    {D : Finset (Fin (N + 1) × Fin (m + 2))}
    {f : Fin (N + 1) → Fin (m + 2) → ℤ} (hf : IsCylinderHeight f)
    (hbound : ∀ v : Fin (N + 1) × Fin (m + 2), v ∉ D → f v.1 v.2 ≤ 2)
    {K : ℤ} (hK : 3 < K) {u v : D} (hu : f u.1.1 u.1.2 = K)
    (hm : meetAtVertex u.1 v.1) :
    (cylinderFaceGraph D).connectedComponentMk u = (cylinderFaceGraph D).connectedComponentMk v := by
  obtain ⟨w, _, hleft, hright⟩ :=
    exists_intermediate_unrevealed_face hf hbound (by rwa [hu]) hm
  have hu' : (cylinderFaceGraph D).connectedComponentMk u = (cylinderFaceGraph D).connectedComponentMk w :=
    hleft.elim (fun h => congrArg _ (Subtype.ext h))
      (fun h => cylinderFaceGraph_component_eq_of_adjacent (u := u) (v := w) h)
  have hv' : (cylinderFaceGraph D).connectedComponentMk w = (cylinderFaceGraph D).connectedComponentMk v :=
    hright.elim (fun h => congrArg _ (Subtype.ext h))
      (fun h => cylinderFaceGraph_component_eq_of_adjacent (u := w) (v := v) h)
  exact hu'.trans hv'

/-- A vertical level crossing contained in a connected component of the
unrevealed faces. -/
def HasComponentVerticalLevelCrossing
    {D : Finset (Fin (N + 1) × Fin (m + 2))} (c : (cylinderFaceGraph D).ConnectedComponent)
    (f : c.supp → ℤ) (r : Fin (N + 1)) (K : ℤ) : Prop :=
  ∃ (l : ℕ) (v : Fin (l + 1) → c.supp), (v 0).1.1 = (r, 0) ∧
    (v (Fin.last l)).1.1.2 = Fin.last (m + 1) ∧ (∀ i, f (v i) = K) ∧
    ∀ i : Fin l, meetAtVertex (v i.castSucc).1.1 (v i.succ).1.1

/-- A component crossing contains a crossing of every interval of rows.
The selected path starts at the last visit to the lower row before the
first visit to the upper row. All its faces stay in that interval. -/
theorem HasComponentVerticalLevelCrossing.exists_slice
    {D : Finset (Fin (N + 1) × Fin (m + 2))}
    {c : (cylinderFaceGraph D).ConnectedComponent} {f : c.supp → ℤ}
    {r : Fin (N + 1)} {K : ℤ} (h : HasComponentVerticalLevelCrossing c f r K)
    {a b : Fin (m + 2)} (hab : a ≤ b) :
    ∃ (l : ℕ) (v : Fin (l + 1) → c.supp), (v 0).1.1.2 = a ∧
      (v (Fin.last l)).1.1.2 = b ∧
      (∀ i, a ≤ (v i).1.1.2 ∧ (v i).1.1.2 ≤ b ∧ f (v i) = K) ∧
      ∀ i : Fin l, meetAtVertex (v i.castSucc).1.1 (v i.succ).1.1 := by
  obtain ⟨l, v, hbottom, htop, hlevel, hstep⟩ := h
  let row (i : Fin (l + 1)) := (v i).1.1.2
  have h0 : row 0 = 0 := congrArg Prod.snd hbottom
  have hlast : row (Fin.last l) = Fin.last (m + 1) := htop
  have hstep_row (i j : Fin (l + 1)) (hij : i.val + 1 = j.val) :
      (row j).val ≤ (row i).val + 1 := by
    let t : Fin l := ⟨i.val, by omega⟩
    have hi : t.castSucc = i := Fin.ext rfl
    have hj : t.succ = j := Fin.ext hij
    exact (by simpa only [hi, hj] using (hstep t).2.2)
  let B := univ.filter fun i => b ≤ row i
  have hB : B.Nonempty := ⟨Fin.last l, mem_filter.mpr
    ⟨mem_univ _, by rw [hlast]; exact Fin.le_last _⟩⟩
  let j := B.min' hB
  have hj : b ≤ row j := (mem_filter.mp (Finset.min'_mem B hB)).2
  have hj_min (i : Fin (l + 1)) (hi : i < j) : row i < b := by
    by_contra! hbi
    exact hi.not_ge (Finset.min'_le B i (mem_filter.mpr ⟨mem_univ _, hbi⟩))
  have hjrow : row j = b := by
    apply le_antisymm _ hj
    by_cases hz : j = 0
    · rw [hz, h0]
      exact Fin.zero_le _
    · have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun hz' => hz (Fin.ext hz'))
      let i : Fin (l + 1) := ⟨j.val - 1, by omega⟩
      have hij : i < j := by change j.val - 1 < j.val; omega
      have hp := hj_min i hij
      have hs := hstep_row i j (by change j.val - 1 + 1 = j.val; omega)
      change (row j).val ≤ b.val
      change (row i).val < b.val at hp
      omega
  let A := univ.filter fun i => i ≤ j ∧ row i ≤ a
  have hA : A.Nonempty := ⟨0, mem_filter.mpr
    ⟨mem_univ _, Fin.zero_le _, by rw [h0]; exact Fin.zero_le _⟩⟩
  let i := A.max' hA
  obtain ⟨hij, hi⟩ := (mem_filter.mp (Finset.max'_mem A hA)).2
  have hi_max (t : Fin (l + 1)) (hit : i < t) (htj : t ≤ j) : a < row t := by
    by_contra! hat
    exact hit.not_ge (Finset.le_max' A t (mem_filter.mpr ⟨mem_univ _, htj, hat⟩))
  have hirow : row i = a := by
    apply le_antisymm hi
    rcases hij.lt_or_eq with hlt | he
    · let t : Fin (l + 1) := ⟨i.val + 1, by omega⟩
      have hit : i < t := Nat.lt_succ_self _
      have htj : t ≤ j := hlt
      have hp := hi_max t hit htj
      have hs := hstep_row i t rfl
      change a.val < (row t).val at hp
      change a.val ≤ (row i).val
      omega
    · simpa only [he, hjrow] using hab
  let q := j.val - i.val
  have hle : i.val ≤ j.val := hij
  let idx (s : Fin (q + 1)) : Fin (l + 1) := ⟨i.val + s.val, by
    have hs := s.isLt
    dsimp [q] at hs
    omega⟩
  have hidx0 : idx 0 = i := Fin.ext (Nat.add_zero _)
  have hidx1 : idx (Fin.last q) = j := Fin.ext (by change i.val + (j.val - i.val) = j.val; omega)
  refine ⟨q, v ∘ idx, by simpa only [Function.comp_apply, hidx0] using hirow,
    by simpa only [Function.comp_apply, hidx1] using hjrow, ?_, ?_⟩
  · intro s
    have hs := s.isLt
    dsimp [q] at hs
    have his : i ≤ idx s := Nat.le_add_right _ _
    have hsj : idx s ≤ j := by change i.val + s.val ≤ j.val; omega
    refine ⟨?_, ?_, hlevel _⟩
    · rcases his.lt_or_eq with hlt | he
      · exact (hi_max _ hlt hsj).le
      · change a ≤ row (idx s)
        rw [← he, hirow]
    · rcases hsj.lt_or_eq with hlt | he
      · exact (hj_min _ hlt).le
      · change row (idx s) ≤ b
        rw [he, hjrow]
  · intro s
    have hs := s.isLt
    dsimp [q] at hs
    let t : Fin l := ⟨i.val + s.val, by omega⟩
    have ht : t.castSucc = idx s.castSucc := Fin.ext rfl
    have ht' : t.succ = idx s.succ := Fin.ext (by
      change i.val + s.val + 1 = i.val + (s.val + 1)
      omega)
    simpa only [Function.comp_apply, ht, ht'] using hstep t

private theorem rootedVerticalLevelCrossing_iff_component
    {D : Finset (Fin (N + 1) × Fin (m + 2))} {f : Fin (N + 1) → Fin (m + 2) → ℤ}
    (hf : IsCylinderHeight f)
    (hbound : ∀ v : Fin (N + 1) × Fin (m + 2), v ∉ D → f v.1 v.2 ≤ 2)
    {K : ℤ} (hK : 3 < K) (r : Fin (N + 1)) :
    HasRootedVerticalLevelCrossing f r K ↔ ∃ c : (cylinderFaceGraph D).ConnectedComponent,
      HasComponentVerticalLevelCrossing c (fun v => f v.1.1.1 v.1.1.2) r K := by
  constructor
  · rintro ⟨l, v, h0, htop, hlevel, hstep⟩
    have hD (i : Fin (l + 1)) : v i ∈ D := by
      by_contra hn
      have h := hbound (v i) hn
      rw [hlevel i] at h
      omega
    let w (i : Fin (l + 1)) : D := ⟨v i, hD i⟩
    let G := cylinderFaceGraph D
    let c := G.connectedComponentMk (w 0)
    have hc (i : Fin (l + 1)) : G.connectedComponentMk (w i) = c := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have he := component_eq_of_meeting_high_faces hf hbound hK
          (u := w i.castSucc) (v := w i.succ) (hlevel i.castSucc) (hstep i)
        exact he.symm.trans ih
    exact ⟨c, l, fun i => ⟨w i, hc i⟩, h0, htop, hlevel, hstep⟩
  · rintro ⟨c, l, v, h0, htop, hlevel, hstep⟩
    exact ⟨l, fun i => (v i).1.1, h0, htop, hlevel, hstep⟩

/-- The crossings from odd starting indices that belong to this component. -/
def cylinderAlternatingComponentEvent {n : ℕ} (S : Fin (2 * n) → Fin (N + 1)) (K : ℤ)
    {D : Finset (Fin (N + 1) × Fin (m + 2))} (c : (cylinderFaceGraph D).ConnectedComponent)
    (f : c.supp → ℤ) : Prop :=
  ∀ i : Fin (2 * n), i.val % 2 ≠ 0 → (∃ v : c.supp, v.1.1 = (S i, 0)) →
    HasComponentVerticalLevelCrossing c f (S i) K

private theorem cylinderAlternatingRevelation_eq_conditioned (hhalf : 2 * k = N + 1)
    {n : ℕ} {S : Fin (2 * n) → Fin (N + 1)} {K : ℤ} {ξ : Fin (N + 1) → Fin (m + 2) → ℤ}
    (hξ : ξ ∈ cylinderHeightFinset N (m + 1) k 0)
    (hA : HasCylinderAlternatingCrossingsAt ξ K n S) :
    let R := cylinderAlternatingZeroStarts (m := m) S
    cylinderClusterRevelation N (m + 1) k ξ 1 R =
      conditionedCylinderHeights N (m + 1) k 0 (cylinderClosedLowerCluster ξ 1 R)ᶜ ξ :=
  cylinderClusterRevelation_eq_conditioned hhalf hξ 1 _ fun v hv =>
    (cylinderAlternatingZeroStarts_height hA v hv).le.trans (by decide)

/-- Given the revelation of the zero crossings' clusters, the alternating
event is exactly the conjunction of its restrictions to the unrevealed
components. -/
theorem alternatingCrossingsAt_iff_componentEvents (hhalf : 2 * k = N + 1)
    {n : ℕ} {S : Fin (2 * n) → Fin (N + 1)} {K : ℤ} (hK : 3 < K)
    {ξ f : Fin (N + 1) → Fin (m + 2) → ℤ}
    (hξ : ξ ∈ cylinderHeightFinset N (m + 1) k 0)
    (hA : HasCylinderAlternatingCrossingsAt ξ K n S)
    (hf : f ∈ cylinderClusterRevelation N (m + 1) k ξ 1 (cylinderAlternatingZeroStarts S)) :
    let D := (cylinderClosedLowerCluster ξ 1 (cylinderAlternatingZeroStarts S))ᶜ
    HasCylinderAlternatingCrossingsAt f K n S ↔
      ∀ c : (cylinderFaceGraph D).ConnectedComponent,
        cylinderAlternatingComponentEvent S K c (fun v => f v.1.1.1 v.1.1.2) := by
  let R := cylinderAlternatingZeroStarts (m := m) S
  let D := (cylinderClosedLowerCluster ξ 1 R)ᶜ
  let G := cylinderFaceGraph D
  have hξH := ((mem_cylinderHeightFinset_iff hhalf 0).mp hξ).2
  have hfix := hf
  rw [cylinderAlternatingRevelation_eq_conditioned hhalf hξ hA] at hfix
  have hfH := ((mem_cylinderHeightFinset_iff hhalf 0).mp (Finset.mem_filter.mp hfix).1).2
  have hbξ (v : Fin (N + 1) × Fin (m + 2)) (hv : v ∉ D) :
      ξ v.1 v.2 ≤ 2 :=
    cylinderClosedLowerCluster_height_le hξH 1 R
      (by simpa only [D, Finset.mem_compl, not_not] using hv)
  have hbf (v : Fin (N + 1) × Fin (m + 2)) (hv : v ∉ D) :
      f v.1 v.2 ≤ 2 :=
    ((Finset.mem_filter.mp hfix).2 v hv).le.trans (hbξ v hv)
  constructor
  · intro h c i hi hstart
    have hc := (Exists.choose_spec h).2.2.2 i
    rw [if_neg hi] at hc
    obtain ⟨d, hd⟩ := (rootedVerticalLevelCrossing_iff_component hfH hbf hK (S i)).mp hc
    obtain ⟨u, hu⟩ := hstart
    obtain ⟨l, v, hv, ht, hf, hwalk⟩ := hd
    have huv : u.1 = (v 0).1 := Subtype.ext (hu.trans hv.symm)
    have he : c = d := (show G.connectedComponentMk u.1 = c from u.2).symm.trans
      ((congrArg G.connectedComponentMk huv).trans (v 0).2)
    subst d
    exact ⟨l, v, hv, ht, hf, hwalk⟩
  · intro h
    obtain ⟨s, hs, hw, hcol, hcross⟩ := hA
    refine ⟨s, hs, hw, hcol, ?_⟩
    intro i
    by_cases hi : i.val % 2 = 0
    · have hr : (S i, 0) ∈ R :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      rw [if_pos hi]
      exact rootedVerticalLevelCrossing_of_cluster_revelation hξH le_rfl R (S i) hr hf
        (by simpa only [if_pos hi] using hcross i)
    · rw [if_neg hi]
      have hc := hcross i
      rw [if_neg hi] at hc
      obtain ⟨c, l, v, hv, _, _, _⟩ :=
        (rootedVerticalLevelCrossing_iff_component hξH hbξ hK (S i)).mp hc
      exact (rootedVerticalLevelCrossing_iff_component hfH hbf hK (S i)).mpr
        ⟨c, h c i hi ⟨v 0, hv⟩⟩

private def filterSubtypeEquiv {α : Type*} (E : Finset α) (P : α → Prop) :
    (E.filter P : Finset α) ≃ {f : E // P f.1} where
  toFun f := ⟨⟨f.1, (Finset.mem_filter.mp f.2).1⟩, (Finset.mem_filter.mp f.2).2⟩
  invFun f := ⟨f.1.1, Finset.mem_filter.mpr ⟨f.1.2, f.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- On an actual alternating-cluster revelation, the conditional crossing
probability is exactly the product of the component probabilities. -/
theorem alternatingClusterRevelation_probability_eq_prod (hhalf : 2 * k = N + 1)
    {n : ℕ} {S : Fin (2 * n) → Fin (N + 1)} {K : ℤ} (hK : 3 < K)
    {ξ : Fin (N + 1) → Fin (m + 2) → ℤ} (hξ : ξ ∈ cylinderHeightFinset N (m + 1) k 0)
    (hA : HasCylinderAlternatingCrossingsAt ξ K n S) :
    let R := cylinderAlternatingZeroStarts (m := m) S
    let D := (cylinderClosedLowerCluster ξ 1 R)ᶜ
    let B := cylinderClusterRevelation N (m + 1) k ξ 1 R
    let _inst : Fintype (cylinderFaceGraph D).ConnectedComponent := Fintype.ofFinite _
    ((B.filter (fun f => HasCylinderAlternatingCrossingsAt f K n S)).card : ℝ) / B.card =
      ∏ c : (cylinderFaceGraph D).ConnectedComponent,
        let A := cylinderComponentHeights N (m + 1) k 0 D ξ c
        ((A.filter (cylinderAlternatingComponentEvent S K c)).card : ℝ) / A.card := by
  let R := cylinderAlternatingZeroStarts (m := m) S
  let D := (cylinderClosedLowerCluster ξ 1 R)ᶜ
  let B := cylinderClusterRevelation N (m + 1) k ξ 1 R
  let C := (cylinderFaceGraph D).ConnectedComponent
  let : Fintype C := Fintype.ofFinite _
  let P (f : Fin (N + 1) → Fin (m + 2) → ℤ) := HasCylinderAlternatingCrossingsAt f K n S
  let E := conditionedCylinderHeights N (m + 1) k 0 D ξ
  let A (c : C) := cylinderComponentHeights N (m + 1) k 0 D ξ c
  let Q (c : C) (u : c.supp → ℤ) := cylinderAlternatingComponentEvent S K c u
  let e : E ≃ ((c : C) → A c) := conditionedCylinderHeightComponentEquiv hhalf 0 D hξ
  have hBE : B = E := cylinderAlternatingRevelation_eq_conditioned hhalf hξ hA
  have hev (f : E) : P f.1 ↔ ∀ c, Q c (e f c).1 := by
    have hf : f.1 ∈ B := hBE.symm ▸ f.2
    have h := alternatingCrossingsAt_iff_componentEvents hhalf hK hξ hA hf
    change P f.1 ↔ ∀ c : C, Q c (fun v => f.1 v.1.1.1 v.1.1.2) at h
    exact h
  let e₁ : {f : E // P f.1} ≃ {g : (c : C) → A c // ∀ c, Q c (g c).1} :=
    e.subtypeEquiv hev
  let e₂ : {g : (c : C) → A c // ∀ c, Q c (g c).1} ≃ ((c : C) → {u : A c // Q c u.1}) :=
    { toFun := fun g c => ⟨g.1 c, g.2 c⟩
      invFun := fun g => ⟨fun c => (g c).1, fun c => (g c).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₃ := Equiv.piCongrRight fun c : C => (filterSubtypeEquiv (A c) (Q c)).symm
  have hcount := Nat.card_congr ((filterSubtypeEquiv E P).trans (e₁.trans (e₂.trans e₃)))
  rw [Nat.card_pi] at hcount
  have hcount' : (E.filter P).card = ∏ c : C, ((A c).filter (Q c)).card := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hcount
  have htotal : E.card = ∏ c : C, (A c).card :=
    card_conditionedCylinderHeights_eq_prod hhalf 0 D hξ
  change ((B.filter P).card : ℝ) / B.card =
    ∏ c : C, (((A c).filter (Q c)).card : ℝ) / (A c).card
  rw [hBE, hcount', htotal]
  simp only [Nat.cast_prod, Finset.prod_div_distrib]


/-- We transfer any positive prescribed-start cylinder probability to the
product for a realized exploration. This applies to the exponential lower
bound from the square-ice free energy. -/
theorem exists_alternatingComponentProduct_of_config_probability_lower
    (hhalf : 2 * k = N + 1) {n : ℕ} (S : Fin (2 * n) → Fin (N + 1))
    {K : ℤ} (hK : 3 < K) {p : ℝ} (hp : 0 < p)
    (hprob : p ≤ (Nat.card {ω : CylinderSectorConfig (N + 1) (m + 1) k //
       ω.IceRule ∧ HasCylinderAlternatingCrossingsAt ω.heightFunction K n S} : ℝ) /
         cylinderSectorPartition 1 (N + 1) (m + 1) k) :
    ∃ ξ ∈ cylinderHeightFinset N (m + 1) k 0,
      HasCylinderAlternatingCrossingsAt ξ K n S ∧
        let R := cylinderAlternatingZeroStarts (m := m) S
        let D := (cylinderClosedLowerCluster ξ 1 R)ᶜ
        let _inst : Fintype (cylinderFaceGraph D).ConnectedComponent := Fintype.ofFinite _
        p ≤ ∏ c : (cylinderFaceGraph D).ConnectedComponent,
          let A := cylinderComponentHeights N (m + 1) k 0 D ξ c
          ((A.filter (cylinderAlternatingComponentEvent S K c)).card : ℝ) / A.card := by
  let E := cylinderHeightFinset N (m + 1) k 0
  let P (f : Fin (N + 1) → Fin (m + 2) → ℤ) := HasCylinderAlternatingCrossingsAt f K n S
  let A := E.filter P
  have hcount := Nat.card_congr ((cylinderHeightEventEquiv (m := m + 1) hhalf P).trans
    (filterSubtypeEquiv E P).symm)
  change Nat.card {ω : CylinderSectorConfig (N + 1) (m + 1) k // ω.IceRule ∧ P ω.heightFunction} =
    Nat.card (A : Finset _) at hcount
  have hAcard : Nat.card (A : Finset _) = A.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hAcard] at hcount
  have hEcard := cylinderHeightFinset_card (m := m + 1) hhalf 0
  change E.card = Nat.card {ω : CylinderSectorConfig (N + 1) (m + 1) k // ω.IceRule} at hEcard
  rw [cylinderSectorPartition_one, ← hEcard] at hprob
  change p ≤ (Nat.card {ω : CylinderSectorConfig (N + 1) (m + 1) k //
    ω.IceRule ∧ P ω.heightFunction} : ℝ) / E.card at hprob
  rw [hcount] at hprob
  have hpos : ∃ f ∈ E, P f := by
    have hA : A.Nonempty := by
      by_contra h
      have ha := Finset.not_nonempty_iff_eq_empty.mp h
      rw [ha, Finset.card_empty, Nat.cast_zero, zero_div] at hprob
      exact hp.not_ge hprob
    obtain ⟨f, hf⟩ := hA
    exact ⟨f, (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2⟩
  obtain ⟨ξ, hξ, _, hcond⟩ := exists_alternating_cluster_revelation_probability_ge S K hpos
  obtain ⟨hξE, hξP⟩ := Finset.mem_filter.mp hξ
  refine ⟨ξ, hξE, hξP, ?_⟩
  exact hprob.trans (hcond.trans (alternatingClusterRevelation_probability_eq_prod hhalf hK hξE hξP).le)

end
end SquareIce.Environment.Torus.SixVertexRowTrace
