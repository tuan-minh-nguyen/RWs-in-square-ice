import SquareIce.TorusLimit.E8ComponentSignCount
import SquareIce.TorusLimit.DKKLMAuxiliary

/-!
# The two odd-face graphs for the E8 completion count

Every edge is indexed by the unit square whose odd diagonal is its dual.
Deleting the plus-signed or minus-signed open even edges gives the two
component graphs. Their union contains every odd diagonal whenever the two
deleted sets are disjoint.
-/

open scoped BigOperators
open SquareIce.Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.OddSpinCompletion

open InfiniteVolume SimpleGraph

variable {L : ℕ}

/-- Face parity is independent of the representative modulo an even period. -/
lemma evenFace_iff_of_vertexMod_eq (hL : Even L) {x y : Lattice}
    (hxy : vertexMod L x = vertexMod L y) : EvenFace x ↔ EvenFace y := by
  have hL' : Even (L : ℤ) := by exact_mod_cast hL
  obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x.1 y.1 L).mp
    (congrArg Prod.fst hxy)
  obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x.2 y.2 L).mp
    (congrArg Prod.snd hxy)
  have he₁ : Even (y.1 - x.1) := ha.symm ▸ hL'.mul_right a
  have he₂ : Even (y.2 - x.2) := hb.symm ▸ hL'.mul_right b
  unfold EvenFace
  rcases he₁ with ⟨a', ha'⟩
  rcases he₂ with ⟨b', hb'⟩
  exact ⟨fun ⟨k, hk⟩ => ⟨k + a' + b', by omega⟩,
    fun ⟨k, hk⟩ => ⟨k - a' - b', by omega⟩⟩

/-- The odd faces of an even-period square torus. -/
abbrev OddVertex (L : ℕ) : Type := {u : Vertex L // OddFace (vertexRep L u)}

/-- Project an odd planar face to the odd torus faces. -/
def oddVertexOf [NeZero L] (hL : Even L) (x : Lattice) (hx : OddFace x) : OddVertex L :=
  ⟨vertexMod L x, by
    have hp := (evenFace_iff_of_vertexMod_eq hL (vertexMod_vertexRep L (vertexMod L x))).symm
    exact (evenFace_or_oddFace _).resolve_left (fun he => not_evenFace_of_oddFace hx (hp.mpr he))⟩

@[simp] lemma oddVertexOf_val [NeZero L] (hL : Even L) (x : Lattice) (hx : OddFace x) :
    (oddVertexOf hL x hx).1 = vertexMod L x := rfl

lemma oddVertex_nonempty [NeZero L] (hL : Even L) : Nonempty (OddVertex L) := by
  refine ⟨oddVertexOf hL (1, 0) ?_⟩
  norm_num [OddFace, Int.odd_iff]

/-- A directed odd diagonal, with its unit-square index. -/
def OddDiagonalStep (u v : OddVertex L) : Prop :=
  ∃ x : Vertex L,
    u.1 = vertexMod L (oddDiagonal (vertexRep L x)).1 ∧
    v.1 = vertexMod L (oddDiagonal (vertexRep L x)).2

/-- The graph of all odd diagonals. -/
noncomputable def oddDiagonalGraph (L : ℕ) : SimpleGraph (OddVertex L) :=
  SimpleGraph.fromRel OddDiagonalStep

/-- The odd graph whose edges are dual to even edges outside `B`. -/
noncomputable def oddOpenGraph (B : Finset (Vertex L)) : SimpleGraph (OddVertex L) :=
  SimpleGraph.fromRel fun u v => ∃ x : Vertex L, x ∉ B ∧
    u.1 = vertexMod L (oddDiagonal (vertexRep L x)).1 ∧
    v.1 = vertexMod L (oddDiagonal (vertexRep L x)).2

/-- The first component graph in the E8 decomposition. -/
noncomputable abbrev oddPlusGraph (Bplus : Finset (Vertex L)) : SimpleGraph (OddVertex L) :=
  oddOpenGraph Bplus

/-- The second component graph in the E8 decomposition. -/
noncomputable abbrev oddMinusGraph (Bminus : Finset (Vertex L)) : SimpleGraph (OddVertex L) :=
  oddOpenGraph Bminus

@[simp] lemma oddOpenGraph_empty : oddOpenGraph (∅ : Finset (Vertex L)) = oddDiagonalGraph L := by
  ext u v
  simp only [oddOpenGraph, oddDiagonalGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · refine ⟨hne, Or.inl ?_⟩
      obtain ⟨x, _, hu, hv⟩ := h
      exact ⟨x, hu, hv⟩
    · refine ⟨hne, Or.inr ?_⟩
      obtain ⟨x, _, hu, hv⟩ := h
      exact ⟨x, hu, hv⟩
  · rintro ⟨hne, h | h⟩
    · refine ⟨hne, Or.inl ?_⟩
      obtain ⟨x, hu, hv⟩ := h
      exact ⟨x, by simp, hu, hv⟩
    · refine ⟨hne, Or.inr ?_⟩
      obtain ⟨x, hu, hv⟩ := h
      exact ⟨x, by simp, hu, hv⟩

/-- Disjoint deleted sets leave every odd diagonal in the union graph. -/
lemma oddDiagonalGraph_le_sup_of_disjoint {Bplus Bminus : Finset (Vertex L)}
    (hd : Disjoint Bplus Bminus) : oddDiagonalGraph L ≤ oddOpenGraph Bplus ⊔ oddOpenGraph Bminus := by
  intro u v huv
  rw [oddDiagonalGraph, SimpleGraph.fromRel_adj] at huv
  rw [sup_adj]
  rw [Finset.disjoint_left] at hd
  have hnot (x : Vertex L) : x ∉ Bplus ∨ x ∉ Bminus := by
    by_cases hx : x ∈ Bplus
    · exact Or.inr (fun hm => hd hx hm)
    · exact Or.inl hx
  rcases huv with ⟨hne, h | h⟩
  · obtain ⟨x, hu, hv⟩ := h
    rcases hnot x with hx | hx
    · exact Or.inl ⟨hne, Or.inl ⟨x, hx, hu, hv⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨x, hx, hu, hv⟩⟩
  · obtain ⟨x, hu, hv⟩ := h
    rcases hnot x with hx | hx
    · exact Or.inl ⟨hne, Or.inr ⟨x, hx, hu, hv⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨x, hx, hu, hv⟩⟩

/-- An even period does not identify the two ends of a unit diagonal. -/
lemma vertexMod_ne_of_even_of_diagonalAdjacent [NeZero L] (hL : Even L)
    {x y : Lattice} (hxy : DiagonalAdjacent x y) : vertexMod L x ≠ vertexMod L y := by
  have hL0 : L ≠ 0 := NeZero.ne L
  have hL2 : 2 ≤ L := by
    obtain ⟨k, hk⟩ := hL
    omega
  intro heq
  have hfst := congrArg Prod.fst heq
  rcases hxy with rfl | rfl | rfl | rfl <;>
    simp only [vertexMod, Prod.fst_add, Prod.fst_sub] at hfst
  all_goals
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mp hfst
    rw [Int.natCast_dvd] at hd
    have hle : L ≤ 1 := Nat.le_of_dvd (by norm_num) (by convert hd using 1; omega)
    omega

/-- The northeast diagonal is an edge of the full odd graph. -/
lemma oddDiagonalGraph_adj_northeast [NeZero L] (hL : Even L)
    (x : Lattice) (hx : OddFace x) :
    (oddDiagonalGraph L).Adj (oddVertexOf hL x hx)
      (oddVertexOf hL (x + (1, 1))
        (oddFace_of_diagonal (show DiagonalAdjacent x (x + (1, 1)) from Or.inl rfl) hx)) := by
  have hne : oddVertexOf hL x hx ≠
      oddVertexOf hL (x + (1, 1))
        (oddFace_of_diagonal (show DiagonalAdjacent x (x + (1, 1)) from Or.inl rfl) hx) := by
    intro heq
    exact vertexMod_ne_of_even_of_diagonalAdjacent hL (Or.inl rfl)
      (congrArg Subtype.val heq)
  have hrep : OddFace (vertexRep L (vertexMod L x)) := (oddVertexOf hL x hx).2
  refine ⟨hne, Or.inl ⟨vertexMod L x, ?_, ?_⟩⟩
  · change vertexMod L x = vertexMod L (oddDiagonal (vertexRep L (vertexMod L x))).1
    rw [oddDiagonal, if_neg (not_evenFace_of_oddFace hrep)]
    exact (vertexMod_vertexRep L (vertexMod L x)).symm
  · change vertexMod L (x + (1, 1)) =
      vertexMod L (oddDiagonal (vertexRep L (vertexMod L x))).2
    rw [oddDiagonal, if_neg (not_evenFace_of_oddFace hrep)]
    simp only [vertexMod_add, vertexMod_vertexRep]

/-- The northwest diagonal is an edge of the full odd graph. -/
lemma oddDiagonalGraph_adj_northwest [NeZero L] (hL : Even L)
    (x : Lattice) (hx : OddFace x) :
    (oddDiagonalGraph L).Adj (oddVertexOf hL x hx)
      (oddVertexOf hL (x + (-1, 1))
        (oddFace_of_diagonal
          (show DiagonalAdjacent x (x + (-1, 1)) from Or.inr (Or.inr (Or.inr (by abel)))) hx)) := by
  let y := x - (1, 0)
  have hy : EvenFace y := by
    rw [OddFace, Int.odd_iff] at hx
    rw [EvenFace, Int.even_iff]
    simp only [y, Prod.fst_sub, Prod.snd_sub]
    omega
  have hxodd : OddFace (x + (-1, 1)) :=
    oddFace_of_diagonal
      (show DiagonalAdjacent x (x + (-1, 1)) from Or.inr (Or.inr (Or.inr (by abel)))) hx
  have hne : oddVertexOf hL x hx ≠ oddVertexOf hL (x + (-1, 1)) hxodd := by
    intro heq
    exact vertexMod_ne_of_even_of_diagonalAdjacent hL
      (show DiagonalAdjacent x (x + (-1, 1)) from Or.inr (Or.inr (Or.inr (by abel))))
      (congrArg Subtype.val heq)
  have hrep : EvenFace (vertexRep L (vertexMod L y)) :=
    (evenFace_iff_of_vertexMod_eq hL (vertexMod_vertexRep L (vertexMod L y))).mpr hy
  refine ⟨hne, Or.inl ⟨vertexMod L y, ?_, ?_⟩⟩
  · change vertexMod L x = vertexMod L (oddDiagonal (vertexRep L (vertexMod L y))).1
    simp only [oddDiagonal, if_pos hrep]
    conv_rhs => rw [vertexMod_add, vertexMod_vertexRep]
    rw [← vertexMod_add]
    congr 1
    dsimp [y]
    abel
  · change vertexMod L (x + (-1, 1)) =
      vertexMod L (oddDiagonal (vertexRep L (vertexMod L y))).2
    simp only [oddDiagonal, if_pos hrep]
    conv_rhs => rw [vertexMod_add, vertexMod_vertexRep]
    rw [← vertexMod_add]
    congr 1
    dsimp [y]
    abel


/-- Northeast diagonal edge in the graph deleting `B`. -/
lemma oddOpenGraph_adj_northeast [NeZero L] (hL : Even L)
    (x : Lattice) (hx : OddFace x) (B : Finset (Vertex L))
    (hxB : vertexMod L x ∉ B) :
    (oddOpenGraph B).Adj (oddVertexOf hL x hx)
      (oddVertexOf hL (x + (1, 1))
        (oddFace_of_diagonal (show DiagonalAdjacent x (x + (1, 1)) from Or.inl rfl) hx)) := by
  have hne : oddVertexOf hL x hx ≠
      oddVertexOf hL (x + (1, 1))
        (oddFace_of_diagonal (show DiagonalAdjacent x (x + (1, 1)) from Or.inl rfl) hx) := by
    intro heq
    exact vertexMod_ne_of_even_of_diagonalAdjacent hL (Or.inl rfl)
      (congrArg Subtype.val heq)
  have hrep : OddFace (vertexRep L (vertexMod L x)) := (oddVertexOf hL x hx).2
  refine ⟨hne, Or.inl ⟨vertexMod L x, hxB, ?_, ?_⟩⟩
  · change vertexMod L x = vertexMod L (oddDiagonal (vertexRep L (vertexMod L x))).1
    rw [oddDiagonal, if_neg (not_evenFace_of_oddFace hrep)]
    exact (vertexMod_vertexRep L (vertexMod L x)).symm
  · change vertexMod L (x + (1, 1)) =
      vertexMod L (oddDiagonal (vertexRep L (vertexMod L x))).2
    rw [oddDiagonal, if_neg (not_evenFace_of_oddFace hrep)]
    simp only [vertexMod_add, vertexMod_vertexRep]

/-- Northwest diagonal edge in the graph deleting `B`. -/
lemma oddOpenGraph_adj_northwest [NeZero L] (hL : Even L)
    (x : Lattice) (hx : OddFace x) (B : Finset (Vertex L))
    (hxB : vertexMod L (x - (1, 0)) ∉ B) :
    (oddOpenGraph B).Adj (oddVertexOf hL x hx)
      (oddVertexOf hL (x + (-1, 1))
        (oddFace_of_diagonal
          (show DiagonalAdjacent x (x + (-1, 1)) from Or.inr (Or.inr (Or.inr (by abel)))) hx)) := by
  let y := x - (1, 0)
  have hy : EvenFace y := by
    rw [OddFace, Int.odd_iff] at hx
    rw [EvenFace, Int.even_iff]
    simp only [y, Prod.fst_sub, Prod.snd_sub]
    omega
  have hxodd : OddFace (x + (-1, 1)) :=
    oddFace_of_diagonal
      (show DiagonalAdjacent x (x + (-1, 1)) from Or.inr (Or.inr (Or.inr (by abel)))) hx
  have hne : oddVertexOf hL x hx ≠ oddVertexOf hL (x + (-1, 1)) hxodd := by
    intro heq
    exact vertexMod_ne_of_even_of_diagonalAdjacent hL
      (show DiagonalAdjacent x (x + (-1, 1)) from Or.inr (Or.inr (Or.inr (by abel))))
      (congrArg Subtype.val heq)
  have hrep : EvenFace (vertexRep L (vertexMod L y)) :=
    (evenFace_iff_of_vertexMod_eq hL (vertexMod_vertexRep L (vertexMod L y))).mpr hy
  refine ⟨hne, Or.inl ⟨vertexMod L y, hxB, ?_, ?_⟩⟩
  · change vertexMod L x = vertexMod L (oddDiagonal (vertexRep L (vertexMod L y))).1
    simp only [oddDiagonal, if_pos hrep]
    conv_rhs => rw [vertexMod_add, vertexMod_vertexRep]
    rw [← vertexMod_add]
    congr 1
    dsimp [y]
    abel
  · change vertexMod L (x + (-1, 1)) =
      vertexMod L (oddDiagonal (vertexRep L (vertexMod L y))).2
    simp only [oddDiagonal, if_pos hrep]
    conv_rhs => rw [vertexMod_add, vertexMod_vertexRep]
    rw [← vertexMod_add]
    congr 1
    dsimp [y]
    abel

lemma oddVertexOf_congr [NeZero L] (hL : Even L) {x y : Lattice}
    (hxy : x = y) (hx : OddFace x) (hy : OddFace y) :
    oddVertexOf hL x hx = oddVertexOf hL y hy := by
  cases hxy
  rfl

lemma oddFace_add_horizontalNat (x : Lattice) (hx : OddFace x) (n : ℕ) :
    OddFace (x + (2 * (n : ℤ), 0)) := by
  rw [OddFace, Int.odd_iff] at hx ⊢
  simp only [Prod.fst_add, Prod.snd_add]
  omega

lemma oddFace_add_verticalNat (x : Lattice) (hx : OddFace x) (n : ℕ) :
    OddFace (x + (0, 2 * (n : ℤ))) := by
  rw [OddFace, Int.odd_iff] at hx ⊢
  simp only [Prod.fst_add, Prod.snd_add]
  omega

/-- Two diagonal steps move an odd face horizontally by two. -/
lemma oddDiagonalGraph_reachable_horizontal_two [NeZero L] (hL : Even L)
    (x : Lattice) (hx : OddFace x) :
    (oddDiagonalGraph L).Reachable (oddVertexOf hL x hx)
      (oddVertexOf hL (x + (2, 0)) (oddFace_add_horizontalNat x hx 1)) := by
  have h₁ := (oddDiagonalGraph_adj_northeast hL x hx).reachable
  have h₂ := (oddDiagonalGraph_adj_northwest hL (x + (2, 0))
    (oddFace_add_horizontalNat x hx 1)).symm.reachable
  have heq : x + (2, 0) + (-1, 1) = x + (1, 1) := by abel
  have hs : oddVertexOf hL (x + (2, 0) + (-1, 1))
      (by exact oddFace_add_horizontalNat x hx 1 |> fun h =>
        oddFace_of_diagonal (show DiagonalAdjacent (x + (2, 0)) (x + (2, 0) + (-1, 1)) from
          Or.inr (Or.inr (Or.inr (by abel)))) h) =
      oddVertexOf hL (x + (1, 1)) (oddFace_of_diagonal (Or.inl rfl) hx) :=
    oddVertexOf_congr hL heq _ _
  rw [hs] at h₂
  exact h₁.trans h₂

/-- Two diagonal steps move an odd face vertically by two. -/
lemma oddDiagonalGraph_reachable_vertical_two [NeZero L] (hL : Even L)
    (x : Lattice) (hx : OddFace x) :
    (oddDiagonalGraph L).Reachable (oddVertexOf hL x hx)
      (oddVertexOf hL (x + (0, 2)) (oddFace_add_verticalNat x hx 1)) := by
  have h₁ := (oddDiagonalGraph_adj_northeast hL x hx).reachable
  have hxy : OddFace (x + (1, 1)) := oddFace_of_diagonal (Or.inl rfl) hx
  have h₂ := (oddDiagonalGraph_adj_northwest hL (x + (1, 1)) hxy).reachable
  have heq : x + (1, 1) + (-1, 1) = x + (0, 2) := by abel
  have hs := oddVertexOf_congr hL heq
    (oddFace_of_diagonal (show DiagonalAdjacent (x + (1, 1)) (x + (1, 1) + (-1, 1)) from
      Or.inr (Or.inr (Or.inr (by abel)))) hxy)
    (oddFace_add_verticalNat x hx 1)
  rw [hs] at h₂
  exact h₁.trans h₂

lemma oddDiagonalGraph_reachable_horizontal_nat [NeZero L] (hL : Even L)
    (x : Lattice) (hx : OddFace x) (n : ℕ) :
    (oddDiagonalGraph L).Reachable (oddVertexOf hL x hx)
      (oddVertexOf hL (x + (2 * (n : ℤ), 0)) (oddFace_add_horizontalNat x hx n)) := by
  induction n with
  | zero =>
      have hs := oddVertexOf_congr hL (show x + (2 * ((0 : ℕ) : ℤ), 0) = x by simp)
        (oddFace_add_horizontalNat x hx 0) hx
      rw [hs]
  | succ n ih =>
      have hstep := oddDiagonalGraph_reachable_horizontal_two hL
        (x + (2 * (n : ℤ), 0)) (oddFace_add_horizontalNat x hx n)
      have h := ih.trans hstep
      have hs := oddVertexOf_congr hL
        (show x + (2 * ((n + 1 : ℕ) : ℤ), 0) = x + (2 * (n : ℤ), 0) + (2, 0) by
          apply Prod.ext
          case fst => simp; ring
          case snd => simp)
        (oddFace_add_horizontalNat x hx (n + 1))
        (oddFace_add_horizontalNat (x + (2 * (n : ℤ), 0))
          (oddFace_add_horizontalNat x hx n) 1)
      rw [hs]
      exact h

lemma oddDiagonalGraph_reachable_vertical_nat [NeZero L] (hL : Even L)
    (x : Lattice) (hx : OddFace x) (n : ℕ) :
    (oddDiagonalGraph L).Reachable (oddVertexOf hL x hx)
      (oddVertexOf hL (x + (0, 2 * (n : ℤ))) (oddFace_add_verticalNat x hx n)) := by
  induction n with
  | zero =>
      have hs := oddVertexOf_congr hL (show x + (0, 2 * ((0 : ℕ) : ℤ)) = x by simp)
        (oddFace_add_verticalNat x hx 0) hx
      rw [hs]
  | succ n ih =>
      have hstep := oddDiagonalGraph_reachable_vertical_two hL
        (x + (0, 2 * (n : ℤ))) (oddFace_add_verticalNat x hx n)
      have h := ih.trans hstep
      have hs := oddVertexOf_congr hL
        (show x + (0, 2 * ((n + 1 : ℕ) : ℤ)) = x + (0, 2 * (n : ℤ)) + (0, 2) by
          apply Prod.ext
          case fst => simp
          case snd => simp; ring)
        (oddFace_add_verticalNat x hx (n + 1))
        (oddFace_add_verticalNat (x + (0, 2 * (n : ℤ)))
          (oddFace_add_verticalNat x hx n) 1)
      rw [hs]
      exact h

/-- Every odd torus face is reachable from the odd face `(1,0)`. -/
lemma oddDiagonalGraph_reachable_of_anchor [NeZero L] (hL : Even L) (u : OddVertex L) :
    (oddDiagonalGraph L).Reachable
      (oddVertexOf hL (1, 0) (by norm_num [OddFace, Int.odd_iff])) u := by
  let a := u.1.1.val
  let b := u.1.2.val
  have hu : OddFace ((a : ℤ), (b : ℤ)) := u.2
  have hp : (a % 2 = 1 ∧ b % 2 = 0) ∨ (a % 2 = 0 ∧ b % 2 = 1) := by
    rw [OddFace, Int.odd_iff] at hu
    omega
  have hanchor : OddFace (1, 0) := by norm_num [OddFace, Int.odd_iff]
  rcases hp with hp | hp
  · have ha : 1 + 2 * (a / 2) = a := by
      have h := Nat.mod_add_div a 2
      omega
    have hb : 2 * (b / 2) = b := by
      have h := Nat.mod_add_div b 2
      omega
    have hh := oddDiagonalGraph_reachable_horizontal_nat hL (1, 0) hanchor (a / 2)
    have hv := oddDiagonalGraph_reachable_vertical_nat hL
      ((1, 0) + (2 * ((a / 2 : ℕ) : ℤ), 0))
      (oddFace_add_horizontalNat (1, 0) hanchor (a / 2)) (b / 2)
    let z : Lattice := (1, 0) + (2 * ((a / 2 : ℕ) : ℤ), 0) +
      (0, 2 * ((b / 2 : ℕ) : ℤ))
    have hz : OddFace z := oddFace_add_verticalNat _ (oddFace_add_horizontalNat _ hanchor _) _
    have hpath : (oddDiagonalGraph L).Reachable (oddVertexOf hL (1, 0) hanchor)
        (oddVertexOf hL z hz) := hh.trans hv
    have hzrep : z = vertexRep L u.1 := by
      apply Prod.ext
      case fst =>
        simp only [z, vertexRep, Prod.fst_add, add_zero]
        change ((1 + 2 * (a / 2) : ℕ) : ℤ) = (a : ℤ)
        exact_mod_cast ha
      case snd =>
        simp only [z, vertexRep, Prod.snd_add, add_zero, zero_add]
        change ((2 * (b / 2) : ℕ) : ℤ) = (b : ℤ)
        exact_mod_cast hb
    have heq : oddVertexOf hL z hz = u := by
      apply Subtype.ext
      change vertexMod L z = u.1
      rw [hzrep, vertexMod_vertexRep]
    rw [← heq]
    exact hpath
  · have ha : 2 * (a / 2) = a := by
      have h := Nat.mod_add_div a 2
      omega
    have hb : 1 + 2 * (b / 2) = b := by
      have h := Nat.mod_add_div b 2
      omega
    have hbase : OddFace (0, 1) := by norm_num [OddFace, Int.odd_iff]
    have hfirst : (oddDiagonalGraph L).Reachable (oddVertexOf hL (1, 0) hanchor)
        (oddVertexOf hL (0, 1) hbase) := by
      have h := (oddDiagonalGraph_adj_northwest hL (1, 0) hanchor).reachable
      have heq : oddVertexOf hL ((1, 0) + (-1, 1))
          (oddFace_of_diagonal
            (show DiagonalAdjacent (1, 0) ((1, 0) + (-1, 1)) from
              Or.inr (Or.inr (Or.inr (by abel)))) hanchor) = oddVertexOf hL (0, 1) hbase :=
        oddVertexOf_congr hL (by norm_num) _ _
      rw [heq] at h
      exact h
    have hh := oddDiagonalGraph_reachable_horizontal_nat hL (0, 1) hbase (a / 2)
    have hv := oddDiagonalGraph_reachable_vertical_nat hL
      ((0, 1) + (2 * ((a / 2 : ℕ) : ℤ), 0))
      (oddFace_add_horizontalNat (0, 1) hbase (a / 2)) (b / 2)
    let z : Lattice := (0, 1) + (2 * ((a / 2 : ℕ) : ℤ), 0) +
      (0, 2 * ((b / 2 : ℕ) : ℤ))
    have hz : OddFace z := oddFace_add_verticalNat _ (oddFace_add_horizontalNat _ hbase _) _
    have hpath : (oddDiagonalGraph L).Reachable (oddVertexOf hL (0, 1) hbase)
        (oddVertexOf hL z hz) := hh.trans hv
    have hzrep : z = vertexRep L u.1 := by
      apply Prod.ext
      case fst =>
        simp only [z, vertexRep, Prod.fst_add, add_zero, zero_add]
        change ((2 * (a / 2) : ℕ) : ℤ) = (a : ℤ)
        exact_mod_cast ha
      case snd =>
        simp only [z, vertexRep, Prod.snd_add, add_zero]
        change ((1 + 2 * (b / 2) : ℕ) : ℤ) = (b : ℤ)
        exact_mod_cast hb
    have heq : oddVertexOf hL z hz = u := by
      apply Subtype.ext
      change vertexMod L z = u.1
      rw [hzrep, vertexMod_vertexRep]
    rw [← heq]
    exact hfirst.trans hpath

/-- The full odd diagonal graph of a positive even torus is preconnected. -/
lemma oddDiagonalGraph_preconnected [NeZero L] (hL : Even L) :
    (oddDiagonalGraph L).Preconnected := by
  intro u v
  exact (oddDiagonalGraph_reachable_of_anchor hL u).symm.trans
    (oddDiagonalGraph_reachable_of_anchor hL v)

/-- The union of the two odd component graphs is preconnected. -/
lemma oddOpenGraph_sup_preconnected_of_disjoint [NeZero L] (hL : Even L)
    {Bplus Bminus : Finset (Vertex L)} (hd : Disjoint Bplus Bminus) :
    (oddOpenGraph Bplus ⊔ oddOpenGraph Bminus).Preconnected :=
  (oddDiagonalGraph_preconnected hL).mono (oddDiagonalGraph_le_sup_of_disjoint hd)

/-- Exact odd-spin range cardinality on the two actual odd graphs. -/
theorem card_spinRange_oddOpenGraph [NeZero L] (hL : Even L)
    (Bplus Bminus : Finset (Vertex L)) (hd : Disjoint Bplus Bminus) :
    Nat.card (spinRange (oddPlusGraph Bplus) (oddMinusGraph Bminus)) =
      2 ^ (Nat.card (oddPlusGraph Bplus).ConnectedComponent +
        Nat.card (oddMinusGraph Bminus).ConnectedComponent - 1) := by
  let _ : Nonempty (OddVertex L) := oddVertex_nonempty hL
  exact card_spinRange _ _ (oddOpenGraph_sup_preconnected_of_disjoint hL hd)

end SquareIce.TorusLimit.DKKLMAuxiliary.OddSpinCompletion
