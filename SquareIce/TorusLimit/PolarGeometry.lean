import SquareIce.TorusLimit.DKKLMPolarWeight
import SquareIce.TorusLimit.PartialCircuitBlocking
import SquareIce.TorusLimit.DKKLMOddGraphs

set_option linter.style.haveILetI false

open SquareIce Environment.Torus
open SquareIce.RaySpinka.PlanarDuality

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume


lemma ordinaryAdjacent_of_adjacent {x y : Lattice} (h : Adjacent x y) :
    OrdinaryAdjacent x y := by
  rw [ordinaryAdjacent_iff_coords]
  rcases h with rfl | rfl | rfl | rfl <;> simp

lemma vertexRep_vertexMod_of_coords (L : ℕ) [NeZero L] {x : Lattice}
    (hx1 : 0 ≤ x.1) (hx1L : x.1 < (L : ℤ))
    (hx2 : 0 ≤ x.2) (hx2L : x.2 < (L : ℤ)) :
    vertexRep L (vertexMod L x) = x := by
  apply Prod.ext
  · change (((x.1 : ZMod L).val : ℤ)) = x.1
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hx1 hx1L]
  · change (((x.2 : ZMod L).val : ℤ)) = x.2
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hx2 hx2L]

lemma agreementCircuitPolygon_vert_mem'
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) [NeZero γ.dropLast.length]
    (i : ZMod (agreementCircuitPolygon C).n) :
    (agreementCircuitPolygon C).vert i ∈ γ := by
  change ZMod γ.dropLast.length at i
  rw [agreementCircuitPolygon_vert C i]
  exact List.mem_of_mem_dropLast (List.get_mem γ.dropLast ⟨i.val, i.val_lt⟩)

lemma coords_of_mem_agreementCircuitInterior
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {z : Lattice}
    (hz : Pick.toReal z ∈ boundedComplementInterior (agreementCircuitPolygon C))
    {left right bottom top : ℤ}
    (hγ : ∀ w ∈ γ, left ≤ w.1 ∧ w.1 ≤ right ∧ bottom ≤ w.2 ∧ w.2 ≤ top) :
    left ≤ z.1 ∧ z.1 ≤ right ∧ bottom ≤ z.2 ∧ z.2 ≤ top := by
  letI : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast, ne_eq]
    have := C.2.2.2
    omega⟩
  have hw := ((mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon C)
    (agreementCircuitPolygon_isSimple C) (Pick.toReal z)).mp hz).2
  have hleft : left ≤ z.1 := by
    by_contra hn
    have hzero : (agreementCircuitPolygon C).winding (Pick.toReal z) = 0 := by
      apply Pick.winding_eq_zero_of_left
      intro i
      have hi := (hγ _ (agreementCircuitPolygon_vert_mem' C i)).1
      change (z.1 : ℝ) < (((agreementCircuitPolygon C).vert i).1 : ℝ)
      exact_mod_cast (show z.1 < ((agreementCircuitPolygon C).vert i).1 by omega)
    exact hw hzero
  have hright : z.1 ≤ right := by
    by_contra hn
    have hzero : (agreementCircuitPolygon C).winding (Pick.toReal z) = 0 := by
      apply Pick.winding_eq_zero_of_right
      intro i
      have hi := (hγ _ (agreementCircuitPolygon_vert_mem' C i)).2.1
      change (((agreementCircuitPolygon C).vert i).1 : ℝ) < (z.1 : ℝ)
      exact_mod_cast (show ((agreementCircuitPolygon C).vert i).1 < z.1 by omega)
    exact hw hzero
  have hbottom : bottom ≤ z.2 := by
    by_contra hn
    have hzero : (agreementCircuitPolygon C).winding (Pick.toReal z) = 0 := by
      apply Pick.winding_eq_zero_of_below
      intro i
      have hi := (hγ _ (agreementCircuitPolygon_vert_mem' C i)).2.2.1
      change (z.2 : ℝ) < (((agreementCircuitPolygon C).vert i).2 : ℝ)
      exact_mod_cast (show z.2 < ((agreementCircuitPolygon C).vert i).2 by omega)
    exact hw hzero
  have htop : z.2 ≤ top := by
    by_contra hn
    have hzero : (agreementCircuitPolygon C).winding (Pick.toReal z) = 0 := by
      apply Pick.winding_eq_zero_of_above
      intro i
      have hi := (hγ _ (agreementCircuitPolygon_vert_mem' C i)).2.2.2
      change (((agreementCircuitPolygon C).vert i).2 : ℝ) ≤ (z.2 : ℝ)
      exact_mod_cast (show ((agreementCircuitPolygon C).vert i).2 ≤ z.2 by omega)
    exact hw hzero
  exact ⟨hleft, hright, hbottom, htop⟩

end SquareIce.TorusLimit.DKKLMAuxiliary

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

lemma mem_circuit_of_adjacent_inside_outside
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {x y : Lattice} (hxy : Adjacent x y)
    (hx : Pick.toReal x ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hy : Pick.toReal y ∉ boundedComplementInterior (agreementCircuitPolygon C)) :
    y ∈ γ := by
  have hx' := (mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon C)
    (agreementCircuitPolygon_isSimple C) (Pick.toReal x)).mp hx
  by_cases hyb : Pick.toReal y ∈ (agreementCircuitPolygon C).boundary
  · obtain ⟨k, hk, hpk⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hyb
    have hd := (List.isChain_iff_getElem.mp C.path.2 k hk).1
    have he := eq_cross_endpoint_of_ordinary_cross_segment_intersection
      (ordinaryAdjacent_of_adjacent hxy) hd
      (show Pick.toReal y ∈ segment ℝ (Pick.toReal x) (Pick.toReal y) ∩
        segment ℝ (Pick.toReal γ[k]) (Pick.toReal γ[k + 1]) from
        ⟨right_mem_segment ℝ _ _, hpk⟩)
    rcases he with he | he
    · have hyk : y = γ[k] := toPlane_injective he
      rw [hyk]
      exact List.getElem_mem _
    · have hyk : y = γ[k + 1] := toPlane_injective he
      rw [hyk]
      exact List.getElem_mem _
  · have hyw : (agreementCircuitPolygon C).winding (Pick.toReal y) = 0 := by
      by_contra hn
      exact hy ((mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon C)
        (agreementCircuitPolygon_isSimple C) (Pick.toReal y)).mpr ⟨hyb, hn⟩)
    have hxpath : Pick.toReal x ∈ PathTrace [x, y] :=
      ⟨x, y, ⟨[], [], by simp⟩, left_mem_segment ℝ _ _⟩
    have hypath : Pick.toReal y ∈ PathTrace [x, y] :=
      ⟨x, y, ⟨[], [], by simp⟩, right_mem_segment ℝ _ _⟩
    obtain ⟨p, hp, hpP⟩ := nonempty_inter_pathTrace_boundary_of_winding_ne
      (agreementCircuitPolygon C) hxpath hypath (fun heq => hx'.2 (heq.trans hyw))
    obtain ⟨k, hk, hpk⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hpP
    rw [pathTrace_cons_cons, pathTrace_singleton, Set.union_empty] at hp
    have hd := (List.isChain_iff_getElem.mp C.path.2 k hk).1
    have hcross := eq_cross_endpoint_of_ordinary_cross_segment_intersection
      (ordinaryAdjacent_of_adjacent hxy) hd ⟨hp, hpk⟩
    rcases hcross with hc | hc
    · change p = Pick.toReal γ[k] at hc
      have hp' : toPlane γ[k] ∈ segment ℝ (toPlane x) (toPlane y) := by
        change Pick.toReal γ[k] ∈ segment ℝ (Pick.toReal x) (Pick.toReal y)
        rwa [← hc]
      rcases eq_ordinary_endpoint_of_toPlane_mem_segment
        (ordinaryAdjacent_of_adjacent hxy) hp' with he | he
      · exfalso
        apply hx'.1
        rw [← he, ← hc]
        exact hpP
      · rw [← he]
        exact List.getElem_mem _
    · change p = Pick.toReal γ[k + 1] at hc
      have hp' : toPlane γ[k + 1] ∈ segment ℝ (toPlane x) (toPlane y) := by
        change Pick.toReal γ[k + 1] ∈ segment ℝ (Pick.toReal x) (Pick.toReal y)
        rwa [← hc]
      rcases eq_ordinary_endpoint_of_toPlane_mem_segment
        (ordinaryAdjacent_of_adjacent hxy) hp' with he | he
      · exfalso
        apply hx'.1
        rw [← he, ← hc]
        exact hpP
      · rw [← he]
        exact List.getElem_mem _


end SquareIce.TorusLimit.DKKLMAuxiliary

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

lemma toReal_mem_agreementCircuitPolygon_boundary_of_getElem
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) [NeZero γ.dropLast.length]
    (k : ℕ) (hk : k < γ.dropLast.length) :
    Pick.toReal (γ[k]'(by simp only [List.length_dropLast] at hk; omega)) ∈
      (agreementCircuitPolygon C).boundary := by
  have hkγ : k < γ.length := by
    simp only [List.length_dropLast] at hk
    omega
  let i : ZMod γ.dropLast.length := k
  have hival : i.val = k := ZMod.val_natCast_of_lt hk
  rw [Pick.LatticePolygon.boundary]
  apply Set.mem_iUnion.mpr
  refine ⟨i, ?_⟩
  change Pick.toReal γ[k] ∈ segment ℝ
    (Pick.toReal ((agreementCircuitPolygon C).vert i))
    (Pick.toReal ((agreementCircuitPolygon C).vert (i + (1 : ZMod γ.dropLast.length))))
  have heq : (agreementCircuitPolygon C).vert i = γ[k] := by
    rw [agreementCircuitPolygon_vert C i]
    simp only [List.get_eq_getElem, List.getElem_dropLast, hival]
  rw [← heq]
  exact left_mem_segment ℝ _ _

lemma toReal_mem_agreementCircuitPolygon_boundary_of_mem
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {z : Lattice} (hz : z ∈ γ) :
    Pick.toReal z ∈ (agreementCircuitPolygon C).boundary := by
  letI : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast, ne_eq]
    have := C.2.2.2
    omega⟩
  obtain ⟨k, hk, hzk⟩ := List.mem_iff_getElem.mp hz
  by_cases hk' : k < γ.dropLast.length
  · rw [← hzk]
    exact toReal_mem_agreementCircuitPolygon_boundary_of_getElem C k hk'
  · have hlast : k = γ.length - 1 := by
      simp only [List.length_dropLast] at hk'
      omega
    have hzero : 0 < γ.dropLast.length := by
      simp only [List.length_dropLast]
      have := C.2.2.2
      omega
    subst k
    rw [← hzk, ← circuit_first_eq_last C]
    exact toReal_mem_agreementCircuitPolygon_boundary_of_getElem C 0 hzero

lemma vertexRep_vertexMod_add_of_bounds (L : ℕ) [NeZero L] (x z : Lattice)
    (h1 : 0 ≤ (vertexRep L (vertexMod L x) + z).1)
    (h1L : (vertexRep L (vertexMod L x) + z).1 < (L : ℤ))
    (h2 : 0 ≤ (vertexRep L (vertexMod L x) + z).2)
    (h2L : (vertexRep L (vertexMod L x) + z).2 < (L : ℤ)) :
    vertexRep L (vertexMod L (x + z)) = vertexRep L (vertexMod L x) + z := by
  have hm : vertexMod L (x + z) =
      vertexMod L (vertexRep L (vertexMod L x) + z) := by
    rw [vertexMod_add, vertexMod_add, vertexMod_vertexRep]
  rw [hm]
  exact vertexRep_vertexMod_of_coords L h1 h1L h2 h2L

lemma origin_not_mem_agreementCircuitInterior_of_window
    (L : ℕ) {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ)
    (hγ : ∀ w ∈ γ, 1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧
      1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2) :
    Pick.toReal (0 : Lattice) ∉ boundedComplementInterior (agreementCircuitPolygon C) := by
  intro h0
  have hb := coords_of_mem_agreementCircuitInterior C h0 hγ
  norm_num at hb

lemma adjacent_vertexRep_vertexMod_of_inside
    (L : ℕ) [NeZero L] {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {x y : Lattice} (hxy : Adjacent x y)
    (hx : Pick.toReal (vertexRep L (vertexMod L x)) ∈
      boundedComplementInterior (agreementCircuitPolygon C))
    (hγ : ∀ w ∈ γ, 1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧
      1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2) :
    Adjacent (vertexRep L (vertexMod L x)) (vertexRep L (vertexMod L y)) := by
  have hb := coords_of_mem_agreementCircuitInterior C hx hγ
  have hdiff : y - x = (1, 0) ∨ y - x = -(1, 0) ∨
      y - x = (0, 1) ∨ y - x = -(0, 1) := by
    rcases hxy with hcase | hcase | hcase | hcase
    · exact Or.inl (by rw [hcase]; abel)
    · exact Or.inr (Or.inl (by rw [hcase]; abel))
    · exact Or.inr (Or.inr (Or.inl (by rw [hcase]; abel)))
    · exact Or.inr (Or.inr (Or.inr (by rw [hcase]; abel)))
  have hy : vertexRep L (vertexMod L y) =
      vertexRep L (vertexMod L x) + (y - x) := by
    calc
      vertexRep L (vertexMod L y) = vertexRep L (vertexMod L (x + (y - x))) :=
        congrArg (fun z => vertexRep L (vertexMod L z)) (show y = x + (y - x) by abel)
      _ = vertexRep L (vertexMod L x) + (y - x) := by
        apply vertexRep_vertexMod_add_of_bounds <;>
          rcases hdiff with hd | hd | hd | hd <;> rw [hd] <;>
          simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at * <;>
          omega
  rcases hdiff with hd | hd | hd | hd
  · rw [hy, hd]
    exact Or.inl rfl
  · rw [hy, hd]
    refine Or.inr (Or.inl ?_)
    abel
  · rw [hy, hd]
    exact Or.inr (Or.inr (Or.inl rfl))
  · rw [hy, hd]
    refine Or.inr (Or.inr (Or.inr ?_))
    abel

end SquareIce.TorusLimit.DKKLMAuxiliary

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

/-- Signed boundary colours on a fundamental torus window. Positive takes
priority; actual oppositely signed arcs are disjoint, so no overlap occurs. -/
def signedCircuitBoundarySign (L : ℕ) (plus minus : List Lattice) (u : Vertex L) :
    Option Bool := by
  classical
  exact if vertexRep L u ∈ plus then some true
    else if vertexRep L u ∈ minus then some false else none

lemma mem_circuit_of_signedCircuitBoundarySign_ne_none {L : ℕ}
    {γ plus minus : List Lattice} {u : Vertex L}
    (hplus : plus ⊆ γ) (hminus : minus ⊆ γ)
    (hs : signedCircuitBoundarySign L plus minus u ≠ none) :
    vertexRep L u ∈ γ := by
  classical
  by_cases hp : vertexRep L u ∈ plus
  · exact hplus hp
  by_cases hm : vertexRep L u ∈ minus
  · exact hminus hm
  · simp [signedCircuitBoundarySign, hp, hm] at hs

lemma vertexRep_vertexMod_of_mem_window (L : ℕ) [NeZero L] {γ : List Lattice}
    {z : Lattice} (hz : z ∈ γ)
    (hγ : ∀ w ∈ γ, 1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧
      1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2) :
    vertexRep L (vertexMod L z) = z := by
  have hb := hγ z hz
  exact vertexRep_vertexMod_of_coords L (by omega) (by omega) (by omega) (by omega)

/-- The strict bounded side of an actual signed circuit, split into two
oppositely signed boundary arcs, descends to an actual polar domain whenever
the circuit has a one-face margin inside an even fundamental torus window. -/
def polarDomainOfSignedCircuitWindow (L : ℕ) [NeZero L] (hL : Even L)
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) (plus minus : List Lattice)
    (hp : SignedAgreementPath h 1 plus) (hm : SignedAgreementPath h (-1) minus)
    (hplus : plus ⊆ γ) (hminus : minus ⊆ γ)
    (hcover : ∀ z ∈ γ, z ∈ plus ∨ z ∈ minus)
    (p m : Lattice) (hpP : p ∈ plus) (hmM : m ∈ minus)
    (hγ : ∀ w ∈ γ, 1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧
      1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2)
    (h0 : Pick.toReal (0 : Lattice) ∉
      boundedComplementInterior (agreementCircuitPolygon C)) :
    PolarDomain L := by
  classical
  have hrep (z : Lattice) (hz : z ∈ γ) : vertexRep L (vertexMod L z) = z :=
    vertexRep_vertexMod_of_mem_window L hz hγ
  have hmark {x : Lattice}
      (hs : signedCircuitBoundarySign L plus minus (vertexMod L x) ≠ none) :
      vertexRep L (vertexMod L x) ∈ γ :=
    mem_circuit_of_signedCircuitBoundarySign_ne_none hplus hminus hs
  exact
    { interior := {u | Pick.toReal (vertexRep L u) ∈
          boundedComplementInterior (agreementCircuitPolygon C)}
      boundarySign := signedCircuitBoundarySign L plus minus
      plusFace := p
      minusFace := m
      plus_sign := by
        simp [signedCircuitBoundarySign, hrep p (hplus hpP), hpP]
      minus_sign := by
        have hnp : m ∉ plus := by
          intro hm'
          exact List.disjoint_left.mp (disjoint_signedAgreementPath_one_neg_one hp hm)
            hm' hmM
        simp [signedCircuitBoundarySign, hrep m (hminus hmM), hmM, hnp]
      origin_outside := by
        have hr : vertexRep L (vertexMod L (0 : Lattice)) = 0 := by
          simp [vertexRep, vertexMod]
        change Pick.toReal (vertexRep L (vertexMod L (0 : Lattice))) ∉
          boundedComplementInterior (agreementCircuitPolygon C)
        rw [hr]
        exact h0
      boundary_outside := by
        intro x hs hi
        have hz := hmark hs
        exact ((mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon C)
          (agreementCircuitPolygon_isSimple C) _).mp hi).1
          (toReal_mem_agreementCircuitPolygon_boundary_of_mem C hz)
      boundary_even := by
        intro x hs
        have hz := hmark hs
        have hr := evenFace_mem_signedAgreementPath C.path hz
        have hvm : vertexMod L x = vertexMod L (vertexRep L (vertexMod L x)) :=
          (vertexMod_vertexRep L _).symm
        exact (OddSpinCompletion.evenFace_iff_of_vertexMod_eq hL hvm).mpr hr
      adjacent_boundary := by
        intro x y hxy hx hy
        have hrepAdj := adjacent_vertexRep_vertexMod_of_inside L C hxy hx hγ
        have hyγ := mem_circuit_of_adjacent_inside_outside C hrepAdj hx hy
        by_cases hp' : vertexRep L (vertexMod L y) ∈ plus
        · simp [signedCircuitBoundarySign, hp']
        · have hm' : vertexRep L (vertexMod L y) ∈ minus :=
            (hcover _ hyγ).resolve_left hp'
          simp [signedCircuitBoundarySign, hp', hm'] }

end SquareIce.TorusLimit.DKKLMAuxiliary

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

lemma mem_plus_of_signedCircuitBoundarySign_eq_true {L : ℕ}
    {plus minus : List Lattice} {u : Vertex L}
    (hs : signedCircuitBoundarySign L plus minus u = some true) :
    vertexRep L u ∈ plus := by
  classical
  by_cases hp : vertexRep L u ∈ plus
  · exact hp
  by_cases hm : vertexRep L u ∈ minus <;>
    simp [signedCircuitBoundarySign, hp, hm] at hs

lemma mem_minus_of_signedCircuitBoundarySign_eq_false {L : ℕ}
    {plus minus : List Lattice} {u : Vertex L}
    (hs : signedCircuitBoundarySign L plus minus u = some false) :
    vertexRep L u ∈ minus := by
  classical
  by_cases hp : vertexRep L u ∈ plus
  · simp [signedCircuitBoundarySign, hp] at hs
  by_cases hm : vertexRep L u ∈ minus
  · exact hm
  · simp [signedCircuitBoundarySign, hp, hm] at hs

/-- On the constructed torus domain, the actual two signed boundary arcs and
one diagonal between them give the literal two-level polar boundary height. -/
theorem polarBoundaryHeight_twoGaugeHeight_signedCircuitWindow
    (L : ℕ) [NeZero L] (hL : Even L) (a : ZeroWindingEnvironment L × Bool)
    {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit (twoGaugeHeight a) κ γ) (plus minus : List Lattice)
    (hp : SignedAgreementPath (twoGaugeHeight a) 1 plus)
    (hm : SignedAgreementPath (twoGaugeHeight a) (-1) minus)
    (hplus : plus ⊆ γ) (hminus : minus ⊆ γ)
    (hcover : ∀ z ∈ γ, z ∈ plus ∨ z ∈ minus)
    (p m : Lattice) (hpP : p ∈ plus) (hmM : m ∈ minus)
    (hγ : ∀ w ∈ γ, 1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧
      1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2)
    (h0 : Pick.toReal (0 : Lattice) ∉
      boundedComplementInterior (agreementCircuitPolygon C))
    {u v : Lattice} (hu : u ∈ plus) (hv : v ∈ minus)
    (huv : DiagonalAdjacent u v) :
    PolarBoundaryHeight
      (polarDomainOfSignedCircuitWindow L hL C plus minus hp hm hplus hminus hcover
        p m hpP hmM hγ h0) (twoGaugeHeight a) := by
  apply polarBoundaryHeight_of_signedArcs _ a hp hm hpP hmM ?_ ?_ hu hv huv
  · intro x hx
    have hp' := mem_plus_of_signedCircuitBoundarySign_eq_true hx
    exact ⟨vertexRep L (vertexMod L x), hp', (vertexMod_vertexRep L _).symm⟩
  · intro x hx
    have hm' := mem_minus_of_signedCircuitBoundarySign_eq_false hx
    exact ⟨vertexRep L (vertexMod L x), hm', (vertexMod_vertexRep L _).symm⟩

end SquareIce.TorusLimit.DKKLMAuxiliary

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

lemma diagonal_specification (x : Lattice) :
    (DiagonalAdjacent (evenDiagonal x).1 (evenDiagonal x).2 ∧
      EvenFace (evenDiagonal x).1) ∧
    (DiagonalAdjacent (oddDiagonal x).1 (oddDiagonal x).2 ∧
      OddFace (oddDiagonal x).1) ∧
    (evenDiagonal x).1 + (evenDiagonal x).2 =
      (oddDiagonal x).1 + (oddDiagonal x).2 := by
  by_cases hx : EvenFace x
  · have ho : OddFace (x + (1, 0)) :=
      oddFace_of_even_adjacent (u := x) (v := x + (1, 0)) (Or.inl rfl) hx
    simp only [evenDiagonal, oddDiagonal, if_pos hx]
    refine ⟨⟨Or.inl rfl, hx⟩, ⟨?_, ho⟩, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (by abel)))
    · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
  · have ho : OddFace x := Int.not_even_iff_odd.mp hx
    have he : EvenFace (x + (1, 0)) :=
      evenFace_of_odd_adjacent (u := x + (1, 0)) (v := x)
        (Or.inr (Or.inl rfl)) ho
    simp only [evenDiagonal, oddDiagonal, if_neg hx]
    refine ⟨⟨?_, he⟩, ⟨Or.inl rfl, ho⟩, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (by abel)))
    · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel

lemma crossesCircuit_of_inside_outside
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {v w : Lattice}
    (hvw : DiagonalAdjacent v w) (hv : OddFace v)
    (hui : Pick.toReal v ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hwi : Pick.toReal w ∉ boundedComplementInterior (agreementCircuitPolygon C)) :
    CrossesCircuit h γ v w := by
  by_contra hc
  have ha : AvoidingOddStep h γ v w := ⟨⟨hvw, hv⟩, hc⟩
  have hwb : Pick.toReal w ∉ (agreementCircuitPolygon C).boundary :=
    avoidingOddStep_subset_compl_agreementCircuitPolygon_boundary C ha
      (right_mem_segment ℝ _ _)
  have hw0 : (agreementCircuitPolygon C).winding (Pick.toReal w) = 0 := by
    by_contra hn
    exact hwi ((mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon C)
      (agreementCircuitPolygon_isSimple C) _).mpr ⟨hwb, hn⟩)
  have hv0 := ((mem_boundedComplementInterior_iff_winding (agreementCircuitPolygon C)
    (agreementCircuitPolygon_isSimple C) _).mp hui).2
  exact hv0 ((winding_eq_of_avoidingOddStep_source C ha).trans hw0)

lemma oddDiagonal_coordinate_bounds (L : ℕ) [NeZero L] (z : Vertex L) :
    (0 ≤ (oddDiagonal (vertexRep L z)).1.1 ∧
      (oddDiagonal (vertexRep L z)).1.1 ≤ (L : ℤ) ∧
      0 ≤ (oddDiagonal (vertexRep L z)).1.2 ∧
      (oddDiagonal (vertexRep L z)).1.2 ≤ (L : ℤ)) ∧
    (0 ≤ (oddDiagonal (vertexRep L z)).2.1 ∧
      (oddDiagonal (vertexRep L z)).2.1 ≤ (L : ℤ) ∧
      0 ≤ (oddDiagonal (vertexRep L z)).2.2 ∧
      (oddDiagonal (vertexRep L z)).2.2 ≤ (L : ℤ)) := by
  have hx1 : 0 ≤ (vertexRep L z).1 := by
    change 0 ≤ ((z.1.val : ℕ) : ℤ)
    positivity
  have hx2 : 0 ≤ (vertexRep L z).2 := by
    change 0 ≤ ((z.2.val : ℕ) : ℤ)
    positivity
  have hx1L : (vertexRep L z).1 < (L : ℤ) := by
    change ((z.1.val : ℕ) : ℤ) < (L : ℤ)
    exact_mod_cast z.1.val_lt
  have hx2L : (vertexRep L z).2 < (L : ℤ) := by
    change ((z.2.val : ℕ) : ℤ) < (L : ℤ)
    exact_mod_cast z.2.val_lt
  by_cases hx : EvenFace (vertexRep L z)
  · simp only [oddDiagonal, if_pos hx, Prod.fst_add, Prod.snd_add]
    omega
  · simp only [oddDiagonal, if_neg hx, Prod.fst_add, Prod.snd_add]
    omega

lemma vertexRep_vertexMod_eq_of_inside_of_bounds
    (L : ℕ) [NeZero L] {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {z : Lattice}
    (hz : Pick.toReal (vertexRep L (vertexMod L z)) ∈
      boundedComplementInterior (agreementCircuitPolygon C))
    (hγ : ∀ w ∈ γ, 1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧
      1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2)
    (hb : 0 ≤ z.1 ∧ z.1 ≤ (L : ℤ) ∧ 0 ≤ z.2 ∧ z.2 ≤ (L : ℤ)) :
    vertexRep L (vertexMod L z) = z := by
  have hi := coords_of_mem_agreementCircuitInterior C hz hγ
  apply vertexRep_vertexMod_of_coords L hb.1
  · have hn : z.1 ≠ (L : ℤ) := by
      intro heq
      have hz0 : (vertexRep L (vertexMod L z)).1 = 0 := by
        simp [vertexRep, vertexMod, heq]
      omega
    omega
  · exact hb.2.2.1
  · have hn : z.2 ≠ (L : ℤ) := by
      intro heq
      have hz0 : (vertexRep L (vertexMod L z)).2 = 0 := by
        simp [vertexRep, vertexMod, heq]
      omega
    omega

lemma vertexRep_vertexMod_pair_of_diagonal_inside
    (L : ℕ) [NeZero L] {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {v w : Lattice}
    (hvw : DiagonalAdjacent v w)
    (hv : Pick.toReal (vertexRep L (vertexMod L v)) ∈
      boundedComplementInterior (agreementCircuitPolygon C))
    (hγ : ∀ z ∈ γ, 1 ≤ z.1 ∧ z.1 ≤ (L : ℤ) - 2 ∧
      1 ≤ z.2 ∧ z.2 ≤ (L : ℤ) - 2)
    (hb : 0 ≤ v.1 ∧ v.1 ≤ (L : ℤ) ∧ 0 ≤ v.2 ∧ v.2 ≤ (L : ℤ)) :
    vertexRep L (vertexMod L v) = v ∧ vertexRep L (vertexMod L w) = w := by
  have hvr := vertexRep_vertexMod_eq_of_inside_of_bounds L C hv hγ hb
  refine ⟨hvr, ?_⟩
  have hi := coords_of_mem_agreementCircuitInterior C hv hγ
  rw [hvr] at hi
  have hw : 0 ≤ w.1 ∧ w.1 < (L : ℤ) ∧ 0 ≤ w.2 ∧ w.2 < (L : ℤ) := by
    rcases hvw with hd | hd | hd | hd <;>
      simp only [hd, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at * <;>
      omega
  exact vertexRep_vertexMod_of_coords L hw.1 hw.2.1 hw.2.2.1 hw.2.2.2

/-- Every square which literally crosses the constructed polar interior has
its even diagonal equal to an unoriented diagonal of the original circuit. -/
theorem circuitDiagonal_evenDiagonal_of_crossingSquare
    (L : ℕ) [NeZero L] (hL : Even L)
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) (plus minus : List Lattice)
    (hp : SignedAgreementPath h 1 plus) (hm : SignedAgreementPath h (-1) minus)
    (hplus : plus ⊆ γ) (hminus : minus ⊆ γ)
    (hcover : ∀ z ∈ γ, z ∈ plus ∨ z ∈ minus)
    (p m : Lattice) (hpP : p ∈ plus) (hmM : m ∈ minus)
    (hγ : ∀ w ∈ γ, 1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧
      1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2)
    (h0 : Pick.toReal (0 : Lattice) ∉
      boundedComplementInterior (agreementCircuitPolygon C))
    (z : Vertex L)
    (hz : (polarDomainOfSignedCircuitWindow L hL C plus minus hp hm hplus hminus hcover
      p m hpP hmM hγ h0).CrossingSquare z) :
    CircuitDiagonal h γ (evenDiagonal (vertexRep L z)).1
      (evenDiagonal (vertexRep L z)).2 := by
  classical
  let o1 := (oddDiagonal (vertexRep L z)).1
  let o2 := (oddDiagonal (vertexRep L z)).2
  have hc : CrossesCircuit h γ o1 o2 := by
    by_cases h1 : Pick.toReal (vertexRep L (vertexMod L o1)) ∈
        boundedComplementInterior (agreementCircuitPolygon C)
    · have hr := vertexRep_vertexMod_pair_of_diagonal_inside L C
        (diagonal_specification (vertexRep L z)).2.1.1 h1 hγ
        (oddDiagonal_coordinate_bounds L z).1
      have hr1 : vertexRep L (vertexMod L o1) = o1 := hr.1
      have hr2 : vertexRep L (vertexMod L o2) = o2 := hr.2
      have hi1 : Pick.toReal o1 ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
        simpa only [hr1] using h1
      have hn2' := hz.mp h1
      change Pick.toReal (vertexRep L (vertexMod L o2)) ∉
        boundedComplementInterior (agreementCircuitPolygon C) at hn2'
      have hn2 : Pick.toReal o2 ∉ boundedComplementInterior (agreementCircuitPolygon C) := by
        simpa only [hr2] using hn2'
      exact crossesCircuit_of_inside_outside C (diagonal_specification _).2.1.1
        (diagonal_specification _).2.1.2 hi1 hn2
    · have h2 : Pick.toReal (vertexRep L (vertexMod L o2)) ∈
          boundedComplementInterior (agreementCircuitPolygon C) := by
        by_contra hn
        exact h1 (hz.mpr hn)
      have hr := vertexRep_vertexMod_pair_of_diagonal_inside L C
        (diagonalAdjacent_symm (diagonal_specification (vertexRep L z)).2.1.1) h2 hγ
        (oddDiagonal_coordinate_bounds L z).2
      have hr1 : vertexRep L (vertexMod L o2) = o2 := hr.1
      have hr2 : vertexRep L (vertexMod L o1) = o1 := hr.2
      have hi2 : Pick.toReal o2 ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
        simpa only [hr1] using h2
      have hn1 : Pick.toReal o1 ∉ boundedComplementInterior (agreementCircuitPolygon C) := by
        simpa only [hr2] using h1
      have hc' := crossesCircuit_of_inside_outside C
        (diagonalAdjacent_symm (diagonal_specification _).2.1.1)
        (oddFace_of_diagonal (diagonal_specification _).2.1.1
          (diagonal_specification _).2.1.2) hi2 hn1
      exact crossesCircuit_symm hc'
  obtain ⟨u, v, ⟨hagree, hpair⟩, hmid⟩ := hc
  have hmid' : u + v = (evenDiagonal (vertexRep L z)).1 +
      (evenDiagonal (vertexRep L z)).2 := hmid.trans (diagonal_specification _).2.2.symm
  have hpairs := eq_or_swap_of_diagonal_midpoint hagree.1
    (diagonal_specification _).1.1 hagree.2.1 (diagonal_specification _).1.2 hmid'
  rcases hpairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hagree, hpair⟩
  · refine ⟨agreementDiagonal_symm hagree, ?_⟩
    exact hpair.elim Or.inr Or.inl

end SquareIce.TorusLimit.DKKLMAuxiliary

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open InfiniteVolume

lemma mem_of_consecutivePair {γ : List Lattice} {u v : Lattice}
    (h : ConsecutivePair γ u v) : u ∈ γ ∧ v ∈ γ := by
  obtain ⟨pre, post, rfl⟩ := h
  simp

/-- If both signed diagonal families of the source circuit are open on the
actual auxiliary state and its open edges are contained in even agreements,
then every crossing square satisfies the exact polar boundary-edge law. -/
theorem polarBoundaryEdges_of_signedCircuitOpens
    (L : ℕ) [NeZero L] (hL : Even L) (a : ZeroWindingState L)
    {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit (twoGaugeHeight a.1) κ γ) (plus minus : List Lattice)
    (hp : SignedAgreementPath (twoGaugeHeight a.1) 1 plus)
    (hm : SignedAgreementPath (twoGaugeHeight a.1) (-1) minus)
    (hplus : plus ⊆ γ) (hminus : minus ⊆ γ)
    (hcover : ∀ z ∈ γ, z ∈ plus ∨ z ∈ minus)
    (p m : Lattice) (hpP : p ∈ plus) (hmM : m ∈ minus)
    (hγ : ∀ w ∈ γ, 1 ≤ w.1 ∧ w.1 ≤ (L : ℤ) - 2 ∧
      1 ≤ w.2 ∧ w.2 ≤ (L : ℤ) - 2)
    (h0 : Pick.toReal (0 : Lattice) ∉
      boundedComplementInterior (agreementCircuitPolygon C))
    (hopenPlus : ∀ z : Vertex L,
      CircuitDiagonal (twoGaugeHeight a.1) γ (evenDiagonal (vertexRep L z)).1
        (evenDiagonal (vertexRep L z)).2 →
      (evenDiagonal (vertexRep L z)).1 ∈ plus → z ∈ a.2)
    (hopenMinus : ∀ z : Vertex L,
      CircuitDiagonal (twoGaugeHeight a.1) γ (evenDiagonal (vertexRep L z)).1
        (evenDiagonal (vertexRep L z)).2 →
      (evenDiagonal (vertexRep L z)).1 ∈ minus → z ∈ a.2)
    (hsupport : a.2 ⊆ evenAgreements a.1.1.1) :
    PolarBoundaryEdges
      (polarDomainOfSignedCircuitWindow L hL C plus minus hp hm hplus hminus hcover
        p m hpP hmM hγ h0) a := by
  intro z hz
  have hd := circuitDiagonal_evenDiagonal_of_crossingSquare L hL C plus minus hp hm
    hplus hminus hcover p m hpP hmM hγ h0 z hz
  have hopen : z ∈ a.2 := by
    have hmem : (evenDiagonal (vertexRep L z)).1 ∈ γ := by
      rcases hd.2 with hp' | hp'
      · exact (mem_of_consecutivePair hp').1
      · exact (mem_of_consecutivePair hp').2
    exact (hcover _ hmem).elim (hopenPlus z hd) (hopenMinus z hd)
  exact ⟨fun h => hsupport h, fun _ => hopen⟩

end SquareIce.TorusLimit.DKKLMAuxiliary
