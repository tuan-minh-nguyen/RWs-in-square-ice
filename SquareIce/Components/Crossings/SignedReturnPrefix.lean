import SquareIce.Components.Crossings.CrossingReturnArc
import SquareIce.RaySpinka.Geometry.SourceQuadPathNormalization

set_option warningAsError true

/-! A clean far-side prefix of an actual return arc.  The path is a literal
prefix, not an arbitrary sublist, so its edges, signed agreement and geometric
trace are retained.  No ordered-crossing family or saturated-component count
is assumed. -/

open Set Classical
open Pick Pick.LatticePolygon
open SquareIce.RaySpinka.PlanarDuality
open SquareIce.PartialCircuitBlocking
open SquareIce.TorusLimit SquareIce.OrderedRectangleCrossings
open SquareIce.TorusLimit.DKKLMAuxiliary

namespace SquareIce.O1CrossingWinding

noncomputable section

/-- The geometric part of a clean far-side return prefix.  Coordinates are
`(transverse, progress)`; every vertex after the high start is strictly above
`l`, including the exact far-side endpoint at level `b`. -/
structure CleanReturnPrefix (O : Pick.LatticePolygon) (l y b : ℤ)
    (L : List Pick.Pt) (u v : Pick.Pt) : Prop where
  length_ge : 2 ≤ L.length
  head_eq : L.head? = some u
  last_eq : L.getLast? = some v
  head_level : u.2 = l
  head_high : y + 2 ≤ u.1
  last_level : v.2 = b
  strict : ∀ i (hi : i < L.length), 0 < i → l < (L[i]'hi).2
  preconnected : IsPreconnected (PathTrace L)
  trace : PathTrace L ⊆ O.boundary
  diagonal : L.IsChain DiagonalAdjacent
  onVertices : ∀ z ∈ L, ∃ i : ZMod O.n, z = O.vert i

/-- A far-side vertex determines a literal clean prefix of the return arc. -/
theorem ReturnArc.exists_cleanReturnPrefix {O : Pick.LatticePolygon} {l y b : ℤ}
    (A : ReturnArc O l y) (hb : l < b) {k : ℕ}
    (hk : k < A.vertices.length) (hfar : b ≤ (A.vertices[k]'hk).2) :
    ∃ L u v, L <+: A.vertices ∧ CleanReturnPrefix O l y b L u v := by
  obtain ⟨j, hj, hjlevel, hclean⟩ := A.exists_cleanEnd hb hk hfar
  have hj0 : 0 < j := by
    by_contra hn
    have hj' : j = 0 := by omega
    subst j
    rw [A.headLevel] at hjlevel
    omega
  let L := A.vertices.take (j + 1)
  have hlen : L.length = j + 1 := by
    simp only [L, List.length_take, Nat.min_eq_left (by omega : j + 1 ≤ A.vertices.length)]
  have hlen2 : 2 ≤ L.length := by rw [hlen]; omega
  have hprefix : L <+: A.vertices := List.take_prefix _ _
  have hinfix : L <:+: A.vertices := hprefix.isInfix
  have hhead : L.head? = some (A.vertices[0]'(by have := A.len; omega)) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1
    simp [L]
  have hlast : L.getLast? = some (A.vertices[j]'hj) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    congr 1
    simp [L, hlen]
  have hstrict : ∀ i (hi : i < L.length), 0 < i → l < (L[i]'hi).2 := by
    intro i hi hi0
    have hij : i ≤ j := by rw [hlen] at hi; omega
    have hiA : i < A.vertices.length := by omega
    have hget : L[i]'hi = A.vertices[i]'hiA := by simp [L]
    rw [hget]
    exact hclean i hiA hi0 hij
  have hcon : ∀ {u v : Pick.Pt}, Consecutive L u v → Consecutive A.vertices u v := by
    intro u v huv
    apply isInfix_pair_iff_consecutive.mp
    exact (isInfix_pair_iff_consecutive.mpr huv).trans hinfix
  refine ⟨L, A.vertices[0]'(by have := A.len; omega), A.vertices[j]'hj, hprefix, {
    length_ge := hlen2
    head_eq := hhead
    last_eq := hlast
    head_level := A.headLevel
    head_high := A.headHigh
    last_level := hjlevel
    strict := hstrict
    preconnected := isPreconnected_pathTrace L
    trace := (pathTrace_subset_of_consecutive_imp hcon).trans A.trace
    diagonal := A.diagonal.infix hinfix
    onVertices := fun z hz => A.onVertices z (hinfix.subset hz) }⟩

/-- On an actual signed agreement circuit, the clean prefix is itself signed
and its vertices belong to the original circuit. -/
theorem ReturnArc.exists_signedCleanReturnPrefix
    {h : Pick.Pt → ℤ} {sign : ℤ} {γ : List Pick.Pt}
    (C : SignedAgreementCircuit h sign γ) {l y b : ℤ}
    (A : ReturnArc (agreementCircuitPolygon C) l y) (hb : l < b)
    {k : ℕ} (hk : k < A.vertices.length) (hfar : b ≤ (A.vertices[k]'hk).2) :
    ∃ L u v, CleanReturnPrefix (agreementCircuitPolygon C) l y b L u v ∧
      SignedAgreementPath h sign L ∧ (∀ z ∈ L, z ∈ γ) := by
  let _ : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast]
    have := C.2.2.2
    omega⟩
  obtain ⟨L, u, v, hprefix, hclean⟩ := A.exists_cleanReturnPrefix hb hk hfar
  refine ⟨L, u, v, hclean, signedAgreementPath_of_isInfix (A.signedPath C) hprefix.isInfix, ?_⟩
  intro z hz
  obtain ⟨i, rfl⟩ := hclean.onVertices z hz
  exact agreementCircuitPolygon_vert_mem' C i

/-- The entire winding argument now ends in an actual signed clean prefix:
its first vertex is strictly high, its last vertex is exactly on the far side,
and all subsequent vertices are strictly above the entry level. -/
theorem exists_signedCleanReturnPrefix_of_winding
    {h : Pick.Pt → ℤ} {sign : ℤ} {γ : List Pick.Pt}
    (C : SignedAgreementCircuit h sign γ) (l y b : ℤ) (hb : l < b)
    (hy : EvenFace (y, l))
    (hnot : ∀ i, (agreementCircuitPolygon C).vert i ≠ (y, l))
    (hw : (agreementCircuitPolygon C).winding (Pick.toReal (y, l)) ≠ 0)
    (δ : ℝ) (hδ : -(1/2 : ℝ) ≤ δ ∧ δ ≤ 1/2)
    (S : Set (ℝ × ℝ)) (hS : IsPreconnected S)
    (hdis : S ⊆ (agreementCircuitPolygon C).boundaryᶜ)
    (hprogress : ∀ z ∈ S, (l : ℝ) < z.2)
    (hp : ((y : ℝ) + δ, (l : ℝ) + 1/2) ∈ S)
    (q : ℝ × ℝ) (hq : q ∈ S) (hfar : (b : ℝ) = q.2) :
    ∃ L u v, CleanReturnPrefix (agreementCircuitPolygon C) l y b L u v ∧
      SignedAgreementPath h sign L ∧ (∀ z ∈ L, z ∈ γ) := by
  let _ : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast]
    have := C.2.2.2
    omega⟩
  have hdiag : ∀ i, DiagonalAdjacent ((agreementCircuitPolygon C).vert i)
      ((agreementCircuitPolygon C).vert (i + 1)) := fun i =>
    (agreementCircuitPolygon_cyclic_agreement C i).1
  have heven : ∀ i, EvenFace ((agreementCircuitPolygon C).vert i) := fun i =>
    evenFace_mem_signedAgreementPath C.path (agreementCircuitPolygon_vert_mem' C i)
  obtain ⟨A, k, hk, hAfar⟩ := exists_returnArc_reaching_farSide
    (agreementCircuitPolygon C) l y b hdiag heven hy hnot hw δ hδ S hS hdis
      hprogress hp q hq hfar
  exact A.exists_signedCleanReturnPrefix C hb hk hAfar

end
end SquareIce.O1CrossingWinding
