import SquareIce.Components.Annuli.EnclosingCircuitGeometry
import SquareIce.Components.Geometry.CircuitGeometry

set_option warningAsError true

/-!
# Exact levels of signed DKKLM agreement circuits

A signed agreement circuit on a normalized one-Lipschitz height has one exact
integer level, not just one selected sign.  This module records that level and
proves the deterministic period-two sign alternation and disjointness needed
by DKKLM's intermediate-level construction.  Disjointness is proved for the
embedded polygon boundaries, not merely for the lists of selected vertices.

No high-height estimate, low adjacent-face circuit, cross-annulus level
separator, or nesting theorem is asserted here.  In particular, an ordinary
`h ≥ k` circuit is not converted directly into a signed agreement circuit.
-/

open SquareIce
open SquareIce.RaySpinka.PlanarDuality
open SquareIce.PartialCircuitBlocking

namespace SquareIce.DKKLMIntermediateLevelGeometry

/-- The bounded complementary interior of a simple lattice polygon is
preconnected.  The two pieces in the polygonal Jordan cover are separated by
their winding labels: the piece containing an off-boundary zero-winding point
cannot contain a nonzero-winding point. -/
theorem isPreconnected_boundedComplementInterior (P : Pick.LatticePolygon)
    (hS : P.IsSimple) : IsPreconnected (boundedComplementInterior P) := by
  obtain ⟨q, hq, hqw⟩ := Pick.exists_abs_winding_eq_one_of_isSimple P hS
  have hqne : P.winding q ≠ 0 := by
    rcases hqw with hqw | hqw <;> rw [hqw] <;> norm_num
  obtain ⟨z, hz, hzw⟩ := Pick.exists_offBoundary_winding_zero P hS
  obtain ⟨A, B, hcover, hA, hB⟩ := Pick.compl_boundary_atMost_two P hS
  have hAsub : A ⊆ P.boundaryᶜ := by
    rw [← hcover]
    exact Set.subset_union_left
  have hBsub : B ⊆ P.boundaryᶜ := by
    rw [← hcover]
    exact Set.subset_union_right
  have piece_eq (X Y : Set (ℝ × ℝ)) (hcover' : X ∪ Y = P.boundaryᶜ)
      (hXpre : IsPreconnected X) (hYpre : IsPreconnected Y)
      (hXsub : X ⊆ P.boundaryᶜ) (hYsub : Y ⊆ P.boundaryᶜ)
      (hqX : q ∈ X) (hzY : z ∈ Y) : boundedComplementInterior P = X := by
    ext x
    constructor
    · intro hx
      have hxne := ((mem_boundedComplementInterior_iff_winding P hS x).mp hx).2
      have hxXY : x ∈ X ∪ Y := by
        rw [hcover']
        exact ((mem_boundedComplementInterior_iff_winding P hS x).mp hx).1
      rcases hxXY with hxX | hxY
      · exact hxX
      · have hzero := Pick.winding_const_of_isPreconnected P hYsub hYpre hxY hzY
        exact (hxne (hzero.trans hzw)).elim
    · intro hxX
      apply (mem_boundedComplementInterior_iff_winding P hS x).mpr
      refine ⟨hXsub hxX, ?_⟩
      have hconst := Pick.winding_const_of_isPreconnected P hXsub hXpre hxX hqX
      rw [hconst]
      exact hqne
  have hqAB : q ∈ A ∪ B := by rwa [hcover]
  have hzAB : z ∈ A ∪ B := by rwa [hcover]
  rcases hqAB with hqA | hqB <;> rcases hzAB with hzA | hzB
  · exact (hqne ((Pick.winding_const_of_isPreconnected P hAsub hA hqA hzA).trans hzw)).elim
  · rw [piece_eq A B hcover hA hB hAsub hBsub hqA hzB]
    exact hA
  · have hcover' : B ∪ A = P.boundaryᶜ := by rwa [Set.union_comm]
    rw [piece_eq B A hcover' hB hA hBsub hAsub hqB hzA]
    exact hB
  · exact (hqne ((Pick.winding_const_of_isPreconnected P hBsub hB hqB hzB).trans hzw)).elim

/-- A signed agreement circuit with the exact height `k` at every vertex.
The selected sign is consequently the sign at level `k`. -/
def ExactLevelAgreementCircuit (h : ℤ × ℤ → ℤ) (k : ℤ)
    (γ : List (ℤ × ℤ)) : Prop :=
  SignedAgreementCircuit h (signPow (k / 2)) γ ∧ ∀ z ∈ γ, h z = k

/-- A signed agreement circuit is nonempty. -/
lemma nonempty_of_signedAgreementCircuit {h : ℤ × ℤ → ℤ} {κ : ℤ}
    {γ : List (ℤ × ℤ)} (C : SignedAgreementCircuit h κ γ) : γ ≠ [] := by
  intro hnil
  subst γ
  have hlen := C.2.2.2
  simp at hlen

/-- Every signed agreement circuit on a normalized one-Lipschitz height has
an exact even level.  This strengthens the already proved constancy of height
along an agreement chain and computes the sign from that level. -/
theorem exists_exactLevelAgreementCircuit {h : ℤ × ℤ → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) {κ : ℤ} {γ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) :
    ∃ k : ℤ, Even k ∧ ExactLevelAgreementCircuit h k γ := by
  have hne := nonempty_of_signedAgreementCircuit C
  let k := h (γ.head hne)
  have hlevel : ∀ z ∈ γ, h z = k := by
    intro z hz
    exact height_eq_head_of_mem_signedAgreementPath h0 hh C.path hne hz
  have hk : Even k :=
    even_height h0 hh (evenFace_mem_signedAgreementPath C.path (List.head_mem hne))
  have hsign : κ = signPow (k / 2) := by
    have hs := evenSpin_mem_signedAgreementPath C.path (List.head_mem hne)
    change signPow (k / 2) = κ at hs
    exact hs.symm
  subst κ
  exact ⟨k, hk, C, hlevel⟩

/-- The level of an exact-level circuit determines its selected sign at every
vertex. -/
lemma evenSpin_of_mem_exactLevelAgreementCircuit {h : ℤ × ℤ → ℤ}
    {k : ℤ} {γ : List (ℤ × ℤ)} (C : ExactLevelAgreementCircuit h k γ)
    {z : ℤ × ℤ} (hz : z ∈ γ) : evenSpin h z = signPow (k / 2) :=
  evenSpin_mem_signedAgreementPath C.1.path hz

/-- Advancing an exact level by two reverses the selected sign. -/
theorem exactLevelAgreementCircuit_add_two_sign {h : ℤ × ℤ → ℤ}
    {k : ℤ} {γ δ : List (ℤ × ℤ)}
    (C : ExactLevelAgreementCircuit h k γ)
    (D : ExactLevelAgreementCircuit h (k + 2) δ)
    {z w : ℤ × ℤ} (hz : z ∈ γ) (hw : w ∈ δ) :
    evenSpin h w = -evenSpin h z := by
  rw [evenSpin_of_mem_exactLevelAgreementCircuit C hz,
    evenSpin_of_mem_exactLevelAgreementCircuit D hw]
  have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
  rw [hdiv, signPow_succ]

/-- Exact-level circuits at different levels cannot share a selected vertex. -/
theorem disjoint_exactLevelAgreementCircuit_of_ne {h : ℤ × ℤ → ℤ}
    {k l : ℤ} {γ δ : List (ℤ × ℤ)} (hkl : k ≠ l)
    (C : ExactLevelAgreementCircuit h k γ)
    (D : ExactLevelAgreementCircuit h l δ) : γ.Disjoint δ := by
  rw [List.disjoint_left]
  intro z hzC hzD
  apply hkl
  exact (C.2 z hzC).symm.trans (D.2 z hzD)

/-- Exact-level circuits at different levels have disjoint polyline traces.
No simplicity or non-backtracking assumption is needed for this disjointness
statement. -/
theorem disjoint_pathTrace_exactLevelAgreementCircuit_of_ne {h : ℤ × ℤ → ℤ}
    {k l : ℤ} {γ δ : List (ℤ × ℤ)} (hkl : k ≠ l)
    (C : ExactLevelAgreementCircuit h k γ)
    (D : ExactLevelAgreementCircuit h l δ) :
    Disjoint (PathTrace γ) (PathTrace δ) := by
  rw [Set.disjoint_left]
  rintro p ⟨u, v, huv, hpC⟩ ⟨x, y, hxy, hpD⟩
  have hCuv := Consecutive.rel C.1.path.2 huv
  have hDxy := Consecutive.rel D.1.path.2 hxy
  have hmeet := common_endpoint_of_even_diagonal_segment_intersection
    hCuv.1 hCuv.2.1 hDxy.1 hDxy.2.1 ⟨hpC, hpD⟩
  have hdisjoint := disjoint_exactLevelAgreementCircuit_of_ne hkl C D
  rw [List.disjoint_left] at hdisjoint
  rcases hmeet with heq | heq | heq | heq
  · apply hdisjoint (Consecutive.left_mem huv)
    rw [heq]
    exact Consecutive.left_mem hxy
  · apply hdisjoint (Consecutive.left_mem huv)
    rw [heq]
    exact Consecutive.right_mem hxy
  · apply hdisjoint (Consecutive.right_mem huv)
    rw [heq]
    exact Consecutive.left_mem hxy
  · apply hdisjoint (Consecutive.right_mem huv)
    rw [heq]
    exact Consecutive.right_mem hxy

/-- Exact-level circuits at different levels have disjoint embedded polygon
boundaries.  The diagonal-segment intersection theorem reduces any meeting to
a common selected endpoint, where the preceding level disjointness applies. -/
theorem disjoint_agreementCircuitPolygon_boundary_of_ne {h : ℤ × ℤ → ℤ}
    {k l : ℤ} {γ δ : List (ℤ × ℤ)} (hkl : k ≠ l)
    (C : ExactLevelAgreementCircuit h k γ)
    (D : ExactLevelAgreementCircuit h l δ) :
    Disjoint (agreementCircuitPolygon C.1).boundary
      (agreementCircuitPolygon D.1).boundary := by
  rw [Set.disjoint_left]
  intro p hpC hpD
  obtain ⟨i, hi, hpi⟩ :=
    exists_original_edge_of_mem_agreementCircuitPolygon_boundary C.1 hpC
  obtain ⟨j, hj, hpj⟩ :=
    exists_original_edge_of_mem_agreementCircuitPolygon_boundary D.1 hpD
  have hCi := List.isChain_iff_getElem.mp C.1.path.2 i hi
  have hDj := List.isChain_iff_getElem.mp D.1.path.2 j hj
  have hmeet := common_endpoint_of_even_diagonal_segment_intersection
    hCi.1 hCi.2.1 hDj.1 hDj.2.1 ⟨hpi, hpj⟩
  have hdisjoint := disjoint_exactLevelAgreementCircuit_of_ne hkl C D
  rw [List.disjoint_left] at hdisjoint
  rcases hmeet with heq | heq | heq | heq
  · apply hdisjoint (List.getElem_mem (l := γ) (n := i) (by omega))
    rw [heq]
    exact List.getElem_mem (l := δ) (n := j) (by omega)
  · apply hdisjoint (List.getElem_mem (l := γ) (n := i) (by omega))
    rw [heq]
    exact List.getElem_mem (l := δ) (n := j + 1) hj
  · apply hdisjoint (List.getElem_mem (l := γ) (n := i + 1) hi)
    rw [heq]
    exact List.getElem_mem (l := δ) (n := j) (by omega)
  · apply hdisjoint (List.getElem_mem (l := γ) (n := i + 1) hi)
    rw [heq]
    exact List.getElem_mem (l := δ) (n := j + 1) hj

/-- DKKLM's forty-four intermediate levels `12,14,...,98`, indexed from
inside/low to outside/high. -/
def dkklmIntermediateLevel (i : Fin 44) : ℤ := 12 + 2 * (i : ℤ)

lemma dkklmIntermediateLevel_injective : Function.Injective dkklmIntermediateLevel := by
  intro i j hij
  apply Fin.ext
  simp only [dkklmIntermediateLevel] at hij
  omega

lemma dkklmIntermediateLevel_bounds (i : Fin 44) :
    12 ≤ dkklmIntermediateLevel i ∧ dkklmIntermediateLevel i ≤ 98 := by
  simp only [dkklmIntermediateLevel]
  have hi := i.isLt
  omega

lemma dkklmIntermediateLevel_divTwo (i : Fin 44) :
    dkklmIntermediateLevel i / 2 = 6 + (i : ℤ) := by
  simp only [dkklmIntermediateLevel]
  omega

/-- The deterministic output expected from the planar level-separator
construction, before choosing a nesting order.  Each circuit is an actual
signed diagonal circuit in the prescribed annulus and surrounds the seed. -/
structure IntermediateLevelCircuitFamily (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (r R : ℕ) where
  circuit : Fin 44 → List (ℤ × ℤ)
  exactLevel : ∀ i, ExactLevelAgreementCircuit h (dkklmIntermediateLevel i) (circuit i)
  annulus : ∀ i, CircuitInAnnulus seed r R (circuit i)
  surrounds : ∀ i, Pick.toReal seed ∈
    boundedComplementInterior (agreementCircuitPolygon (exactLevel i).1)

/-- Circuits at two distinct DKKLM intermediate levels have disjoint traces. -/
theorem IntermediateLevelCircuitFamily.disjoint_pathTrace {h : ℤ × ℤ → ℤ}
    {seed : ℤ × ℤ} {r R : ℕ} (F : IntermediateLevelCircuitFamily h seed r R)
    {i j : Fin 44} (hij : i ≠ j) : Disjoint (PathTrace (F.circuit i)) (PathTrace (F.circuit j)) := by
  apply disjoint_pathTrace_exactLevelAgreementCircuit_of_ne
    (fun hlevel => hij (dkklmIntermediateLevel_injective hlevel))
    (F.exactLevel i) (F.exactLevel j)

/-- Consecutive intermediate levels have opposite selected signs. -/
theorem IntermediateLevelCircuitFamily.sign_reverse_succ {h : ℤ × ℤ → ℤ}
    {seed : ℤ × ℤ} {r R : ℕ} (F : IntermediateLevelCircuitFamily h seed r R)
    (i : Fin 43) : SignedAgreementCircuit h
      (-signPow (dkklmIntermediateLevel i.castSucc / 2)) (F.circuit i.succ) := by
  have hlevel : dkklmIntermediateLevel i.succ = dkklmIntermediateLevel i.castSucc + 2 := by
    simp only [dkklmIntermediateLevel, Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  have C := (F.exactLevel i.succ).1
  rw [hlevel] at C
  have hdiv : (dkklmIntermediateLevel i.castSucc + 2) / 2 =
      dkklmIntermediateLevel i.castSucc / 2 + 1 := by omega
  rw [hdiv, signPow_succ] at C
  exact C

/-- Every odd-numbered intermediate level (in zero-based indexing) carries an
actual negative signed circuit. -/
theorem IntermediateLevelCircuitFamily.negative_of_odd_index {h : ℤ × ℤ → ℤ}
    {seed : ℤ × ℤ} {r R : ℕ} (F : IntermediateLevelCircuitFamily h seed r R)
    (i : Fin 44) {j : ℕ} (hij : (i : ℕ) = 2 * j + 1) :
    SignedAgreementCircuit h (-1) (F.circuit i) := by
  have hsign : signPow (dkklmIntermediateLevel i / 2) = -1 := by
    rw [dkklmIntermediateLevel_divTwo]
    apply signPow_of_odd
    refine ⟨j + 3, ?_⟩
    omega
  rw [← hsign]
  exact (F.exactLevel i).1

/-- Every even-numbered intermediate level (in zero-based indexing) carries an
actual positive signed circuit. -/
theorem IntermediateLevelCircuitFamily.positive_of_even_index {h : ℤ × ℤ → ℤ}
    {seed : ℤ × ℤ} {r R : ℕ} (F : IntermediateLevelCircuitFamily h seed r R)
    (i : Fin 44) {j : ℕ} (hij : (i : ℕ) = 2 * j) :
    SignedAgreementCircuit h 1 (F.circuit i) := by
  have hsign : signPow (dkklmIntermediateLevel i / 2) = 1 := by
    rw [dkklmIntermediateLevel_divTwo]
    apply signPow_of_even
    refine ⟨j + 3, ?_⟩
    omega
  rw [← hsign]
  exact (F.exactLevel i).1

/-- One exterior vertex incidence upgrades trace disjointness to nesting of
bounded Jordan interiors.  The common interior point fixes the winding label;
preconnectedness propagates it first along the outer circuit and then across
the whole inner interior. -/
theorem boundedComplementInterior_subset_of_outer_vertex {h : ℤ × ℤ → ℤ}
    {κ ι : ℤ} {γ δ : List (ℤ × ℤ)}
    (C : SignedAgreementCircuit h κ γ) (D : SignedAgreementCircuit h ι δ)
    (hdisjoint : Disjoint (PathTrace γ) (PathTrace δ))
    {s : ℝ × ℝ} (hsC : s ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hsD : s ∈ boundedComplementInterior (agreementCircuitPolygon D))
    {z : ℤ × ℤ} (hz : z ∈ δ)
    (hzC : Pick.toReal z ∉ boundedComplementInterior (agreementCircuitPolygon C)) :
    boundedComplementInterior (agreementCircuitPolygon C) ⊆
      boundedComplementInterior (agreementCircuitPolygon D) := by
  have hzD : Pick.toReal z ∈ PathTrace δ :=
    agreementCircuitPolygon_boundary_subset_pathTrace D
      (TorusLimit.DKKLMAuxiliary.toReal_mem_agreementCircuitPolygon_boundary_of_mem D hz)
  have hzoff : Pick.toReal z ∉ (agreementCircuitPolygon C).boundary := by
    intro hzboundary
    exact Set.disjoint_left.mp hdisjoint
      (agreementCircuitPolygon_boundary_subset_pathTrace C hzboundary) hzD
  have hzw : (agreementCircuitPolygon C).winding (Pick.toReal z) = 0 := by
    by_contra hne
    exact hzC ((mem_boundedComplementInterior_iff_winding
      (agreementCircuitPolygon C) (agreementCircuitPolygon_isSimple C) _).mpr ⟨hzoff, hne⟩)
  have hoff : PathTrace δ ⊆ (agreementCircuitPolygon C).boundaryᶜ := by
    intro p hpD hpC
    exact Set.disjoint_left.mp hdisjoint
      (agreementCircuitPolygon_boundary_subset_pathTrace C hpC) hpD
  have hzero : ∀ p ∈ (agreementCircuitPolygon D).boundary,
      (agreementCircuitPolygon C).winding p = 0 := by
    intro p hp
    have hpD := agreementCircuitPolygon_boundary_subset_pathTrace D hp
    have hconst := Pick.winding_const_of_isPreconnected (agreementCircuitPolygon C)
      hoff (isPreconnected_pathTrace δ) hpD hzD
    exact hconst.trans hzw
  intro p hpC
  have hpCne := ((mem_boundedComplementInterior_iff_winding
    (agreementCircuitPolygon C) (agreementCircuitPolygon_isSimple C) _).mp hpC).2
  have hpDoff : p ∉ (agreementCircuitPolygon D).boundary := by
    intro hpD
    exact hpCne (hzero p hpD)
  apply (mem_boundedComplementInterior_iff_winding
    (agreementCircuitPolygon D) (agreementCircuitPolygon_isSimple D) _).mpr
  refine ⟨hpDoff, ?_⟩
  have hsub : boundedComplementInterior (agreementCircuitPolygon C) ⊆
      (agreementCircuitPolygon D).boundaryᶜ := by
    intro q hqC hqD
    have hqCne := ((mem_boundedComplementInterior_iff_winding
      (agreementCircuitPolygon C) (agreementCircuitPolygon_isSimple C) _).mp hqC).2
    exact hqCne (hzero q hqD)
  have hconst := Pick.winding_const_of_isPreconnected (agreementCircuitPolygon D)
    hsub (isPreconnected_boundedComplementInterior
      (agreementCircuitPolygon C) (agreementCircuitPolygon_isSimple C)) hpC hsC
  rw [hconst]
  exact ((mem_boundedComplementInterior_iff_winding
    (agreementCircuitPolygon D) (agreementCircuitPolygon_isSimple D) _).mp hsD).2

/-- Within the literal forty-four-level family, an outer-vertex incidence is
exactly the additional local input needed to obtain nesting. -/
theorem IntermediateLevelCircuitFamily.nested_of_outer_vertex {h : ℤ × ℤ → ℤ}
    {seed : ℤ × ℤ} {r R : ℕ} (F : IntermediateLevelCircuitFamily h seed r R)
    {i j : Fin 44} (hij : i ≠ j) {z : ℤ × ℤ} (hz : z ∈ F.circuit j)
    (hzC : Pick.toReal z ∉ boundedComplementInterior
      (agreementCircuitPolygon (F.exactLevel i).1)) :
    boundedComplementInterior (agreementCircuitPolygon (F.exactLevel i).1) ⊆
      boundedComplementInterior (agreementCircuitPolygon (F.exactLevel j).1) := by
  exact boundedComplementInterior_subset_of_outer_vertex
    (F.exactLevel i).1 (F.exactLevel j).1 (F.disjoint_pathTrace hij)
    (F.surrounds i) (F.surrounds j) hz hzC

end SquareIce.DKKLMIntermediateLevelGeometry
