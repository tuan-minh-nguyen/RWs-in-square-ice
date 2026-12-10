import SquareIce.Probability.DCKMOQuadProbability
import SquareIce.Probability.DCKMOCycleInterior

/-!
# Low crossings in the comparison quads for the slit estimate

Applying the symmetric-quad bound to the reflected heights `t - h`
gives the low-crossing estimate from an upper bound on the sum of each
reflected pair of trace values. The arithmetic below treats the integer
cutoffs in the square and reflected cases of DCKMO Lemma 3.5
(DOI 10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open SquareIce Environment InfiniteVolume SimpleGraph
open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.DCKMOQuadParity
open SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- Reflection of primal vertices in the vertical line of centres of
the faces whose southwest corners have first component `m`. -/
def verticalPrimalReflection (m : ℤ) (p : Lattice) : Lattice :=
  (2 * m + 1 - p.1, p.2)

/-- The same reflection on faces indexed by their southwest corners. -/
def verticalFaceReflection (m : ℤ) (u : Lattice) : Lattice :=
  (2 * m - u.1, u.2)

@[simp] theorem verticalPrimalReflection_involutive (m : ℤ) (p : Lattice) :
    verticalPrimalReflection m (verticalPrimalReflection m p) = p := by
  ext <;> simp [verticalPrimalReflection]

@[simp] theorem verticalFaceReflection_involutive (m : ℤ) (u : Lattice) :
    verticalFaceReflection m (verticalFaceReflection m u) = u := by
  ext <;> simp [verticalFaceReflection]

theorem verticalReflection_mem_faceCorners_iff (m : ℤ) (p u : Lattice) :
    verticalPrimalReflection m p ∈ faceCorners (verticalFaceReflection m u) ↔
      p ∈ faceCorners u := by
  simp only [verticalPrimalReflection, verticalFaceReflection, faceCorners, east, north,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff]
  omega

private theorem verticalFaceReflection_adjacent_iff (m : ℤ) (u v : Lattice) :
    ColoringAdjacent (verticalFaceReflection m u) (verticalFaceReflection m v) ↔
      ColoringAdjacent u v := by
  simp only [ColoringAdjacent, verticalFaceReflection, east, north, Prod.ext_iff]
  omega

/-- Reflection of the ambient lattice through a column of faces. -/
def latticeGraphVerticalReflection (m : ℤ) : latticeGraph ≃g latticeGraph where
  toEquiv := ⟨verticalFaceReflection m, verticalFaceReflection m,
    verticalFaceReflection_involutive m, verticalFaceReflection_involutive m⟩
  map_rel_iff' := verticalFaceReflection_adjacent_iff m _ _

theorem verticalFaceReflection_map_edge_involutive (m : ℤ) (e : Sym2 Lattice) :
    Sym2.map (verticalFaceReflection m) (Sym2.map (verticalFaceReflection m) e) = e := by
  induction e using Sym2.inductionOn with
  | hf u v => simp only [Sym2.map_mk, verticalFaceReflection_involutive]

theorem mem_walk_map_verticalReflection_support {a b : Lattice} (p : latticeGraph.Walk a b)
    (m : ℤ) (x : Lattice) :
    x ∈ (p.map (latticeGraphVerticalReflection m).toHom).support ↔
      verticalFaceReflection m x ∈ p.support := by
  rw [Walk.support_map, List.mem_map]
  change (∃ y ∈ p.support, verticalFaceReflection m y = x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [verticalFaceReflection_involutive] using hy
  · intro hx
    exact ⟨_, hx, verticalFaceReflection_involutive m x⟩

theorem mem_walk_map_verticalReflection_edges {a b : Lattice} (p : latticeGraph.Walk a b)
    (m : ℤ) (e : Sym2 Lattice) :
    e ∈ (p.map (latticeGraphVerticalReflection m).toHom).edges ↔
      Sym2.map (verticalFaceReflection m) e ∈ p.edges := by
  rw [Walk.edges_map, List.mem_map]
  change (∃ f ∈ p.edges, Sym2.map (verticalFaceReflection m) f = e) ↔ _
  constructor
  · rintro ⟨f, hf, rfl⟩
    rwa [verticalFaceReflection_map_edge_involutive]
  · intro he
    exact ⟨_, he, verticalFaceReflection_map_edge_involutive m e⟩

/-- The reflection used for the excursion cases of DCKMO Lemma 3.5
acts on the exact generated graph when the primal set is invariant. -/
def generatedFaceVerticalReflection {V : Set Lattice} (m : ℤ)
    (hV : ∀ p, verticalPrimalReflection m p ∈ V ↔ p ∈ V) :
    generatedFaceGraph V ≃g generatedFaceGraph V := by
  let liftFace (u : generatedFaceDomain V) : generatedFaceDomain V :=
    ⟨verticalFaceReflection m u.1, by
      obtain ⟨p, hp, hpV⟩ := u.2
      exact ⟨verticalPrimalReflection m p, (verticalReflection_mem_faceCorners_iff m p u.1).mpr hp,
        (hV p).mpr hpV⟩⟩
  have hi (u : generatedFaceDomain V) : liftFace (liftFace u) = u :=
    Subtype.ext (verticalFaceReflection_involutive m u.1)
  refine ⟨⟨liftFace, liftFace, hi, hi⟩, ?_⟩
  intro u v
  change generatedFaceAdjacent V (verticalFaceReflection m u.1) (verticalFaceReflection m v.1) ↔
    generatedFaceAdjacent V u.1 v.1
  constructor
  · rintro ⟨ha, p, hpu, hpv, hpV⟩
    use (verticalFaceReflection_adjacent_iff m u.1 v.1).mp ha, verticalPrimalReflection m p
    exact ⟨(verticalReflection_mem_faceCorners_iff m _ _).mp (by simpa only
      [verticalPrimalReflection_involutive] using hpu),
      (verticalReflection_mem_faceCorners_iff m _ _).mp (by simpa only
        [verticalPrimalReflection_involutive] using hpv), (hV p).mpr hpV⟩
  · rintro ⟨ha, p, hpu, hpv, hpV⟩
    exact ⟨(verticalFaceReflection_adjacent_iff m u.1 v.1).mpr ha, verticalPrimalReflection m p,
      (verticalReflection_mem_faceCorners_iff m p u.1).mpr hpu,
      (verticalReflection_mem_faceCorners_iff m p v.1).mpr hpv, (hV p).mpr hpV⟩

/-- The reflection through a column of faces preserves checkerboard parity. -/
theorem generatedFaceVerticalReflection_parity {V : Set Lattice} (m : ℤ)
    (hV : ∀ p, verticalPrimalReflection m p ∈ V ↔ p ∈ V) (u : generatedFaceDomain V) :
    let v := generatedFaceVerticalReflection m hV u
    (v.1.1 + v.1.2) % 2 = (u.1.1 + u.1.2) % 2 := by
  change (2 * m - u.1.1 + u.1.2) % 2 = (u.1.1 + u.1.2) % 2
  omega

/-- Reflection preserves the generated boundary, including the faces
at concave turns of the bounding paths. -/
theorem generatedFaceVerticalReflection_boundary {V : Set Lattice} (m : ℤ)
    (hV : ∀ p, verticalPrimalReflection m p ∈ V ↔ p ∈ V) (u : generatedFaceDomain V) :
    generatedFaceVerticalReflection m hV u ∈ generatedFaceBoundary V ↔
      u ∈ generatedFaceBoundary V := by
  change (¬ faceCorners (verticalFaceReflection m u.1) ⊆ V) ↔ (¬ faceCorners u.1 ⊆ V)
  apply not_congr
  constructor
  · intro h p hp
    exact (hV p).mp (h ((verticalReflection_mem_faceCorners_iff m p _).mpr hp))
  · intro h p hp
    have hq : verticalPrimalReflection m p ∈ faceCorners u.1 :=
      (verticalReflection_mem_faceCorners_iff m _ _).mp
        (by simpa only [verticalPrimalReflection_involutive] using hp)
    exact (hV p).mp (h hq)

/-- Reflecting the boundary edges reflects the enclosed primal set. -/
theorem latticeCycleInterior_verticalReflection_of_edges {a b : Lattice}
    (γ : latticeGraph.Walk a a) (δ : latticeGraph.Walk b b) (hγ : γ.IsTrail) (hδ : δ.IsTrail)
    (m : ℤ) (he : ∀ e, Sym2.map (verticalFaceReflection m) e ∈ δ.edges ↔ e ∈ γ.edges)
    (p : Lattice) :
    verticalPrimalReflection m p ∈ latticeCycleInterior δ ↔ p ∈ latticeCycleInterior γ := by
  let V := latticeCycleInterior γ
  let D := latticeCycleInterior δ
  let W := verticalPrimalReflection m ⁻¹' D
  have hV : V.Finite := latticeCycleInterior_finite γ
  have hi : Function.Injective (verticalPrimalReflection m) :=
    (show Function.Involutive (verticalPrimalReflection m) from verticalPrimalReflection_involutive m).injective
  have hW : W.Finite := Set.Finite.preimage hi.injOn (latticeCycleInterior_finite δ)
  have hside (q : Lattice) : Sym2.map (verticalFaceReflection m) (rightDualSide q) =
      rightDualSide (verticalPrimalReflection m (east q)) := by
    change s((2 * m - q.1, q.2 - 1), (2 * m - q.1, q.2)) =
      s((2 * m + 1 - (q.1 + 1), q.2 - 1), (2 * m + 1 - (q.1 + 1), q.2))
    rw [show 2 * m + 1 - (q.1 + 1) = 2 * m - q.1 by omega]
  have hswap (q : Lattice) :
      east (verticalPrimalReflection m (east q)) = verticalPrimalReflection m q := by
    exact Prod.ext (by dsimp only [verticalPrimalReflection, east]; omega) rfl
  have hEq : V = W := by
    apply eq_of_finite_rightDualSides hV hW
    intro q
    rw [latticeCycleInterior_rightSide_iff γ hγ, ← he, hside,
      ← latticeCycleInterior_rightSide_iff δ hδ, hswap]
    change ((verticalPrimalReflection m (east q) ∈ D ∧ verticalPrimalReflection m q ∉ D) ∨
      (verticalPrimalReflection m (east q) ∉ D ∧ verticalPrimalReflection m q ∈ D)) ↔
        ((verticalPrimalReflection m q ∈ D ∧ verticalPrimalReflection m (east q) ∉ D) ∨
         (verticalPrimalReflection m q ∉ D ∧ verticalPrimalReflection m (east q) ∈ D))
    tauto
  change p ∈ W ↔ p ∈ V
  rw [hEq]

/-- An ambient cycle invariant under vertical reflection bounds a
primal domain invariant under the corresponding reflection. -/
theorem latticeCycleInterior_verticalReflection {a : Lattice} (γ : latticeGraph.Walk a a)
    (hγ : γ.IsTrail) (m : ℤ)
    (he : ∀ e, Sym2.map (verticalFaceReflection m) e ∈ γ.edges ↔ e ∈ γ.edges)
    (p : Lattice) :
    verticalPrimalReflection m p ∈ latticeCycleInterior γ ↔ p ∈ latticeCycleInterior γ :=
  latticeCycleInterior_verticalReflection_of_edges γ γ hγ hγ m he p

private def exactBoundaryHeight_subEquiv {X : Type*} (G : SimpleGraph X) (p : X → ℤ)
    (B : Set X) (ξ : X → ℤ) (t : ℤ) :
    ExactBoundaryHeight G p B ξ ≃ ExactBoundaryHeight G (fun x => t - p x) B (fun x => t - ξ x) := by
  let shift {p ξ : X → ℤ} (h : ExactBoundaryHeight G p B ξ) :
      ExactBoundaryHeight G (fun x => t - p x) B (fun x => t - ξ x) := by
    refine ⟨fun x => t - h.1 x, ?_, ?_, ?_⟩
    · intro x y hxy
      change |(t - h.1 x) - (t - h.1 y)| = 1
      rw [show (t - h.1 x) - (t - h.1 y) = h.1 y - h.1 x by ring, abs_sub_comm]
      exact h.2.1 x y hxy
    · intro x
      change (t - h.1 x) % 2 = (t - p x) % 2
      rw [Int.sub_emod, h.2.2.1 x, ← Int.sub_emod]
    · intro x hx
      exact congrArg (t - ·) (h.2.2.2 x hx)
  refine ⟨shift, fun h => ⟨(shift h).1, ?_⟩, ?_, ?_⟩
  · simpa only [ExactHeightCondition, sub_sub_cancel] using (shift h).2
  · intro f
    exact Subtype.ext (funext fun x => sub_sub_cancel t (f.1 x))
  · intro g
    exact Subtype.ext (funext fun x => sub_sub_cancel t (g.1 x))

section

variable {V : Set Lattice} [Fintype V]
variable {a b c d : generatedFaceDomain V}

/-- A symmetric quad has a low crossing with probability at least one
half if the boundary sum across reflection is at most twice the
crossing level. The parity convention is transformed with the height. -/
theorem generatedFaceQuad_one_half_le_low_crossing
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
    (hB : ∀ x, e x ∈ B ↔ x ∈ B) (t : ℤ)
    (hξ : ∀ x ∈ B, ξ x + ξ (e x) ≤ 2 * t)
    [Finite (ExactBoundaryHeight (generatedFaceGraph V) p B ξ)]
    [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) p B ξ)] :
    (1 / 2 : ℝ) ≤ finiteUniformMass
      (fun h : ExactBoundaryHeight (generatedFaceGraph V) p B ξ =>
        Crossing Set.univ {x | x ∈ ab.support} {x | x ∈ cd.support}
          (generatedFaceGraph V).Adj (fun x => h.1 x ≤ t)) := by
  let G := generatedFaceGraph V
  let A := ExactBoundaryHeight G p B ξ
  let C := ExactBoundaryHeight G (fun x => t - p x) B (fun x => t - ξ x)
  let E : A ≃ C := exactBoundaryHeight_subEquiv G p B ξ t
  let _ : Finite C := Finite.of_equiv A E
  let _ : Nonempty C := Nonempty.map E inferInstance
  have hpar (x : generatedFaceDomain V) : (t - p (e x)) % 2 = (t - p x) % 2 := by
    rw [Int.sub_emod, hparity x, ← Int.sub_emod]
  have ho (x : generatedFaceDomain V) (hx : x ∈ B) : -(t - ξ (e x)) ≤ t - ξ x := by
    have h := hξ x hx
    omega
  have h := generatedFaceQuad_one_half_le_nonnegative_crossing ab bc cd da had hcb hcycle
    hboundary e hab hcd B (fun x => t - ξ x) (fun x => t - p x) hpar hB ho
  let Low (g : A) := Crossing Set.univ {x | x ∈ ab.support} {x | x ∈ cd.support}
    G.Adj (fun x => g.1 x ≤ t)
  let High (g : C) := Crossing Set.univ {x | x ∈ ab.support} {x | x ∈ cd.support}
    G.Adj (fun x => 0 ≤ g.1 x)
  have eP : {g : A // Low g} ≃ {g : C // High g} := E.subtypeEquiv (fun g => by
    have he : (fun x => g.1 x ≤ t) = (fun x => 0 ≤ (E g).1 x) := by
      funext x
      exact propext sub_nonneg.symm
    simp only [Low, High, he])
  change (1 / 2 : ℝ) ≤ finiteUniformMass Low
  change (1 / 2 : ℝ) ≤ finiteUniformMass High at h
  simpa only [finiteUniformMass, Nat.card_congr eP, Nat.card_congr E] using h

end

/-- If a reflected pair of faces has both heights at most `k` and at
least one at most `⌊k / 4⌋`, the shifted trace satisfies the order in
the symmetric-quad estimate. The choices of loss 3 and 5 require
respectively `k ≥ 28` and `k ≥ 44`. -/
theorem slit_trace_pair_sum_le {a b k loss : ℤ}
    (hk : 8 * loss + 4 ≤ k) (ha : a ≤ k) (hb : b ≤ k) (hsmall : a ≤ k / 4 ∨ b ≤ k / 4) :
    a + b ≤ 2 * ((3 * k) / 4 - loss) := by
  rcases hsmall with h | h <;> omega

end SquareIce.RaySpinka.DCKMOBoundaryPushing
