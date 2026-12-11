import SquareIce.Probability.RaySpinkaLevelTwoWinding
import SquareIce.TorusLimit.SourceJordanArm

/-! # Geometric consequences of an enclosing signed circuit -/

open SquareIce Components InfiniteVolume Set
open SquareIce.RaySpinka.PlanarDuality

namespace SquareIce.TorusLimit.DKKLMAuxiliary

lemma ordinaryAdjacent_of_adjacent {x y : Lattice} (h : Adjacent x y) :
    OrdinaryAdjacent x y := by
  rw [ordinaryAdjacent_iff_coords]
  rcases h with rfl | rfl | rfl | rfl <;> simp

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

lemma agreementCircuitPolygon_vert_mem'
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) [NeZero γ.dropLast.length]
    (i : ZMod (agreementCircuitPolygon C).n) :
    (agreementCircuitPolygon C).vert i ∈ γ := by
  change ZMod γ.dropLast.length at i
  rw [agreementCircuitPolygon_vert C i]
  exact List.mem_of_mem_dropLast (List.get_mem γ.dropLast ⟨i.val, i.val_lt⟩)

end SquareIce.TorusLimit.DKKLMAuxiliary

namespace SquareIce.ComponentBandBridge.O1O3ProtectiveBatch

open TorusLimit TorusLimit.DKKLMAuxiliary

/-- Two points in the same centered box are within twice its radius. -/
theorem mem_centeredFaceBox_twice {a v z : Lattice} {R : ℕ}
    (hv : v ∈ centeredFaceBox a R) (hz : z ∈ centeredFaceBox a R) :
    z ∈ centeredFaceBox v (2 * R) := by
  rw [mem_centeredFaceBox] at hv hz ⊢
  push_cast
  omega

/-- An enclosing agreement circuit can be regarded as a circuit about
 each enclosed point, with no inner-radius requirement. -/
theorem circuitInAnnulus_recenter_zero {a v : Lattice} {r R : ℕ}
    {γ : List Lattice} (hann : CircuitInAnnulus a r R γ)
    (hv : v ∈ centeredFaceBox a R) :
    CircuitInAnnulus v 0 (2 * R) γ := by
  apply List.forall_iff_forall_mem.mpr
  intro z hz
  exact ⟨mem_centeredFaceBox_twice hv
    ((List.forall_iff_forall_mem.mp hann z hz).1), Nat.zero_le _⟩

/-- A single enclosing circuit traps the native component at each
 enclosed lattice point, with radius at most `1 + 4R`. -/
theorem dualRadius_le_of_enclosing_circuit
    {h : Lattice → ℤ} {a v : Lattice} {κ : ℤ} {γ : List Lattice}
    {r R : ℕ} (C : SignedAgreementCircuit h κ γ)
    (hann : CircuitInAnnulus a r R γ)
    (hv : v ∈ centeredFaceBox a R)
    (hin : Pick.toReal v ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hf : (complementComponent h v).Finite) :
    dualRadius h v hf ≤ 1 + 4 * (R : ℝ) := by
  have hsep := circuitSeparates_of_mem_boundedComplementInterior C
    (circuitInAnnulus_recenter_zero hann hv) hin
  have hfill := planeFill_subset_closedBall_of_complement_subset hf
    (complementComponent_subset_centeredFaceBox_of_circuitSeparates hsep)
  have hdiam := Metric.diam_le_of_subset_closedBall (by positivity :
      0 ≤ ((2 * R : ℕ) : ℝ)) hfill
  unfold dualRadius
  push_cast at hdiam
  linarith

/-- An ordinary step from the bounded Jordan side stays on that side unless
 it ends at a circuit vertex. -/
theorem mem_boundedComplementInterior_of_adjacent_of_not_mem
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {x y : Lattice}
    (hx : Pick.toReal x ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hxy : Adjacent x y) (hy : y ∉ γ) :
    Pick.toReal y ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
  by_contra hy'
  exact hy (TorusLimit.DKKLMAuxiliary.mem_circuit_of_adjacent_inside_outside
    C hxy hx hy')

/-- Jordan enclosure propagates along an ordinary path in a set disjoint
 from the actual signed circuit. -/
theorem mem_boundedComplementInterior_of_path
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {a y : Lattice}
    (ha : Pick.toReal a ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (S : Set Lattice) (hd : ∀ w ∈ S, w ∉ γ)
    (hp : Relation.ReflTransGen
      (fun u w : Lattice => Adjacent u w ∧ u ∈ S ∧ w ∈ S) a y) :
    Pick.toReal y ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
  induction hp with
  | refl => exact ha
  | @tail _ w _ hstep ih =>
    exact mem_boundedComplementInterior_of_adjacent_of_not_mem C ih hstep.1
      (hd w hstep.2.2)

end SquareIce.ComponentBandBridge.O1O3ProtectiveBatch
