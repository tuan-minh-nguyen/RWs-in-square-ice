import SquareIce.DKKLM.Annulus.CircuitTail
import SquareIce.DKKLM.Circuit.CircuitChain
import SquareIce.RaySpinka.Estimates.SurroundingLoop

set_option autoImplicit false
set_option warningAsError true

/-!
# A surrounding loop from four overlapping boxes

We cover the box of radius $2a$ by the four boxes of radius $a$ centred
at $(\pm a,\pm a)$. For each of the four boxes, we consider a domain
whose boundary avoids that box and has absolute height at least two.
The internal boundary of the union avoids all four boxes. We extract
a simple diagonal loop on this boundary.
-/

open SquareIce InfiniteVolume
namespace SquareIce.RaySpinka.SelectedZero

open FiniteHeight MaximalEvenDomain DiagonalLoop

/-- The centre of one of the four boxes of radius $a$. -/
def quadrant (a : ℕ) (i : Bool × Bool) : Lattice :=
  (if i.1 then (a : ℤ) else -(a : ℤ), if i.2 then (a : ℤ) else -(a : ℤ))

/-- A domain enclosing the box with even internal boundary at absolute
height at least two. -/
def enclosedHigh {D : Finset Lattice} (z : Lattice) (a : ℕ) : Set (Height01 D) :=
  {y | ∃ B : Finset Lattice, vertexBox z a ⊆ B ∧ B ⊆ vertexBox z (2 * (a + 1)) ∧
    ∀ v ∈ bd B, v ∉ vertexBox z a ∧ EvenVertex v ∧ 2 ≤ |extendHeight D y v|}

theorem quadrant_subset {a : ℕ} (h : 4 ≤ a) (i : Bool × Bool) :
    vertexBox (quadrant a i) (2 * (a + 1)) ⊆ vertexBox 0 (4 * a - 2) := by
  intro v hv
  simp only [vertexBox, quadrant, Finset.mem_product, Finset.mem_Icc,
    Prod.fst_zero, Prod.snd_zero] at hv ⊢
  split_ifs at hv <;> omega

private theorem mem_quadrant {v : Lattice} {a : ℕ} (hv : v ∈ vertexBox 0 (2 * a)) :
    ∃ i, v ∈ vertexBox (quadrant a i) a := by
  refine ⟨(decide (0 ≤ v.1), decide (0 ≤ v.2)), ?_⟩
  simp only [vertexBox, quadrant, Finset.mem_product, Finset.mem_Icc,
    Prod.fst_zero, Prod.snd_zero, decide_eq_true_eq] at hv ⊢
  split_ifs <;> omega

/-- The four domains need not be disjoint or have disjoint boundaries. -/
theorem surroundsAbs_of_quadrants {q a : ℕ} (ha : 4 ≤ a) (hq : 2 ^ q = 2 * a)
    {y : Height01 (evenBox (2 ^ (q + 1)))}
    (h : ∀ i, y ∈ enclosedHigh (quadrant a i) a) : SurroundsAbs q y := by
  classical
  simp only [enclosedHigh, Set.mem_ofPred_eq] at h
  choose B hB using h
  let U := Finset.univ.biUnion B
  have sub (i) : B i ⊆ U := fun _ hv => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
  have hbox : vertexBox 0 (2 * a) ⊆ U := by
    intro v hv
    obtain ⟨i, hi⟩ := mem_quadrant hv
    exact sub i ((hB i).1 hi)
  have hu {v} (hv : v ∈ bd U) :
      v ∈ vertexBox 0 (4 * a - 2) ∧ EvenVertex v ∧ 2 ≤ |extendHeight _ y v| := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (bd_subset U hv)
    exact ⟨quadrant_subset ha i ((hB i).2.1 hi),
      ((hB i).2.2 v (mem_bd_of_subset (sub i) hv hi)).2⟩
  have hout {v} (hv : v ∈ bd U) : v ∉ vertexBox 0 (2 ^ q) := by
    rw [hq]
    intro hmem
    obtain ⟨i, hi⟩ := mem_quadrant hmem
    exact ((hB i).2.2 v (mem_bd_of_subset (sub i) hv ((hB i).1 hi))).1 hi
  obtain ⟨γ, hz, _, hs, _⟩ := exists_boundary_loop (fun _ hv => (hu hv).2.1)
    ((vertexBox_subset_vertexBox 0 (by omega : 1 ≤ 2 * a)).trans hbox)
  refine ⟨γ, ?_, ?_, fun t ht => ⟨hout (hs t ht), (hu (hs t ht)).2.2⟩⟩
  · have hsmall : γ.enclosed ⊆ vertexBox 0 (4 * a - 2) := by
      apply subset_box
      intro v hv
      obtain ⟨t, ht, rfl⟩ := γ.boundary hv
      exact (hu (hs t ht)).1
    rw [pow_succ, hq, show 2 * a * 2 = 4 * a - 1 + 1 by omega]
    exact hsmall.trans ((vertexBox_subset_vertexBox 0 (by omega : 4 * a - 2 ≤ 4 * a - 1)).trans
      (inner_evenBox _))
  · intro v hv
    by_contra hn
    obtain ⟨w, hw, hw'⟩ := hit_boundary (box_connected _) (center_mem_vertexBox _ _) hv hz hn
    obtain ⟨t, ht, rfl⟩ := γ.boundary hw
    exact hout (hs t ht) hw'

open TorusLimit DKKLMAuxiliary DKKLMAuxiliary.PlaneExterior

private theorem mem_box_iff_closedBall {z v : Lattice} {a : ℕ} :
    v ∈ vertexBox z a ↔ Pick.toReal v ∈ Metric.closedBall (Pick.toReal z) (a : ℝ) := by
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Metric.mem_closedBall,
    Prod.dist_eq, Real.dist_eq, Pick.toReal, max_le_iff, abs_le]
  norm_cast
  omega

/-- The inner box lies in a finite set with boundary spins of
the prescribed sign. The set stays inside the closed outer box. -/
theorem exists_spin_enclosure {ω : PlaneSpinState} {z : Lattice} {a : ℕ} {κ : ℤ}
    (hc : ω ∈ planeAnnularCircuitEvent (Pick.toReal z) ((a : ℝ) + 1) (2 * ((a : ℝ) + 1)) κ) :
    ∃ B : Finset Lattice, vertexBox z a ⊆ B ∧ B ⊆ vertexBox z (2 * (a + 1)) ∧
      ∀ v ∈ bd B, v ∉ vertexBox z a ∧ EvenVertex v ∧ evenSpin (planeHeight ω) v = κ := by
  classical
  obtain ⟨γ, C, hγ, hz⟩ := hc
  let P := agreementCircuitPolygon C
  let I := boundedComplementInterior P
  let S := {v : Lattice | Pick.toReal v ∈ I ∨ v ∈ γ}
  have hinner {v : Lattice} (hv : v ∈ vertexBox z a) : Pick.toReal v ∈ I :=
    DKKLMCircuitChain.closedBall_subset_interior C (by positivity) hγ hz
      (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one)
        (mem_box_iff_closedBall.mp hv))
  have hball : P.boundary ⊆ Metric.closedBall (Pick.toReal z) (2 * ((a : ℝ) + 1)) := by
    intro p hp
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact (hγ hp).2
  have hout : S ⊆ (vertexBox z (2 * (a + 1)) : Set Lattice) := by
    intro v hv
    apply mem_box_iff_closedBall.mpr
    push_cast
    rcases hv with hi | hg
    · exact Metric.ball_subset_closedBall (DKKLMCircuitChain.interior_subset_ball hball hi)
    · exact hball (toReal_mem_agreementCircuitPolygon_boundary_of_mem C hg)
  let D := ((vertexBox z (2 * (a + 1))).finite_toSet.subset hout).toFinset
  have hm {v : Lattice} : v ∈ D ↔ v ∈ S := Set.Finite.mem_toFinset _
  have hi : vertexBox z a ⊆ D := fun _ hv => hm.mpr (Or.inl (hinner hv))
  refine ⟨D, hi, fun _ hv => hout (hm.mp hv), ?_⟩
  intro v hv
  obtain ⟨h, w, hw, e⟩ := mem_bd_iff.mp hv
  have hvi : Pick.toReal v ∉ I := by
    intro hin
    have hwi : Pick.toReal w ∉ I := fun h' => hw (hm.mpr (Or.inl h'))
    exact hw (hm.mpr (Or.inr (mem_circuit_of_adjacent_inside_outside C
      ((coloringAdjacent_iff_adjacent _ _).mp e) hin hwi)))
  exact ⟨fun h' => hvi (hinner h'), List.forall_iff_forall_mem.mp C.path.1 v
    ((hm.mp h).resolve_left hvi)⟩

end SquareIce.RaySpinka.SelectedZero
