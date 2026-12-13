import SquareIce.RaySpinka.Coupling.PinComparison
import SquareIce.RaySpinka.Estimates.LoopDomain
import SquareIce.RaySpinka.Exploration.NestedSearch

set_option autoImplicit false
set_option warningAsError true

/-!
# Ray–Spinka, Lemma 4.7 and Corollary 4.8 at dyadic radii

We start with the uniform bound proved in `oneAnnulusEstimate_of_arm_bound`.
We condition on the absolute heights outside the next box. Using the
comparison for absolute heights, we bound the probability of missing
every loop without assuming independence between the annuli.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight EvenDomainPadding MaximalEvenDomain Coupling
open scoped Classical

/-- We remove the odd vertices of the internal boundary of the box. -/
noncomputable def evenBox (r : ℕ) : Finset Lattice :=
  (vertexBox 0 r).filter fun v => EvenVertex v ∨ v ∉ bd (vertexBox 0 r)

theorem evenBox_subset (r : ℕ) : evenBox r ⊆ vertexBox 0 r :=
  Finset.filter_subset _ _

theorem inner_evenBox (r : ℕ) : vertexBox 0 r ⊆ evenBox (r + 1) := by
  intro v hv
  have hs := vertexBox_subset_vertexBox 0 (Nat.le_succ r)
  exact Finset.mem_filter.mpr ⟨hs hv, Or.inr fun h =>
    DiagonalLoop.outside_inner_box h (Finset.Subset.refl _) hv⟩

theorem evenBox_boundary (r : ℕ) : EvenBoundary (evenBox r) := by
  intro v hv
  obtain ⟨h, he | hi⟩ := Finset.mem_filter.mp v.2
  · exact he
  by_contra ho
  obtain ⟨w, hw, ha⟩ := exists_adjacent_outside_of_mem_boundary v hv
  have hw' : w ∈ vertexBox 0 r := by
    by_contra hn
    exact hi (mem_bd_iff.mpr ⟨h, w, hn, ha⟩)
  exact hw (Finset.mem_filter.mpr ⟨hw', Or.inl
    ((evenVertex_iff_not_of_adjacent (coloringAdjacent_symm ha)).mpr ho)⟩)

/-- The single annulus used in the proof of Ray–Spinka, Lemma 4.7.
With probability at least $1-e^{-d}$ a diagonal loop with $|h| ≥ 2$
strictly surrounds the inner box. -/
def OneAnnulusEstimate : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ q : ℕ, 200 ≤ 2 ^ q →
    ∀ [Fintype (Height01 (evenBox (2 ^ (q + 1))))] [Nonempty (Height01 (evenBox (2 ^ (q + 1))))],
      probability (PMF.uniformOfFintype (Height01 (evenBox (2 ^ (q + 1)))))
        {y | ¬ SurroundsAbs q y} ≤ Real.exp (-d)

variable {D : Finset Lattice} [Fintype (Height01 D)] [Nonempty (Height01 D)]

/-- We compare the innermost annulus with a fresh height on the even box.
Failure to surround the next larger box depends only on the exterior. -/
private theorem miss_inner (he : EvenBoundary D) (q : ℕ)
    (hbox : vertexBox 0 (2 ^ (q + 1)) ⊆ D)
    [Fintype (Height01 (evenBox (2 ^ (q + 1))))] [Nonempty (Height01 (evenBox (2 ^ (q + 1))))] :
    probability (PMF.uniformOfFintype (Height01 D)) {x | ¬ SurroundsAbs q x} ≤
      probability (PMF.uniformOfFintype (Height01 (evenBox (2 ^ (q + 1)))))
        {y | ¬ SurroundsAbs q y} *
      probability (PMF.uniformOfFintype (Height01 D)) {x | ¬ SurroundsAbs (q + 1) x} := by
  have hi := evenBox_subset (2 ^ (q + 1))
  have hs := vertexBox_subset_vertexBox 0 (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_succ q))
  refine le_trans (probability_mono ?_) (probability_failure_le_of_exterior
    (hi.trans hbox) he (evenBox_boundary _) {x | ¬ SurroundsAbs q x} _ _ ?_ ?_ ?_)
  · intro x hx
    refine ⟨hx, ?_⟩
    rintro ⟨γ, hg, hb, hl⟩
    exact hx ⟨γ, hg, hs.trans hb, fun t ht =>
      ⟨fun h => (hl t ht).1 (hs h), (hl t ht).2⟩⟩
  · rintro x y h hx ⟨γ, hg, hb, hl⟩
    refine hx ⟨γ, hg, hb, fun t ht => ⟨(hl t ht).1, ?_⟩⟩
    have hm := hg (bd_subset _ ((γ.support_iff t).mp ht))
    rw [h _ hm (corner_even t) (fun hv => (hl t ht).1 (hi hv))]
    exact (hl t ht).2
  · rintro x y h hx ⟨γ, hg, hb, hl⟩
    refine hx ⟨γ, hg.trans (hi.trans hbox), hb, fun t ht => ⟨(hl t ht).1, ?_⟩⟩
    exact (hl t ht).2.trans (h _ (hg (bd_subset _ ((γ.support_iff t).mp ht))))
  · rintro x y h hx ⟨γ, hg, hb, hl⟩
    refine hx ⟨γ, hg, hb, fun t ht => ⟨(hl t ht).1, ?_⟩⟩
    exact (hl t ht).2.trans (h _ (hg (bd_subset _ ((γ.support_iff t).mp ht))))

/-- The dyadic form of Corollary 4.8. We retain the same exponent for all
widths and all finite simply connected domains with even internal boundary. -/
theorem corollary48 (h : OneAnnulusEstimate) :
    ∃ d : ℝ, 0 < d ∧
    ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
      FiniteSimplyConnected D → EvenBoundary D → ∀ q u : ℕ, 200 ≤ 2 ^ q →
      vertexBox 0 (2 ^ (q + u)) ⊆ D →
      probability (PMF.uniformOfFintype (Height01 D)) {y | ¬ Surrounds q y} ≤ Real.exp (-d * u) := by
  obtain ⟨d, hd, ha⟩ := h
  refine ⟨d, hd, ?_⟩
  intro D _ _ hD he q u hq hb
  refine le_trans (probability_mono (T := {x | ¬ SurroundsAbs q x})
    (fun _ hx h => hx (h.surrounds hD he))) ?_
  induction u generalizing q with
  | zero =>
    simpa using probability_le_one (PMF.uniformOfFintype (Height01 D)) {x | ¬ SurroundsAbs q x}
  | succ u ih =>
    have ht : vertexBox 0 (2 ^ (q + 1 + u)) ⊆ D := by
      rwa [show q + 1 + u = q + (u + 1) by omega]
    have hi := (vertexBox_subset_vertexBox 0 (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_add_right (q + 1) u))).trans ht
    obtain ⟨z, hz⟩ := hD.complement.1
    let E := evenBox (2 ^ (q + 1))
    let _ := height01Fintype E z (fun hv => hz (hi (evenBox_subset _ hv)))
    let _ := NestedSearch.height_nonempty E
    have hq' := hq.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ q))
    rw [Nat.cast_succ, mul_add, mul_one, add_comm, Real.exp_add]
    exact (miss_inner he q hi).trans
      (mul_le_mul (ha q hq) (ih _ hq' ht) (probability_nonneg _ _) (Real.exp_pos _).le)

end SquareIce.RaySpinka.SelectedZero
