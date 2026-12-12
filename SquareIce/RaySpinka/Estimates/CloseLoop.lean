import SquareIce.RaySpinka.Estimates.LoopDomain
import SquareIce.RaySpinka.Estimates.EssentialSteps

set_option autoImplicit false
set_option warningAsError true

/-!
# Essential loops close to the preceding boundary

We follow the upper bound in Ray–Spinka, Proposition 4.1. We locate
a vertex of a level loop near a prescribed exterior vertex. We also
locate a vertex of the same loop outside a larger box about that point.
-/

open SquareIce InfiniteVolume
namespace SquareIce.RaySpinka.SelectedZero
open FiniteAlternating (VertexConnected)
open FiniteHeight MaximalEvenDomain DiagonalLoop

/-- A simple diagonal loop at height $2$ or $-2$ visits the box of
radius $b$ about $z$ and leaves the box of radius $2^r b$ about $z$. -/
def LongLoop {D : Finset Lattice} (y : Height01 D) (z : Lattice) (b r : ℕ) : Prop :=
  ∃ (γ : DiagonalLoop) (K : ℤ), |K| = 2 ∧ γ.enclosed ⊆ D ∧
    (∀ t ∈ γ.walk.support, extendHeight D y (corner t) = K) ∧
    (∃ t ∈ γ.walk.support, corner t ∈ vertexBox z b) ∧
    (∃ t ∈ γ.walk.support, corner t ∉ vertexBox z (2 ^ r * b))

theorem box_connected_at (z : Lattice) (r : ℕ) :
    VertexConnected (vertexBox z r : Set Lattice) := by
  have hm (x : Lattice) : x - z ∈ vertexBox 0 r ↔ x ∈ vertexBox z r := by
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero, Prod.snd_zero,
      Prod.fst_sub, Prod.snd_sub]
    omega
  have hm' {x : Lattice} (hx : x ∈ vertexBox 0 r) : x + z ∈ vertexBox z r :=
    (hm _).mp (by rwa [add_sub_cancel_right])
  have shift {x y : Lattice} (p : Reach (vertexBox 0 r : Set Lattice) x y) :
      Reach (vertexBox z r : Set Lattice) (x + z) (y + z) := by
    induction p with
    | refl => exact .refl
    | tail _ e ih =>
      refine ih.tail ⟨?_, hm' e.2.1, hm' e.2.2⟩
      have h := e.1
      simp only [ColoringAdjacent, east, north, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h ⊢
      omega
  refine ⟨⟨z, center_mem_vertexBox _ _⟩, fun x hx y hy => ?_⟩
  simpa only [sub_add_cancel] using
    shift ((box_connected r).2 _ ((hm _).mpr hx) _ ((hm _).mpr hy))

variable {D : Finset Lattice} {x : Height01 D} {z : Lattice} {b r R k : ℕ}
variable {γ : DiagonalLoop} {K : ℤ}

private theorem near_vertex (hz : z ∈ vertexBox 0 (R + b)) (hout : z ∉ γ.enclosed)
    (hb : vertexBox 0 R ⊆ γ.enclosed) :
    ∃ t ∈ γ.walk.support, corner t ∈ vertexBox z b := by
  let f := fun a : ℤ => max (-(R : ℤ)) (min a (R : ℤ))
  let w : Lattice := (f z.1, f z.2)
  have hw : w ∈ vertexBox 0 R ∧ w ∈ vertexBox z b := by
    simp only [w, f, vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero, Prod.snd_zero,
      Nat.cast_add] at hz ⊢
    omega
  obtain ⟨v, hv, hv'⟩ := hit_boundary (box_connected_at z b) hw.2
    (center_mem_vertexBox _ _) (hb hw.1) hout
  obtain ⟨t, ht, rfl⟩ := γ.boundary hv
  exact ⟨t, ht, hv'⟩

private theorem far_vertex {a : ℕ} (z : Lattice) (hb : vertexBox 0 R ⊆ γ.enclosed)
    (hk : ¬ γ.enclosed ⊆ vertexBox 0 k) (hgap : 2 * a < max k R) :
    ∃ t ∈ γ.walk.support, corner t ∉ vertexBox z a := by
  by_contra! hs
  have hg : γ.enclosed ⊆ vertexBox z a := by
    apply subset_box
    intro v hv
    obtain ⟨t, ht, rfl⟩ := γ.boundary hv
    exact hs t ht
  have hd : γ.enclosed ⊆ vertexBox 0 (2 * a) := by
    intro v hv
    have h₀ := hg (hb (center_mem_vertexBox 0 R))
    have h := hg hv
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero, Prod.snd_zero,
      Nat.cast_mul, Nat.cast_ofNat] at h₀ h ⊢
    omega
  rcases lt_max_iff.mp hgap with h | h
  · exact hk (hd.trans (vertexBox_subset_vertexBox 0 h.le))
  · exact not_vertexBox_subset_of_lt 0 h (hb.trans hd)

/-- The loop surrounding the origin encloses the smaller box because
its vertices belong to the boundary of a domain containing the larger box. -/
theorem enclosed_of_box {F : Finset Lattice} (ho : 0 ∈ γ.enclosed)
    (hs : ∀ t ∈ γ.walk.support, corner t ∈ bd F) (hb : vertexBox 0 (R + 1) ⊆ F) :
    vertexBox 0 R ⊆ γ.enclosed := by
  intro v hv
  by_contra hn
  obtain ⟨w, hw, hw'⟩ := hit_boundary (box_connected R) (center_mem_vertexBox 0 R) hv ho hn
  obtain ⟨t, ht, rfl⟩ := γ.boundary hw
  exact outside_inner_box (hs t ht) hb hw'

/-- A loop enclosing the box of radius $R$ and extending beyond the
box of radius $k$ crosses the annulus about the exterior point $z$. -/
theorem longLoop_of_close (ho : Eligible x D 0 γ K) (hz : z ∈ vertexBox 0 (R + b + 1))
    (hz' : z ∉ D) (hb : vertexBox 0 R ⊆ γ.enclosed) (hk : ¬ γ.enclosed ⊆ vertexBox 0 k)
    (hgap : 2 * (2 ^ r * (2 * b)) < max k R) (hb₀ : 100 ≤ b) : LongLoop x z (2 * b) r := by
  have h := vertexBox_subset_vertexBox 0 (show R + b + 1 ≤ R + 2 * b by omega) hz
  exact ⟨γ, K, by simpa only [sub_zero] using ho.jump, ho.sub, ho.level,
    near_vertex h (fun h => hz' (ho.sub h)) hb, far_vertex z hb hk hgap⟩

open ProbabilityTheory RaySpinkaGeneralHeight FiniteColoringModel EvenDomainPadding Coupling

/-- A simple diagonal path at height two in $D$ starts in the box
of radius $b$ about $z$ and ends outside the box of radius $2^r b$.
We index the vertices in the rotated lattice. -/
def CrossesAtTwo {D : Finset Lattice} (y : Height01 D) (z : Lattice) (b r : ℕ) : Prop :=
  ∃ (i j : Lattice) (p : latticeGraph.Walk i j), p.IsPath ∧
    corner i ∈ vertexBox z b ∧ corner j ∉ vertexBox z (2 ^ r * b) ∧
    ∀ t ∈ p.support, corner t ∈ D ∧ extendHeight D y (corner t) = 2

private theorem crossing_of_loop {γ : DiagonalLoop} {y : Height01 D}
    (hD : γ.enclosed ⊆ D)
    (hl : ∀ t ∈ γ.walk.support, extendHeight D y (corner t) = 2)
    (hi : ∃ i ∈ γ.walk.support, corner i ∈ vertexBox z b)
    (hj : ∃ j ∈ γ.walk.support, corner j ∉ vertexBox z (2 ^ r * b)) :
    CrossesAtTwo y z b r := by
  obtain ⟨i, hi, hin⟩ := hi
  obtain ⟨j, hj, hout⟩ := hj
  let p := γ.walk.rotate i hi
  have hm : j ∈ p.support := (γ.walk.mem_support_rotate_iff i hi).mpr hj
  refine ⟨i, j, p.takeUntil j hm, (γ.simple.rotate hi).isPath_takeUntil hm, hin, hout, ?_⟩
  intro t ht
  have ht' := (γ.walk.mem_support_rotate_iff i hi).mp (p.support_takeUntil_subset_support hm ht)
  exact ⟨hD (bd_subset _ ((γ.support_iff t).mp ht')), hl t ht'⟩

private def negate (he : EvenBoundary D) (x : Height01 D) : Height01 D := by
  refine ⟨fun v => -x.1 v, ?_, ?_⟩
  · intro v w hvw
    dsimp only
    rw [neg_sub_neg, abs_sub_comm]
    exact x.2.1 v w hvw
  · intro v hv
    dsimp only
    rw [← x.2.2 v hv, height_boundary_zero he x v hv, neg_zero]

private theorem negate_involutive (he : EvenBoundary D) : Function.Involutive (negate he) := by
  intro x
  exact Subtype.ext (funext fun v => neg_neg (x.1 v))

/-- We bound the two possible signs by twice the probability of a
crossing at height two under the same uniform law. -/
theorem probability_longLoop_le [Fintype (Height01 D)] [Nonempty (Height01 D)]
    (he : EvenBoundary D) (z : Lattice) (b r : ℕ) :
    probability (PMF.uniformOfFintype (Height01 D)) {x | LongLoop x z b r} ≤
      2 * probability (PMF.uniformOfFintype (Height01 D)) {x | CrossesAtTwo x z b r} := by
  let e := (negate_involutive he).toPerm (negate he)
  let A := {x : Height01 D | CrossesAtTwo x z b r}
  refine (probability_pair _ (T := A) (U := e ⁻¹' A) ?_).trans ?_
  · rintro x ⟨γ, K, hk, hd, hl, hi, hj⟩
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 2)).mp hk with rfl | rfl
    · exact Or.inl (crossing_of_loop hd hl hi hj)
    · right
      change CrossesAtTwo (negate he x) z b r
      refine crossing_of_loop hd ?_ hi hj
      intro t ht
      have hm := hd (bd_subset _ ((γ.support_iff t).mp ht))
      have h := hl t ht
      rw [extendHeight, dif_pos hm] at h ⊢
      exact (congrArg Neg.neg h).trans (neg_neg _)
  · rw [SelectedReflection.uniform_preimage, two_mul]

end SquareIce.RaySpinka.SelectedZero
