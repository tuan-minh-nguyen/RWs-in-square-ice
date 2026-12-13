import SquareIce.DCKMO.Geometry.BoundaryCycle
import SquareIce.RaySpinka.Geometry.DiagonalCells

set_option autoImplicit false
set_option warningAsError true

/-!
# Outermost simple diagonal level loops

For Ray–Spinka, §4.1, we pass from a maximal admissible domain to the
simple diagonal level loop surrounding the origin. We rotate the grid so
that the even vertices become corners and the odd vertices become cell
centres. We take a cycle of exposed sides about a cell next to the origin.
Using connectivity of the cells inside any competing loop, we prove that
our loop encloses it.
-/

open SquareIce InfiniteVolume RaySpinkaGeneralHeight DCKMOQuadParity
namespace SquareIce.RaySpinka.SelectedZero

open FiniteAlternating (FiniteSimplyConnected VertexConnected)
open DCKMOBoundaryPushing FiniteHeight FiniteColoringModel MaximalEvenDomain

/-- In the original lattice, the vertices of the loop are the images
of the successive vertices of the simple cycle under $z\mapsto
(z_1+z_2,z_1-z_2)$. -/
structure DiagonalLoop where
  start : Lattice
  walk : latticeGraph.Walk start start
  simple : walk.IsCycle

namespace DiagonalLoop

variable {D B E A : Finset Lattice} {x : Height01 E} {L K : ℤ}

noncomputable def enclosed (γ : DiagonalLoop) : Finset Lattice :=
  (region_finite (latticeCycleInterior_finite γ.walk)).toFinset

theorem mem_enclosed (γ : DiagonalLoop) (z : Lattice) :
    z ∈ γ.enclosed ↔ z ∈ region (latticeCycleInterior γ.walk) :=
  Set.Finite.mem_toFinset _

theorem boundary (γ : DiagonalLoop) {v : Lattice} (hv : v ∈ bd γ.enclosed) :
    ∃ z ∈ γ.walk.support, v = corner z := by
  obtain ⟨h, w, hw, e⟩ := mem_bd_iff.mp hv
  obtain ⟨z, rfl, hz, hn⟩ := region_exit ((γ.mem_enclosed _).mp h)
    (mt (γ.mem_enclosed _).mpr hw) e
  let _ := (latticeCycleInterior_finite γ.walk).fintype
  exact ⟨z, (mem_generatedFaceBoundary_latticeCycleInterior_iff γ.walk γ.simple
    ⟨z, hz⟩).mp hn, rfl⟩

/-- The internal boundary consists precisely of the vertices of the
simple diagonal loop. -/
theorem support_iff (γ : DiagonalLoop) (z : Lattice) :
    z ∈ γ.walk.support ↔ corner z ∈ bd γ.enclosed := by
  constructor
  · intro hz
    let _ := (latticeCycleInterior_finite γ.walk).fintype
    obtain ⟨e, he, hze⟩ := (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil
      γ.simple.not_nil).mp hz
    have hb : e ∈ ambientGeneratedFaceBoundaryEdges (latticeCycleInterior γ.walk) := by
      rw [ambientGeneratedFaceBoundaryEdges_latticeCycleInterior _ γ.simple.isTrail]
      exact List.mem_toFinset.mpr he
    obtain ⟨i, hi, hn⟩ := Set.not_subset.mp (not_faceCorners_subset_of_ambient_boundary hb hze)
    have hm := mem_generatedFaceDomain_of_ambient_boundary hb hze
    refine mem_bd_iff.mpr ⟨(γ.mem_enclosed _).mpr (Or.inr ⟨z, hm, rfl⟩), cell i, ?_,
      corner_cell_adj hi⟩
    intro hc
    rcases (γ.mem_enclosed _).mp hc with ⟨j, hj, hji⟩ | ⟨w, _, hw⟩
    · exact hn (cell_injective hji ▸ hj)
    · exact cell_odd i (hw ▸ corner_even w)
  · intro h
    obtain ⟨w, hw, he⟩ := γ.boundary h
    exact (corner_injective he).symm ▸ hw

/-- The next level differs from the previous one by two and the loop
surrounds the origin inside the previous domain. -/
structure Eligible (x : Height01 E) (A : Finset Lattice) (L : ℤ)
    (γ : DiagonalLoop) (K : ℤ) : Prop where
  sub : γ.enclosed ⊆ A
  origin : 0 ∈ γ.enclosed
  strict : 0 ∉ γ.walk.support
  even : Even K
  jump : |K - L| = 2
  level : ∀ z ∈ γ.walk.support, extendHeight E x (corner z) = K

/-- We compare with every eligible simple loop, allowing both possible
increments of the height. -/
def Outermost (x : Height01 E) (A : Finset Lattice) (L : ℤ)
    (γ : DiagonalLoop) (K : ℤ) : Prop :=
  Eligible x A L γ K ∧
    ∀ δ H, Eligible x A L δ H → δ.enclosed ⊆ γ.enclosed

/-- The enclosure, level and vertex set of an outermost loop are
independent of the choice of the starting vertex and orientation. -/
theorem Outermost.unique {γ δ : DiagonalLoop} {H : ℤ} (h : Outermost x A L γ K)
    (h' : Outermost x A L δ H) :
    γ.enclosed = δ.enclosed ∧ K = H ∧ ∀ z, z ∈ γ.walk.support ↔ z ∈ δ.walk.support := by
  have he := Finset.Subset.antisymm (h'.2 _ _ h.1) (h.2 _ _ h'.1)
  have hs (z : Lattice) : z ∈ γ.walk.support ↔ z ∈ δ.walk.support := by
    rw [γ.support_iff, δ.support_iff, he]
  have hz := γ.walk.start_mem_support
  exact ⟨he, (h.1.level _ hz).symm.trans (h'.1.level _ ((hs _).mp hz)), hs⟩

theorem connected {γ : DiagonalLoop} (h : 0 ∈ γ.enclosed) :
    VertexConnected (γ.enclosed : Set Lattice) := by
  rw [show (γ.enclosed : Set Lattice) = region (latticeCycleInterior γ.walk) from
    Set.ext fun _ => γ.mem_enclosed _]
  apply region_connected (latticeCycleInterior_preconnected _ γ.simple)
  rcases (γ.mem_enclosed 0).mp h with ⟨i, hi, _⟩ | ⟨_, ⟨i, _, hi⟩, _⟩ <;> exact ⟨i, hi⟩

/-- We fill the inside of a competitor in the parent domain before
applying maximality. Its new boundary stays on the original loop. -/
private theorem eligible_subset {γ : DiagonalLoop} {H : ℤ} (s : Next x D L B K)
    (had : A ⊆ D) (h : Eligible x A L γ H) : γ.enclosed ⊆ B := by
  obtain ⟨a, ha⟩ := s.parent.complement.1
  have hi := h.sub.trans had
  have hs := subset_fill hi a
  apply hs.trans
  refine s.largest _ ⟨fill_subset _ _ _, hs h.origin,
    simplyConnected_fill hi s.parent (connected h.origin) ha, ?_⟩
  intro v hv
  obtain ⟨z, hz, rfl⟩ := γ.boundary (bd_fill_subset hi s.parent.complement ha hv)
  exact ⟨corner_even z, by dsimp only; rw [h.level z hz, h.jump]⟩

private def cells (B : Finset Lattice) : Set Lattice := {i | cell i ∈ B}

private theorem cells_finite (B : Finset Lattice) : (cells B).Finite := by
  exact B.finite_toSet.preimage cell_injective.injOn

private theorem on_boundary [Fintype (cells B)] (hEven : ∀ v ∈ bd B, EvenVertex v)
    {e : Sym2 Lattice} (he : e ∈ ambientGeneratedFaceBoundaryEdges (cells B))
    {z : Lattice} (hz : z ∈ e) : corner z ∈ bd B := by
  obtain ⟨i, hi, hB⟩ := mem_generatedFaceDomain_of_ambient_boundary he hz
  have h : corner z ∈ B := by
    by_contra hn
    have hbd : cell i ∈ bd B :=
      mem_bd_iff.mpr ⟨hB, _, hn, coloringAdjacent_symm (corner_cell_adj hi)⟩
    exact cell_odd i (hEven _ hbd)
  obtain ⟨j, hj, hj'⟩ := Set.not_subset.mp (not_faceCorners_subset_of_ambient_boundary he hz)
  exact mem_bd_iff.mpr ⟨h, cell j, hj', corner_cell_adj hj⟩

/-- The complement of $B$ is connected. A loop with all its vertices
in $B$ cannot enclose a point outside $B$. -/
private theorem inside {γ : DiagonalLoop} (hB : FiniteSimplyConnected B)
    (hs : ∀ z ∈ γ.walk.support, corner z ∈ bd B) : γ.enclosed ⊆ B := by
  intro v hv
  by_contra h
  obtain ⟨a, ha⟩ := Finset.exists_notMem (B ∪ γ.enclosed)
  rw [Finset.mem_union, not_or] at ha
  obtain ⟨w, hw, hw'⟩ := hit_boundary hB.complement h ha.1 hv ha.2
  obtain ⟨z, hz, rfl⟩ := γ.boundary hw
  exact hw' (bd_subset B (hs _ hz))

private theorem origin_cell {γ : DiagonalLoop} (h : 0 ∈ γ.enclosed) :
    ∃ i ∈ faceCorners 0, i ∈ latticeCycleInterior γ.walk := by
  rcases (γ.mem_enclosed 0).mp h with ⟨i, _, hi⟩ | ⟨z, hz, he⟩
  · exact (cell_odd i (hi.symm ▸ (by simp [EvenVertex] : EvenVertex (0 : Lattice)))).elim
  · have hz0 : z = 0 := corner_injective (he.trans (by simp [corner]; rfl))
    exact hz0 ▸ hz

/-- An interior path through cells of $B$ cannot cross a cycle of exposed sides. -/
private theorem covers [Fintype (cells B)] {γ δ : DiagonalLoop}
    (hγ : faceCorners 0 ⊆ latticeCycleInterior γ.walk)
    (hs : ∀ e ∈ γ.walk.edges, e ∈ ambientGeneratedFaceBoundaryEdges (cells B))
    (ho : 0 ∈ δ.enclosed) (hi : δ.enclosed ⊆ B) : δ.enclosed ⊆ γ.enclosed := by
  have hsub : latticeCycleInterior δ.walk ⊆ cells B :=
    fun i h => hi ((δ.mem_enclosed (cell i)).mpr (Or.inl ⟨i, h, rfl⟩))
  obtain ⟨i, hi', hiδ⟩ := origin_cell ho
  let _ := (latticeCycleInterior_finite γ.walk).fintype
  have h : latticeCycleInterior δ.walk ⊆ latticeCycleInterior γ.walk := by
    apply subset_of_preconnected_of_ambient_boundary_subset hsub
      (latticeCycleInterior_preconnected δ.walk δ.simple) ⟨i, hiδ, hγ hi'⟩
    rw [ambientGeneratedFaceBoundaryEdges_latticeCycleInterior _ γ.simple.isTrail]
    exact fun e he => hs e (List.mem_toFinset.mp he)
  intro z hz
  apply (γ.mem_enclosed _).mpr
  exact Set.union_subset_union (Set.image_mono h) (Set.image_mono (generatedFaceDomain_mono h))
    ((δ.mem_enclosed _).mp hz)

theorem outside_inner_box {k : ℕ} {v : Lattice}
    (hv : v ∈ bd D) (hi : vertexBox 0 (k + 1) ⊆ D) : v ∉ vertexBox 0 k := by
  intro h
  obtain ⟨_, w, hw, e⟩ := mem_bd_iff.mp hv
  apply hw
  apply hi
  simp only [ColoringAdjacent, east, north, vertexBox, Finset.mem_product, Finset.mem_Icc,
    Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Nat.cast_add, Nat.cast_one] at e h ⊢
  omega

/-- In any finite set with even internal boundary containing the unit
box, we select a simple boundary loop around the origin. Its enclosure
contains that of every loop surrounding the origin with enclosure in
the set. -/
theorem exists_boundary_loop (hEven : ∀ v ∈ bd B, EvenVertex v) (hb : vertexBox 0 1 ⊆ B) :
    ∃ γ : DiagonalLoop, 0 ∈ γ.enclosed ∧ 0 ∉ γ.walk.support ∧
      (∀ z ∈ γ.walk.support, corner z ∈ bd B) ∧
      ∀ δ : DiagonalLoop, 0 ∈ δ.enclosed → δ.enclosed ⊆ B → δ.enclosed ⊆ γ.enclosed := by
  let _ := (cells_finite B).fintype
  have hv : 0 ∈ cells B := hb (by decide : cell 0 ∈ vertexBox 0 1)
  obtain ⟨a, p, hp, h0, hs⟩ := exists_boundary_cycle hv
  let γ : DiagonalLoop := ⟨a, p, hp⟩
  have hs' (z) (hz : z ∈ γ.walk.support) : corner z ∈ bd B := by
    obtain ⟨e, he, hz'⟩ := (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil
      hp.not_nil).mp hz
    exact on_boundary hEven (hs e he) hz'
  have hgen : (0 : Lattice) ∈ generatedFaceDomain (latticeCycleInterior p) :=
    ⟨0, by simp [faceCorners], h0⟩
  have hor : 0 ∈ γ.enclosed := (γ.mem_enclosed _).mpr (Or.inr ⟨0, hgen, by simp [corner]⟩)
  have hstrict : 0 ∉ γ.walk.support := fun hz =>
    outside_inner_box (k := 0) (hs' 0 hz) hb (by decide)
  have hγ : faceCorners 0 ⊆ latticeCycleInterior p := by
    let _ := (latticeCycleInterior_finite p).fintype
    exact of_not_not fun hn => hstrict
      ((mem_generatedFaceBoundary_latticeCycleInterior_iff p hp ⟨0, hgen⟩).mp hn)
  exact ⟨γ, hor, hstrict, hs', fun _ => covers hγ hs⟩

/-- We extract the outermost loop from the boundary of the maximal
domain. We allow any intermediate set $B ⊆ A ⊆ D$. -/
theorem exists_outermost (s : Next x D L B K) (hba : B ⊆ A)
    (had : A ⊆ D) (hb : vertexBox 0 1 ⊆ B) :
    ∃ γ : DiagonalLoop, Outermost x A L γ K ∧ γ.enclosed ⊆ B ∧
      ∀ z ∈ γ.walk.support, corner z ∈ bd B := by
  obtain ⟨γ, hor, hstrict, hs, hmax⟩ :=
    exists_boundary_loop (fun v hv => (s.level.2.2.2 v hv).1) hb
  have hi := inside s.level.2.2.1 hs
  exact ⟨γ, ⟨⟨hi.trans hba, hor, hstrict, s.even, s.jump, fun z hz => (s.level.2.2.2 _ (hs z hz)).2⟩,
    fun δ _ hδ => hmax δ hδ.origin (eligible_subset s had hδ)⟩, hi, hs⟩

/-- We count successive essential loops after the initial boundary.
At each step we may pass over the next loop. Only loops satisfying
$P$ contribute to the count. -/
inductive CountAtLeast (P : DiagonalLoop → Prop) (x : Height01 E) :
    ℕ → Finset Lattice → ℤ → Prop
  | zero {A : Finset Lattice} {L : ℤ} : CountAtLeast P x 0 A L
  | take {n : ℕ} {A : Finset Lattice} {L K : ℤ} {γ : DiagonalLoop} : Outermost x A L γ K → P γ →
      CountAtLeast P x n γ.enclosed K → CountAtLeast P x (n + 1) A L
  | skip {n : ℕ} {A : Finset Lattice} {L K : ℤ} {γ : DiagonalLoop} : Outermost x A L γ K →
      CountAtLeast P x n γ.enclosed K → CountAtLeast P x n A L

/-- We test the actual vertices of a loop against the annulus. -/
def Intersects (r R : ℕ) (γ : DiagonalLoop) : Prop :=
  ∃ z ∈ γ.walk.support, corner z ∈ vertexBox 0 R ∧ corner z ∉ vertexBox 0 r

def Contained (r R : ℕ) (γ : DiagonalLoop) : Prop :=
  ∀ z ∈ γ.walk.support, corner z ∈ vertexBox 0 R ∧ corner z ∉ vertexBox 0 r

/-- We may decrease the required count and enlarge the class of loops. -/
theorem CountAtLeast.mono {P Q : DiagonalLoop → Prop} {D I : Finset Lattice}
    {x : Height01 D} {m n : ℕ} {K : ℤ} (h : CountAtLeast P x n I K)
    (hm : m ≤ n) (hp : ∀ γ, P γ → Q γ) : CountAtLeast Q x m I K := by
  induction h generalizing m with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hm; exact .zero
  | take ho hg _ ih =>
    cases m with
    | zero => exact .zero
    | succ m => exact .take ho (hp _ hg) (ih (Nat.le_of_succ_le_succ hm))
  | skip ho _ ih => exact .skip ho (ih hm)

end DiagonalLoop

theorem box_connected (r : ℕ) :
    FiniteAlternating.VertexConnected (vertexBox 0 r : Set Lattice) := by
  suffices rootComponent (vertexBox 0 r) 0 = vertexBox 0 r from
    this ▸ rootComponent_connected (center_mem_vertexBox 0 r)
  apply Finset.Subset.antisymm (fun _ hv => (mem_rootComponent.mp hv).1)
  let d := fun z : Lattice => z.1.natAbs + z.2.natAbs
  intro z hz
  induction z using WellFounded.induction (measure d).wf with
  | h z ih =>
    by_cases h0 : z = 0
    · subst z
      exact mem_rootComponent.mpr ⟨hz, .refl⟩
    have hp : ∃ v ∈ vertexBox 0 r, ColoringAdjacent v z ∧ d v < d z := by
      obtain ⟨x, y⟩ := z
      simp only [d, vertexBox, Finset.mem_product, Finset.mem_Icc,
        Prod.fst_zero, Prod.snd_zero] at hz ⊢
      rcases lt_trichotomy x 0 with hx | hx | hx
      · exact ⟨(x + 1, y), by omega, Or.inr (Or.inl rfl), by dsimp; omega⟩
      · have hy : y ≠ 0 := fun h => h0 (Prod.ext hx h)
        rcases hy.lt_or_gt with hy | hy
        · exact ⟨(x, y + 1), by omega, Or.inr (Or.inr (Or.inr rfl)), by dsimp; omega⟩
        · exact ⟨(x, y - 1), by omega, Or.inr (Or.inr (Or.inl (by simp [north]))), by dsimp; omega⟩
      · exact ⟨(x - 1, y), by omega, Or.inl (by simp [east]), by dsimp; omega⟩
    obtain ⟨v, hv, e, hd⟩ := hp
    have p := (mem_rootComponent.mp (ih v hd hv)).2
    exact mem_rootComponent.mpr ⟨hz, p.tail ⟨e, hv, hz⟩⟩

end SquareIce.RaySpinka.SelectedZero
