import SquareIce.Components.Geometry.ConnectedSeparatorMeasurability
import SquareIce.Components.Geometry.InfiniteExteriorComponents
import SquareIce.TorusLimit.CheckerboardDualOverwrite

/-! # A connected separator obtained by changing even spins -/

namespace SquareIce.TorusLimit

open MeasureTheory SquareIce.Components

/-- The graph of open steps between odd cells, in the coordinates of the even
diagonal square lattice. -/
def checkerboardDualGraph {α : Type*} (σ : (ℤ × ℤ) → α) : SimpleGraph (ℤ × ℤ) where
  Adj := DualOpenStep σ
  symm.symm _ _ h := dualOpenStep_symm h
  loopless.irrefl v h := by
    have hadj := h.1
    rw [adjacent_iff_coords] at hadj
    omega

theorem checkerboardDualGraph_reachable_iff {α : Type*} {σ : (ℤ × ℤ) → α} {v w : ℤ × ℤ} :
    (checkerboardDualGraph σ).Reachable v w ↔ Relation.EqvGen (DualOpenStep σ) v w := by
  let _ : Std.Symm (DualOpenStep σ) := ⟨fun _ _ h => dualOpenStep_symm h⟩
  simp only [Relation.EqvGen.eqvGen_eq_reflTransGen, SimpleGraph.reachable_eq_reflTransGen,
    checkerboardDualGraph]

theorem image_reachable_checkerboardDualGraph_eq_complementComponent {h : (ℤ × ℤ) → ℤ}
    (v : ℤ × ℤ) :
    oddDiagonalFace '' {w | (checkerboardDualGraph
        (fun p => decide (evenSpin h (evenDiagonalFace p) = 1))).Reachable v w} =
      complementComponent h (oddDiagonalFace v) := by
  ext w
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact dualOpenStep_eqvGen_iff.mp (checkerboardDualGraph_reachable_iff.mp hw)
  · intro hw
    have hodd : OddFace w := oddFace_of_mem_complementComponent (oddFace_oddDiagonalFace v) hw
    obtain ⟨w', rfl⟩ := exists_oddDiagonalFace hodd
    exact ⟨w', checkerboardDualGraph_reachable_iff.mpr (dualOpenStep_eqvGen_iff.mpr hw), rfl⟩

theorem finite_reachable_checkerboardDualGraph_iff {h : (ℤ × ℤ) → ℤ} (v : ℤ × ℤ) :
    {w | (checkerboardDualGraph (fun p => decide (evenSpin h (evenDiagonalFace p) = 1))).Reachable
      v w}.Finite ↔ (complementComponent h (oddDiagonalFace v)).Finite := by
  rw [← image_reachable_checkerboardDualGraph_eq_complementComponent v]
  exact (Set.finite_image_iff oddDiagonalFace_injective.injOn).symm

theorem measurableSet_checkerboardDualGraph_adj {Ω : Type*} [MeasurableSpace Ω]
    {σ : Ω → (ℤ × ℤ) → Bool} (hσ : ∀ p, Measurable fun ω => σ ω p)
    (v w : ℤ × ℤ) : MeasurableSet {ω | (checkerboardDualGraph (σ ω)).Adj v w} := by
  change MeasurableSet {ω | Adjacent v w ∧ ∃ p q, IsCellCorner p v ∧ IsCellCorner p w ∧
    IsCellCorner q v ∧ IsCellCorner q w ∧ σ ω p ≠ σ ω q}
  exact (measurable_const.and <| .exists fun p => .exists fun q =>
    measurable_const.and <| measurable_const.and <| measurable_const.and <|
      measurable_const.and <| (measurableSet_eq_fun (hσ p) (hσ q)).mem.not).setOf

theorem checkerboardDualGraph_adj_coord_le {α : Type*} {σ : (ℤ × ℤ) → α} {v w : ℤ × ℤ}
    (h : (checkerboardDualGraph σ).Adj v w) : |w.1 - v.1| ≤ 1 ∧ |w.2 - v.2| ≤ 1 := by
  have hadj := h.1
  rw [adjacent_iff_coords] at hadj
  simp only [abs_le]
  omega

theorem finite_neighborSet_checkerboardDualGraph {α : Type*} (σ : (ℤ × ℤ) → α) (v : ℤ × ℤ) :
    ((checkerboardDualGraph σ).neighborSet v).Finite := by
  let B := Finset.Icc (v.1 - 1) (v.1 + 1) ×ˢ Finset.Icc (v.2 - 1) (v.2 + 1)
  refine B.finite_toSet.subset ?_
  intro w hw
  have hcoord := checkerboardDualGraph_adj_coord_le hw
  simp only [abs_le] at hcoord
  change w ∈ B
  simp only [B, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Translation of the spin field transports the dual graph by the same
translation on odd vertices. -/
def checkerboardDualGraph_translateIso {α : Type*} (σ : (ℤ × ℤ) → α) (t : ℤ × ℤ) :
    checkerboardDualGraph (fun p => σ (t + p)) ≃g checkerboardDualGraph σ where
  toEquiv := Equiv.addLeft t
  map_rel_iff' := dualOpenStep_translate_iff.symm

theorem checkerboardDualGraph_comp_of_injective {α β : Type*} (σ : (ℤ × ℤ) → α)
    {f : α → β} (hf : Function.Injective f) :
    checkerboardDualGraph (f ∘ σ) = checkerboardDualGraph σ := by
  ext v w
  simp only [checkerboardDualGraph, DualOpenStep, Function.comp_apply, hf.ne_iff]

theorem deleteVertices_checkerboardDualGraph_overwrite {n : ℤ} {phase : Bool}
    {σ : (ℤ × ℤ) → Bool} (hn : 0 < n) :
    deleteVertices (checkerboardDualGraph (checkerboardOverwrite n phase σ))
        (checkerboardDualRegion n : Set (ℤ × ℤ)) =
      deleteVertices (checkerboardDualGraph σ) (checkerboardDualRegion n : Set (ℤ × ℤ)) := by
  ext v w
  change (DualOpenStep (checkerboardOverwrite n phase σ) v w ∧ _ ∧ _) ↔
    (DualOpenStep σ v w ∧ _ ∧ _)
  constructor <;> intro ⟨h, hv, hw⟩
  · exact ⟨(dualOpenStep_checkerboardOverwrite_iff_of_not_mem hn hv hw).mp h, hv, hw⟩
  · exact ⟨(dualOpenStep_checkerboardOverwrite_iff_of_not_mem hn hv hw).mpr h, hv, hw⟩

/-- The graph after the overwrite is connected when restricted to its finite
dual region. -/
theorem checkerboardDualRegion_preconnected {n : ℤ} {phase : Bool}
    {σ : (ℤ × ℤ) → Bool} (hn : 0 < n) :
    ((checkerboardDualGraph (checkerboardOverwrite n phase σ)).induce
      (checkerboardDualRegion n : Set (ℤ × ℤ))).Preconnected := by
  let τ := checkerboardOverwrite n phase σ
  let S : Set (ℤ × ℤ) := checkerboardDualRegion n
  let R := checkerboardDualRegionStep n τ
  let _ : Std.Symm R := ⟨fun _ _ h => ⟨h.2.1, h.1, dualOpenStep_symm h.2.2⟩⟩
  have hzero : (0, 0) ∈ S := by
    change (0, 0) ∈ checkerboardDualRegion n
    simp only [checkerboardDualRegion, Finset.mem_union, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_Ico]
    omega
  let G := (checkerboardDualGraph τ).induce S
  have path {a b : ℤ × ℤ} (h : Relation.ReflTransGen R a b) (ha : a ∈ S) :
      ∃ hb : b ∈ S, G.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    induction h with
    | refl => exact ⟨ha, SimpleGraph.Reachable.rfl⟩
    | tail _ hadj ih =>
      obtain ⟨_, hpath⟩ := ih
      exact ⟨hadj.2.1, hpath.trans (SimpleGraph.Adj.reachable (G := G) hadj.2.2)⟩
  intro v w
  have hv : G.Reachable ⟨(0, 0), hzero⟩ v := by
    have hvpath : Relation.EqvGen R (0, 0) v.1 := checkerboardDualRegion_reachable hn v.2
    rw [Relation.EqvGen.eqvGen_eq_reflTransGen] at hvpath
    exact (path hvpath hzero).choose_spec
  have hw : G.Reachable ⟨(0, 0), hzero⟩ w := by
    have hwpath : Relation.EqvGen R (0, 0) w.1 := checkerboardDualRegion_reachable hn w.2
    rw [Relation.EqvGen.eqvGen_eq_reflTransGen] at hwpath
    exact (path hwpath hzero).choose_spec
  exact hv.symm.trans hw

/-- Overwriting the even square joins three attached infinite exterior
components without changing the exterior graph. -/
def threeInfiniteBranches_checkerboardOverwrite {n : ℤ} {phase : Bool}
    {σ : (ℤ × ℤ) → Bool} (hn : 0 < n)
    (hcorners : ∀ c ∈ checkerboardDualCorners n, ∀ a, ¬ DualOpenStep σ a c)
    (entrance branch : Fin 3 → ℤ × ℤ)
    (hentrance : ∀ i, entrance i ∈ checkerboardDualRegion n)
    (hbranch : ∀ i, branch i ∉ checkerboardDualRegion n)
    (hattach : ∀ i, DualOpenStep σ (entrance i) (branch i))
    (hinfinite : ∀ i, {b | (deleteVertices (checkerboardDualGraph σ)
      (checkerboardDualRegion n : Set (ℤ × ℤ))).Reachable (branch i) b}.Infinite)
    (hdistinct : ∀ ⦃i j⦄, i ≠ j → ¬ (deleteVertices (checkerboardDualGraph σ)
      (checkerboardDualRegion n : Set (ℤ × ℤ))).Reachable (branch i) (branch j)) :
    ThreeInfiniteBranches (checkerboardDualGraph (checkerboardOverwrite n phase σ))
      (checkerboardDualRegion n : Set (ℤ × ℤ)) where
  preconnected := checkerboardDualRegion_preconnected hn
  center := entrance 0
  center_mem := hentrance 0
  branch := branch
  branch_notMem := hbranch
  reachable_branch i := by
    apply SimpleGraph.Reachable.trans _ (SimpleGraph.Adj.reachable
      (dualOpenStep_checkerboardOverwrite_of_outside (hbranch i) hcorners (hattach i)))
    let τ := checkerboardOverwrite n phase σ
    let S : Set (ℤ × ℤ) := checkerboardDualRegion n
    let G := checkerboardDualGraph τ
    let inclusion : G.induce S →g G := ⟨Subtype.val, fun h => h⟩
    exact (checkerboardDualRegion_preconnected hn ⟨entrance 0, hentrance 0⟩
      ⟨entrance i, hentrance i⟩).map inclusion
  infinite i := by
    rw [deleteVertices_checkerboardDualGraph_overwrite hn]
    exact hinfinite i
  not_reachable hij := by
    rw [deleteVertices_checkerboardDualGraph_overwrite hn]
    exact hdistinct hij

/-- If three distinct infinite components meet the region and the omitted
corners are isolated, the overwritten graph has three infinite branches. -/
theorem nonempty_threeInfiniteBranches_checkerboardOverwrite_of_infinite_components
    {n : ℤ} {phase : Bool} {σ : (ℤ × ℤ) → Bool} (hn : 0 < n)
    (hcorners : ∀ c ∈ checkerboardDualCorners n, ∀ a, ¬ DualOpenStep σ a c)
    (u : Fin 3 → ℤ × ℤ) (hu : ∀ i, u i ∈ checkerboardDualRegion n)
    (hinfinite : ∀ i, {v | (checkerboardDualGraph σ).Reachable (u i) v}.Infinite)
    (hpair : Pairwise fun i j => ¬ (checkerboardDualGraph σ).Reachable (u i) (u j)) :
    Nonempty (ThreeInfiniteBranches (checkerboardDualGraph (checkerboardOverwrite n phase σ))
      (checkerboardDualRegion n : Set (ℤ × ℤ))) := by
  obtain ⟨branch, hbranch, hpair'⟩ := exists_infinite_exteriorComponents_adjacent
    (finite_neighborSet_checkerboardDualGraph σ) (checkerboardDualRegion n).finite_toSet
    u hu hinfinite hpair
  choose entrance hentrance hattach using fun i => (hbranch i).2.2.1
  exact ⟨threeInfiniteBranches_checkerboardOverwrite hn hcorners entrance branch
    hentrance (fun i => (hbranch i).1) hattach (fun i => (hbranch i).2.2.2) hpair'⟩

end SquareIce.TorusLimit
