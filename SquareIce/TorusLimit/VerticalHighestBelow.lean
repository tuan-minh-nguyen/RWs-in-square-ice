import SquareIce.TorusLimit.BacktrackingLowerEnvelopeFiniteEnergy
import SquareIce.TorusLimit.FiniteGeometricHighestPathCounterexample

set_option warningAsError true

/-!
# Vertical-maximal positive crossings below a negative crossing

The finite object in the selection is the vertex footprint, not a bounded-length
list and not a self-avoiding replacement. Every genuine backtracking crossing
therefore covers itself in the finite catalogue. The selected path is an
original list realizing a maximal footprint for columnwise vertical domination.

This is a finite maximal-path theorem, not a claim that incomparable paths have
a common greatest upper envelope. It does not construct the full alternating
exploration or any probability estimate.
-/

open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow

open Components InfiniteVolume OrderedRectangleCrossings
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.BacktrackingLowerEnvelope
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SmallWidthGeometry

/-- Every vertex of the first list has a same-column vertex of the second list
at least as high. Repeated vertices and backtracking are irrelevant. -/
def VerticalDominated (γ δ : List Lattice) : Prop :=
  ∀ v ∈ γ, ∃ w ∈ δ, v.1 = w.1 ∧ v.2 ≤ w.2

lemma VerticalDominated.refl (γ : List Lattice) : VerticalDominated γ γ := by
  intro v hv
  exact ⟨v, hv, rfl, le_rfl⟩

lemma VerticalDominated.trans {γ δ ε : List Lattice}
    (hγδ : VerticalDominated γ δ) (hδε : VerticalDominated δ ε) :
    VerticalDominated γ ε := by
  intro v hv
  obtain ⟨w, hw, hvw, hle⟩ := hγδ v hv
  obtain ⟨u, hu, hwu, hle'⟩ := hδε w hw
  exact ⟨u, hu, hvw.trans hwu, hle.trans hle'⟩

/-- Every common-column contact of the second path is strictly above the
corresponding vertex of the first path. -/
def StrictlyBelow (γ δ : List Lattice) : Prop :=
  ∀ v ∈ γ, ∀ w ∈ δ, v.1 = w.1 → v.2 < w.2

/-- A genuine positive crossing strictly below the prescribed negative path.
There is no `Nodup`, progress-monotonicity, START-index, or bounded-length
condition on `γ`. -/
def PositiveCrossingBelow (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (negative γ : List Lattice) : Prop :=
  ∃ z : Lattice, CrossesFromOnPath h x n 0 1 z γ ∧ StrictlyBelow γ negative

/-- A finite vertex footprint with columnwise vertical domination. -/
structure VerticalFootprint where
  vertices : Finset Lattice
  deriving DecidableEq

instance : LE VerticalFootprint where
  le s t := ∀ v ∈ s.vertices, ∃ w ∈ t.vertices, v.1 = w.1 ∧ v.2 ≤ w.2

instance instIsTransVerticalFootprint : IsTrans VerticalFootprint LE.le where
  trans s t u hst htu := by
    intro v hv
    obtain ⟨w, hw, hvw, hle⟩ := hst v hv
    obtain ⟨q, hq, hwq, hle'⟩ := htu w hw
    exact ⟨q, hq, hvw.trans hwq, hle.trans hle'⟩

/-- The only finiteness quotient used for arbitrary backtracking paths. -/
def pathFootprint (γ : List Lattice) : VerticalFootprint := ⟨γ.toFinset⟩

lemma verticalDominated_iff_footprint_le {γ δ : List Lattice} :
    VerticalDominated γ δ ↔ pathFootprint γ ≤ pathFootprint δ := by
  constructor
  · intro h v hv
    change v ∈ γ.toFinset at hv
    rw [List.mem_toFinset] at hv
    obtain ⟨w, hw, hvw, hle⟩ := h v hv
    exact ⟨w, List.mem_toFinset.mpr hw, hvw, hle⟩
  · intro h v hv
    obtain ⟨w, hw, hvw, hle⟩ := h v (List.mem_toFinset.mpr hv)
    exact ⟨w, List.mem_toFinset.mp hw, hvw, hle⟩

/-- The finite catalogue of footprints of all actual positive crossings below
`negative`. Its members are supports, not truncated path representatives. -/
noncomputable def belowFootprintCatalogue (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (negative : List Lattice) : Finset VerticalFootprint := by
  classical
  exact ((centeredFaceBox x (24 * n)).powerset.filter fun s =>
    ∃ γ, PositiveCrossingBelow h x n negative γ ∧ γ.toFinset = s).image
      (fun s => (⟨s⟩ : VerticalFootprint))

/-- Catalogue membership is exactly realization by an actual crossing with
that footprint. -/
theorem mem_belowFootprintCatalogue_iff {h : Lattice → ℤ} {x : Lattice} {n : ℕ}
    {negative : List Lattice} {s : VerticalFootprint} :
    s ∈ belowFootprintCatalogue h x n negative ↔
      ∃ γ, PositiveCrossingBelow h x n negative γ ∧ pathFootprint γ = s := by
  classical
  constructor
  · intro hs
    simp only [belowFootprintCatalogue, Finset.mem_image, Finset.mem_filter,
      Finset.mem_powerset] at hs
    obtain ⟨t, ⟨_ht, hγ⟩, hts⟩ := hs
    obtain ⟨γ, hγ, hγt⟩ := hγ
    refine ⟨γ, hγ, ?_⟩
    rw [← hts]
    exact congrArg VerticalFootprint.mk hγt
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hbelow⟩ := hγ
    simp only [belowFootprintCatalogue, Finset.mem_image, Finset.mem_filter,
      Finset.mem_powerset, pathFootprint]
    refine ⟨γ.toFinset, ⟨?_, ⟨γ, ?_, rfl⟩⟩, rfl⟩
    · intro v hv
      rw [List.mem_toFinset] at hv
      exact mem_centeredFaceBox_of_mem_crossingRectangle (hsupp v hv)
    · exact ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hbelow⟩

/-- Every actual candidate covers its own footprint in the finite catalogue;
in particular no loop erasure is involved. -/
theorem pathFootprint_mem_belowFootprintCatalogue {h : Lattice → ℤ} {x : Lattice}
    {n : ℕ} {negative γ : List Lattice}
    (hγ : PositiveCrossingBelow h x n negative γ) :
    pathFootprint γ ∈ belowFootprintCatalogue h x n negative :=
  mem_belowFootprintCatalogue_iff.mpr ⟨γ, hγ, rfl⟩

lemma finite_image_pathFootprint (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (negative : List Lattice) :
    (pathFootprint '' {γ | PositiveCrossingBelow h x n negative γ}).Finite := by
  apply (belowFootprintCatalogue h x n negative).finite_toSet.subset
  rintro s ⟨γ, hγ, rfl⟩
  exact pathFootprint_mem_belowFootprintCatalogue hγ

/-- Existence of an actual path with a maximal vertical footprint among all
actual positive crossings below the negative path. -/
theorem exists_verticalMaximal_positiveCrossingBelow (h : Lattice → ℤ)
    (x : Lattice) (n : ℕ) (negative : List Lattice)
    (hne : ∃ γ, PositiveCrossingBelow h x n negative γ) :
    ∃ γ, PositiveCrossingBelow h x n negative γ ∧
      ∀ δ, PositiveCrossingBelow h x n negative δ →
        VerticalDominated γ δ → VerticalDominated δ γ := by
  obtain ⟨γ, hγ, hmax⟩ := Set.Finite.exists_maximalFor' pathFootprint
    {γ | PositiveCrossingBelow h x n negative γ}
    (finite_image_pathFootprint h x n negative) hne
  refine ⟨γ, hγ, ?_⟩
  intro δ hδ hγδ
  rw [verticalDominated_iff_footprint_le]
  exact hmax hδ (verticalDominated_iff_footprint_le.mp hγδ)

/-- A selected original path with maximal genuine vertical footprint. -/
noncomputable def verticalHighestBelow (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (negative γ₀ : List Lattice)
    (hγ₀ : PositiveCrossingBelow h x n negative γ₀) : List Lattice :=
  Classical.choose (exists_verticalMaximal_positiveCrossingBelow h x n negative
    ⟨γ₀, hγ₀⟩)

theorem verticalHighestBelow_spec (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (negative γ₀ : List Lattice)
    (hγ₀ : PositiveCrossingBelow h x n negative γ₀) :
    PositiveCrossingBelow h x n negative
      (verticalHighestBelow h x n negative γ₀ hγ₀) ∧
    ∀ δ, PositiveCrossingBelow h x n negative δ →
      VerticalDominated (verticalHighestBelow h x n negative γ₀ hγ₀) δ →
        VerticalDominated δ (verticalHighestBelow h x n negative γ₀ hγ₀) := by
  exact Classical.choose_spec
    (exists_verticalMaximal_positiveCrossingBelow h x n negative ⟨γ₀, hγ₀⟩)

/-- The chosen path is an actual signed-agreement crossing; this projects its
full specification without changing the list. -/
theorem verticalHighestBelow_crossesFromOnPath (h : Lattice → ℤ) (x : Lattice)
    (n : ℕ) (negative γ₀ : List Lattice)
    (hγ₀ : PositiveCrossingBelow h x n negative γ₀) :
    ∃ z, CrossesFromOnPath h x n 0 1 z
      (verticalHighestBelow h x n negative γ₀ hγ₀) := by
  obtain ⟨z, hcross, _hbelow⟩ := (verticalHighestBelow_spec h x n negative γ₀ hγ₀).1
  exact ⟨z, hcross⟩

/-- The literal closed strip containing an east crossing rectangle. -/
noncomputable def eastCrossingStrip (x : Lattice) (n : ℕ) : Finset Lattice :=
  closedStrip (x.1 + (n : ℤ), x.2 - 24 * (n : ℤ)) n (48 * n)

lemma mem_eastCrossingStrip_of_mem_crossingRectangle {x v : Lattice} {n : ℕ}
    (hv : integerToPlane v ∈ crossingRectangle x n 0) : v ∈ eastCrossingStrip x n := by
  have hr := (mem_crossingRectangle_iff 0).mp hv
  norm_num [eastCrossingStrip, mem_closedStrip, crossingProgress, crossingOrder,
    crossingStart] at hr ⊢
  omega

/-- A unit horizontal-step chain meets every integer column between its
endpoints, irrespective of vertical or horizontal backtracking. -/
theorem exists_mem_fst_eq_of_unitStep_chain {path : List Lattice}
    (hchain : path.IsChain (fun u v => |u.1 - v.1| = 1))
    (hne : path ≠ []) {a : ℤ}
    (hlo : (path.head hne).1 ≤ a) (hhi : a ≤ (path.getLast hne).1) :
    ∃ v ∈ path, v.1 = a := by
  induction path with
  | nil => exact (hne rfl).elim
  | cons u tail ih =>
    cases tail with
    | nil =>
      refine ⟨u, by simp, ?_⟩
      simp only [List.head_cons, List.getLast_singleton] at hlo hhi
      omega
    | cons v rest =>
      simp only [List.head_cons] at hlo
      by_cases hau : a ≤ u.1
      · exact ⟨u, by simp, by omega⟩
      · have hstep : |u.1 - v.1| = 1 := (List.isChain_cons_cons.mp hchain).1
        have hva : v.1 ≤ a := by
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hstep with h | h <;> omega
        obtain ⟨w, hw, hwa⟩ := ih (List.isChain_cons.mp hchain).2 (by simp) hva
          (by simpa only [List.getLast_cons_cons] using hhi)
        exact ⟨w, by simp [hw], hwa⟩

/-- Every genuine east crossing meets each column of its literal rectangle. -/
theorem exists_mem_fst_eq_of_crossesFromOnPath {h : Lattice → ℤ} {x z : Lattice}
    {n : ℕ} {sign : ℤ} {path : List Lattice}
    (hp : CrossesFromOnPath h x n 0 sign z path) {a : ℤ}
    (ha : x.1 + (n : ℤ) ≤ a ∧ a ≤ x.1 + 2 * (n : ℤ)) :
    ∃ v ∈ path, v.1 = a := by
  obtain ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩ := hp
  have hne : path ≠ [] := by
    intro hnil
    subst path
    simp at hhead
  have hchain : path.IsChain (fun u v => |u.1 - v.1| = 1) := by
    apply hsigned.2.imp
    intro u v huv
    rcases huv.1 with h | h | h | h <;> subst v <;> norm_num
  have hhead' : (path.head hne) = z := by
    rw [List.head?_eq_some_head hne] at hhead
    exact Option.some.inj hhead
  have hlast' : path.getLast hne = w := by
    rw [List.getLast?_eq_some_getLast hne] at hlast
    exact Option.some.inj hlast
  apply exists_mem_fst_eq_of_unitStep_chain hchain hne
  · rw [hhead']
    norm_num [crossingProgress, crossingStart] at hstart
    omega
  · rw [hlast']
    norm_num [crossingProgress, crossingStart] at hend
    omega

/-- The lower-envelope region of the selected positive path is nested in that
of the negative path above it. This is the exact region consumed by the
arbitrary-backtracking finite-energy module. -/
theorem belowBacktrackingPathRegion_subset_of_strictlyBelow {h : Lattice → ℤ}
    {x z : Lattice} {n : ℕ} {sign : ℤ} {positive negative : List Lattice}
    (hp : CrossesFromOnPath h x n 0 sign z positive)
    (hbelow : StrictlyBelow positive negative) :
    belowBacktrackingPathRegion (x.1 + (n : ℤ), x.2 - 24 * (n : ℤ))
        n (48 * n) positive ⊆
      belowBacktrackingPathRegion (x.1 + (n : ℤ), x.2 - 24 * (n : ℤ))
        n (48 * n) negative := by
  intro v hv
  rw [mem_belowBacktrackingPathRegion] at hv ⊢
  refine ⟨hv.1, hv.2.1, ?_⟩
  intro w hw hvw
  have hcols : x.1 + (n : ℤ) ≤ v.1 ∧ v.1 ≤ x.1 + 2 * (n : ℤ) := by
    have hs := mem_closedStrip.mp hv.1
    norm_num at hs ⊢
    omega
  obtain ⟨u, hu, hu1⟩ := exists_mem_fst_eq_of_crossesFromOnPath hp hcols
  exact (hv.2.2 u hu hu1.symm).trans (hbelow u hu w hw (hu1.trans hvw))

/-- Fixed-path candidates are rectangle-local; the negative path is fixed as
part of the previous history. -/
theorem positiveCrossingBelow_congr {h g : Lattice → ℤ} {x : Lattice} {n : ℕ}
    {negative γ : List Lattice}
    (heq : ∀ v, integerToPlane v ∈ crossingRectangle x n 0 → h v = g v) :
    PositiveCrossingBelow h x n negative γ ↔
      PositiveCrossingBelow g x n negative γ := by
  constructor <;> rintro ⟨z, hcross, hbelow⟩
  · exact ⟨z, (crossesFromOnPath_highestStart_congr heq).mp hcross, hbelow⟩
  · exact ⟨z, (crossesFromOnPath_highestStart_congr heq).mpr hcross, hbelow⟩

end SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow
