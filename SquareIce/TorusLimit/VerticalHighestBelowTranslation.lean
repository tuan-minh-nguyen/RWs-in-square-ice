import SquareIce.TorusLimit.VerticalHighestBelow
import SquareIce.Components.Geometry.ComponentTranslation

set_option warningAsError true

/-!
# Translation covariance of vertical-maximal positive crossings

For an even lattice translation `a`, paths and rectangle centres are shifted by
`a`, while the normalized height is re-anchored with `translatedHeight h (-a)`.
If the spin gauge `evenSpin h (-a)` is one, every signed path is preserved.
The geometric shift transports positive candidates, both vertical orders, and
the full arbitrary-backtracking lower-envelope region.

The selected list uses `Classical.choose`, so no literal equality of two
independently chosen representatives is asserted.  Instead, the translate of
the previously selected path is proved to satisfy the complete positive and
vertical-maximal specification in the translated model.  This is the invariant
statement appropriate to an order whose maximal elements need not be comparable.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.Translation

open Components InfiniteVolume OrderedRectangleCrossings
open SquareIce.ComponentTranslation
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.BacktrackingLowerEnvelope
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SmallWidthGeometry

/-- Geometric translation of every path vertex, retaining all backtracks. -/
def translatePath (a : Lattice) (γ : List Lattice) : List Lattice :=
  γ.map (· + a)

@[simp] lemma mem_translatePath {a v : Lattice} {γ : List Lattice} :
    v ∈ translatePath a γ ↔ ∃ u ∈ γ, u + a = v := by
  exact List.mem_map

@[simp] lemma translatePath_zero (γ : List Lattice) :
    translatePath 0 γ = γ := by
  simp [translatePath]

@[simp] lemma translatePath_add_neg (a : Lattice) (γ : List Lattice) :
    translatePath a (translatePath (-a) γ) = γ := by
  simp [translatePath, List.map_map, Function.comp_def, add_assoc]

@[simp] lemma translatePath_neg_add (a : Lattice) (γ : List Lattice) :
    translatePath (-a) (translatePath a γ) = γ := by
  simp [translatePath, List.map_map, Function.comp_def, add_assoc]

@[simp] lemma translatePath_head_eq {a z : Lattice} {γ : List Lattice} :
    (translatePath a γ).head? = some (z + a) ↔ γ.head? = some z := by
  simp [translatePath, List.head?_map, Option.map_eq_some_iff]

@[simp] lemma translatePath_getLast_eq {a z : Lattice} {γ : List Lattice} :
    (translatePath a γ).getLast? = some (z + a) ↔ γ.getLast? = some z := by
  simp [translatePath, List.getLast?_map, Option.map_eq_some_iff]

/-- Translation preserves columnwise vertical domination. -/
lemma verticalDominated_translatePath (a : Lattice) {γ δ : List Lattice}
    (h : VerticalDominated γ δ) :
    VerticalDominated (translatePath a γ) (translatePath a δ) := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := mem_translatePath.mp hv
  obtain ⟨w, hw, hcol, hle⟩ := h u hu
  refine ⟨w + a, mem_translatePath.mpr ⟨w, hw, rfl⟩, ?_, ?_⟩
  · simp only [Prod.fst_add, hcol]
  · simp only [Prod.snd_add]
    omega

@[simp] lemma verticalDominated_translatePath_iff {a : Lattice} {γ δ : List Lattice} :
    VerticalDominated (translatePath a γ) (translatePath a δ) ↔
      VerticalDominated γ δ := by
  constructor
  · intro h
    have h' := verticalDominated_translatePath (-a) h
    simpa using h'
  · exact verticalDominated_translatePath a

/-- Translation preserves the strict same-column separation of two paths. -/
lemma strictlyBelow_translatePath (a : Lattice) {γ δ : List Lattice}
    (h : StrictlyBelow γ δ) :
    StrictlyBelow (translatePath a γ) (translatePath a δ) := by
  intro v hv w hw hcol
  obtain ⟨u, hu, rfl⟩ := mem_translatePath.mp hv
  obtain ⟨q, hq, rfl⟩ := mem_translatePath.mp hw
  have hcol' : u.1 = q.1 := by
    simpa only [Prod.fst_add, add_left_inj] using hcol
  have hlt := h u hu q hq hcol'
  simpa only [Prod.snd_add, add_lt_add_iff_right] using hlt

@[simp] lemma strictlyBelow_translatePath_iff {a : Lattice} {γ δ : List Lattice} :
    StrictlyBelow (translatePath a γ) (translatePath a δ) ↔ StrictlyBelow γ δ := by
  constructor
  · intro h
    have h' := strictlyBelow_translatePath (-a) h
    simpa using h'
  · exact strictlyBelow_translatePath a

lemma evenFace_neg {a : Lattice} (ha : EvenFace a) : EvenFace (-a) := by
  unfold EvenFace at ha ⊢
  obtain ⟨k, hk⟩ := ha
  refine ⟨-k, ?_⟩
  simp only [Prod.fst_neg, Prod.snd_neg]
  omega

/-- At gauge one, a translated path vertex has exactly its original spin. -/
lemma evenSpin_translate_add_of_gauge {h : Lattice → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {a u : Lattice} (ha : EvenFace a)
    (hgauge : evenSpin h (-a) = 1) (hu : EvenFace u) :
    evenSpin (translatedHeight h (-a)) (u + a) = evenSpin h u := by
  rw [evenSpin_translatedHeight h0 hh (evenFace_neg ha)
    ((evenFace_add_iff ha).2 hu), hgauge, one_mul]
  simp

/-- The signed-agreement predicate is exactly covariant, not merely invariant
on the old crossing rectangle. -/
lemma signedAgreementPath_translatePath_iff {h : Lattice → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {a : Lattice} (ha : EvenFace a)
    (hgauge : evenSpin h (-a) = 1) {sign : ℤ} {γ : List Lattice} :
    SignedAgreementPath h sign γ ↔
      SignedAgreementPath (translatedHeight h (-a)) sign (translatePath a γ) := by
  constructor
  · intro hp
    constructor
    · rw [translatePath, List.forall_map_iff]
      apply hp.1.imp
      intro u hu
      refine ⟨(evenFace_add_iff ha).2 hu.1, ?_⟩
      rw [evenSpin_translate_add_of_gauge h0 hh ha hgauge hu.1]
      exact hu.2
    · rw [translatePath, List.isChain_map]
      apply hp.2.imp
      intro u v huv
      have hv : EvenFace v := evenFace_of_diagonal huv.1 huv.2.1
      refine ⟨diagonalAdjacent_add a huv.1, (evenFace_add_iff ha).2 huv.2.1, ?_⟩
      rw [evenSpin_translate_add_of_gauge h0 hh ha hgauge huv.2.1,
        evenSpin_translate_add_of_gauge h0 hh ha hgauge hv]
      exact huv.2.2
  · intro hp
    have hall := hp.1
    have hchain := hp.2
    rw [translatePath, List.forall_map_iff] at hall
    rw [translatePath, List.isChain_map] at hchain
    constructor
    · apply hall.imp
      intro u hu
      change EvenFace (u + a) ∧
        evenSpin (translatedHeight h (-a)) (u + a) = sign at hu
      have hu0 : EvenFace u := (evenFace_add_iff ha).1 hu.1
      refine ⟨hu0, ?_⟩
      rw [evenSpin_translate_add_of_gauge h0 hh ha hgauge hu0] at hu
      exact hu.2
    · apply hchain.imp
      intro u v huv
      have hu0 : EvenFace u := (evenFace_add_iff ha).1 huv.2.1
      have hdiag : DiagonalAdjacent u v := by
        have hd := diagonalAdjacent_add (-a) huv.1
        simpa only [add_neg_cancel_right] using hd
      have hv : EvenFace v := evenFace_of_diagonal hdiag hu0
      refine ⟨hdiag, hu0, ?_⟩
      have hs := huv.2.2
      rw [evenSpin_translate_add_of_gauge h0 hh ha hgauge hu0,
        evenSpin_translate_add_of_gauge h0 hh ha hgauge hv] at hs
      exact hs

/-- Centre and path translates preserve membership in every oriented crossing
rectangle; the arithmetic does not depend on the direction. -/
lemma mem_crossingRectangle_translate_iff {a x v : Lattice} {n : ℕ} {d : Fin 4} :
    integerToPlane (v + a) ∈ crossingRectangle (x + a) n d ↔
      integerToPlane v ∈ crossingRectangle x n d := by
  rw [mem_crossingRectangle_iff, mem_crossingRectangle_iff]
  simp only [add_sub_add_right_eq_sub]

/-- Full fixed-path crossing data, including arbitrary repetitions and
backtracking, is invariant under the re-anchored translation. -/
theorem crossesFromOnPath_translatePath_iff {h : Lattice → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {a : Lattice} (ha : EvenFace a)
    (hgauge : evenSpin h (-a) = 1) {x z : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {γ : List Lattice} :
    CrossesFromOnPath h x n d sign z γ ↔
      CrossesFromOnPath (translatedHeight h (-a)) (x + a) n d sign
        (z + a) (translatePath a γ) := by
  constructor
  · rintro ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩
    refine ⟨w + a, translatePath_head_eq.mpr hhead,
      translatePath_getLast_eq.mpr hlast, ?_, ?_, ?_, ?_⟩
    · simpa only [add_sub_add_right_eq_sub] using hstart
    · simpa only [add_sub_add_right_eq_sub] using hend
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := mem_translatePath.mp hv
      exact mem_crossingRectangle_translate_iff.mpr (hsupp u hu)
    · exact (signedAgreementPath_translatePath_iff h0 hh ha hgauge).mp hsigned
  · rintro ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩
    refine ⟨w - a, translatePath_head_eq.mp hhead, ?_, ?_, ?_, ?_, ?_⟩
    · have hl := translatePath_getLast_eq (a := a) (γ := γ) (z := w - a)
      apply hl.mp
      simpa using hlast
    · simpa only [add_sub_add_right_eq_sub] using hstart
    · have hcoord : w - a - x = w - (x + a) := by abel
      rw [hcoord]
      exact hend
    · intro v hv
      apply mem_crossingRectangle_translate_iff.mp
      exact hsupp (v + a) (mem_translatePath.mpr ⟨v, hv, rfl⟩)
    · exact (signedAgreementPath_translatePath_iff h0 hh ha hgauge).mpr hsigned

/-- The entire class of genuine positive candidates below the translated
negative path is transported, including all arbitrary-backtracking paths. -/
theorem positiveCrossingBelow_translatePath_iff {h : Lattice → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {a : Lattice} (ha : EvenFace a)
    (hgauge : evenSpin h (-a) = 1) {x : Lattice} {n : ℕ}
    {negative γ : List Lattice} :
    PositiveCrossingBelow h x n negative γ ↔
      PositiveCrossingBelow (translatedHeight h (-a)) (x + a) n
        (translatePath a negative) (translatePath a γ) := by
  constructor
  · rintro ⟨z, hcross, hbelow⟩
    exact ⟨z + a,
      (crossesFromOnPath_translatePath_iff h0 hh ha hgauge).mp hcross,
      strictlyBelow_translatePath a hbelow⟩
  · rintro ⟨z, hcross, hbelow⟩
    have hcross' : ∃ q, z = q + a := by
      exact ⟨z - a, by simp⟩
    obtain ⟨q, rfl⟩ := hcross'
    exact ⟨q, (crossesFromOnPath_translatePath_iff h0 hh ha hgauge).mpr hcross,
      strictlyBelow_translatePath_iff.mp hbelow⟩

/-- The translate of the actual `verticalHighestBelow` choice is again a
positive candidate with the full vertical-maximal specification.  This does
not compare it with an independent `Classical.choose` representative. -/
theorem verticalHighestBelow_translatePath_spec {h : Lattice → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {a : Lattice} (ha : EvenFace a)
    (hgauge : evenSpin h (-a) = 1) {x : Lattice} {n : ℕ}
    {negative γ₀ : List Lattice}
    (hγ₀ : PositiveCrossingBelow h x n negative γ₀) :
    PositiveCrossingBelow (translatedHeight h (-a)) (x + a) n
        (translatePath a negative)
        (translatePath a (verticalHighestBelow h x n negative γ₀ hγ₀)) ∧
      ∀ δ, PositiveCrossingBelow (translatedHeight h (-a)) (x + a) n
        (translatePath a negative) δ →
        VerticalDominated
          (translatePath a (verticalHighestBelow h x n negative γ₀ hγ₀)) δ →
        VerticalDominated δ
          (translatePath a (verticalHighestBelow h x n negative γ₀ hγ₀)) := by
  let selected := verticalHighestBelow h x n negative γ₀ hγ₀
  have hs := verticalHighestBelow_spec h x n negative γ₀ hγ₀
  constructor
  · exact (positiveCrossingBelow_translatePath_iff h0 hh ha hgauge).mp hs.1
  · intro δ hδ hle
    have hδold : PositiveCrossingBelow h x n negative (translatePath (-a) δ) := by
      apply (positiveCrossingBelow_translatePath_iff h0 hh ha hgauge).mpr
      simpa using hδ
    have hleold : VerticalDominated selected (translatePath (-a) δ) := by
      have hle' := verticalDominated_translatePath (-a) hle
      simpa only [selected, translatePath_neg_add] using hle'
    have hgeold := hs.2 (translatePath (-a) δ) hδold hleold
    have hge := verticalDominated_translatePath a hgeold
    simpa only [selected, translatePath_add_neg] using hge

lemma mem_closedStrip_translate_iff {a x v : Lattice} {width height : ℕ} :
    v + a ∈ closedStrip (x + a) width height ↔ v ∈ closedStrip x width height := by
  simp only [mem_closedStrip, Prod.fst_add, Prod.snd_add]
  omega

/-- Exact lower-envelope membership under a geometric path translation. -/
lemma mem_belowBacktrackingPathRegion_translate_iff {a x v : Lattice}
    (ha : EvenFace a) {width height : ℕ} {γ : List Lattice} :
    v + a ∈ belowBacktrackingPathRegion (x + a) width height (translatePath a γ) ↔
      v ∈ belowBacktrackingPathRegion x width height γ := by
  constructor
  · intro hv
    rw [mem_belowBacktrackingPathRegion] at hv ⊢
    refine ⟨mem_closedStrip_translate_iff.mp hv.1,
      (evenFace_add_iff ha).mp hv.2.1, ?_⟩
    intro u hu hcol
    have hb := hv.2.2 (u + a) (mem_translatePath.mpr ⟨u, hu, rfl⟩) (by
      simp only [Prod.fst_add, hcol])
    simpa only [Prod.snd_add, add_lt_add_iff_right] using hb
  · intro hv
    rw [mem_belowBacktrackingPathRegion] at hv ⊢
    refine ⟨mem_closedStrip_translate_iff.mpr hv.1,
      (evenFace_add_iff ha).mpr hv.2.1, ?_⟩
    intro w hw hcol
    obtain ⟨u, hu, rfl⟩ := mem_translatePath.mp hw
    have hcol' : v.1 = u.1 := by
      simpa only [Prod.fst_add, add_left_inj] using hcol
    have hb := hv.2.2 u hu hcol'
    simpa only [Prod.snd_add, add_lt_add_iff_right] using hb

/-- The whole finite lower-envelope region is exactly the translated finite
region, with no truncation or loss of backtracking vertices. -/
theorem belowBacktrackingPathRegion_translatePath {a x : Lattice}
    (ha : EvenFace a) {width height : ℕ} (γ : List Lattice) :
    belowBacktrackingPathRegion (x + a) width height (translatePath a γ) =
      (belowBacktrackingPathRegion x width height γ).image (· + a) := by
  classical
  ext v
  constructor
  · intro hv
    refine Finset.mem_image.mpr ⟨v - a, ?_, by simp⟩
    apply (mem_belowBacktrackingPathRegion_translate_iff ha).mp
    simpa using hv
  · intro hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact (mem_belowBacktrackingPathRegion_translate_iff ha).mpr hu

/-- Every path-valued start-index reveal has the same finite index after
translation. -/
theorem hasPathCrossingAtStartIndex_translatePath_iff {h : Lattice → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) {a : Lattice} (ha : EvenFace a)
    (hgauge : evenSpin h (-a) = 1) {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {i : ℕ} {γ : List Lattice} :
    HasPathCrossingAtStartIndex h x n d sign i γ ↔
      HasPathCrossingAtStartIndex (translatedHeight h (-a)) (x + a) n d sign i
        (translatePath a γ) := by
  constructor
  · rintro ⟨z, hcross, hindex⟩
    exact ⟨z + a, (crossesFromOnPath_translatePath_iff h0 hh ha hgauge).mp hcross,
      by simpa only [add_sub_add_right_eq_sub] using hindex⟩
  · rintro ⟨z, hcross, hindex⟩
    refine ⟨z - a, ?_, ?_⟩
    · apply (crossesFromOnPath_translatePath_iff h0 hh ha hgauge).mpr
      simpa using hcross
    · have hcoord : z - a - x = z - (x + a) := by abel
      rw [hcoord]
      exact hindex

/-- Existence of a signed crossing at a start index is translation invariant. -/
theorem hasCrossingAtStartIndex_translatePath_iff {h : Lattice → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) {a : Lattice} (ha : EvenFace a)
    (hgauge : evenSpin h (-a) = 1) {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {i : ℕ} :
    HasCrossingAtStartIndex h x n d sign i ↔
      HasCrossingAtStartIndex (translatedHeight h (-a)) (x + a) n d sign i := by
  constructor
  · rintro ⟨z, hcross, hindex⟩
    obtain ⟨γ, hγ⟩ := (crossesFrom_iff_exists_onPath h x z n d _).mp hcross
    refine ⟨z + a, (crossesFrom_iff_exists_onPath
      (translatedHeight h (-a)) (x + a) (z + a) n d _).mpr
        ⟨translatePath a γ,
          (crossesFromOnPath_translatePath_iff h0 hh ha hgauge).mp hγ⟩, ?_⟩
    simpa only [add_sub_add_right_eq_sub] using hindex
  · rintro ⟨z, hcross, hindex⟩
    obtain ⟨γ, hγ⟩ := (crossesFrom_iff_exists_onPath
      (translatedHeight h (-a)) (x + a) z n d _).mp hcross
    refine ⟨z - a, (crossesFrom_iff_exists_onPath h x (z - a) n d _).mpr
      ⟨translatePath (-a) γ, ?_⟩, ?_⟩
    · apply (crossesFromOnPath_translatePath_iff h0 hh ha hgauge).mpr
      simpa using hγ
    · have hcoord : z - a - x = z - (x + a) := by abel
      rw [hcoord]
      exact hindex

/-- The complete greedy prefix condition, including minimality at every stage,
is transported without changing its list of start indices. -/
theorem highestStartPrefixFrom_translatePath_iff {h : Lattice → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) {a : Lattice} (ha : EvenFace a)
    (hgauge : evenSpin h (-a) = 1) {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {lower : ℕ} {l : List ℕ} :
    HighestStartPrefixFrom h x n d sign lower l ↔
      HighestStartPrefixFrom (translatedHeight h (-a)) (x + a) n d sign lower l := by
  induction l generalizing sign lower with
  | nil => rfl
  | cons j js ih =>
      simp only [HighestStartPrefixFrom,
        hasCrossingAtStartIndex_translatePath_iff h0 hh ha hgauge, ih]

/-- The terminal empty search is preserved together with each finite prefix. -/
theorem noStartAfterPrefix_translatePath_iff {h : Lattice → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) {a : Lattice} (ha : EvenFace a)
    (hgauge : evenSpin h (-a) = 1) {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {lower : ℕ} {l : List ℕ} :
    NoStartAfterPrefix h x n d sign lower l ↔
      NoStartAfterPrefix (translatedHeight h (-a)) (x + a) n d sign lower l := by
  induction l generalizing sign lower with
  | nil =>
      simp only [NoStartAfterPrefix,
        hasCrossingAtStartIndex_translatePath_iff h0 hh ha hgauge]
  | cons j js ih =>
      simp only [NoStartAfterPrefix, ih]

theorem isHighestStartExploration_translatePath_iff {h : Lattice → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) {a : Lattice} (ha : EvenFace a)
    (hgauge : evenSpin h (-a) = 1) {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {lower : ℕ} {l : List ℕ} :
    IsHighestStartExploration h x n d sign lower l ↔
      IsHighestStartExploration (translatedHeight h (-a)) (x + a) n d sign lower l := by
  simp only [IsHighestStartExploration,
    highestStartPrefixFrom_translatePath_iff h0 hh ha hgauge,
    noStartAfterPrefix_translatePath_iff h0 hh ha hgauge]

/-- The canonical finite start-index history is exactly unchanged. -/
theorem highestStartObservation_translatePath {h : Lattice → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) {a : Lattice} (ha : EvenFace a)
    (hgauge : evenSpin h (-a) = 1) (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) :
    highestStartObservation (translatedHeight h (-a)) (x + a) n d sign =
      highestStartObservation h x n d sign := by
  apply isHighestStartExploration_unique
    (highestStartObservation_spec (translatedHeight h (-a)) (x + a) n d sign).2
  exact (isHighestStartExploration_translatePath_iff h0 hh ha hgauge).mp
    (highestStartObservation_spec h x n d sign).2

/-- Every supplied complete path-valued finite history transports to the
translated model.  Both the path list at every stage and the terminal absence
of a further start are retained. -/
theorem highestStartPathObservation_translatePath {h : Lattice → ℤ}
    (h0 : h 0 = 0) (hh : OneLipschitz h) {a : Lattice} (ha : EvenFace a)
    (hgauge : evenSpin h (-a) = 1) {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {l : List ℕ} {paths : Fin l.length → List Lattice}
    (hp : HighestStartPathObservation h x n d sign l paths) :
    HighestStartPathObservation (translatedHeight h (-a)) (x + a) n d sign l
      (fun i => translatePath a (paths i)) := by
  refine ⟨?_, ?_⟩
  · rw [highestStartObservation_translatePath h0 hh ha hgauge]
    exact hp.1
  · intro i
    exact (hasPathCrossingAtStartIndex_translatePath_iff h0 hh ha hgauge).mp (hp.2 i)

end SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.Translation
