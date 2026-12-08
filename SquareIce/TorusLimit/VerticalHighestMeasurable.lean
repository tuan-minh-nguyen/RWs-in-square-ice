import SquareIce.TorusLimit.VerticalHighestBelow

set_option autoImplicit false
set_option warningAsError true

/-!
# Rectangle-measurable canonical vertical-maximal footprints

This module replaces an arbitrary `Classical.choose` among vertically maximal
paths by a deterministic choice among their finite footprints.  The vertical
order is never changed and no greatest upper envelope is asserted: a separate
fixed linear order is used only to break ties between vertically maximal
footprints.  The empty catalogue is represented by `none`.

The selector depends only on heights in the original crossing rectangle.
Consequently all of its equality cells are clopen on actual square-ice
environments.  The existing exact highest-start history cells give the matching
measurability statement for the preceding finite history.
-/

open SquareIce Environment.Torus MeasureTheory Set Topology

namespace SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow

open Components InfiniteVolume OrderedRectangleCrossings
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.BacktrackingLowerEnvelope
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SmallWidthGeometry

noncomputable section

/-- Finite footprints form a countable type via their underlying vertex set. -/
instance instCountableVerticalFootprintMeasurable : Countable VerticalFootprint := by
  apply Function.Injective.countable (f := VerticalFootprint.vertices)
  intro s t h
  cases s
  cases t
  cases h
  rfl

/-- Maximum for a private tie-break order.  The order is local to this
definition, so it cannot replace the existing vertical `≤` on footprints. -/
noncomputable def tieBreakMax (s : Finset VerticalFootprint) (hs : s.Nonempty) :
    VerticalFootprint := by
  letI : Encodable VerticalFootprint := Encodable.ofCountable _
  letI : LinearOrder VerticalFootprint :=
    LinearOrder.lift' (fun t => Encodable.encode t) Encodable.encode_injective
  exact s.max' hs

theorem tieBreakMax_mem {s : Finset VerticalFootprint} (hs : s.Nonempty) :
    tieBreakMax s hs ∈ s := by
  let _ : Encodable VerticalFootprint := Encodable.ofCountable _
  let _ : LinearOrder VerticalFootprint :=
    LinearOrder.lift' (fun t => Encodable.encode t) Encodable.encode_injective
  exact s.max'_mem hs

/-- The vertically maximal members of a finite footprint catalogue. -/
noncomputable def verticalMaximalCatalogue (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (negative : List Lattice) : Finset VerticalFootprint := by
  classical
  exact (belowFootprintCatalogue h x n negative).filter fun s =>
    ∀ t ∈ belowFootprintCatalogue h x n negative, s ≤ t → t ≤ s

theorem verticalMaximalCatalogue_nonempty_of_exists {h : Lattice → ℤ}
    {x : Lattice} {n : ℕ} {negative : List Lattice}
    (hne : ∃ γ, PositiveCrossingBelow h x n negative γ) :
    (verticalMaximalCatalogue h x n negative).Nonempty := by
  classical
  obtain ⟨γ, hγ, hmax⟩ := exists_verticalMaximal_positiveCrossingBelow h x n negative hne
  refine ⟨pathFootprint γ, Finset.mem_filter.mpr
    ⟨pathFootprint_mem_belowFootprintCatalogue hγ, ?_⟩⟩
  intro t ht hle
  obtain ⟨δ, hδ, rfl⟩ := mem_belowFootprintCatalogue_iff.mp ht
  exact verticalDominated_iff_footprint_le.mp
    (hmax δ hδ (verticalDominated_iff_footprint_le.mpr hle))

theorem verticalMaximalCatalogue_nonempty_iff {h : Lattice → ℤ}
    {x : Lattice} {n : ℕ} {negative : List Lattice} :
    (verticalMaximalCatalogue h x n negative).Nonempty ↔
      ∃ γ, PositiveCrossingBelow h x n negative γ := by
  classical
  constructor
  · intro hne
    obtain ⟨s, hs⟩ := hne
    have hs' := (Finset.mem_filter.mp hs).1
    obtain ⟨γ, hγ, _hγs⟩ := mem_belowFootprintCatalogue_iff.mp hs'
    exact ⟨γ, hγ⟩
  · exact verticalMaximalCatalogue_nonempty_of_exists

/-- The catalogue of candidates is invariant under every height change outside
its literal crossing rectangle. -/
theorem belowFootprintCatalogue_congr {h g : Lattice → ℤ} {x : Lattice}
    {n : ℕ} {negative : List Lattice}
    (heq : ∀ v, integerToPlane v ∈ crossingRectangle x n 0 → h v = g v) :
    belowFootprintCatalogue h x n negative = belowFootprintCatalogue g x n negative := by
  classical
  ext s
  simp only [mem_belowFootprintCatalogue_iff]
  constructor <;> rintro ⟨γ, hγ, hγs⟩ <;> refine ⟨γ, ?_, hγs⟩
  · exact (positiveCrossingBelow_congr heq).mp hγ
  · exact (positiveCrossingBelow_congr heq).mpr hγ

/-- Deterministic selection of one vertically maximal footprint. -/
noncomputable def canonicalVerticalHighestFootprint (h : Lattice → ℤ)
    (x : Lattice) (n : ℕ) (negative : List Lattice) : Option VerticalFootprint := by
  classical
  exact if hne : (verticalMaximalCatalogue h x n negative).Nonempty then
    some (tieBreakMax (verticalMaximalCatalogue h x n negative) hne)
  else none

/-- On a nonempty candidate class the canonical footprint is realized by a
genuine original arbitrary-backtracking crossing and is vertically maximal. -/
theorem canonicalVerticalHighestFootprint_spec {h : Lattice → ℤ} {x : Lattice}
    {n : ℕ} {negative γ₀ : List Lattice}
    (hγ₀ : PositiveCrossingBelow h x n negative γ₀) :
    ∃ s, canonicalVerticalHighestFootprint h x n negative = some s ∧
      ∃ γ, PositiveCrossingBelow h x n negative γ ∧ pathFootprint γ = s ∧
        ∀ δ, PositiveCrossingBelow h x n negative δ →
          VerticalDominated γ δ → VerticalDominated δ γ := by
  classical
  have hne : (verticalMaximalCatalogue h x n negative).Nonempty :=
    verticalMaximalCatalogue_nonempty_of_exists ⟨γ₀, hγ₀⟩
  refine ⟨tieBreakMax (verticalMaximalCatalogue h x n negative) hne, ?_, ?_⟩
  · simp only [canonicalVerticalHighestFootprint, dif_pos hne]
  · have hsmax := tieBreakMax_mem hne
    have hs := Finset.mem_filter.mp hsmax
    obtain ⟨γ, hγ, hγs⟩ := mem_belowFootprintCatalogue_iff.mp hs.1
    refine ⟨γ, hγ, hγs, ?_⟩
    intro δ hδ hγδ
    have hle : pathFootprint γ ≤ pathFootprint δ :=
      verticalDominated_iff_footprint_le.mp hγδ
    have hδle : pathFootprint δ ≤ pathFootprint γ := by
      rw [hγs]
      apply hs.2 (pathFootprint δ) (pathFootprint_mem_belowFootprintCatalogue hδ)
      rwa [← hγs]
    exact verticalDominated_iff_footprint_le.mpr hδle

/-- The selector is empty exactly when there is no genuine candidate. -/
theorem canonicalVerticalHighestFootprint_eq_none_iff {h : Lattice → ℤ}
    {x : Lattice} {n : ℕ} {negative : List Lattice} :
    canonicalVerticalHighestFootprint h x n negative = none ↔
      ¬ ∃ γ, PositiveCrossingBelow h x n negative γ := by
  classical
  constructor
  · intro hnone hex
    have hne := verticalMaximalCatalogue_nonempty_of_exists hex
    simp only [canonicalVerticalHighestFootprint, dif_pos hne, reduceCtorEq] at hnone
  · intro hno
    have hne : ¬ (verticalMaximalCatalogue h x n negative).Nonempty := by
      rwa [verticalMaximalCatalogue_nonempty_iff]
    simp only [canonicalVerticalHighestFootprint, dif_neg hne]

/-- The complete deterministic selector is rectangle-local. -/
theorem canonicalVerticalHighestFootprint_congr {h g : Lattice → ℤ}
    {x : Lattice} {n : ℕ} {negative : List Lattice}
    (heq : ∀ v, integerToPlane v ∈ crossingRectangle x n 0 → h v = g v) :
    canonicalVerticalHighestFootprint h x n negative =
      canonicalVerticalHighestFootprint g x n negative := by
  classical
  have hc := belowFootprintCatalogue_congr (h := h) (g := g)
    (negative := negative) heq
  unfold canonicalVerticalHighestFootprint verticalMaximalCatalogue
  rw [hc]


section Regions

/-- Lower-envelope geometry read directly from a finite vertex footprint. -/
noncomputable def belowVerticalFootprintRegion (x : Lattice) (w h : ℕ)
    (s : VerticalFootprint) : Finset Lattice := by
  classical
  exact (closedStrip x w h).filter fun v =>
    EvenFace v ∧ ∀ u ∈ s.vertices, v.1 = u.1 → v.2 < u.2

/-- The footprint region is literally the existing arbitrary-backtracking
region of every path with that footprint. -/
theorem belowVerticalFootprintRegion_eq_path {x : Lattice} {w h : ℕ}
    {s : VerticalFootprint} {γ : List Lattice} (hγs : pathFootprint γ = s) :
    belowVerticalFootprintRegion x w h s = belowBacktrackingPathRegion x w h γ := by
  classical
  subst s
  ext v
  simp only [belowVerticalFootprintRegion, Finset.mem_filter, pathFootprint,
    List.mem_toFinset, mem_belowBacktrackingPathRegion]

/-- The deterministic lower-envelope region of the canonical selected footprint.
If no positive crossing exists, this is the empty region. -/
noncomputable def canonicalBelowFootprintRegion (h : Lattice → ℤ) (x : Lattice)
    (n : ℕ) (negative : List Lattice) : Finset Lattice :=
  match canonicalVerticalHighestFootprint h x n negative with
  | some s => belowVerticalFootprintRegion
      (x.1 + (n : ℤ), x.2 - 24 * (n : ℤ)) n (48 * n) s
  | none => ∅

/-- The canonical region is represented by a genuine vertically maximal
original crossing and is nested in the previous negative path's region. -/
theorem canonicalBelowFootprintRegion_spec {h : Lattice → ℤ} {x : Lattice}
    {n : ℕ} {negative γ₀ : List Lattice}
    (hγ₀ : PositiveCrossingBelow h x n negative γ₀) :
    ∃ γ, PositiveCrossingBelow h x n negative γ ∧
      (∀ δ, PositiveCrossingBelow h x n negative δ →
        VerticalDominated γ δ → VerticalDominated δ γ) ∧
      canonicalBelowFootprintRegion h x n negative =
        belowBacktrackingPathRegion (x.1 + (n : ℤ), x.2 - 24 * (n : ℤ))
          n (48 * n) γ ∧
      canonicalBelowFootprintRegion h x n negative ⊆
        belowBacktrackingPathRegion (x.1 + (n : ℤ), x.2 - 24 * (n : ℤ))
          n (48 * n) negative := by
  classical
  obtain ⟨s, hs, γ, hγ, hγs, hmax⟩ := canonicalVerticalHighestFootprint_spec hγ₀
  refine ⟨γ, hγ, hmax, ?_, ?_⟩
  · simp only [canonicalBelowFootprintRegion, hs]
    exact belowVerticalFootprintRegion_eq_path hγs
  · obtain ⟨z, hcross, hbelow⟩ := hγ
    have hregion : canonicalBelowFootprintRegion h x n negative =
        belowBacktrackingPathRegion (x.1 + (n : ℤ), x.2 - 24 * (n : ℤ))
          n (48 * n) γ := by
      simp only [canonicalBelowFootprintRegion, hs]
      exact belowVerticalFootprintRegion_eq_path hγs
    rw [hregion]
    exact belowBacktrackingPathRegion_subset_of_strictlyBelow hcross hbelow

/-- The entire canonical region is rectangle-local. -/
theorem canonicalBelowFootprintRegion_congr {h g : Lattice → ℤ} {x : Lattice}
    {n : ℕ} {negative : List Lattice}
    (heq : ∀ v, integerToPlane v ∈ crossingRectangle x n 0 → h v = g v) :
    canonicalBelowFootprintRegion h x n negative =
      canonicalBelowFootprintRegion g x n negative := by
  classical
  unfold canonicalBelowFootprintRegion
  rw [canonicalVerticalHighestFootprint_congr heq]

end Regions

section Measurability

variable {α : Type*}

/-- The equality cell of a height-functional observation. -/
def rectangleLocalEqualityEvent (F : (Lattice → ℤ) → α) (_x : Lattice) (_n : ℕ)
    (a : α) : Set Environment :=
  {ω | F (normalizedHeight ω) = a}

/-- A functional depending only on the literal east-crossing rectangle has
clopen equality cells on actual square-ice environments. -/
theorem isClopen_rectangleLocalEqualityEvent (F : (Lattice → ℤ) → α)
    (x : Lattice) (n : ℕ)
    (hlocal : ∀ {h g : Lattice → ℤ},
      (∀ v, integerToPlane v ∈ crossingRectangle x n 0 → h v = g v) → F h = F g)
    (a : α) : IsClopen (rectangleLocalEqualityEvent F x n a) := by
  let box := centeredFaceBox x (24 * n)
  let extend (b : box → ℤ) (v : Lattice) := if hv : v ∈ box then b ⟨v, hv⟩ else 0
  let cells : Set (box → ℤ) := {b | F (extend b) = a}
  have hrestrict : Continuous (fun ω : Environment =>
      fun v : box => normalizedHeight ω v) :=
    continuous_pi (fun v => TorusLimit.continuous_normalizedHeight_int v)
  have heq : rectangleLocalEqualityEvent F x n a =
      (fun ω : Environment => fun v : box => normalizedHeight ω v) ⁻¹' cells := by
    ext ω
    change (F (normalizedHeight ω) = a ↔
      F (extend (fun v : box => normalizedHeight ω v)) = a)
    rw [hlocal (h := normalizedHeight ω)
      (g := extend (fun v : box => normalizedHeight ω v))]
    intro v hv
    have hb : v ∈ box := mem_centeredFaceBox_of_mem_crossingRectangle hv
    simp only [extend, dif_pos hb]
  rw [heq]
  exact (isClopen_discrete cells).preimage hrestrict

/-- With the discrete target σ-algebra, every such rectangle-local observation
into a countable type is measurable. -/
theorem measurable_rectangleLocal [Countable α] (F : (Lattice → ℤ) → α)
    (x : Lattice) (n : ℕ)
    (hlocal : ∀ {h g : Lattice → ℤ},
      (∀ v, integerToPlane v ∈ crossingRectangle x n 0 → h v = g v) → F h = F g) :
    @Measurable Environment α inferInstance ⊤ (fun ω => F (normalizedHeight ω)) := by
  let _ : MeasurableSpace α := ⊤
  apply measurable_to_countable'
  intro a
  exact (isClopen_rectangleLocalEqualityEvent F x n hlocal a).1.measurableSet

/-- Every equality cell of the deterministic maximal footprint is clopen. -/
theorem isClopen_canonicalVerticalHighestFootprint_eq (x : Lattice) (n : ℕ)
    (negative : List Lattice) (s : Option VerticalFootprint) :
    IsClopen {ω : Environment |
      canonicalVerticalHighestFootprint (normalizedHeight ω) x n negative = s} := by
  exact isClopen_rectangleLocalEqualityEvent
    (fun h => canonicalVerticalHighestFootprint h x n negative) x n
    (fun {_ _} heq => canonicalVerticalHighestFootprint_congr heq) s

/-- The canonical vertically maximal footprint is Borel measurable on actual
square-ice environments. -/
theorem measurable_canonicalVerticalHighestFootprint (x : Lattice) (n : ℕ)
    (negative : List Lattice) :
    @Measurable Environment (Option VerticalFootprint) inferInstance ⊤
      (fun ω => canonicalVerticalHighestFootprint (normalizedHeight ω) x n negative) := by
  exact measurable_rectangleLocal
    (fun h => canonicalVerticalHighestFootprint h x n negative) x n
    (fun {_ _} heq => canonicalVerticalHighestFootprint_congr heq)

/-- Every equality cell of the canonical resampling region is clopen. -/
theorem isClopen_canonicalBelowFootprintRegion_eq (x : Lattice) (n : ℕ)
    (negative : List Lattice) (S : Finset Lattice) :
    IsClopen {ω : Environment |
      canonicalBelowFootprintRegion (normalizedHeight ω) x n negative = S} := by
  exact isClopen_rectangleLocalEqualityEvent
    (fun h => canonicalBelowFootprintRegion h x n negative) x n
    (fun {_ _} heq => canonicalBelowFootprintRegion_congr heq) S

/-- The selected arbitrary-backtracking lower-envelope region is measurable. -/
theorem measurable_canonicalBelowFootprintRegion (x : Lattice) (n : ℕ)
    (negative : List Lattice) :
    @Measurable Environment (Finset Lattice) inferInstance ⊤
      (fun ω => canonicalBelowFootprintRegion (normalizedHeight ω) x n negative) := by
  exact measurable_rectangleLocal
    (fun h => canonicalBelowFootprintRegion h x n negative) x n
    (fun {_ _} heq => canonicalBelowFootprintRegion_congr heq)

/-- Function-level measurability of the pre-existing full start-index history,
obtained from its exact clopen cells rather than a second history proof. -/
theorem measurable_highestStartObservation (x : Lattice) (n : ℕ)
    (d : Fin 4) (sign : ℤ) :
    @Measurable Environment (List ℕ) inferInstance ⊤
      (fun ω => highestStartObservation (normalizedHeight ω) x n d sign) := by
  let _ : MeasurableSpace (List ℕ) := ⊤
  apply measurable_to_countable'
  intro l
  exact (isClopen_highestStartObservationEvent x n d sign l).1.measurableSet


/-- Joint measurability of the previous full start-index history and the next
canonical lower-envelope region below a fixed previous path. -/
theorem measurable_highestStartObservation_and_canonicalBelowFootprintRegion
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (negative : List Lattice) :
    @Measurable Environment (List ℕ × Finset Lattice) inferInstance
      (@MeasurableSpace.prod (List ℕ) (Finset Lattice) ⊤ ⊤)
      (fun ω => (highestStartObservation (normalizedHeight ω) x n d sign,
        canonicalBelowFootprintRegion (normalizedHeight ω) x n negative)) := by
  let _ : MeasurableSpace (List ℕ) := ⊤
  let _ : MeasurableSpace (Finset Lattice) := ⊤
  exact (measurable_highestStartObservation x n d sign).prodMk
    (measurable_canonicalBelowFootprintRegion x n negative)

/-- A full supplied path-history cell can be combined with the observation of
the next canonical region below any one of its paths.  This is a finite-stage
cell, not an assertion that arbitrary below-path edits preserve that cell. -/
theorem isClopen_pathHistory_and_canonicalBelowFootprintRegion_eq
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ)
    (l : List ℕ) (paths : Fin l.length → List Lattice) (i : Fin l.length)
    (S : Finset Lattice) :
    IsClopen (highestStartPathObservationEvent x n d sign l paths ∩
      {ω : Environment | canonicalBelowFootprintRegion (normalizedHeight ω)
        x n (paths i) = S}) := by
  exact (isClopen_highestStartPathObservationEvent x n d sign l paths).inter
    (isClopen_canonicalBelowFootprintRegion_eq x n (paths i) S)

end Measurability

end
end SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow
