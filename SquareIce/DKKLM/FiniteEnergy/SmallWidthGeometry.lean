import SquareIce.DKKLM.FiniteEnergy.AdaptiveSmallWidth
import SquareIce.TorusLimit.MonotoneHighestPathStability

set_option autoImplicit false
set_option warningAsError true

/-!
# Uniform small-width below-trace geometry and conditional blockers

For a closed integer rectangle of width `w` and height `h`, and any realized
column-height function `y` of an adaptive preceding trace, we retain *every*
even face in that rectangle strictly below the trace.  The finite set is
clipped only by the top, bottom and side boundaries of the rectangle.  Its
cardinality is at most `(w + 1) * (h + 1)`, including after reduction modulo
an arbitrary even torus period.

On the actual double-reveal signed E8 kernel, the fixed-set all-plus estimate
therefore gives a uniform lower bound with exponent `4000000 * ρ` whenever
`1 ≤ w ≤ 1000`, `1 ≤ ρ` and `h ≤ 1000 * ρ`.  The factor four pays for both
closed boundaries; no floor/ceiling or infinite vertical fibre is hidden.
The same decrement applies to every finite catalogue of negative paths which
enters that whole below-trace set.  Disjointness from the actual positive and
history/exterior reveals is retained as a hypothesis: modular wraparound must
not be used to discard revealed coordinates silently.

This is a uniform geometric/cardinality assembly for the small-width mechanism
in DKKLM (333), not a proof of the adaptive highest-path cell, equation (332),
the large-width case or a full-plane limit.
-/

open scoped BigOperators ENNReal NNReal Classical
open SquareIce Environment.Torus MeasureTheory Set

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SmallWidthGeometry

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.AdaptiveSmallWidth
open SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope

noncomputable section

/-- Integer points of the literal closed strip
`x + [0,w] × [0,h]`.  The upper boundaries are included. -/
def closedStrip (x : Lattice) (w h : ℕ) : Finset Lattice :=
  (Finset.Icc x.1 (x.1 + (w : ℤ))) ×ˢ
    (Finset.Icc x.2 (x.2 + (h : ℤ)))

@[simp] theorem mem_closedStrip {x v : Lattice} {w h : ℕ} :
    v ∈ closedStrip x w h ↔
      (x.1 ≤ v.1 ∧ v.1 ≤ x.1 + (w : ℤ)) ∧
      (x.2 ≤ v.2 ∧ v.2 ≤ x.2 + (h : ℤ)) := by
  simp only [closedStrip, Finset.mem_product, Finset.mem_Icc]

/-- The finite strip is exactly the integer-point support of the existing
continuum `translatedRectangle`, with both upper boundaries included. -/
theorem integerToPlane_mem_translatedRectangle_iff {x v : Lattice} {w h : ℕ} :
    Components.integerToPlane v ∈
      translatedRectangle x 0 (w : ℝ) 0 (h : ℝ) ↔ v ∈ closedStrip x w h := by
  rw [mem_translatedRectangle]
  simp only [Components.integerToPlane, mem_closedStrip]
  norm_cast
  simp only [add_zero]

@[simp] theorem card_closedStrip (x : Lattice) (w h : ℕ) :
    (closedStrip x w h).card = (w + 1) * (h + 1) := by
  have hcard (a : ℤ) (n : ℕ) :
      (Finset.Icc a (a + (n : ℤ))).card = n + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [closedStrip, Finset.card_product, hcard]

/-- All even faces of the closed strip strictly below at least one realized
column height.  This is the literal `strictlyBelow` region, not a vertically
truncated sample. -/
def belowTraceRegion (x z : Lattice) (w h : ℕ) (y : Fin (w + 1) → ℤ) :
    Finset Lattice :=
  (closedStrip x w h).filter fun v =>
    EvenFace v ∧ v ∈ MonotoneSignedTrace.strictlyBelow z y

@[simp] theorem mem_belowTraceRegion {x z v : Lattice} {w h : ℕ}
    {y : Fin (w + 1) → ℤ} :
    v ∈ belowTraceRegion x z w h y ↔
      v ∈ closedStrip x w h ∧ EvenFace v ∧
      ∃ i : Fin (w + 1), v.1 = z.1 + (i : ℤ) ∧ v.2 < y i := by
  constructor
  · intro hv
    exact Finset.mem_filter.mp hv
  · intro hv
    exact Finset.mem_filter.mpr hv

/-- No point on any realized trace column-height is counted below that same
trace. -/
theorem trace_vertex_notMem_belowTraceRegion (x z : Lattice) (w h : ℕ)
    (y : Fin (w + 1) → ℤ) (i : Fin (w + 1)) :
    MonotoneSignedTrace.vertex z y i ∉ belowTraceRegion x z w h y := by
  intro hv
  obtain ⟨j, hcol, hlt⟩ := ((mem_belowTraceRegion).mp hv).2.2
  have hji : j = i := by
    apply Fin.ext
    have hcol' := hcol
    simp only [MonotoneSignedTrace.vertex] at hcol'
    have : (j : ℤ) = (i : ℤ) := by omega
    exact_mod_cast this
  subst j
  simp only [MonotoneSignedTrace.vertex] at hlt
  exact (lt_irrefl _ hlt)

/-- The planar region has the closed-strip cardinality bound, independently of
how high or low the adaptive trace heights lie. -/
theorem card_belowTraceRegion_le (x z : Lattice) (w h : ℕ)
    (y : Fin (w + 1) → ℤ) :
    (belowTraceRegion x z w h y).card ≤ (w + 1) * (h + 1) := by
  calc
    (belowTraceRegion x z w h y).card ≤ (closedStrip x w h).card :=
      Finset.card_filter_le _ _
    _ = (w + 1) * (h + 1) := card_closedStrip x w h

/-- The actual torus target obtained by reducing the whole planar below-trace
region.  Taking an image can only decrease its cardinality. -/
def torusBelowTraceRegion (L : ℕ) (x z : Lattice) (w h : ℕ)
    (y : Fin (w + 1) → ℤ) : Finset (Vertex L) :=
  (belowTraceRegion x z w h y).image (vertexMod L)

@[simp] theorem vertexMod_mem_torusBelowTraceRegion {L : ℕ} {x z u : Lattice}
    {w h : ℕ} {y : Fin (w + 1) → ℤ}
    (hu : u ∈ belowTraceRegion x z w h y) :
    vertexMod L u ∈ torusBelowTraceRegion L x z w h y :=
  Finset.mem_image.mpr ⟨u, hu, rfl⟩

theorem card_torusBelowTraceRegion_le (L : ℕ) (x z : Lattice) (w h : ℕ)
    (y : Fin (w + 1) → ℤ) :
    (torusBelowTraceRegion L x z w h y).card ≤ (w + 1) * (h + 1) :=
  Finset.card_image_le.trans (card_belowTraceRegion_le x z w h y)

/-- Reduced members really are even-face coordinates; even period is the exact
condition needed to transport parity between representatives. -/
theorem torusBelowTraceRegion_even {L : ℕ} [NeZero L] (hL : Even L)
    (x z : Lattice) (w h : ℕ) (y : Fin (w + 1) → ℤ) :
    ∀ q ∈ torusBelowTraceRegion L x z w h y, EvenFace (vertexRep L q) := by
  intro q hq
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
  have he := ((mem_belowTraceRegion).mp hu).2.1
  exact (evenFace_vertexMod_iff hL
    (vertexMod_vertexRep L (vertexMod L u)).symm).mp he

/-- The closed-boundary arithmetic at DKKLM scale.  It is uniform in all trace
heights and all rectangle translations. -/
theorem card_torusBelowTraceRegion_le_paper {L : ℕ} (x z : Lattice)
    (w h ρ : ℕ) (y : Fin (w + 1) → ℤ)
    (hw0 : 1 ≤ w) (hw : w ≤ 1000) (hρ : 1 ≤ ρ) (hh : h ≤ 1000 * ρ) :
    (torusBelowTraceRegion L x z w h y).card ≤ 4000000 * ρ := by
  have hwp : w + 1 ≤ 2000 := by omega
  have hhp : h + 1 ≤ 2000 * ρ := by omega
  calc
    (torusBelowTraceRegion L x z w h y).card ≤ (w + 1) * (h + 1) :=
      card_torusBelowTraceRegion_le L x z w h y
    _ ≤ 2000 * (2000 * ρ) := Nat.mul_le_mul hwp hhp
    _ = 4000000 * ρ := by ring

/-- Raising the exponent of a base at least one lowers its inverse power. -/
theorem inv_pow_le_inv_pow_of_card_le {a : ℝ} (ha : 1 ≤ a)
    {k B : ℕ} (hk : k ≤ B) : (a ^ B)⁻¹ ≤ (a ^ k)⁻¹ := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hp : a ^ k ≤ a ^ B := pow_le_pow_right₀ ha hk
  exact inv_anti₀ (pow_pos ha0 _) hp

/-- All-plus lower bound for the entire adaptive below-trace region, with the
paper-scale exponent linear in `ρ`. -/
theorem inv_mul_le_map_filter_inter_measureReal_torusBelowTraceRegion
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R Q : EvenSpinReveal L) (hRQ : EvenSpinReveal.Compatible R Q)
    (hsupp : ∃ s ∈ R.event ∩ Q.event, s ∈ (spinPMF L c hc).support)
    (x z : Lattice) (w h ρ : ℕ) (y : Fin (w + 1) → ℤ)
    (hw0 : 1 ≤ w) (hw : w ≤ 1000) (hρ : 1 ≤ ρ) (hh : h ≤ 1000 * ρ)
    (hSR : ∀ q ∈ torusBelowTraceRegion L x z w h y, q ∉ R.spinSupport)
    (hSQ : ∀ q ∈ torusBelowTraceRegion L x z w h y, q ∉ Q.spinSupport) :
    ((32 * (c : ℝ) ^ 4) ^ (4000000 * ρ))⁻¹ ≤
      (((spinPMF L c hc).filter (R.event ∩ Q.event) hsupp).map
        toSignedState).toMeasure.real
          (signedPositiveSetEvent (torusBelowTraceRegion L x z w h y)) := by
  have hcard := card_torusBelowTraceRegion_le_paper (L := L)
    x z w h ρ y hw0 hw hρ hh
  have ha : 1 ≤ 32 * (c : ℝ) ^ 4 := by
    have hc' : 1 ≤ (c : ℝ) := by exact_mod_cast hc
    nlinarith [sq_nonneg ((c : ℝ) ^ 2 - 1)]
  calc
    ((32 * (c : ℝ) ^ 4) ^ (4000000 * ρ))⁻¹ ≤
        ((32 * (c : ℝ) ^ 4) ^ (torusBelowTraceRegion L x z w h y).card)⁻¹ :=
      inv_pow_le_inv_pow_of_card_le ha hcard
    _ ≤ _ := inv_mul_le_map_filter_inter_measureReal_positiveSetEvent
      hL c hc R Q hRQ hsupp _ hSR hSQ (torusBelowTraceRegion_even hL x z w h y)

/-- Uniform decrement for every finite negative next-path family entering the
whole planar below-trace region. -/
theorem map_filter_inter_negativePathFamily_belowTrace_le
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (R Q : EvenSpinReveal L) (hRQ : EvenSpinReveal.Compatible R Q)
    (hsupp : ∃ s ∈ R.event ∩ Q.event, s ∈ (spinPMF L c hc).support)
    (x z : Lattice) (w h ρ : ℕ) (y : Fin (w + 1) → ℤ)
    (hw0 : 1 ≤ w) (hw : w ≤ 1000) (hρ : 1 ≤ ρ) (hh : h ≤ 1000 * ρ)
    (hSR : ∀ q ∈ torusBelowTraceRegion L x z w h y, q ∉ R.spinSupport)
    (hSQ : ∀ q ∈ torusBelowTraceRegion L x z w h y, q ∉ Q.spinSupport)
    (Γ : List (List Lattice))
    (hΓ : ∀ γ ∈ Γ, ∃ u, u ∈ γ ∧ u ∈ belowTraceRegion x z w h y) :
    (((spinPMF L c hc).filter (R.event ∩ Q.event) hsupp).map
      toSignedState).toMeasure.real (signedOpenPathFamilyEvent false Γ) ≤
        1 - ((32 * (c : ℝ) ^ 4) ^ (4000000 * ρ))⁻¹ := by
  have hΓ' : ∀ γ ∈ Γ, ∃ u, u ∈ γ ∧
      vertexMod L u ∈ torusBelowTraceRegion L x z w h y := by
    intro γ hγ
    obtain ⟨u, huγ, hu⟩ := hΓ γ hγ
    exact ⟨u, huγ, vertexMod_mem_torusBelowTraceRegion hu⟩
  have hbase := map_filter_inter_negativePathFamily_le_one_sub_inv
    hL c hc R Q hRQ hsupp _ hSR hSQ (torusBelowTraceRegion_even hL x z w h y) Γ hΓ'
  have hcard := card_torusBelowTraceRegion_le_paper (L := L)
    x z w h ρ y hw0 hw hρ hh
  have ha : 1 ≤ 32 * (c : ℝ) ^ 4 := by
    have hc' : 1 ≤ (c : ℝ) := by exact_mod_cast hc
    nlinarith [sq_nonneg ((c : ℝ) ^ 2 - 1)]
  have hpow := inv_pow_le_inv_pow_of_card_le ha hcard
  linarith

end

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SmallWidthGeometry
