import SquareIce.DKKLM.FiniteEnergy.SmallWidthGeometry
import SquareIce.DKKLM.FiniteEnergy.RectangleExteriorFiniteEnergy
import SquareIce.TorusLimit.FlatStarComponentSigns

set_option autoImplicit false
set_option warningAsError true

/-!
# Uniform finite energy below an arbitrary backtracking path

For an arbitrary path in a closed strip, the lower-envelope region contains an
even face exactly when it is strictly below *every* path vertex in its column.
Backtracking and repeated vertical motion are allowed. Unlike the earlier
`DKKLMSmallWidthGeometry` theorem, the positive conditioning reveal here is
literally `signedPathReveal` for that path, and its spin-support exclusion is
proved rather than assumed. A period larger than both strip dimensions rules
out modular collisions between distinct strip vertices.

The resulting lower bound is on the actual normalized double-reveal signed E8
kernel. The second reveal remains arbitrary in the main theorem and is the
literal buffered rectangle-exterior reveal in the corollary. In that corollary
the target's canonical representatives lie in the source rectangle, so the
exterior exclusion follows from `Metric.infDist_zero_of_mem`.

This is a new arbitrary-backtracking path estimate. It is not asserted to be
the full DKKLM highest-path cell: identifying every required next crossing
with a path entering this lower envelope, and treating earlier adaptive
history reveals, remain separate geometric obligations.
-/

open scoped BigOperators ENNReal NNReal Classical
open SquareIce Environment.Torus MeasureTheory Set

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.BacktrackingLowerEnvelope

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open SquareIce.UnpinnedDKKLM.FullPlaneConditional
open SquareIce.TorusLimit.FlatStar
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.AdaptiveSmallWidth
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SmallWidthGeometry
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior

noncomputable section

/-- Every even face of the closed strip which is strictly below all path
vertices in the same column. There is no monotonicity or self-avoidance
condition on `γ`. -/
def belowBacktrackingPathRegion (x : Lattice) (w h : ℕ) (γ : List Lattice) :
    Finset Lattice :=
  (closedStrip x w h).filter fun v =>
    EvenFace v ∧ ∀ u ∈ γ, v.1 = u.1 → v.2 < u.2

@[simp] theorem mem_belowBacktrackingPathRegion {x v : Lattice} {w h : ℕ}
    {γ : List Lattice} :
    v ∈ belowBacktrackingPathRegion x w h γ ↔
      v ∈ closedStrip x w h ∧ EvenFace v ∧
        ∀ u ∈ γ, v.1 = u.1 → v.2 < u.2 := by
  exact Finset.mem_filter

/-- No path vertex lies strictly below the path's own lower envelope. -/
theorem not_mem_belowBacktrackingPathRegion_of_mem_path {x : Lattice} {w h : ℕ}
    {γ : List Lattice} {u : Lattice} (hu : u ∈ γ) :
    u ∉ belowBacktrackingPathRegion x w h γ := by
  intro hmem
  exact (lt_irrefl u.2) ((mem_belowBacktrackingPathRegion.mp hmem).2.2 u hu rfl)

/-- The actual torus target obtained by reducing the full planar lower
envelope; no vertical truncation is introduced. -/
def torusBelowBacktrackingPathRegion (L : ℕ) (x : Lattice) (w h : ℕ)
    (γ : List Lattice) : Finset (Vertex L) :=
  (belowBacktrackingPathRegion x w h γ).image (vertexMod L)

/-- Reduced lower-envelope members are even-face coordinates. -/
theorem torusBelowBacktrackingPathRegion_even {L : ℕ} [NeZero L] (hL : Even L)
    (x : Lattice) (w h : ℕ) (γ : List Lattice) :
    ∀ q ∈ torusBelowBacktrackingPathRegion L x w h γ,
      EvenFace (vertexRep L q) := by
  intro q hq
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
  have he := (mem_belowBacktrackingPathRegion.mp hv).2.1
  exact (evenFace_vertexMod_iff hL
    (vertexMod_vertexRep L (vertexMod L v)).symm).mp he

/-- The cardinality bound is independent of the number of backtracks and of
how many times the path revisits a column. -/
theorem card_torusBelowBacktrackingPathRegion_le (L : ℕ) (x : Lattice)
    (w h : ℕ) (γ : List Lattice) :
    (torusBelowBacktrackingPathRegion L x w h γ).card ≤ (w + 1) * (h + 1) := by
  calc
    (torusBelowBacktrackingPathRegion L x w h γ).card ≤
        (belowBacktrackingPathRegion x w h γ).card := Finset.card_image_le
    _ ≤ (closedStrip x w h).card := Finset.card_filter_le _ _
    _ = (w + 1) * (h + 1) := card_closedStrip x w h

/-- DKKLM's small-width scale, with both closed boundaries retained. -/
theorem card_torusBelowBacktrackingPathRegion_le_paper {L : ℕ} (x : Lattice)
    (w h ρ : ℕ) (γ : List Lattice) (hw0 : 1 ≤ w) (hw : w ≤ 1000)
    (hρ : 1 ≤ ρ) (hh : h ≤ 1000 * ρ) :
    (torusBelowBacktrackingPathRegion L x w h γ).card ≤ 4000000 * ρ := by
  have hwp : w + 1 ≤ 2000 := by omega
  have hhp : h + 1 ≤ 2000 * ρ := by omega
  calc
    (torusBelowBacktrackingPathRegion L x w h γ).card ≤ (w + 1) * (h + 1) :=
      card_torusBelowBacktrackingPathRegion_le L x w h γ
    _ ≤ 2000 * (2000 * ρ) := Nat.mul_le_mul hwp hhp
    _ = 4000000 * ρ := by ring

/-- Distinct vertices in a strip narrower than the period in both directions
have distinct torus residues. -/
theorem residueDifferenceBound_lt_of_mem_closedStrip {v u : Lattice}
    {x : Lattice} {w h L : ℕ} (hv : v ∈ closedStrip x w h)
    (hu : u ∈ closedStrip x w h) (hL : max w h < L) :
    ResidueDifferenceBound v u < L := by
  have hv' := mem_closedStrip.mp hv
  have hu' := mem_closedStrip.mp hu
  have hfst : (v.1 - u.1).natAbs ≤ w := by
    by_cases hnonneg : 0 ≤ v.1 - u.1
    · have hle : ((v.1 - u.1).natAbs : ℤ) ≤ (w : ℤ) := by
        rw [Int.natAbs_of_nonneg hnonneg]
        omega
      exact_mod_cast hle
    · rw [← Int.natAbs_neg]
      have hnonneg' : 0 ≤ -(v.1 - u.1) := by omega
      have hle : ((-(v.1 - u.1)).natAbs : ℤ) ≤ (w : ℤ) := by
        rw [Int.natAbs_of_nonneg hnonneg']
        omega
      exact_mod_cast hle
  have hsnd : (v.2 - u.2).natAbs ≤ h := by
    by_cases hnonneg : 0 ≤ v.2 - u.2
    · have hle : ((v.2 - u.2).natAbs : ℤ) ≤ (h : ℤ) := by
        rw [Int.natAbs_of_nonneg hnonneg]
        omega
      exact_mod_cast hle
    · rw [← Int.natAbs_neg]
      have hnonneg' : 0 ≤ -(v.2 - u.2) := by omega
      have hle : ((-(v.2 - u.2)).natAbs : ℤ) ≤ (h : ℤ) := by
        rw [Int.natAbs_of_nonneg hnonneg']
        omega
      exact_mod_cast hle
  exact lt_of_le_of_lt (max_le_max hfst hsnd) hL

/-- The arbitrary backtracking path's actual spin reveal does not intersect
the lower-envelope target. This proves the former `hSR` hypothesis from strip
geometry and the period bound. -/
theorem pathReveal_spinDisjoint_torusBelowBacktrackingPathRegion
    {L : ℕ} [NeZero L] (hL : Even L) (x : Lattice) (w h : ℕ)
    (γ : List Lattice) (hγeven : γ.Forall EvenFace)
    (hγbox : ∀ u ∈ γ, u ∈ closedStrip x w h) (hperiod : max w h < L)
    (sign : Bool) :
    ∀ q ∈ torusBelowBacktrackingPathRegion L x w h γ,
      q ∉ (signedPathReveal hL sign hγeven).spinSupport := by
  intro q hqS hqR
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hqS
  obtain ⟨u, hu, hmod⟩ :=
    (mem_signedPathReveal_spinSupport hL sign hγeven (vertexMod L v)).mp hqR
  by_cases hvu : v = u
  · subst u
    exact (not_mem_belowBacktrackingPathRegion_of_mem_path hu) hv
  · have hdiff := residueDifferenceBound_lt_of_mem_closedStrip
      (mem_belowBacktrackingPathRegion.mp hv).1 (hγbox u hu) hperiod
    exact (vertexMod_ne_of_residueDifferenceBound_lt hvu hdiff) hmod.symm

/-- **Actual normalized-kernel all-plus estimate below an arbitrary
backtracking path.** Only the independent second reveal's support exclusion
remains; the positive path reveal's exclusion is proved above. -/
theorem inv_mul_le_map_filter_backtrackingPath_measureReal_positiveSetEvent
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (x : Lattice) (w h ρ : ℕ) (γ : List Lattice) (hγeven : γ.Forall EvenFace)
    (hγbox : ∀ u ∈ γ, u ∈ closedStrip x w h) (hperiod : max w h < L)
    (Q : EvenSpinReveal L)
    (hRQ : EvenSpinReveal.Compatible (signedPathReveal hL true hγeven) Q)
    (hsupp : ∃ s ∈ (signedPathReveal hL true hγeven).event ∩ Q.event,
      s ∈ (spinPMF L c hc).support)
    (hw0 : 1 ≤ w) (hw : w ≤ 1000) (hρ : 1 ≤ ρ) (hh : h ≤ 1000 * ρ)
    (hSQ : ∀ q ∈ torusBelowBacktrackingPathRegion L x w h γ, q ∉ Q.spinSupport) :
    ((32 * (c : ℝ) ^ 4) ^ (4000000 * ρ))⁻¹ ≤
      (((spinPMF L c hc).filter
        ((signedPathReveal hL true hγeven).event ∩ Q.event) hsupp).map
        toSignedState).toMeasure.real
          (signedPositiveSetEvent (torusBelowBacktrackingPathRegion L x w h γ)) := by
  have hcard := card_torusBelowBacktrackingPathRegion_le_paper (L := L)
    x w h ρ γ hw0 hw hρ hh
  have ha : 1 ≤ 32 * (c : ℝ) ^ 4 := by
    have hc' : 1 ≤ (c : ℝ) := by exact_mod_cast hc
    nlinarith [sq_nonneg ((c : ℝ) ^ 2 - 1)]
  calc
    ((32 * (c : ℝ) ^ 4) ^ (4000000 * ρ))⁻¹ ≤
        ((32 * (c : ℝ) ^ 4) ^
          (torusBelowBacktrackingPathRegion L x w h γ).card)⁻¹ :=
      inv_pow_le_inv_pow_of_card_le ha hcard
    _ ≤ _ := inv_mul_le_map_filter_inter_measureReal_positiveSetEvent
      hL c hc (signedPathReveal hL true hγeven) Q hRQ hsupp _
      (pathReveal_spinDisjoint_torusBelowBacktrackingPathRegion
        hL x w h γ hγeven hγbox hperiod true)
      hSQ (torusBelowBacktrackingPathRegion_even hL x w h γ)

/-- The matching next-negative decrement for every finite catalogue of paths
entering the lower envelope. No shape or progress condition is imposed on the
conditioning path or on paths in `Γ`. -/
theorem map_filter_backtrackingPath_negativePathFamily_le
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (x : Lattice) (w h ρ : ℕ) (γ : List Lattice) (hγeven : γ.Forall EvenFace)
    (hγbox : ∀ u ∈ γ, u ∈ closedStrip x w h) (hperiod : max w h < L)
    (Q : EvenSpinReveal L)
    (hRQ : EvenSpinReveal.Compatible (signedPathReveal hL true hγeven) Q)
    (hsupp : ∃ s ∈ (signedPathReveal hL true hγeven).event ∩ Q.event,
      s ∈ (spinPMF L c hc).support)
    (hw0 : 1 ≤ w) (hw : w ≤ 1000) (hρ : 1 ≤ ρ) (hh : h ≤ 1000 * ρ)
    (hSQ : ∀ q ∈ torusBelowBacktrackingPathRegion L x w h γ, q ∉ Q.spinSupport)
    (Γ : List (List Lattice))
    (hΓ : ∀ β ∈ Γ, ∃ u, u ∈ β ∧ u ∈ belowBacktrackingPathRegion x w h γ) :
    (((spinPMF L c hc).filter
      ((signedPathReveal hL true hγeven).event ∩ Q.event) hsupp).map
      toSignedState).toMeasure.real (signedOpenPathFamilyEvent false Γ) ≤
        1 - ((32 * (c : ℝ) ^ 4) ^ (4000000 * ρ))⁻¹ := by
  have hΓ' : ∀ β ∈ Γ, ∃ u, u ∈ β ∧
      vertexMod L u ∈ torusBelowBacktrackingPathRegion L x w h γ := by
    intro β hβ
    obtain ⟨u, huβ, hu⟩ := hΓ β hβ
    exact ⟨u, huβ, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
  have hbase := map_filter_inter_negativePathFamily_le_one_sub_inv
    hL c hc (signedPathReveal hL true hγeven) Q hRQ hsupp _
    (pathReveal_spinDisjoint_torusBelowBacktrackingPathRegion
      hL x w h γ hγeven hγbox hperiod true)
    hSQ (torusBelowBacktrackingPathRegion_even hL x w h γ) Γ hΓ'
  have hcard := card_torusBelowBacktrackingPathRegion_le_paper (L := L)
    x w h ρ γ hw0 hw hρ hh
  have ha : 1 ≤ 32 * (c : ℝ) ^ 4 := by
    have hc' : 1 ≤ (c : ℝ) := by exact_mod_cast hc
    nlinarith [sq_nonneg ((c : ℝ) ^ 2 - 1)]
  have hpow := inv_pow_le_inv_pow_of_card_le ha hcard
  linarith

/-- Literal buffered-exterior version. The target's canonical representatives
are in the source rectangle and `r > 0`, so their distance to that rectangle
is zero and none belongs to `rectangleExteriorSupport`. -/
theorem inv_mul_le_map_filter_backtrackingPath_bufferedExterior
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (x : Lattice) (w h ρ : ℕ) (γ : List Lattice) (hγeven : γ.Forall EvenFace)
    (hγbox : ∀ u ∈ γ, u ∈ closedStrip x w h) (hperiod : max w h < L)
    (z : Lattice) (r : ℕ) (d : Fin 4) (hr : 0 < r) (ξ : Vertex L → Bool)
    (hRQ : EvenSpinReveal.Compatible (signedPathReveal hL true hγeven)
      (bufferedExteriorReveal z r d ξ))
    (hsupp : ∃ s ∈ (signedPathReveal hL true hγeven).event ∩
      (bufferedExteriorReveal z r d ξ).event, s ∈ (spinPMF L c hc).support)
    (hw0 : 1 ≤ w) (hw : w ≤ 1000) (hρ : 1 ≤ ρ) (hh : h ≤ 1000 * ρ)
    (hrep : ∀ q ∈ torusBelowBacktrackingPathRegion L x w h γ,
      Pick.toReal (vertexRep L q) ∈ crossingRectangle z r d) :
    ((32 * (c : ℝ) ^ 4) ^ (4000000 * ρ))⁻¹ ≤
      (((spinPMF L c hc).filter
        ((signedPathReveal hL true hγeven).event ∩
          (bufferedExteriorReveal z r d ξ).event) hsupp).map
        toSignedState).toMeasure.real
          (signedPositiveSetEvent (torusBelowBacktrackingPathRegion L x w h γ)) := by
  apply inv_mul_le_map_filter_backtrackingPath_measureReal_positiveSetEvent
    hL c hc x w h ρ γ hγeven hγbox hperiod _ hRQ hsupp hw0 hw hρ hh
  intro q hq hqext
  have hext := (mem_bufferedExteriorReveal_spinSupport).mp hqext
  have hd := hext.2
  have hzero := Metric.infDist_zero_of_mem (hrep q hq)
  rw [hzero] at hd
  have hrR : 0 < (r : ℝ) / 5 := by positivity
  exact (not_le_of_gt hrR) hd

end
end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.BacktrackingLowerEnvelope
