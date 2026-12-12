import SquareIce.DKKLM.FiniteEnergy.AdaptiveRandomSetFiniteEnergy

set_option autoImplicit false
set_option warningAsError true

/-!
# Adaptive finite energy on full-plane E8 pushforwards

A plane stopping rule is lifted to a torus by reducing its realized finite
region to residues.  The charged plane event and its intersection with the
adaptive all-plus event are required to be clopen.  Their inverse images are
then estimated by the original adaptive E8 partition, whose cells retain every
off-region even spin and every auxiliary edge square with both endpoints off
the region.  No fixed exterior cell is substituted for an adaptive cell in
this estimate.

For weak limits the denominator is bounded below away from zero along the
actual sequence, so the limiting ratio is a genuine conditional ratio.  The
construction does not identify a highest path or the intended full-plane law.
-/

open scoped BigOperators ENNReal NNReal Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneAdaptiveFiniteEnergy

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
open SquareIce.TorusLimit.DKKLMAuxiliary.AdaptiveRandomSetFiniteEnergy

noncomputable section

/-- The full-plane all-plus event on the region realized at the sample. -/
def planeAdaptiveAllPlusEvent (S : PlaneSpinState → Finset Lattice) :
    Set PlaneSpinState := {s | ∀ z ∈ S s, planeSpin s z = true}

/-- Reduction of a plane stopping rule to an adaptive torus stopping rule. -/
def liftedRegion (L : ℕ) [NeZero L] (S : PlaneSpinState → Finset Lattice)
    (a : State L) : Finset (Vertex L) := planeResidues L (S (planeOfState a))

/-- Exact transport of the charged adaptive all-plus intersection. -/
theorem planeOfState_preimage_adaptive_inter {L : ℕ} [NeZero L]
    (hL : Even L) (C : Set PlaneSpinState) (S : PlaneSpinState → Finset Lattice)
    (hEven : ∀ s ∈ C, ∀ z ∈ S s, EvenFace z) :
    (planeOfState ⁻¹' C) ∩ adaptiveAllPlusEvent (liftedRegion L S) =
      planeOfState ⁻¹' (C ∩ planeAdaptiveAllPlusEvent S) := by
  ext a
  constructor
  · rintro ⟨haC, haPlus⟩
    refine ⟨haC, ?_⟩
    intro z hz
    have hv := haPlus (vertexMod L z) (mem_planeResidues L hz)
    exact (planeSpin_planeOfState hL (hEven (planeOfState a) haC z hz) a).trans hv
  · rintro ⟨haC, haPlus⟩
    refine ⟨haC, ?_⟩
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    exact (planeSpin_planeOfState hL (hEven (planeOfState a) haC z hz) a).symm.trans
      (haPlus z hz)

/-- Lifted regions contain only even residues on the charged event. -/
theorem liftedRegion_even {L : ℕ} [NeZero L] (hL : Even L)
    (C : Set PlaneSpinState) (S : PlaneSpinState → Finset Lattice)
    (hEven : ∀ s ∈ C, ∀ z ∈ S s, EvenFace z) :
    ∀ a ∈ planeOfState ⁻¹' C, ∀ v ∈ liftedRegion L S a,
      EvenFace (vertexRep L v) := by
  intro a ha v hv
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
  exact evenFace_mem_planeResidues hL
    (hEven (planeOfState a) ha) _ (mem_planeResidues L hz)

/-- A uniform plane cardinality bound gives the same bound on every lift. -/
theorem liftedRegion_card_le {L : ℕ} [NeZero L]
    (C : Set PlaneSpinState) (S : PlaneSpinState → Finset Lattice) (B : ℕ)
    (hcard : ∀ s ∈ C, (S s).card ≤ B) :
    ∀ a ∈ planeOfState ⁻¹' C, (liftedRegion L S a).card ≤ B := by
  intro a ha
  exact Finset.card_image_le.trans (hcard (planeOfState a) ha)

/-- **Adaptive finite energy after exact original-E8 plane pushforward.**
The `CellStable` hypothesis is the literal off-region spin/edge-square
stability used by the finite adaptive partition, not a fixed-cell replacement.
-/
theorem inv_mul_le_e8Plane_adaptiveAllPlus_div
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (C : Set PlaneSpinState) (S : PlaneSpinState → Finset Lattice)
    (hEven : ∀ s ∈ C, ∀ z ∈ S s, EvenFace z)
    (hstable : ∀ T, CellStable (planeOfState ⁻¹' C) (liftedRegion L S) T)
    (B : ℕ) (hcard : ∀ s ∈ C, (S s).card ≤ B)
    (hCcl : IsClopen C)
    (hNcl : IsClopen (C ∩ planeAdaptiveAllPlusEvent S))
    (hC : 0 < (e8PlaneProbability L c hc : Measure PlaneSpinState).real C) :
    ((32 * (c : ℝ) ^ 4) ^ B)⁻¹ ≤
      (e8PlaneProbability L c hc : Measure PlaneSpinState).real
        (C ∩ planeAdaptiveAllPlusEvent S) /
      (e8PlaneProbability L c hc : Measure PlaneSpinState).real C := by
  have hC' : 0 < (e8PMF L c hc).toMeasure.real (planeOfState ⁻¹' C) := by
    rwa [e8Plane_measureReal c hc C hCcl.1.measurableSet] at hC
  rw [e8Plane_measureReal c hc C hCcl.1.measurableSet,
    e8Plane_measureReal c hc (C ∩ planeAdaptiveAllPlusEvent S)
      hNcl.1.measurableSet,
    ← planeOfState_preimage_adaptive_inter hL C S hEven]
  exact inv_mul_le_e8_adaptiveAllPlus_div hL c hc (planeOfState ⁻¹' C)
    (liftedRegion L S) (liftedRegion_even hL C S hEven) hstable B
    (liftedRegion_card_le C S B hcard) hC'

/-- Division-free form, including null charged plane events. -/
theorem inv_mul_mul_le_e8Plane_adaptiveAllPlus
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (hL : Even L) (c : ℝ≥0) (hc : 1 ≤ c)
    (C : Set PlaneSpinState) (S : PlaneSpinState → Finset Lattice)
    (hEven : ∀ s ∈ C, ∀ z ∈ S s, EvenFace z)
    (hstable : ∀ T, CellStable (planeOfState ⁻¹' C) (liftedRegion L S) T)
    (B : ℕ) (hcard : ∀ s ∈ C, (S s).card ≤ B)
    (hCcl : IsClopen C)
    (hNcl : IsClopen (C ∩ planeAdaptiveAllPlusEvent S)) :
    ((32 * (c : ℝ) ^ 4) ^ B)⁻¹ *
        (e8PlaneProbability L c hc : Measure PlaneSpinState).real C ≤
      (e8PlaneProbability L c hc : Measure PlaneSpinState).real
        (C ∩ planeAdaptiveAllPlusEvent S) := by
  rw [e8Plane_measureReal c hc C hCcl.1.measurableSet,
    e8Plane_measureReal c hc (C ∩ planeAdaptiveAllPlusEvent S)
      hNcl.1.measurableSet,
    ← planeOfState_preimage_adaptive_inter hL C S hEven]
  exact inv_mul_mul_le_e8_adaptiveAllPlus hL c hc (planeOfState ⁻¹' C)
    (liftedRegion L S) (liftedRegion_even hL C S hEven) hstable B
    (liftedRegion_card_le C S B hcard)

/-- Ratios of the clopen charged adaptive events pass to any weak limit with
an eventually uniform positive denominator floor. -/
theorem le_plane_adaptive_ratio_of_tendsto
    {Q : ℕ → ProbabilityMeasure PlaneSpinState} {π : ProbabilityMeasure PlaneSpinState}
    (hQ : Tendsto Q atTop (𝓝 π)) (C : Set PlaneSpinState)
    (S : PlaneSpinState → Finset Lattice)
    (hCcl : IsClopen C) (hNcl : IsClopen (C ∩ planeAdaptiveAllPlusEvent S))
    (δ d : ℝ) (hd : 0 < d)
    (hfloor : ∀ᶠ k in atTop, d ≤ (Q k : Measure PlaneSpinState).real C)
    (hbound : ∀ᶠ k in atTop, δ ≤
      (Q k : Measure PlaneSpinState).real (C ∩ planeAdaptiveAllPlusEvent S) /
        (Q k : Measure PlaneSpinState).real C) :
    δ ≤ (π : Measure PlaneSpinState).real (C ∩ planeAdaptiveAllPlusEvent S) /
      (π : Measure PlaneSpinState).real C := by
  have hK := SquareIce.RaySpinka.LimitCoupling.tendsto_measureReal_of_isClopen hQ hCcl
  have hN := SquareIce.RaySpinka.LimitCoupling.tendsto_measureReal_of_isClopen hQ hNcl
  have hπC : 0 < (π : Measure PlaneSpinState).real C :=
    hd.trans_le (ge_of_tendsto hK hfloor)
  exact ge_of_tendsto (hN.div hK hπC.ne') hbound

end

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneAdaptiveFiniteEnergy
