import SquareIce.TorusLimit.AgreementPlanarGeometry
import SquareIce.TorusLimit.SourceJordanArm
import SquareIce.Components.AlmostEverywhereActualBand

/-!
# Surrounding agreement circuits and the discrete radius

We transfer bounds for surrounding agreement circuits in the unpinned height
to the discrete dual filling radius on its arrow marginal.
-/

open scoped ENNReal
open Set MeasureTheory

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

private theorem componentRadiusTop_of_unpinned_heightRep
    {ω : Environment} {h : Lattice → ℤ} (hrep : HeightRep ω h)
    (h0 : Even (h 0)) (seed : Lattice) :
    componentRadiusTop (normalizedHeight ω) seed = componentRadiusTop h seed := by
  rw [normalizedHeight_eq_sub_origin hrep]
  have hcomp := complementComponent_sub_even (h := h) h0 seed
  by_cases hC : (complementComponent h seed).Finite
  · have hC' : (complementComponent (fun z => h z - h 0) seed).Finite := by rwa [hcomp]
    rw [componentRadiusTop_of_finite hC', componentRadiusTop_of_finite hC,
      dualRadius_sub_even h0 seed hC hC']
  · have hC' : ¬ (complementComponent (fun z => h z - h 0) seed).Finite := by
      rw [hcomp]
      exact hC
    rw [componentRadiusTop_of_infinite hC', componentRadiusTop_of_infinite hC]

/-- An agreement circuit in the given annulus contains the seed in its bounded
complementary region. Its sign may be either of the two selected spins. -/
def HasSurroundingAgreementCircuit (h : Lattice → ℤ) (seed : Lattice) (r R : ℕ) : Prop :=
  ∃ (κ : ℤ) (γ : List Lattice) (C : SignedAgreementCircuit h κ γ),
    CircuitInAnnulus seed r R γ ∧
      Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon C)

theorem hasSurroundingAgreementCircuit_of_jordanNested
    {h : Lattice → ℤ} {seed : Lattice} {r R : ℕ}
    (C : JordanNestedAlternatingCircuits h seed r R) :
    HasSurroundingAgreementCircuit h seed r R :=
  ⟨-1, C.inner, C.inner_signed, C.inner_ann, C.inner_inside⟩

/-- The planar component of the seed remains on its side of any agreement
circuit. -/
theorem planarComponent_subset_of_surroundingAgreementCircuit
    {h : Lattice → ℤ} {seed : Lattice} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) :
    connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) ⊆
      connectedComponentIn (agreementCircuitPolygon C).boundaryᶜ (Pick.toReal seed) := by
  apply connectedComponentIn_mono
  intro p hp hedge
  obtain ⟨k, hk, hseg⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hedge
  exact hp ⟨γ[k], γ[k + 1], List.isChain_iff_getElem.mp C.path.2 k hk, hseg⟩

/-- For the actual arrow marginal, a radius greater than `L` is bounded by
the probability of the absence of a surrounding circuit in the unpinned
spin field. Using the inner circuit, the absence event is contained in
the defect event of DKKLM equation (334) whenever its circuit data are
represented by a Jordan-nested pair. -/
theorem measure_componentRadiusTop_gt_le_no_surroundingCircuit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {π : Measure Environment}
    {arrows : Ω → Environment} (harrows : AEMeasurable arrows μ)
    (hπ : Measure.map arrows μ = π) (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (seed : Lattice) {L : ℝ} (hL : 64 ≤ L) :
    π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤
      μ {s | ¬ HasSurroundingAgreementCircuit (height s) seed 4 ⌊L / 8⌋₊} := by
  rw [← hπ, Measure.map_apply_of_aemeasurable harrows (measurableSet_componentRadiusTop_gt seed L)]
  apply measure_mono_ae
  filter_upwards [hheight] with s hs
  intro hbad hcir
  obtain ⟨κ, γ, hC, hAnn, hInside⟩ := hcir
  have hsep := circuitSeparates_of_mem_boundedComplementInterior hC hAnn hInside
  have hbound := componentRadiusTop_le_of_circuitSeparates hL hsep
  change ENNReal.ofReal L < componentRadiusTop (normalizedHeight (arrows s)) seed at hbad
  rw [componentRadiusTop_of_unpinned_heightRep hs.1 hs.2 seed] at hbad
  exact (not_lt_of_ge hbound) hbad

/-- A bound for the absence of the source alternating circuit pair at
integer outer radii transfers to the actual radius tail at all real scales.
In DKKLM (334) the absence of this pair has cost at least one. -/
theorem measure_componentRadiusTop_gt_le_of_nested_circuit_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {π : Measure Environment}
    {arrows : Ω → Environment} (harrows : AEMeasurable arrows μ)
    (hπ : Measure.map arrows μ = π) (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (seed : Lattice) {β : ℝ} (hβ : 0 < β)
    (htail : ∀ R : ℕ, 8 ≤ R →
      μ {s | ¬ Nonempty (JordanNestedAlternatingCircuits (height s) seed 4 R)} ≤
        ENNReal.ofReal ((4 / (R : ℝ)) ^ β))
    (L : ℝ) (hL : 64 ≤ L) :
    π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤
      ENNReal.ofReal ((64 : ℝ) ^ β * L ^ (-β)) := by
  let R := ⌊L / 8⌋₊
  have hR : 8 ≤ R := Nat.le_floor (by norm_num; linarith)
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hLpos : 0 < L := by linarith
  have hfloor : L / 8 < (R : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhalf : L / 16 ≤ (R : ℝ) := by linarith
  have hratio : 4 / (R : ℝ) ≤ 64 / L := by
    apply (div_le_iff₀ hRpos).2
    rw [div_mul_eq_mul_div, le_div_iff₀ hLpos]
    linarith
  calc
    _ ≤ μ {s | ¬ HasSurroundingAgreementCircuit (height s) seed 4 R} :=
      measure_componentRadiusTop_gt_le_no_surroundingCircuit harrows hπ height hheight seed hL
    _ ≤ μ {s | ¬ Nonempty (JordanNestedAlternatingCircuits (height s) seed 4 R)} := by
      apply measure_mono
      rintro s hs ⟨C⟩
      exact hs (hasSurroundingAgreementCircuit_of_jordanNested C)
    _ ≤ ENNReal.ofReal ((4 / (R : ℝ)) ^ β) := htail R hR
    _ ≤ ENNReal.ofReal ((64 / L) ^ β) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hratio hβ.le)
    _ = _ := by
      rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity),
        Real.rpow_neg_eq_inv_rpow]

end SquareIce.TorusLimit
