import SquareIce.TorusLimit.FilledPlanarRegion
import SquareIce.TorusLimit.OddFaceInPlanarComponent
import SquareIce.TorusLimit.PlaneAgreementComponents

/-! # Diameter of the filled planar component inside an agreement circuit -/

open scoped ENNReal
open Set Metric MeasureTheory Filter Topology

namespace SquareIce.TorusLimit

open InfiniteVolume

private theorem toReal_mem_closedBall_of_mem_centeredFaceBox
    {seed v : Lattice} {R : ℕ} (hv : v ∈ centeredFaceBox seed R) :
    Pick.toReal v ∈ closedBall (Pick.toReal seed) (R : ℝ) := by
  rw [mem_centeredFaceBox] at hv
  have hx : |v.1 - seed.1| ≤ (R : ℤ) := abs_le.mpr hv.1
  have hy : |v.2 - seed.2| ≤ (R : ℤ) := abs_le.mpr hv.2
  simp only [mem_closedBall, Prod.dist_eq, Real.dist_eq, Pick.toReal, max_le_iff]
  exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩

/-- For any face inside an agreement circuit, its filled planar component
lies in the closed box containing the circuit. -/
theorem filledPlanarComponent_subset_closedBall_of_insideAgreementCircuit
    {h : Lattice → ℤ} {center seed : Lattice} {κ : ℤ} {γ : List Lattice} {r R : ℕ}
    (C : SignedAgreementCircuit h κ γ) (hann : CircuitInAnnulus center r R γ)
    (hin : Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon C)) :
    filledPlanarRegion (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)) ⊆
      closedBall (Pick.toReal center) (R : ℝ) := by
  have hvertex (z : Lattice) (hz : z ∈ γ) :
      Pick.toReal z ∈ closedBall (Pick.toReal center) (R : ℝ) :=
    toReal_mem_closedBall_of_mem_centeredFaceBox ((List.forall_iff_forall_mem.mp hann z hz).1)
  have hboundary : (agreementCircuitPolygon C).boundary ⊆ closedBall (Pick.toReal center) (R : ℝ) := by
    intro p hp
    obtain ⟨k, hk, hseg⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hp
    exact (convex_closedBall _ _).segment_subset
      (hvertex _ (List.getElem_mem _)) (hvertex _ (List.getElem_mem hk)) hseg
  apply filledPlanarRegion_subset_closedBall
  exact (planarComponent_subset_of_surroundingAgreementCircuit (seed := seed) C).trans
    (connectedComponentIn_subset_closedBall_of_isBounded hboundary hin.2)

/-- A surrounding agreement circuit bounds the fill of the actual planar
component in the same closed box as the circuit. -/
theorem filledPlanarComponent_subset_closedBall_of_surroundingAgreementCircuit
    {h : Lattice → ℤ} {seed : Lattice} {κ : ℤ} {γ : List Lattice} {r R : ℕ}
    (C : SignedAgreementCircuit h κ γ) (hann : CircuitInAnnulus seed r R γ)
    (hin : Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon C)) :
    filledPlanarRegion (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)) ⊆
      closedBall (Pick.toReal seed) (R : ℝ) :=
  filledPlanarComponent_subset_closedBall_of_insideAgreementCircuit C hann hin

/-- The radius `1 + diam` of the actual planar fill
has the deterministic circuit bound used in the manuscript. -/
theorem filledPlanarComponent_radius_le_of_surroundingAgreementCircuit
    {h : Lattice → ℤ} {seed : Lattice} {L : ℝ} (hL : 64 ≤ L)
    (hc : HasSurroundingAgreementCircuit h seed 4 ⌊L / 8⌋₊) :
    1 + diam (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed))) ≤ L := by
  obtain ⟨κ, γ, C, hann, hin⟩ := hc
  have hdiam := diam_le_of_subset_closedBall (Nat.cast_nonneg _)
    (filledPlanarComponent_subset_closedBall_of_surroundingAgreementCircuit C hann hin)
  have hR : (⌊L / 8⌋₊ : ℝ) ≤ L / 8 := Nat.floor_le (by linarith)
  linarith

/-- Multiplying the even spins by one common sign on the circuit preserves
its vertices and changes its prescribed sign by that factor. -/
theorem signedAgreementCircuit_of_spin_mul_on_vertices
    {h k : Lattice → ℤ} {s a : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h s γ)
    (hspin : ∀ u ∈ γ, evenSpin k u = a * evenSpin h u) :
    SignedAgreementCircuit k (a * s) γ := by
  refine ⟨⟨?_, ?_⟩, C.2⟩
  · apply List.forall_iff_forall_mem.mpr
    intro u hu
    refine ⟨evenFace_mem_signedAgreementPath C.path hu, ?_⟩
    rw [hspin u hu, evenSpin_mem_signedAgreementPath C.path hu]
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    have hi' : i < γ.length := by omega
    have hstep := List.isChain_iff_getElem.mp C.path.2 i hi
    refine ⟨hstep.1, hstep.2.1, ?_⟩
    rw [hspin _ (List.getElem_mem hi'), hspin _ (List.getElem_mem hi), hstep.2.2]

private theorem hasSurroundingAgreementCircuit_sub_even_iff
    {h : Lattice → ℤ} {a : ℤ} (ha : Even a) (seed : Lattice) (r R : ℕ) :
    HasSurroundingAgreementCircuit (fun v => h v - a) seed r R ↔
      HasSurroundingAgreementCircuit h seed r R := by
  constructor
  · rintro ⟨s, γ, C, hann, hin⟩
    have C' := signedAgreementCircuit_of_spin_mul_on_vertices (a := signPow (a / 2)) C
      (k := h) (fun u _ => by
        rw [evenSpin_sub_even h a ha, ← mul_assoc, signPow_sq, one_mul])
    exact ⟨_, γ, C', hann, hin⟩
  · rintro ⟨s, γ, C, hann, hin⟩
    have C' := signedAgreementCircuit_of_spin_mul_on_vertices C
      (fun u _ => evenSpin_sub_even h a ha u)
    exact ⟨_, γ, C', hann, hin⟩

private theorem measurableSet_hasSurroundingAgreementCircuit
    (seed : Lattice) (r R : ℕ) :
    MeasurableSet {ω : Environment |
      HasSurroundingAgreementCircuit (normalizedHeight ω) seed r R} := by
  classical
  apply ComponentBandBridge.measurableSet_of_heightLocallyPersistent
  rintro ω ⟨s, γ, C, hann, hin⟩
  refine ⟨γ.toFinset, fun η hη => ?_⟩
  have C' := signedAgreementCircuit_of_spin_mul_on_vertices (a := 1) C
    (k := normalizedHeight η) (fun u hu => by
      rw [one_mul]
      exact congrArg (fun z : ℤ => signPow (z / 2)) (hη u (List.mem_toFinset.mpr hu)))
  exact ⟨_, γ, C', hann, hin⟩

/-- The planar component at the seed is unbounded or the radius of its fill
exceeds the specified threshold. -/
def PlanarComponentRadiusGt (h : Lattice → ℤ) (seed : Lattice) (L : ℝ) : Prop :=
  let C := connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)
  ¬ Bornology.IsBounded C ∨ L < 1 + diam (filledPlanarRegion C)

/-- The manuscript's planar radius event is bounded by the absence of the
source alternating circuit pair. The event includes unbounded components. -/
theorem measure_filledPlanarComponent_radius_gt_le_circuit_defect
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {π : Measure Environment}
    {arrows : Ω → Environment} (harrows : AEMeasurable arrows μ)
    (hπ : Measure.map arrows μ = π) (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (seed : Lattice) {L : ℝ} (hL : 64 ≤ L) :
    π {ω | PlanarComponentRadiusGt (normalizedHeight ω) seed L} ≤
      μ {s | ¬ Nonempty (JordanNestedAlternatingCircuits (height s) seed 4 ⌊L / 8⌋₊)} := by
  let R := ⌊L / 8⌋₊
  let A := {ω : Environment | ¬ HasSurroundingAgreementCircuit (normalizedHeight ω) seed 4 R}
  have hA : MeasurableSet A := (measurableSet_hasSurroundingAgreementCircuit seed 4 R).compl
  calc
    _ ≤ π A := by
      apply measure_mono
      intro ω hbad hc
      have hdiam := filledPlanarComponent_radius_le_of_surroundingAgreementCircuit hL hc
      obtain ⟨s, γ, C, hann, hin⟩ := hc
      have hfill := filledPlanarComponent_subset_closedBall_of_surroundingAgreementCircuit C hann hin
      have hb := isBounded_closedBall.subset ((subset_filledPlanarRegion _).trans hfill)
      exact hbad.elim (fun hn => hn hb) (not_lt_of_ge hdiam)
    _ = μ (arrows ⁻¹' A) := by
      rw [← hπ, Measure.map_apply_of_aemeasurable harrows hA]
    _ ≤ _ := by
      apply measure_mono_ae
      filter_upwards [hheight] with s hs
      rintro hno ⟨P⟩
      apply hno
      rw [normalizedHeight_eq_sub_origin hs.1, hasSurroundingAgreementCircuit_sub_even_iff hs.2]
      exact hasSurroundingAgreementCircuit_of_jordanNested P

/-- The alternating circuit estimate at integer outer radii bounds the
manuscript's planar radius at all real scales `L ≥ 64`. -/
theorem measure_filledPlanarComponent_radius_gt_le_power
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {π : Measure Environment}
    {arrows : Ω → Environment} (harrows : AEMeasurable arrows μ)
    (hπ : Measure.map arrows μ = π) (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (seed : Lattice) {β : ℝ} (hβ : 0 < β)
    (htail : ∀ R : ℕ, 8 ≤ R →
      μ {s | ¬ Nonempty (JordanNestedAlternatingCircuits (height s) seed 4 R)} ≤
        ENNReal.ofReal ((4 / (R : ℝ)) ^ β))
    {L : ℝ} (hL : 64 ≤ L) :
    π {ω | PlanarComponentRadiusGt (normalizedHeight ω) seed L} ≤
      ENNReal.ofReal ((64 : ℝ) ^ β * L ^ (-β)) := by
  let R := ⌊L / 8⌋₊
  have hR : 8 ≤ R := Nat.le_floor (by norm_num; linarith)
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hLpos : 0 < L := by linarith
  have hfloor : L / 8 < (R : ℝ) + 1 := Nat.lt_floor_add_one _
  have hratio : 4 / (R : ℝ) ≤ 64 / L := by
    apply (div_le_iff₀ hRpos).2
    rw [div_mul_eq_mul_div, le_div_iff₀ hLpos]
    linarith
  calc
    _ ≤ μ {s | ¬ Nonempty (JordanNestedAlternatingCircuits (height s) seed 4 R)} :=
      measure_filledPlanarComponent_radius_gt_le_circuit_defect harrows hπ height hheight seed hL
    _ ≤ ENNReal.ofReal ((4 / (R : ℝ)) ^ β) := htail R hR
    _ ≤ ENNReal.ofReal ((64 / L) ^ β) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hratio hβ.le)
    _ = _ := by
      rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity),
        Real.rpow_neg_eq_inv_rpow]

/-- One probability-one event on the arrow marginal has bounded planar
components at every point of the complement of the agreement graph. -/
theorem ae_allPlanarComponents_bounded_of_circuit_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {π : Measure Environment}
    {arrows : Ω → Environment} (harrows : AEMeasurable arrows μ)
    (hπ : Measure.map arrows μ = π) (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    {β : ℝ} (hβ : 0 < β)
    (htail : ∀ v : Lattice, OddFace v → ∀ R : ℕ, 8 ≤ R →
      μ {s | ¬ Nonempty (JordanNestedAlternatingCircuits (height s) v 4 R)} ≤
        ENNReal.ofReal ((4 / (R : ℝ)) ^ β)) :
    ∀ᵐ ω ∂π, ∀ p ∈ (embeddedAgreementEdges (normalizedHeight ω))ᶜ,
      Bornology.IsBounded (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ p) := by
  have hreal : Tendsto (fun L : ℝ => (64 : ℝ) ^ β * L ^ (-β)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hβ).const_mul ((64 : ℝ) ^ β)
  have hlim : Tendsto (fun L : ℝ => ENNReal.ofReal ((64 : ℝ) ^ β * L ^ (-β)))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hreal
  have hfinite (v : {v : Lattice // OddFace v}) : ∀ᵐ ω ∂π,
      Bornology.IsBounded (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
        (Pick.toReal v.1)) := by
    rw [ae_iff]
    apply le_antisymm _ bot_le
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (64 : ℝ)] with L hL
    have hsubset : {ω | ¬ Bornology.IsBounded
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ (Pick.toReal v.1))} ⊆
        {ω | PlanarComponentRadiusGt (normalizedHeight ω) v.1 L} := fun _ h => Or.inl h
    exact (measure_mono hsubset).trans
      (measure_filledPlanarComponent_radius_gt_le_power harrows hπ height hheight v.1 hβ
        (htail v.1 v.2) hL)
  filter_upwards [ae_all_iff.mpr hfinite] with ω hω
  exact fun _ hp => isBounded_planarComponent_of_allOddFaces (fun v hv => hω ⟨v, hv⟩) hp

end SquareIce.TorusLimit
