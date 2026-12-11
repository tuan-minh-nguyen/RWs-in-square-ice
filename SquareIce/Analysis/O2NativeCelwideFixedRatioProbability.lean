import SquareIce.Analysis.O2NativeCelwideTwoCircuit
import SquareIce.TorusLimit.DKKLMIntermediateLevelNesting
import SquareIce.TorusLimit.PartialCircuitBlocking
import SquareIce.TorusLimit.PlanarComponentRadius
import SquareIce.Components.HeightGauge

set_option autoImplicit false
set_option warningAsError true

/-!
# Fixed-ratio opposite signed circuits on the actual full-plane law

This module isolates the probability step at `main.tex` 2708--2718. The
external input is stated on the actual arrow law and in the intersection
form of DKKLM Corollary 16.6 / Theorem 17.1(vi). The exterior selected-spin
sigma fields and all norm/annulus conversions are proved here. No DKKLM
finite-domain theorem or full-plane law-identification theorem is asserted.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory Set Classical

namespace SquareIce.Analysis.O2NativeCelwideFixedRatioProbability

open SquareIce Components InfiniteVolume TorusLimit
open SquareIce.RaySpinka.PlanarDuality
open SquareIce.PartialCircuitBlocking
open ComponentBandBridge ComponentBandBridge.ComponentNormalized

noncomputable section

/-- Agreement edges expressed using an arbitrary selected-spin field. -/
def AgreementDiagonalSpin (σ : Lattice → ℤ) (u v : Lattice) : Prop :=
  DiagonalAdjacent u v ∧ EvenFace u ∧ σ u = σ v

/-- Signed paths expressed using an arbitrary selected-spin field. -/
def SignedAgreementPathSpin (σ : Lattice → ℤ) (κ : ℤ) (γ : List Lattice) : Prop :=
  γ.Forall (fun u => EvenFace u ∧ σ u = κ) ∧ γ.IsChain (AgreementDiagonalSpin σ)

/-- Signed circuits expressed using an arbitrary selected-spin field. -/
def SignedAgreementCircuitSpin (σ : Lattice → ℤ) (κ : ℤ) (γ : List Lattice) : Prop :=
  SignedAgreementPathSpin σ κ γ ∧ γ.head? = γ.getLast? ∧
    γ.dropLast.Nodup ∧ 5 ≤ γ.length

@[simp] theorem signedAgreementCircuitSpin_evenSpin (h : Lattice → ℤ) (κ : ℤ)
    (γ : List Lattice) :
    SignedAgreementCircuitSpin (evenSpin h) κ γ ↔ SignedAgreementCircuit h κ γ := by
  rfl

/-- A selected-spin value on a fixed list determines the signed-circuit
predicate. -/
theorem signedAgreementCircuitSpin_congr_of_forall_mem {σ τ : Lattice → ℤ}
    {κ : ℤ} {γ : List Lattice} (h : ∀ z ∈ γ, σ z = τ z) :
    SignedAgreementCircuitSpin σ κ γ ↔ SignedAgreementCircuitSpin τ κ γ := by
  have hpath : SignedAgreementPathSpin σ κ γ ↔ SignedAgreementPathSpin τ κ γ := by
    constructor
    · rintro ⟨hvertices, hchain⟩
      refine ⟨?_, ?_⟩
      · apply List.forall_iff_forall_mem.mpr
        intro z hz
        exact ⟨(List.forall_iff_forall_mem.mp hvertices z hz).1,
          (h z hz).symm.trans (List.forall_iff_forall_mem.mp hvertices z hz).2⟩
      · apply hchain.imp_of_mem_imp
        intro u v hu hv huv
        exact ⟨huv.1, huv.2.1, (h u hu).symm.trans (huv.2.2.trans (h v hv))⟩
    · rintro ⟨hvertices, hchain⟩
      refine ⟨?_, ?_⟩
      · apply List.forall_iff_forall_mem.mpr
        intro z hz
        exact ⟨(List.forall_iff_forall_mem.mp hvertices z hz).1,
          (h z hz).trans (List.forall_iff_forall_mem.mp hvertices z hz).2⟩
      · apply hchain.imp_of_mem_imp
        intro u v hu hv huv
        exact ⟨huv.1, huv.2.1, (h u hu).trans (huv.2.2.trans (h v hv).symm)⟩
  rw [SignedAgreementCircuitSpin, SignedAgreementCircuitSpin, hpath]

private lemma measurableSet_spinVertex (κ : ℤ) (z : Lattice) :
    MeasurableSet {σ : Lattice → ℤ | EvenFace z ∧ σ z = κ} := by
  by_cases hz : EvenFace z
  · rw [show {σ : Lattice → ℤ | EvenFace z ∧ σ z = κ} = {σ | σ z = κ} by
      ext σ; simp [hz]]
    exact measurableSet_eq_fun (measurable_pi_apply z) measurable_const
  · rw [show {σ : Lattice → ℤ | EvenFace z ∧ σ z = κ} = ∅ by
      ext σ; simp [hz]]
    exact MeasurableSet.empty

private lemma measurableSet_agreementDiagonalSpin (u v : Lattice) :
    MeasurableSet {σ : Lattice → ℤ | AgreementDiagonalSpin σ u v} := by
  by_cases hd : DiagonalAdjacent u v
  · by_cases hu : EvenFace u
    · rw [show {σ : Lattice → ℤ | AgreementDiagonalSpin σ u v} = {σ | σ u = σ v} by
        ext σ; simp [AgreementDiagonalSpin, hd, hu]]
      exact measurableSet_eq_fun (measurable_pi_apply u) (measurable_pi_apply v)
    · rw [show {σ : Lattice → ℤ | AgreementDiagonalSpin σ u v} = ∅ by
        ext σ; simp [AgreementDiagonalSpin, hd, hu]]
      exact MeasurableSet.empty
  · rw [show {σ : Lattice → ℤ | AgreementDiagonalSpin σ u v} = ∅ by
      ext σ; simp [AgreementDiagonalSpin, hd]]
    exact MeasurableSet.empty

private lemma measurableSet_spinForall (κ : ℤ) (γ : List Lattice) :
    MeasurableSet {σ : Lattice → ℤ | γ.Forall (fun u => EvenFace u ∧ σ u = κ)} := by
  induction γ with
  | nil =>
      rw [show {σ : Lattice → ℤ | [].Forall (fun u => EvenFace u ∧ σ u = κ)} = Set.univ by
        ext σ; simp]
      exact MeasurableSet.univ
  | cons z γ ih =>
      rw [show {σ : Lattice → ℤ | (z :: γ).Forall (fun u => EvenFace u ∧ σ u = κ)} =
        {σ | EvenFace z ∧ σ z = κ} ∩
          {σ | γ.Forall (fun u => EvenFace u ∧ σ u = κ)} by
        ext σ; simp]
      exact (measurableSet_spinVertex κ z).inter ih

private lemma measurableSet_spinChain (γ : List Lattice) :
    MeasurableSet {σ : Lattice → ℤ | γ.IsChain (AgreementDiagonalSpin σ)} := by
  induction γ with
  | nil =>
      rw [show {σ : Lattice → ℤ | [].IsChain (AgreementDiagonalSpin σ)} = Set.univ by
        ext σ; simp]
      exact MeasurableSet.univ
  | cons z γ ih =>
      cases γ with
      | nil =>
          rw [show {σ : Lattice → ℤ | [z].IsChain (AgreementDiagonalSpin σ)} = Set.univ by
            ext σ; simp]
          exact MeasurableSet.univ
      | cons w γ =>
          rw [show {σ : Lattice → ℤ | (z :: w :: γ).IsChain (AgreementDiagonalSpin σ)} =
            {σ | AgreementDiagonalSpin σ z w} ∩
              {σ | (w :: γ).IsChain (AgreementDiagonalSpin σ)} by
            ext σ; simp]
          exact (measurableSet_agreementDiagonalSpin z w).inter ih

private lemma measurableSet_signedAgreementCircuitSpin (κ : ℤ) (γ : List Lattice) :
    MeasurableSet {σ : Lattice → ℤ | SignedAgreementCircuitSpin σ κ γ} := by
  rw [show {σ : Lattice → ℤ | SignedAgreementCircuitSpin σ κ γ} =
    if γ.head? = γ.getLast? ∧ γ.dropLast.Nodup ∧ 5 ≤ γ.length then
      {σ | γ.Forall (fun u => EvenFace u ∧ σ u = κ)} ∩
        {σ | γ.IsChain (AgreementDiagonalSpin σ)}
    else ∅ by
    ext σ
    by_cases hγ : γ.head? = γ.getLast? ∧ γ.dropLast.Nodup ∧ 5 ≤ γ.length
    · simp [SignedAgreementCircuitSpin, SignedAgreementPathSpin, hγ]
    · simp [SignedAgreementCircuitSpin, hγ]]
  split_ifs
  · exact (measurableSet_spinForall κ γ).inter (measurableSet_spinChain γ)
  · exact MeasurableSet.empty

/-- One genuine signed Jordan circuit enclosing the seed and supported in a
square lattice annulus. -/
structure JordanSignedCircuit (h : Lattice → ℤ) (seed : Lattice)
    (r R : ℕ) (sign : ℤ) where
  circuit : List Lattice
  ann : CircuitInAnnulus seed r R circuit
  signed : SignedAgreementCircuit h sign circuit
  seed_inside : Pick.toReal seed ∈
    boundedComplementInterior (agreementCircuitPolygon signed)

/-- The source circuit event transported to discrete signed Jordan circuits on
an arbitrary selected-spin field. -/
def spinAnnularCircuitEvent (seed : Lattice) (r R : ℕ) (sign : ℤ) :
    Set (Lattice → ℤ) :=
  {σ | ∃ (γ : List Lattice) (hγ : 5 ≤ γ.length),
    CircuitInAnnulus seed r R γ ∧ SignedAgreementCircuitSpin σ sign γ ∧
      Pick.toReal seed ∈ boundedComplementInterior (signedCircuitPolygon γ hγ)}

private def fixedSpinAnnularCircuitEvent (seed : Lattice) (r R : ℕ) (sign : ℤ)
    (γ : List Lattice) (hγ : 5 ≤ γ.length) : Set (Lattice → ℤ) :=
  {σ | CircuitInAnnulus seed r R γ ∧ SignedAgreementCircuitSpin σ sign γ ∧
    Pick.toReal seed ∈ boundedComplementInterior (signedCircuitPolygon γ hγ)}

private lemma measurableSet_fixedSpinAnnularCircuitEvent
    (seed : Lattice) (r R : ℕ) (sign : ℤ) (γ : List Lattice) (hγ : 5 ≤ γ.length) :
    MeasurableSet (fixedSpinAnnularCircuitEvent seed r R sign γ hγ) := by
  let P : Prop := CircuitInAnnulus seed r R γ ∧
    Pick.toReal seed ∈ boundedComplementInterior (signedCircuitPolygon γ hγ)
  have hset : fixedSpinAnnularCircuitEvent seed r R sign γ hγ =
      if P then {σ : Lattice → ℤ | SignedAgreementCircuitSpin σ sign γ} else ∅ := by
    by_cases hP : P
    · ext σ
      simp only [fixedSpinAnnularCircuitEvent, Set.mem_ofPred_eq, if_pos hP]
      constructor
      · rintro ⟨_, hcircuit, _⟩
        exact hcircuit
      · intro hcircuit
        exact ⟨hP.1, hcircuit, hP.2⟩
    · ext σ
      simp only [fixedSpinAnnularCircuitEvent, Set.mem_ofPred_eq, if_neg hP,
        Set.mem_empty_iff_false]
      constructor
      · rintro ⟨hann, _, hinside⟩
        exact hP ⟨hann, hinside⟩
      · exact False.elim
  rw [hset]
  split_ifs
  · exact measurableSet_signedAgreementCircuitSpin sign γ
  · exact MeasurableSet.empty

private lemma spinAnnularCircuitEvent_eq_iUnion (seed : Lattice) (r R : ℕ) (sign : ℤ) :
    spinAnnularCircuitEvent seed r R sign =
      ⋃ (γ : List Lattice) (hγ : 5 ≤ γ.length),
        fixedSpinAnnularCircuitEvent seed r R sign γ hγ := by
  ext σ
  constructor
  · rintro ⟨γ, hγ, hann, hcircuit, hinside⟩
    exact Set.mem_iUnion.mpr ⟨γ, Set.mem_iUnion.mpr ⟨hγ, hann, hcircuit, hinside⟩⟩
  · intro hσ
    simp only [Set.mem_iUnion] at hσ
    exact hσ

/-- The discrete source circuit event is countably cylindrical. -/
theorem measurableSet_spinAnnularCircuitEvent (seed : Lattice) (r R : ℕ) (sign : ℤ) :
    MeasurableSet (spinAnnularCircuitEvent seed r R sign) := by
  rw [spinAnnularCircuitEvent_eq_iUnion]
  exact MeasurableSet.iUnion fun γ => MeasurableSet.iUnion fun hγ =>
    measurableSet_fixedSpinAnnularCircuitEvent seed r R sign γ hγ

/-- The actual full-plane event for a single enclosing signed circuit. -/
def actualAnnularSignedCircuitEvent (seed : Lattice) (r R : ℕ) (sign : ℤ) :
    Set Environment :=
  {ω | Nonempty (JordanSignedCircuit (normalizedHeight ω) seed r R sign)}

/-- Exterior selected spins. The masking convention makes the comap on the
full function space exactly the exterior selected-spin sigma field, without
adding any information from the inner box. -/
def exteriorSelectedSpinField (seed : Lattice) (B : ℕ) (ω : Environment) :
    Lattice → ℤ :=
  fun z => if EvenFace z ∧ z ∉ centeredFaceBox seed B then
    evenSpin (normalizedHeight ω) z else 0

/-- Sigma field of selected spins outside the closed square of radius `B`. -/
@[instance_reducible] def exteriorSelectedSpinSigma (seed : Lattice) (B : ℕ) :
    MeasurableSpace Environment :=
  MeasurableSpace.comap (exteriorSelectedSpinField seed B) inferInstance

lemma measurable_exteriorSelectedSpinField (seed : Lattice) (B : ℕ) :
    Measurable (exteriorSelectedSpinField seed B) := by
  apply measurable_pi_lambda
  intro z
  unfold exteriorSelectedSpinField
  split_ifs
  · exact measurable_evenSpin_normalizedHeight z
  · exact measurable_const

lemma exteriorSelectedSpinSigma_le (seed : Lattice) (B : ℕ) :
    exteriorSelectedSpinSigma seed B ≤ (inferInstance : MeasurableSpace Environment) :=
  (measurable_exteriorSelectedSpinField seed B).comap_le

private theorem latticeRadius_le_of_mem_box {seed z : Lattice} {B : ℕ}
    (hz : z ∈ centeredFaceBox seed B) : latticeRadius seed z ≤ B := by
  rw [mem_centeredFaceBox] at hz
  have h1 : |z.1 - seed.1| ≤ (B : ℤ) := abs_le.mpr hz.1
  have h2 : |z.2 - seed.2| ≤ (B : ℤ) := abs_le.mpr hz.2
  rw [Int.abs_eq_natAbs] at h1 h2
  exact max_le (by exact_mod_cast h1) (by exact_mod_cast h2)

private theorem exteriorSelectedSpinField_eq_of_mem_circuit
    {seed : Lattice} {B r R : ℕ} (hBr : B < r) {γ : List Lattice}
    (hann : CircuitInAnnulus seed r R γ) {ω : Environment}
    {z : Lattice} (hz : z ∈ γ) (hzeven : EvenFace z) :
    exteriorSelectedSpinField seed B ω z = evenSpin (normalizedHeight ω) z := by
  have hzr := (List.forall_iff_forall_mem.mp hann z hz).2
  have hzbox : z ∉ centeredFaceBox seed B := by
    intro hzbox
    have := latticeRadius_le_of_mem_box hzbox
    omega
  simp [exteriorSelectedSpinField, hzeven, hzbox]

/-- Exact exterior certification of every annular signed-circuit event whose
inner box is strictly contained in the annulus hole. -/
theorem actualAnnularSignedCircuitEvent_eq_exterior_preimage
    {seed : Lattice} {B r R : ℕ} (hBr : B < r) (sign : ℤ) :
    actualAnnularSignedCircuitEvent seed r R sign =
      exteriorSelectedSpinField seed B ⁻¹' spinAnnularCircuitEvent seed r R sign := by
  ext ω
  constructor
  · rintro ⟨C⟩
    have hcircuit : SignedAgreementCircuitSpin (exteriorSelectedSpinField seed B ω)
        sign C.circuit := by
      rw [signedAgreementCircuitSpin_congr_of_forall_mem
        (σ := exteriorSelectedSpinField seed B ω) (τ := evenSpin (normalizedHeight ω))
        (fun z hz => exteriorSelectedSpinField_eq_of_mem_circuit hBr C.ann hz
          (evenFace_mem_signedAgreementPath C.signed.path hz)),
        signedAgreementCircuitSpin_evenSpin]
      exact C.signed
    refine ⟨C.circuit, C.signed.2.2.2, C.ann, hcircuit, ?_⟩
    exact C.seed_inside
  · rintro ⟨γ, hγ, hann, hcircuit, hinside⟩
    have hcircuit' : SignedAgreementCircuit (normalizedHeight ω) sign γ := by
      rw [← signedAgreementCircuitSpin_evenSpin]
      apply (signedAgreementCircuitSpin_congr_of_forall_mem
        (σ := exteriorSelectedSpinField seed B ω) (τ := evenSpin (normalizedHeight ω))
        (fun z hz => exteriorSelectedSpinField_eq_of_mem_circuit hBr hann hz
          ((List.forall_iff_forall_mem.mp hcircuit.1.1 z hz).1))).mp
      exact hcircuit
    let C : SignedAgreementCircuit (normalizedHeight ω) sign γ := hcircuit'
    have hinside' : Pick.toReal seed ∈
        boundedComplementInterior (agreementCircuitPolygon C) := hinside
    exact ⟨{ circuit := γ, ann := hann, signed := C, seed_inside := hinside' }⟩

/-- The outer event used below is measurable before conditioning on the
inner-ball selected-spin field. -/
theorem measurableSet_actualAnnularSignedCircuitEvent_exterior
    {seed : Lattice} {B r R : ℕ} (hBr : B < r) (sign : ℤ) :
    MeasurableSet[exteriorSelectedSpinSigma seed B]
      (actualAnnularSignedCircuitEvent seed r R sign) := by
  rw [actualAnnularSignedCircuitEvent_eq_exterior_preimage hBr sign]
  exact ⟨spinAnnularCircuitEvent seed r R sign,
    measurableSet_spinAnnularCircuitEvent seed r R sign, rfl⟩

/-- In particular a nonempty annulus event is Borel in the original arrow
cylinder sigma algebra. -/
theorem measurableSet_actualAnnularSignedCircuitEvent
    {seed : Lattice} {r R : ℕ} (hr : 0 < r) (sign : ℤ) :
    MeasurableSet (actualAnnularSignedCircuitEvent seed r R sign) := by
  exact exteriorSelectedSpinSigma_le seed 0 _
    (measurableSet_actualAnnularSignedCircuitEvent_exterior (B := 0) hr sign)

private theorem centeredFaceBox_mono' {seed : Lattice} {R S : ℕ} (hRS : R ≤ S) :
    centeredFaceBox seed R ⊆ centeredFaceBox seed S := by
  intro z hz
  rw [mem_centeredFaceBox] at hz ⊢
  have hRS' : (R : ℤ) ≤ (S : ℤ) := by exact_mod_cast hRS
  omega

/-- Annulus containment, with no change of lattice or square norm. -/
theorem circuitInAnnulus_mono' {seed : Lattice} {a b r R : ℕ}
    {γ : List Lattice} (hra : r ≤ a) (hbR : b ≤ R)
    (hγ : CircuitInAnnulus seed a b γ) : CircuitInAnnulus seed r R γ := by
  apply List.forall_iff_forall_mem.mpr
  intro z hz
  have hz' := List.forall_iff_forall_mem.mp hγ z hz
  exact ⟨centeredFaceBox_mono' hbR hz'.1, hra.trans hz'.2⟩

/-- Monotonicity of the genuine signed Jordan event under annulus enlargement. -/
theorem actualAnnularSignedCircuitEvent_mono {seed : Lattice} {a b r R : ℕ}
    {sign : ℤ} (hra : r ≤ a) (hbR : b ≤ R) :
    actualAnnularSignedCircuitEvent seed a b sign ⊆
      actualAnnularSignedCircuitEvent seed r R sign := by
  rintro ω ⟨C⟩
  exact ⟨{ C with ann := circuitInAnnulus_mono' hra hbR C.ann }⟩

private theorem latticeRadius_le_of_toReal_mem_closedBall {seed z : Lattice} {R : ℕ}
    (hz : Pick.toReal z ∈ Metric.closedBall (Pick.toReal seed) (R : ℝ)) :
    latticeRadius seed z ≤ R := by
  simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Pick.toReal,
    max_le_iff] at hz
  have h1 : |z.1 - seed.1| ≤ (R : ℤ) := by exact_mod_cast hz.1
  have h2 : |z.2 - seed.2| ≤ (R : ℤ) := by exact_mod_cast hz.2
  rw [Int.abs_eq_natAbs] at h1 h2
  exact max_le (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- A circuit vertex farther out than every vertex of an enclosing circuit
cannot lie in that circuit's bounded Jordan interior. -/
theorem not_mem_boundedComplementInterior_of_radius_gt
    {h : Lattice → ℤ} {seed : Lattice} {r R : ℕ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) (hann : CircuitInAnnulus seed r R γ)
    {z : Lattice} (hz : R < latticeRadius seed z) :
    Pick.toReal z ∉ boundedComplementInterior (agreementCircuitPolygon C) := by
  intro hzin
  have hvertex (w : Lattice) (hw : w ∈ γ) :
      Pick.toReal w ∈ Metric.closedBall (Pick.toReal seed) (R : ℝ) := by
    have hwbox := (List.forall_iff_forall_mem.mp hann w hw).1
    rw [mem_centeredFaceBox] at hwbox
    have h1 : |w.1 - seed.1| ≤ (R : ℤ) := abs_le.mpr hwbox.1
    have h2 : |w.2 - seed.2| ≤ (R : ℤ) := abs_le.mpr hwbox.2
    simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Pick.toReal,
      max_le_iff]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hboundary : (agreementCircuitPolygon C).boundary ⊆
      Metric.closedBall (Pick.toReal seed) (R : ℝ) := by
    intro p hp
    obtain ⟨k, hk, hseg⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hp
    exact (convex_closedBall _ _).segment_subset
      (hvertex _ (List.getElem_mem _)) (hvertex _ (List.getElem_mem hk)) hseg
  have hsub := SquareIce.TorusLimit.connectedComponentIn_subset_closedBall_of_isBounded
    hboundary hzin.2
  have hzball := hsub (mem_connectedComponentIn hzin.1)
  exact (not_le_of_gt hz) (latticeRadius_le_of_toReal_mem_closedBall hzball)

/-- Traces of opposite `+1`/`-1` agreement circuits are disjoint, including
crossings of their embedded segments as well as common vertices. -/
theorem disjoint_pathTrace_positive_negative {h : Lattice → ℤ} {γ δ : List Lattice}
    (C : SignedAgreementCircuit h 1 γ) (D : SignedAgreementCircuit h (-1) δ) :
    Disjoint (PathTrace γ) (PathTrace δ) := by
  apply Set.disjoint_left.mpr
  intro p hpC hpD
  obtain ⟨w, hwC, hwD⟩ :=
    exists_common_vertex_of_signedAgreementPath_trace_intersection C.path D.path ⟨hpC, hpD⟩
  exact List.disjoint_left.mp (disjoint_signedAgreementCircuit_one_neg_one C D) hwC hwD

/-- Two separated opposite circuits automatically form the exact nested
object consumed by the component-localization argument. -/
noncomputable def JordanSignedCircuit.nestedOfSeparated
    {h : Lattice → ℤ} {seed : Lattice} {rI RI rO RO r : ℕ}
    (I : JordanSignedCircuit h seed rI RI 1)
    (O : JordanSignedCircuit h seed rO RO (-1))
    (hrI : r ≤ rI) (hrO : r ≤ rO) (hsep : RI < rO) (hRO : RI ≤ RO) :
    JordanNestedSignedCircuits h seed r RO (-1) 1 where
  outer := O.circuit
  inner := I.circuit
  outer_ann := circuitInAnnulus_mono' hrO le_rfl O.ann
  inner_ann := circuitInAnnulus_mono' hrI hRO I.ann
  outer_signed := O.signed
  inner_signed := I.signed
  inner_inside := I.seed_inside
  nested := by
    have hOlen : 0 < O.circuit.length := by
      have hlen := O.signed.2.2.2
      omega
    let z := O.circuit[0]'hOlen
    have hzO : z ∈ O.circuit := List.getElem_mem _
    have hzrad : RI < latticeRadius seed z :=
      hsep.trans_le (List.forall_iff_forall_mem.mp O.ann z hzO).2
    exact DKKLMIntermediateLevelGeometry.boundedComplementInterior_subset_of_outer_vertex
      I.signed O.signed (disjoint_pathTrace_positive_negative I.signed O.signed)
      I.seed_inside O.seed_inside hzO
      (not_mem_boundedComplementInterior_of_radius_gt I.signed I.ann hzrad)

/-- The reversed orientation has the same separated Jordan support. -/
noncomputable def JordanSignedCircuit.nestedOfSeparatedNegPos
    {h : Lattice → ℤ} {seed : Lattice} {rI RI rO RO r : ℕ}
    (I : JordanSignedCircuit h seed rI RI (-1))
    (O : JordanSignedCircuit h seed rO RO 1)
    (hrI : r ≤ rI) (hrO : r ≤ rO) (hsep : RI < rO) (hRO : RI ≤ RO) :
    JordanNestedSignedCircuits h seed r RO 1 (-1) where
  outer := O.circuit
  inner := I.circuit
  outer_ann := circuitInAnnulus_mono' hrO le_rfl O.ann
  inner_ann := circuitInAnnulus_mono' hrI hRO I.ann
  outer_signed := O.signed
  inner_signed := I.signed
  inner_inside := I.seed_inside
  nested := by
    have hOlen : 0 < O.circuit.length := by
      have hlen := O.signed.2.2.2
      omega
    let z := O.circuit[0]'hOlen
    have hzO : z ∈ O.circuit := List.getElem_mem _
    have hzrad : RI < latticeRadius seed z :=
      hsep.trans_le (List.forall_iff_forall_mem.mp O.ann z hzO).2
    exact DKKLMIntermediateLevelGeometry.boundedComplementInterior_subset_of_outer_vertex
      I.signed O.signed (disjoint_pathTrace_positive_negative O.signed I.signed).symm
      I.seed_inside O.seed_inside hzO
      (not_mem_boundedComplementInterior_of_radius_gt I.signed I.ann hzrad)

/-- The manuscript event at `main.tex` 2708: positive selected-spin circuit in
`(A,4A)` and negative selected-spin circuit in `(8A,32A)`, each genuinely
surrounding the seed. -/
def actualFixedRatioOppositeCircuitEvent (seed : Lattice) (A : ℕ) : Set Environment :=
  actualAnnularSignedCircuitEvent seed A (4 * A) 1 ∩
    actualAnnularSignedCircuitEvent seed (8 * A) (32 * A) (-1)

/-- The two literal ratio-two source events before annulus enlargement. -/
def actualSourceFixedRatioOppositeCircuitEvent (seed : Lattice) (A : ℕ) : Set Environment :=
  actualAnnularSignedCircuitEvent seed (2 * A) (4 * A) 1 ∩
    actualAnnularSignedCircuitEvent seed (16 * A) (32 * A) (-1)

/-- Norm conversion is only enlargement of lattice-square annuli; no change of
ensemble, circuit predicate or sign convention is made. -/
theorem actualSourceFixedRatioOppositeCircuitEvent_subset (seed : Lattice) (A : ℕ) :
    actualSourceFixedRatioOppositeCircuitEvent seed A ⊆
      actualFixedRatioOppositeCircuitEvent seed A := by
  intro ω hω
  exact ⟨actualAnnularSignedCircuitEvent_mono (show A ≤ 2 * A by omega) le_rfl hω.1,
    actualAnnularSignedCircuitEvent_mono (show 8 * A ≤ 16 * A by omega) le_rfl hω.2⟩

/-- On the genuine fixed-ratio event, the circuits nest with positive inner
and negative outer sign and retain the exact broad radii used downstream. -/
theorem exists_jordanNestedSignedCircuits_of_fixedRatio
    {ω : Environment} {seed : Lattice} {A : ℕ} (hA : 0 < A)
    (hω : ω ∈ actualFixedRatioOppositeCircuitEvent seed A) :
    Nonempty (JordanNestedSignedCircuits (normalizedHeight ω) seed A (32 * A) (-1) 1) := by
  rcases hω with ⟨⟨I⟩, ⟨O⟩⟩
  exact ⟨I.nestedOfSeparated O le_rfl (by omega) (by omega) (by omega)⟩

/-- The exact separated witnesses are available as well as their
common-annulus conversion. This supplies the literal inner `(A,4A)` and outer
`(8A,32A)` fields used by component localization. -/
theorem exists_nested_witnesses_of_fixedRatio
    {ω : Environment} {seed : Lattice} {A : ℕ} (hA : 0 < A)
    (hω : ω ∈ actualFixedRatioOppositeCircuitEvent seed A) :
    ∃ (I : JordanSignedCircuit (normalizedHeight ω) seed A (4 * A) 1)
      (O : JordanSignedCircuit (normalizedHeight ω) seed (8 * A) (32 * A) (-1)),
      boundedComplementInterior (agreementCircuitPolygon I.signed) ⊆
        boundedComplementInterior (agreementCircuitPolygon O.signed) := by
  rcases hω with ⟨⟨I⟩, ⟨O⟩⟩
  let J := I.nestedOfSeparated O le_rfl (show A ≤ 8 * A by omega)
    (show 4 * A < 8 * A by omega) (show 4 * A ≤ 32 * A by omega)
  exact ⟨I, O, J.nested⟩

/-- Literal full-plane DKKLM circuit input on the actual law. The
intersection inequality is the conditional estimate multiplied by `π E`; it
is valid even when `E` has zero mass and introduces no artificial division.
The source applies only to the two genuine selected signs, not arbitrary
integer labels. -/
structure ActualUniformDKKLMCircuitInput (D : StationaryModel) where
  mass : ℝ≥0∞
  mass_pos : 0 < mass
  circuit_intersection_mass_le :
    ∀ (seed : Lattice) (r : ℕ), 4 ≤ r →
      ∀ (sign : ℤ), sign = 1 ∨ sign = -1 →
      ∀ E : Set Environment, MeasurableSet[exteriorSelectedSpinSigma seed (2 * r)] E →
        mass * D.π E ≤ D.π (E ∩ actualAnnularSignedCircuitEvent seed r (2 * r) sign)

namespace ActualUniformDKKLMCircuitInput

variable {D : StationaryModel}

/-- The source outer circuit has uniform mass on the actual law. -/
theorem mass_le_outer (P : ActualUniformDKKLMCircuitInput D)
    (seed : Lattice) (A : ℕ) (hA : 4 ≤ 16 * A) :
    P.mass ≤ D.π (actualAnnularSignedCircuitEvent seed (16 * A) (32 * A) (-1)) := by
  have h := P.circuit_intersection_mass_le seed (16 * A) hA (-1) (Or.inr rfl)
    Set.univ MeasurableSet.univ
  simpa only [measure_univ, mul_one, Set.univ_inter,
    show 2 * (16 * A) = 32 * A by omega] using h

/-- The source inner estimate applies after fixing the exterior outer-circuit
event, with exactly the exterior sigma field from the source statement. -/
theorem mass_mul_outer_le_inter (P : ActualUniformDKKLMCircuitInput D)
    (seed : Lattice) (A : ℕ) (hA : 4 ≤ 2 * A) :
    P.mass * D.π (actualAnnularSignedCircuitEvent seed (16 * A) (32 * A) (-1)) ≤
      D.π (actualSourceFixedRatioOppositeCircuitEvent seed A) := by
  have hout : MeasurableSet[exteriorSelectedSpinSigma seed (2 * (2 * A))]
      (actualAnnularSignedCircuitEvent seed (16 * A) (32 * A) (-1)) := by
    exact measurableSet_actualAnnularSignedCircuitEvent_exterior
      (B := 2 * (2 * A)) (by omega) (-1)
  have h := P.circuit_intersection_mass_le seed (2 * A) hA 1 (Or.inl rfl) _ hout
  simpa only [actualSourceFixedRatioOppositeCircuitEvent, Set.inter_comm,
    show 2 * (2 * A) = 4 * A by omega] using h

/-- **Uniform fixed-ratio positive mass.** Two applications of the literal
source input give `c²` on the source pair, hence on the manuscript's wider
annuli. -/
theorem mass_sq_le_fixedRatio (P : ActualUniformDKKLMCircuitInput D)
    (seed : Lattice) (A : ℕ) (hA : 4 ≤ 2 * A) :
    P.mass * P.mass ≤ D.π (actualFixedRatioOppositeCircuitEvent seed A) := by
  have houter := P.mass_le_outer seed A (by omega)
  have hinter := P.mass_mul_outer_le_inter seed A hA
  calc
    P.mass * P.mass ≤
        P.mass * D.π (actualAnnularSignedCircuitEvent seed (16 * A) (32 * A) (-1)) :=
      mul_le_mul_of_nonneg_left houter (by positivity)
    _ ≤ D.π (actualSourceFixedRatioOppositeCircuitEvent seed A) := hinter
    _ ≤ D.π (actualFixedRatioOppositeCircuitEvent seed A) :=
      measure_mono (actualSourceFixedRatioOppositeCircuitEvent_subset seed A)

/-- In particular the uniform mass is strictly positive and independent of
`seed` and `A` at the indicated scales. -/
theorem fixedRatio_pos (P : ActualUniformDKKLMCircuitInput D)
    (seed : Lattice) (A : ℕ) (hA : 4 ≤ 2 * A) :
    0 < D.π (actualFixedRatioOppositeCircuitEvent seed A) := by
  have hs : 0 < P.mass * P.mass := ENNReal.mul_pos P.mass_pos.ne' P.mass_pos.ne'
  exact hs.trans_le (P.mass_sq_le_fixedRatio seed A hA)

end ActualUniformDKKLMCircuitInput

/-- Both orientations of the manuscript's opposite-circuit event on an
arbitrary height representative. -/
def fixedRatioTwoOrientationAtHeight (h : Lattice → ℤ) (seed : Lattice) (A : ℕ) : Prop :=
  (Nonempty (JordanSignedCircuit h seed A (4 * A) 1) ∧
      Nonempty (JordanSignedCircuit h seed (8 * A) (32 * A) (-1))) ∨
    (Nonempty (JordanSignedCircuit h seed A (4 * A) (-1)) ∧
      Nonempty (JordanSignedCircuit h seed (8 * A) (32 * A) 1))

/-- The spin-reversal-invariant form on the actual origin-normalized height. -/
def actualFixedRatioTwoOrientationCircuitEvent (seed : Lattice) (A : ℕ) : Set Environment :=
  {ω | fixedRatioTwoOrientationAtHeight (normalizedHeight ω) seed A}

/-- Every point of the two-orientation event supplies a genuine nested pair
in one of the two opposite sign orders. -/
theorem exists_either_jordanNestedSignedCircuits_of_twoOrientation
    {ω : Environment} {seed : Lattice} {A : ℕ} (hA : 0 < A)
    (hω : ω ∈ actualFixedRatioTwoOrientationCircuitEvent seed A) :
    Nonempty (JordanNestedSignedCircuits (normalizedHeight ω) seed A (32 * A) (-1) 1) ∨
      Nonempty (JordanNestedSignedCircuits (normalizedHeight ω) seed A (32 * A) 1 (-1)) := by
  rcases hω with hω | hω
  · exact Or.inl (exists_jordanNestedSignedCircuits_of_fixedRatio hA hω)
  · rcases hω with ⟨⟨I⟩, ⟨O⟩⟩
    exact Or.inr ⟨I.nestedOfSeparatedNegPos O le_rfl (by omega) (by omega) (by omega)⟩

/-- The ordered manuscript event is genuinely Borel, not merely an outer
measure assignment. -/
theorem measurableSet_actualFixedRatioOppositeCircuitEvent
    {seed : Lattice} {A : ℕ} (hA : 0 < A) :
    MeasurableSet (actualFixedRatioOppositeCircuitEvent seed A) := by
  exact (measurableSet_actualAnnularSignedCircuitEvent (r := A) hA 1).inter
    (measurableSet_actualAnnularSignedCircuitEvent (r := 8 * A) (by omega) (-1))

/-- Both ordered orientations form a measurable union. -/
theorem measurableSet_actualFixedRatioTwoOrientationCircuitEvent
    {seed : Lattice} {A : ℕ} (hA : 0 < A) :
    MeasurableSet (actualFixedRatioTwoOrientationCircuitEvent seed A) := by
  rw [show actualFixedRatioTwoOrientationCircuitEvent seed A =
    actualFixedRatioOppositeCircuitEvent seed A ∪
      (actualAnnularSignedCircuitEvent seed A (4 * A) (-1) ∩
        actualAnnularSignedCircuitEvent seed (8 * A) (32 * A) 1) by rfl]
  exact (measurableSet_actualFixedRatioOppositeCircuitEvent hA).union
    ((measurableSet_actualAnnularSignedCircuitEvent (r := A) hA (-1)).inter
      (measurableSet_actualAnnularSignedCircuitEvent (r := 8 * A) (by omega) 1))

/-- The ordered event is one orientation of the reversal-invariant union. -/
theorem actualFixedRatioOppositeCircuitEvent_subset_twoOrientation (seed : Lattice) (A : ℕ) :
    actualFixedRatioOppositeCircuitEvent seed A ⊆
      actualFixedRatioTwoOrientationCircuitEvent seed A := by
  intro ω hω
  exact Or.inl hω

namespace ActualUniformDKKLMCircuitInput

/-- The same `c²` bound holds on the spin-reversal-invariant event. -/
theorem mass_sq_le_twoOrientation {D : StationaryModel}
    (P : ActualUniformDKKLMCircuitInput D) (seed : Lattice) (A : ℕ) (hA : 4 ≤ 2 * A) :
    P.mass * P.mass ≤ D.π (actualFixedRatioTwoOrientationCircuitEvent seed A) :=
  (P.mass_sq_le_fixedRatio seed A hA).trans
    (measure_mono (actualFixedRatioOppositeCircuitEvent_subset_twoOrientation seed A))

end ActualUniformDKKLMCircuitInput

/-- Subtracting an even constant scales all selected spins by one common sign
and preserves every agreement circuit, with its sign scaled accordingly. -/
theorem signedAgreementCircuit_sub_even_scaled {h : Lattice → ℤ} {a : ℤ} (ha : Even a)
    {κ : ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h κ γ) :
    SignedAgreementCircuit (fun z => h z - a) (signPow (a / 2) * κ) γ := by
  refine ⟨⟨?_, ?_⟩, C.2⟩
  · apply List.forall_iff_forall_mem.mpr
    intro z hz
    refine ⟨evenFace_mem_signedAgreementPath C.path hz, ?_⟩
    rw [evenSpin_sub_even h a ha, evenSpin_mem_signedAgreementPath C.path hz]
  · apply C.path.2.imp_of_mem_imp
    intro u v _ _ huv
    exact (agreementDiagonal_sub_even_iff ha u v).mpr huv

/-- The scaled-sign circuit statement is an equivalence, not merely a
one-way construction. -/
theorem signedAgreementCircuit_sub_even_scaled_iff {h : Lattice → ℤ} {a : ℤ}
    (ha : Even a) {κ : ℤ} {γ : List Lattice} :
    SignedAgreementCircuit (fun z => h z - a) (signPow (a / 2) * κ) γ ↔
      SignedAgreementCircuit h κ γ := by
  constructor
  · intro C
    refine ⟨⟨?_, ?_⟩, C.2⟩
    · apply List.forall_iff_forall_mem.mpr
      intro z hz
      refine ⟨evenFace_mem_signedAgreementPath C.path hz, ?_⟩
      have hs0 : signPow (a / 2) ≠ 0 := by
        intro hs
        have hsquare := signPow_sq (a / 2)
        rw [hs] at hsquare
        norm_num at hsquare
      apply mul_left_cancel₀ hs0
      have hzspin := evenSpin_mem_signedAgreementPath C.path hz
      rw [evenSpin_sub_even h a ha] at hzspin
      exact hzspin
    · apply C.path.2.imp_of_mem_imp
      intro u v _ _ huv
      exact (agreementDiagonal_sub_even_iff ha u v).mp huv
  · exact signedAgreementCircuit_sub_even_scaled ha

/-- Transport an enclosing circuit to another even representative. -/
noncomputable def JordanSignedCircuit.reanchor
    {h : Lattice → ℤ} {seed : Lattice} {r R : ℕ} {κ : ℤ} {a : ℤ}
    (C : JordanSignedCircuit h seed r R κ) (ha : Even a) :
    JordanSignedCircuit (fun z => h z - a) seed r R (signPow (a / 2) * κ) where
  circuit := C.circuit
  ann := C.ann
  signed := signedAgreementCircuit_sub_even_scaled ha C.signed
  seed_inside := by
    simpa only [agreementCircuitPolygon, signedCircuitPolygon] using C.seed_inside

private theorem nonempty_jordanSignedCircuit_sub_even_scaled_iff
    {h : Lattice → ℤ} {a : ℤ} (ha : Even a) {seed : Lattice} {r R : ℕ} {κ : ℤ} :
    Nonempty (JordanSignedCircuit (fun z => h z - a) seed r R (signPow (a / 2) * κ)) ↔
      Nonempty (JordanSignedCircuit h seed r R κ) := by
  constructor
  · rintro ⟨C⟩
    let C' : SignedAgreementCircuit h κ C.circuit :=
      (signedAgreementCircuit_sub_even_scaled_iff ha).mp C.signed
    have hinside : Pick.toReal seed ∈
        boundedComplementInterior (agreementCircuitPolygon C') := by
      simpa only [agreementCircuitPolygon, signedCircuitPolygon] using C.seed_inside
    exact ⟨{ circuit := C.circuit, ann := C.ann, signed := C', seed_inside := hinside }⟩
  · rintro ⟨C⟩
    exact ⟨C.reanchor ha⟩

private def fixedRatioSignedPairAtHeight (h : Lattice → ℤ) (seed : Lattice) (A : ℕ)
    (innerSign outerSign : ℤ) : Prop :=
  Nonempty (JordanSignedCircuit h seed A (4 * A) innerSign) ∧
    Nonempty (JordanSignedCircuit h seed (8 * A) (32 * A) outerSign)

private theorem fixedRatioSignedPairAtHeight_sub_even_scaled_iff
    {h : Lattice → ℤ} {a : ℤ} (ha : Even a) (seed : Lattice) (A : ℕ)
    (innerSign outerSign : ℤ) :
    fixedRatioSignedPairAtHeight (fun z => h z - a) seed A
        (signPow (a / 2) * innerSign) (signPow (a / 2) * outerSign) ↔
      fixedRatioSignedPairAtHeight h seed A innerSign outerSign := by
  exact and_congr (nonempty_jordanSignedCircuit_sub_even_scaled_iff ha)
    (nonempty_jordanSignedCircuit_sub_even_scaled_iff ha)

/-- **Reanchoring compatibility.** Even reanchoring can interchange the two
ordered orientations, but preserves their union exactly. -/
theorem fixedRatioTwoOrientationAtHeight_sub_even_iff
    {h : Lattice → ℤ} {a : ℤ} (ha : Even a) (seed : Lattice) (A : ℕ) :
    fixedRatioTwoOrientationAtHeight (fun z => h z - a) seed A ↔
      fixedRatioTwoOrientationAtHeight h seed A := by
  unfold fixedRatioTwoOrientationAtHeight
  have H := fixedRatioSignedPairAtHeight_sub_even_scaled_iff (h := h) ha seed A
  rcases signPow_eq_or (a / 2) with hs | hs
  · exact or_congr
      (by simpa [fixedRatioSignedPairAtHeight, hs] using H 1 (-1))
      (by simpa [fixedRatioSignedPairAtHeight, hs] using H (-1) 1)
  · have Hflip :
        (Nonempty (JordanSignedCircuit (fun z => h z - a) seed A (4 * A) 1) ∧
          Nonempty (JordanSignedCircuit (fun z => h z - a) seed (8 * A) (32 * A) (-1))) ↔
        (Nonempty (JordanSignedCircuit h seed A (4 * A) (-1)) ∧
          Nonempty (JordanSignedCircuit h seed (8 * A) (32 * A) 1)) := by
      simpa [fixedRatioSignedPairAtHeight, hs] using H (-1) 1
    have Hsame :
        (Nonempty (JordanSignedCircuit (fun z => h z - a) seed A (4 * A) (-1)) ∧
          Nonempty (JordanSignedCircuit (fun z => h z - a) seed (8 * A) (32 * A) 1)) ↔
        (Nonempty (JordanSignedCircuit h seed A (4 * A) 1) ∧
          Nonempty (JordanSignedCircuit h seed (8 * A) (32 * A) (-1))) := by
      simpa [fixedRatioSignedPairAtHeight, hs] using H 1 (-1)
    constructor
    · intro hpair
      rcases hpair with hpair | hpair
      · exact Or.inr (Hflip.mp hpair)
      · exact Or.inl (Hsame.mp hpair)
    · intro hpair
      rcases hpair with hpair | hpair
      · exact Or.inr (Hsame.mpr hpair)
      · exact Or.inl (Hflip.mpr hpair)

/-- Every even height representative of an arrow environment gives exactly the
same spin-reversal-invariant fixed-ratio event as the normalized height. -/
theorem fixedRatioTwoOrientationAtHeight_normalizedHeight_iff
    {ω : Environment} {h : Lattice → ℤ} (hh : HeightRep ω h) (h0 : Even (h 0))
    (seed : Lattice) (A : ℕ) :
    fixedRatioTwoOrientationAtHeight (normalizedHeight ω) seed A ↔
      fixedRatioTwoOrientationAtHeight h seed A := by
  rw [normalizedHeight_eq_sub_origin hh]
  exact fixedRatioTwoOrientationAtHeight_sub_even_iff h0 seed A

/-- A measurable even height representative of each arrow configuration.
The even origin condition permits direct comparison with the origin-normalized
height; no particular representative is selected by `StationaryModel`. -/
structure EvenHeightRepresentation where
  height : Environment → Lattice → ℤ
  heightRep : ∀ ω, HeightRep ω (height ω)
  origin_even : ∀ ω, Even (height ω 0)
  measurable_evenSpin : ∀ z, Measurable (fun ω => evenSpin (height ω) z)

/-- An annular signed circuit in a specified source representative. -/
def representedAnnularSignedCircuitEvent (H : EvenHeightRepresentation)
    (seed : Lattice) (r R : ℕ) (sign : ℤ) : Set Environment :=
  {ω | Nonempty (JordanSignedCircuit (H.height ω) seed r R sign)}

/-- Exterior spins in the same representative as the cited DKKLM law. -/
def representedExteriorSelectedSpinField (H : EvenHeightRepresentation)
    (seed : Lattice) (B : ℕ) (ω : Environment) : Lattice → ℤ :=
  fun z => if EvenFace z ∧ z ∉ centeredFaceBox seed B then evenSpin (H.height ω) z else 0

/-- Exterior source-spin sigma field for a represented law. -/
@[instance_reducible] def representedExteriorSelectedSpinSigma
    (H : EvenHeightRepresentation) (seed : Lattice) (B : ℕ) : MeasurableSpace Environment :=
  MeasurableSpace.comap (representedExteriorSelectedSpinField H seed B) inferInstance

lemma measurable_representedExteriorSelectedSpinField
    (H : EvenHeightRepresentation) (seed : Lattice) (B : ℕ) :
    Measurable (representedExteriorSelectedSpinField H seed B) := by
  apply measurable_pi_lambda
  intro z
  unfold representedExteriorSelectedSpinField
  split_ifs
  · exact H.measurable_evenSpin z
  · exact measurable_const

lemma representedExteriorSelectedSpinSigma_le
    (H : EvenHeightRepresentation) (seed : Lattice) (B : ℕ) :
    representedExteriorSelectedSpinSigma H seed B ≤
      (inferInstance : MeasurableSpace Environment) :=
  (measurable_representedExteriorSelectedSpinField H seed B).comap_le

/-- Exact exterior certification in the represented spin law. -/
theorem representedAnnularSignedCircuitEvent_eq_exterior_preimage
    (H : EvenHeightRepresentation) {seed : Lattice} {B r R : ℕ} (hBr : B < r) (sign : ℤ) :
    representedAnnularSignedCircuitEvent H seed r R sign =
      representedExteriorSelectedSpinField H seed B ⁻¹'
        spinAnnularCircuitEvent seed r R sign := by
  ext ω
  constructor
  · rintro ⟨C⟩
    have hcircuit : SignedAgreementCircuitSpin (representedExteriorSelectedSpinField H seed B ω)
        sign C.circuit := by
      have hmask (z : Lattice) (hz : z ∈ C.circuit) :
          representedExteriorSelectedSpinField H seed B ω z = evenSpin (H.height ω) z := by
        have hzr := (List.forall_iff_forall_mem.mp C.ann z hz).2
        have hzbox : z ∉ centeredFaceBox seed B := by
          intro hzbox
          have := latticeRadius_le_of_mem_box hzbox
          omega
        simp [representedExteriorSelectedSpinField,
          evenFace_mem_signedAgreementPath C.signed.path hz, hzbox]
      rw [signedAgreementCircuitSpin_congr_of_forall_mem hmask,
        signedAgreementCircuitSpin_evenSpin]
      exact C.signed
    exact ⟨C.circuit, C.signed.2.2.2, C.ann, hcircuit, C.seed_inside⟩
  · rintro ⟨γ, hγ, hann, hcircuit, hinside⟩
    have hmask (z : Lattice) (hz : z ∈ γ) :
        representedExteriorSelectedSpinField H seed B ω z = evenSpin (H.height ω) z := by
      have hzr := (List.forall_iff_forall_mem.mp hann z hz).2
      have hzbox : z ∉ centeredFaceBox seed B := by
        intro hzbox
        have := latticeRadius_le_of_mem_box hzbox
        omega
      simp [representedExteriorSelectedSpinField,
        (List.forall_iff_forall_mem.mp hcircuit.1.1 z hz).1, hzbox]
    have hcircuit' : SignedAgreementCircuit (H.height ω) sign γ := by
      rw [← signedAgreementCircuitSpin_evenSpin]
      exact (signedAgreementCircuitSpin_congr_of_forall_mem hmask).mp hcircuit
    let C : SignedAgreementCircuit (H.height ω) sign γ := hcircuit'
    have hinside' : Pick.toReal seed ∈
        boundedComplementInterior (agreementCircuitPolygon C) := hinside
    exact ⟨{ circuit := γ, ann := hann, signed := C, seed_inside := hinside' }⟩

/-- The outer represented event is measurable before inner conditioning. -/
theorem measurableSet_representedAnnularSignedCircuitEvent_exterior
    (H : EvenHeightRepresentation) {seed : Lattice} {B r R : ℕ}
    (hBr : B < r) (sign : ℤ) :
    MeasurableSet[representedExteriorSelectedSpinSigma H seed B]
      (representedAnnularSignedCircuitEvent H seed r R sign) := by
  rw [representedAnnularSignedCircuitEvent_eq_exterior_preimage H hBr sign]
  exact ⟨spinAnnularCircuitEvent seed r R sign,
    measurableSet_spinAnnularCircuitEvent seed r R sign, rfl⟩

/-- Ordered manuscript annuli in the represented law. -/
def representedFixedRatioOppositeCircuitEvent (H : EvenHeightRepresentation)
    (seed : Lattice) (A : ℕ) : Set Environment :=
  representedAnnularSignedCircuitEvent H seed A (4 * A) 1 ∩
    representedAnnularSignedCircuitEvent H seed (8 * A) (32 * A) (-1)

/-- Ratio-two source annuli in the represented law. -/
def representedSourceFixedRatioOppositeCircuitEvent (H : EvenHeightRepresentation)
    (seed : Lattice) (A : ℕ) : Set Environment :=
  representedAnnularSignedCircuitEvent H seed (2 * A) (4 * A) 1 ∩
    representedAnnularSignedCircuitEvent H seed (16 * A) (32 * A) (-1)

private theorem representedAnnularSignedCircuitEvent_mono
    (H : EvenHeightRepresentation) {seed : Lattice} {a b r R : ℕ}
    {sign : ℤ} (hra : r ≤ a) (hbR : b ≤ R) :
    representedAnnularSignedCircuitEvent H seed a b sign ⊆
      representedAnnularSignedCircuitEvent H seed r R sign := by
  rintro ω ⟨C⟩
  exact ⟨{ C with ann := circuitInAnnulus_mono' hra hbR C.ann }⟩

/-- DKKLM's full-plane conditional circuit estimate on an explicitly
represented actual law. This does not silently substitute the normalized
representative for the source representative. -/
structure RepresentedUniformDKKLMCircuitInput
    (H : EvenHeightRepresentation) (D : StationaryModel) where
  mass : ℝ≥0∞
  mass_pos : 0 < mass
  circuit_intersection_mass_le :
    ∀ (seed : Lattice) (r : ℕ), 4 ≤ r →
      ∀ (sign : ℤ), sign = 1 ∨ sign = -1 →
      ∀ E : Set Environment,
        MeasurableSet[representedExteriorSelectedSpinSigma H seed (2 * r)] E →
        mass * D.π E ≤ D.π
          (E ∩ representedAnnularSignedCircuitEvent H seed r (2 * r) sign)

namespace RepresentedUniformDKKLMCircuitInput

variable {H : EvenHeightRepresentation} {D : StationaryModel}

/-- Two literal ratio-two source applications in one represented ensemble. -/
theorem mass_sq_le_representedFixedRatio
    (P : RepresentedUniformDKKLMCircuitInput H D) (seed : Lattice) (A : ℕ)
    (hA : 4 ≤ 2 * A) :
    P.mass * P.mass ≤ D.π (representedFixedRatioOppositeCircuitEvent H seed A) := by
  have hout0 := P.circuit_intersection_mass_le seed (16 * A) (by omega) (-1)
    (Or.inr rfl) Set.univ MeasurableSet.univ
  have hout : P.mass ≤
      D.π (representedAnnularSignedCircuitEvent H seed (16 * A) (32 * A) (-1)) := by
    simpa only [measure_univ, mul_one, Set.univ_inter,
      show 2 * (16 * A) = 32 * A by omega] using hout0
  have houtExterior : MeasurableSet[representedExteriorSelectedSpinSigma H seed (2 * (2 * A))]
      (representedAnnularSignedCircuitEvent H seed (16 * A) (32 * A) (-1)) :=
    measurableSet_representedAnnularSignedCircuitEvent_exterior H
      (B := 2 * (2 * A)) (by omega) (-1)
  have hin0 := P.circuit_intersection_mass_le seed (2 * A) hA 1 (Or.inl rfl) _ houtExterior
  have hinter : P.mass *
      D.π (representedAnnularSignedCircuitEvent H seed (16 * A) (32 * A) (-1)) ≤
      D.π (representedSourceFixedRatioOppositeCircuitEvent H seed A) := by
    simpa only [representedSourceFixedRatioOppositeCircuitEvent, Set.inter_comm,
      show 2 * (2 * A) = 4 * A by omega] using hin0
  have hsource : P.mass * P.mass ≤
      D.π (representedSourceFixedRatioOppositeCircuitEvent H seed A) :=
    (mul_le_mul_of_nonneg_left hout (by positivity)).trans hinter
  apply hsource.trans
  apply measure_mono
  intro ω hω
  exact ⟨representedAnnularSignedCircuitEvent_mono H (show A ≤ 2 * A by omega) le_rfl hω.1,
    representedAnnularSignedCircuitEvent_mono H (show 8 * A ≤ 16 * A by omega) le_rfl hω.2⟩

/-- Reanchoring transports the ordered represented pair to one of the two
normalized orientations; no ordered reversal-invariance is falsely asserted. -/
theorem representedFixedRatioOppositeCircuitEvent_subset_normalizedTwoOrientation
    (H : EvenHeightRepresentation) (seed : Lattice) (A : ℕ) :
    representedFixedRatioOppositeCircuitEvent H seed A ⊆
      actualFixedRatioTwoOrientationCircuitEvent seed A := by
  intro ω hω
  apply (fixedRatioTwoOrientationAtHeight_normalizedHeight_iff
    (H.heightRep ω) (H.origin_even ω) seed A).mpr
  exact Or.inl hω

/-- **Actual normalized-law conclusion.** The cited represented DKKLM input
gives uniform positive mass on the genuine opposite-circuit event, invariant
under every even reanchoring. -/
theorem mass_sq_le_normalizedTwoOrientation
    (P : RepresentedUniformDKKLMCircuitInput H D) (seed : Lattice) (A : ℕ)
    (hA : 4 ≤ 2 * A) :
    P.mass * P.mass ≤ D.π (actualFixedRatioTwoOrientationCircuitEvent seed A) :=
  (P.mass_sq_le_representedFixedRatio seed A hA).trans
    (measure_mono (representedFixedRatioOppositeCircuitEvent_subset_normalizedTwoOrientation
      H seed A))

/-- Strict positivity of the normalized two-orientation event. -/
theorem normalizedTwoOrientation_pos
    (P : RepresentedUniformDKKLMCircuitInput H D) (seed : Lattice) (A : ℕ)
    (hA : 4 ≤ 2 * A) :
    0 < D.π (actualFixedRatioTwoOrientationCircuitEvent seed A) :=
  (ENNReal.mul_pos P.mass_pos.ne' P.mass_pos.ne').trans_le
    (P.mass_sq_le_normalizedTwoOrientation seed A hA)

end RepresentedUniformDKKLMCircuitInput

/-- The origin-normalized height is one admissible representative. -/
def normalizedHeightRepresentation : EvenHeightRepresentation where
  height := normalizedHeight
  heightRep := normalizedHeight_rep
  origin_even := fun _ => by simp
  measurable_evenSpin := measurable_evenSpin_normalizedHeight

/-- The earlier anchored input is exactly the normalized specialization of the
represented input, making its extra applicability requirement explicit. -/
def ActualUniformDKKLMCircuitInput.toRepresented {D : StationaryModel}
    (P : ActualUniformDKKLMCircuitInput D) :
    RepresentedUniformDKKLMCircuitInput normalizedHeightRepresentation D where
  mass := P.mass
  mass_pos := P.mass_pos
  circuit_intersection_mass_le := by
    intro seed r hr sign hsign E hE
    exact P.circuit_intersection_mass_le seed r hr sign hsign E hE

end

end SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
