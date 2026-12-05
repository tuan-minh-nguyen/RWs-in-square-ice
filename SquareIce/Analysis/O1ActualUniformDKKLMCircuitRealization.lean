import SquareIce.Components.O1SaturatedPhysicalBandClient
import SquareIce.Components.ActualStrictAnnulusInterface
import SquareIce.TorusLimit.BalancedPlaneE1
import SquareIce.Components.ContinuousSquareAnnulus

set_option autoImplicit false
set_option warningAsError true

/-!
# Realize the normalized DKKLM circuit interface on an actual full-plane law

The named source record below is the normalized, real-annulus form of DKKLM
Corollary 16.6 and Theorem 17.1(vi).  It is explicitly an external source
input, not a proof of that native theorem.  We prove the discrete realization:
real square-annulus polygon support gives the original integer-radius Jordan
circuit, and the real exterior selected-spin field agrees exactly with the
established integer field.  The resulting record is fed to the accepted
saturated-band client on the balanced full-plane model.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory Set Classical

namespace SquareIce.Analysis.O1ActualUniformDKKLMCircuitRealization

open SquareIce Components InfiniteVolume TorusLimit ComponentBandBridge
open SquareIce.OrderedRectangleCrossings
open SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment
open SquareIce.TorusLimit.O1PhysicalNesting
open SquareIce.RaySpinka.PlanarDuality
open SquareIce.PartialCircuitBlocking
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
open SquareIce.TorusLimit.DKKLMAuxiliary

noncomputable section

/-- A closed square in the source `ℓ∞` norm, with a real centre and radius. -/
def realSquareClosedBall (x : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {z | max |z.1 - x.1| |z.2 - x.2| ≤ r}

/-- The normalized-height circuit event on the source's literal real square
annulus.  The same circuit supplies its Jordan enclosure certificate. -/
def actualRealAnnularSignedCircuitEvent (x : ℝ × ℝ) (r R : ℝ) (sign : ℤ) :
    Set Environment :=
  {ω | ∃ (γ : List Lattice) (hγ : 5 ≤ γ.length),
    (signedCircuitPolygon γ hγ).boundary ⊆ realSquareAnnulus x r R ∧
    SignedAgreementCircuit (normalizedHeight ω) sign γ ∧
    x ∈ boundedComplementInterior (signedCircuitPolygon γ hγ)}

/-- Fixed-list part of the real-annulus event. -/
private def fixedActualRealAnnularSignedCircuitEvent (x : ℝ × ℝ) (r R : ℝ)
    (sign : ℤ) (γ : List Lattice) (hγ : 5 ≤ γ.length) : Set Environment :=
  {ω | (signedCircuitPolygon γ hγ).boundary ⊆ realSquareAnnulus x r R ∧
    SignedAgreementCircuit (normalizedHeight ω) sign γ ∧
    x ∈ boundedComplementInterior (signedCircuitPolygon γ hγ)}

/-- A fixed signed circuit depends on only its list of normalized heights. -/
private lemma heightLocallyPersistent_realizationSignedCircuit
    (κ : ℤ) (γ : List Lattice) :
    HeightLocallyPersistent
      (fun ω => SignedAgreementCircuit (normalizedHeight ω) κ γ) := by
  intro ω hC
  refine ⟨γ.toFinset, ?_⟩
  intro η hη
  have hheight (z : Lattice) (hz : z ∈ γ) :
      normalizedHeight η z = normalizedHeight ω z :=
    hη z (List.mem_toFinset.mpr hz)
  have hspin (z : Lattice) (hz : z ∈ γ) :
      evenSpin (normalizedHeight η) z = evenSpin (normalizedHeight ω) z := by
    simp only [evenSpin]
    rw [hheight z hz]
  rcases hC with ⟨⟨hvertices, hchain⟩, hhead, hnodup, hlength⟩
  refine ⟨⟨?_, ?_⟩, hhead, hnodup, hlength⟩
  · rw [List.forall_iff_forall_mem] at hvertices ⊢
    intro z hz
    exact ⟨(hvertices z hz).1, (hspin z hz).trans (hvertices z hz).2⟩
  · apply hchain.imp_of_mem_imp
    intro u v hu hv huv
    exact ⟨huv.1, huv.2.1, (hspin u hu).trans (huv.2.2.trans (hspin v hv).symm)⟩

private lemma measurableSet_realizationSignedCircuit (κ : ℤ) (γ : List Lattice) :
    MeasurableSet {ω : Environment |
      SignedAgreementCircuit (normalizedHeight ω) κ γ} :=
  measurableSet_of_heightLocallyPersistent
    (heightLocallyPersistent_realizationSignedCircuit κ γ)

private lemma actualRealAnnularSignedCircuitEvent_eq_iUnion
    (x : ℝ × ℝ) (r R : ℝ) (sign : ℤ) :
    actualRealAnnularSignedCircuitEvent x r R sign =
      ⋃ (γ : List Lattice) (hγ : 5 ≤ γ.length),
        fixedActualRealAnnularSignedCircuitEvent x r R sign γ hγ := by
  ext ω
  simp only [actualRealAnnularSignedCircuitEvent, fixedActualRealAnnularSignedCircuitEvent,
    Set.mem_ofPred_eq, Set.mem_iUnion]

private lemma measurableSet_fixedActualRealAnnularSignedCircuitEvent
    (x : ℝ × ℝ) (r R : ℝ) (sign : ℤ) (γ : List Lattice) (hγ : 5 ≤ γ.length) :
    MeasurableSet (fixedActualRealAnnularSignedCircuitEvent x r R sign γ hγ) := by
  let P : Prop := (signedCircuitPolygon γ hγ).boundary ⊆ realSquareAnnulus x r R ∧
    x ∈ boundedComplementInterior (signedCircuitPolygon γ hγ)
  have hset : fixedActualRealAnnularSignedCircuitEvent x r R sign γ hγ =
      if P then {ω : Environment | SignedAgreementCircuit (normalizedHeight ω) sign γ}
      else ∅ := by
    by_cases hP : P
    · ext ω
      simp only [fixedActualRealAnnularSignedCircuitEvent, Set.mem_ofPred_eq, if_pos hP]
      constructor
      · rintro ⟨_, hC, _⟩
        exact hC
      · intro hC
        exact ⟨hP.1, hC, hP.2⟩
    · ext ω
      simp only [fixedActualRealAnnularSignedCircuitEvent, Set.mem_ofPred_eq, if_neg hP,
        Set.mem_empty_iff_false]
      constructor
      · rintro ⟨hbound, _, hinside⟩
        exact hP ⟨hbound, hinside⟩
      · exact False.elim
  rw [hset]
  split_ifs
  · exact measurableSet_realizationSignedCircuit sign γ
  · exact MeasurableSet.empty

/-- The real source event is Borel in the actual arrow-cylinder sigma algebra. -/
theorem measurableSet_actualRealAnnularSignedCircuitEvent
    (x : ℝ × ℝ) (r R : ℝ) (sign : ℤ) :
    MeasurableSet (actualRealAnnularSignedCircuitEvent x r R sign) := by
  rw [actualRealAnnularSignedCircuitEvent_eq_iUnion]
  exact MeasurableSet.iUnion fun γ => MeasurableSet.iUnion fun hγ =>
    measurableSet_fixedActualRealAnnularSignedCircuitEvent x r R sign γ hγ

/-- Exterior normalized selected spins outside the source's real square. -/
def realExteriorSelectedSpinField (x : ℝ × ℝ) (B : ℝ) (ω : Environment) :
    Lattice → ℤ :=
  fun z => if EvenFace z ∧ Pick.toReal z ∉ realSquareClosedBall x B then
    evenSpin (normalizedHeight ω) z else 0

/-- The sigma field generated by those exterior spins. -/
@[instance_reducible] def realExteriorSelectedSpinSigma (x : ℝ × ℝ) (B : ℝ) :
    MeasurableSpace Environment :=
  MeasurableSpace.comap (realExteriorSelectedSpinField x B) inferInstance

lemma measurable_realExteriorSelectedSpinField (x : ℝ × ℝ) (B : ℝ) :
    Measurable (realExteriorSelectedSpinField x B) := by
  apply measurable_pi_lambda
  intro z
  unfold realExteriorSelectedSpinField
  split_ifs
  · exact measurable_evenSpin_normalizedHeight z
  · exact measurable_const

lemma realExteriorSelectedSpinSigma_le (x : ℝ × ℝ) (B : ℝ) :
    realExteriorSelectedSpinSigma x B ≤ (inferInstance : MeasurableSpace Environment) :=
  (measurable_realExteriorSelectedSpinField x B).comap_le

/-- Named external source record: the normalized full-plane specialization of
DKKLM's conditional estimate, retaining real radii and both source signs.
This is stronger than the unproved unpinned-to-normalized transfer and is not
asserted as a native theorem here. -/
structure NormalizedRealAnnulusCircuitSource (D : StationaryModel) where
  mass : ℝ≥0∞
  mass_pos : 0 < mass
  circuit_conditional_mass_ge :
    ∀ (x : ℝ × ℝ) (r : ℝ), 4 ≤ r →
      ∀ (sign : ℤ), sign = 1 ∨ sign = -1 →
      ∀ E : Set Environment, MeasurableSet[realExteriorSelectedSpinSigma x (2 * r)] E →
        0 < D.π E →
        mass ≤ D.π (E ∩ actualRealAnnularSignedCircuitEvent x r (2 * r) sign) / D.π E

namespace NormalizedRealAnnulusCircuitSource

variable {D : StationaryModel}

/-- Multiplication by `π E` turns the native conditional bound into an
intersection bound.  The separate null branch is essential: no conditional
probability or positive exterior mass is assumed. -/
theorem circuit_intersection_mass_le (S : NormalizedRealAnnulusCircuitSource D)
    (x : ℝ × ℝ) (r : ℝ) (hr : 4 ≤ r) (sign : ℤ) (hsign : sign = 1 ∨ sign = -1)
    (E : Set Environment) (hE : MeasurableSet[realExteriorSelectedSpinSigma x (2 * r)] E) :
    S.mass * D.π E ≤ D.π (E ∩ actualRealAnnularSignedCircuitEvent x r (2 * r) sign) := by
  by_cases hzero : D.π E = 0
  · simp [hzero]
  · have hpos : 0 < D.π E := (pos_iff_ne_zero).mpr hzero
    exact ENNReal.mul_le_of_le_div
      (S.circuit_conditional_mass_ge x r hr sign hsign E hE hpos)

end NormalizedRealAnnulusCircuitSource

/-- The natural selected-face radius casts to the source `ℓ∞` radius. -/
lemma cast_latticeRadius (seed z : Lattice) :
    (latticeRadius seed z : ℝ) =
      max |(z.1 : ℝ) - (seed.1 : ℝ)| |(z.2 : ℝ) - (seed.2 : ℝ)| := by
  rw [latticeRadius, Nat.cast_max]
  congr 1
  · rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]
    simp only [Nat.cast_natAbs]
    norm_cast
  · rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]
    simp only [Nat.cast_natAbs]
    norm_cast

/-- Exact `ℓ∞` conversion at a lattice point. -/
lemma toReal_mem_realSquareAnnulus_iff {seed z : Lattice} {r R : ℝ} :
    Pick.toReal z ∈ realSquareAnnulus (Pick.toReal seed) r R ↔
      r < (latticeRadius seed z : ℝ) ∧ (latticeRadius seed z : ℝ) ≤ R := by
  change r < max |(z.1 : ℝ) - (seed.1 : ℝ)| |(z.2 : ℝ) - (seed.2 : ℝ)| ∧
    max |(z.1 : ℝ) - (seed.1 : ℝ)| |(z.2 : ℝ) - (seed.2 : ℝ)| ≤ R ↔ _
  rw [← cast_latticeRadius]

/-- The native box membership is the natural-radius inequality. -/
lemma mem_centeredFaceBox_iff_latticeRadius_le_realization
    {seed z : Lattice} {B : ℕ} :
    z ∈ centeredFaceBox seed B ↔ latticeRadius seed z ≤ B := by
  refine ⟨?_, mem_centeredFaceBox_of_latticeRadius_le⟩
  intro h
  rw [mem_centeredFaceBox] at h
  have h₁ : |z.1 - seed.1| ≤ (B : ℤ) := abs_le.mpr ⟨h.1.1, h.1.2⟩
  have h₂ : |z.2 - seed.2| ≤ (B : ℤ) := abs_le.mpr ⟨h.2.1, h.2.2⟩
  rw [Int.abs_eq_natAbs] at h₁ h₂
  exact max_le (by exact_mod_cast h₁) (by exact_mod_cast h₂)

/-- On lattice points and natural radii the real closed square is exactly the
native centred face box. -/
lemma toReal_mem_realSquareClosedBall_nat_iff {seed z : Lattice} {B : ℕ} :
    Pick.toReal z ∈ realSquareClosedBall (Pick.toReal seed) (B : ℝ) ↔
      z ∈ centeredFaceBox seed B := by
  rw [mem_centeredFaceBox_iff_latticeRadius_le_realization]
  change max |(z.1 : ℝ) - (seed.1 : ℝ)| |(z.2 : ℝ) - (seed.2 : ℝ)| ≤ (B : ℝ) ↔ _
  rw [← cast_latticeRadius]
  exact_mod_cast Iff.rfl

/-- The real and established integer exterior fields coincide definitionally
up to the proved square/box identification. -/
theorem realExteriorSelectedSpinField_nat (seed : Lattice) (B : ℕ) :
    realExteriorSelectedSpinField (Pick.toReal seed) (B : ℝ) =
      exteriorSelectedSpinField seed B := by
  funext ω z
  simp only [realExteriorSelectedSpinField, exteriorSelectedSpinField,
    toReal_mem_realSquareClosedBall_nat_iff]

/-- Consequently their conditioning sigma fields are identical. -/
theorem realExteriorSelectedSpinSigma_nat (seed : Lattice) (B : ℕ) :
    realExteriorSelectedSpinSigma (Pick.toReal seed) (B : ℝ) =
      exteriorSelectedSpinSigma seed B := by
  rw [realExteriorSelectedSpinSigma, exteriorSelectedSpinSigma,
    realExteriorSelectedSpinField_nat]

/-- Specialize the actual real event to an integer centre and integer radii.
No radius, sign, polygon or enclosure data is changed. -/
theorem actualRealAnnularSignedCircuitEvent_nat_subset
    (seed : Lattice) (r R : ℕ) (sign : ℤ) :
    actualRealAnnularSignedCircuitEvent (Pick.toReal seed) (r : ℝ) (R : ℝ) sign ⊆
      actualAnnularSignedCircuitEvent seed r R sign := by
  rintro ω ⟨γ, hγ, hbound, C, hinside⟩
  have hann : CircuitInAnnulus seed r R γ := by
    apply List.forall_iff_forall_mem.mpr
    intro z hz
    have hzmem : Pick.toReal z ∈ (agreementCircuitPolygon C).boundary :=
      toReal_mem_agreementCircuitPolygon_boundary_of_mem C hz
    have hzreal : Pick.toReal z ∈ realSquareAnnulus (Pick.toReal seed) (r : ℝ) (R : ℝ) := by
      apply hbound
      simpa only [signedCircuitPolygon, agreementCircuitPolygon] using hzmem
    rw [toReal_mem_realSquareAnnulus_iff] at hzreal
    have hr : r < latticeRadius seed z := by exact_mod_cast hzreal.1
    have hR : latticeRadius seed z ≤ R := by exact_mod_cast hzreal.2
    exact ⟨mem_centeredFaceBox_of_latticeRadius_le hR, by omega⟩
  refine ⟨{ circuit := γ, ann := hann, signed := C, seed_inside := ?_ }⟩
  simpa only [signedCircuitPolygon, agreementCircuitPolygon] using hinside

/-- Construct the established actual interface from the named real-annulus
source record.  Neither the target record nor its positivity is an input. -/
noncomputable def toActualUniformDKKLMCircuitInput {D : StationaryModel}
    (S : NormalizedRealAnnulusCircuitSource D) :
    ActualUniformDKKLMCircuitInput D where
  mass := S.mass
  mass_pos := S.mass_pos
  circuit_intersection_mass_le := by
    intro seed r hr sign hsign E hE
    have hrreal : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hEreal : MeasurableSet[
        realExteriorSelectedSpinSigma (Pick.toReal seed) (2 * (r : ℝ))] E := by
      rw [show (2 * (r : ℝ)) = ((2 * r : ℕ) : ℝ) by norm_num,
        realExteriorSelectedSpinSigma_nat]
      exact hE
    have h := S.circuit_intersection_mass_le (Pick.toReal seed) (r : ℝ)
      hrreal sign hsign E hEreal
    apply h.trans
    apply measure_mono
    intro ω hω
    refine ⟨hω.1, ?_⟩
    have hreal : ω ∈ actualRealAnnularSignedCircuitEvent (Pick.toReal seed)
        (r : ℝ) (((2 * r : ℕ) : ℝ)) sign := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hω.2
    exact actualRealAnnularSignedCircuitEvent_nat_subset seed r (2 * r) sign hreal

/-- The constructed input is consumed by the accepted exact-count saturated
band theorem on the prescribed balanced full-plane square-ice law. -/
theorem balancedPlane_exists_dyadicScale_measure_positive_sourceCount_and_orderedCrossings
    (E : E1.BalancedPlaneLimit) (S : NormalizedRealAnnulusCircuitSource E.model)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω)
    (seed : Lattice) (k : ℕ) (hk : 7 ≤ k) :
    ∃ q : ℕ, q ∈ ratio128Levels k ∧ 32 ≤ dyadicScale q ∧
      0 < E.model.π {ω | 0 < sourceSameScaleCount (normalizedHeight ω) seed (dyadicScale q) ∧
        ∃ d : Fin 4, ∃ sign : ℤ, (sign = 1 ∨ sign = -1) ∧
          HasOrderedCrossings (normalizedHeight ω) seed (crossingN (dyadicScale q)) d sign
            (sourceSameScaleCount (normalizedHeight ω) seed (dyadicScale q))} :=
  O1PhysicalNesting.exists_dyadicScale_measure_positive_sourceCount_and_orderedCrossings
    (toActualUniformDKKLMCircuitInput S) hfinite seed k hk

end

end SquareIce.Analysis.O1ActualUniformDKKLMCircuitRealization
