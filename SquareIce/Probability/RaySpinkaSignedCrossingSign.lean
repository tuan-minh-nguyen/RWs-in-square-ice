import SquareIce.Probability.RaySpinkaAbsoluteCrossingSelection
import SquareIce.TorusLimit.FiniteExpectation

/-!
# Sign comparison for planar absolute crossings

DCHLRR (3.1) starts with
`P(|h| ≥ m crossing) ≤ 2 P(h ≥ m crossing)`.  This file proves that comparison
for the actual normalized uniform signed planar `Hom` law whenever `Bpos = ∅`
and the path relation satisfies the source step bound.  It also identifies the
left side with `signedAbsoluteProbability` from the crossing-selection module.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka

namespace SquareIce.RaySpinka.SignedCrossingSign

open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.AbsoluteCrossingSelection

noncomputable section

/-- Finite uniform configuration types are discrete measurable spaces. -/
noncomputable instance signedHomFintype {D : Set Lattice}
    (C : PlanarBoundaryData D) [Admissible C] : Fintype (SignedHom C) :=
  Fintype.ofFinite _

noncomputable instance signedHomMeasurableSpace {D : Set Lattice}
    (C : PlanarBoundaryData D) : MeasurableSpace (SignedHom C) := ⊤

instance signedHomMeasurableSingletonClass {D : Set Lattice}
    (C : PlanarBoundaryData D) : MeasurableSingletonClass (SignedHom C) :=
  ⟨fun _ => trivial⟩

/-- The actual normalized uniform signed planar law. -/
noncomputable def planarSignedUniformMeasure {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] : Measure (SignedHom C) :=
  (PMF.uniformOfFintype (SignedHom C)).toMeasure

instance planarSignedUniformMeasure_isProbability {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] :
    IsProbabilityMeasure (planarSignedUniformMeasure C) := by
  unfold planarSignedUniformMeasure
  infer_instance

/-- Global negation preserves the source homomorphism and parity conditions. -/
def planarHeightNeg {D : Set Lattice} (h : PlanarHeight D) : PlanarHeight D where
  val v := -h.1 v
  property := by
    constructor
    · intro v w hvw
      have hh := h.2.1 hvw
      change |(-h.1 v) - (-h.1 w)| = 1
      have heq : (-h.1 v) - (-h.1 w) = -(h.1 v - h.1 w) := by abel
      rw [heq, abs_neg]
      exact hh
    · intro v hv
      exact Even.neg (h.2.2 v hv)

/-- Negation of an admissible signed configuration in the absence of positively
wired boundary vertices. -/
def signedHomNeg {D : Set Lattice} (C : PlanarBoundaryData D)
    (hC : C.Bpos = ∅) (h : SignedHom C) : SignedHom C where
  val := planarHeightNeg h.1
  property := by
    intro v hv
    have hvS : v ∈ C.Bsym := by
      simpa [PlanarBoundaryData.boundary, hC] using hv
    change -h.1.1 v ∈ C.κ v
    exact C.neg_mem_κ hvS (h.2 v hv)

/-- Height flip is an involutive equivalence of the actual signed Hom space. -/
def signedHomNegEquiv {D : Set Lattice} (C : PlanarBoundaryData D)
    (hC : C.Bpos = ∅) : SignedHom C ≃ SignedHom C where
  toFun := signedHomNeg C hC
  invFun := signedHomNeg C hC
  left_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    simp [signedHomNeg, planarHeightNeg]
  right_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    simp [signedHomNeg, planarHeightNeg]

/-- Uniform counting measure is exactly flip invariant. -/
theorem map_planarSignedUniformMeasure_neg {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (hC : C.Bpos = ∅) :
    Measure.map (signedHomNegEquiv C hC) (planarSignedUniformMeasure C) =
      planarSignedUniformMeasure C := by
  exact TorusLimit.uniformPmfMeasure_map_equiv (signedHomNegEquiv C hC)

/-- Uniform-measure probabilities as the same normalized indicator sums used
for the signed/absolute law identity. -/
theorem planarSignedUniformMeasure_real {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (E : Set (SignedHom C)) :
    (planarSignedUniformMeasure C).real E =
      (∑ h : SignedHom C, eventIndicator E h) / (Fintype.card (SignedHom C) : ℝ) := by
  unfold planarSignedUniformMeasure
  rw [← integral_indicator_one (s := E) MeasurableSet.of_discrete]
  rw [TorusLimit.integral_uniformPmfMeasure]
  congr 1

/-- The root sign mechanism specialized to the actual planar uniform law.
The relation and its strict increment bound are kept explicit, allowing both
ordinary and the source's diagonal crossing relations. -/
theorem signedAbsCrossing_measureReal_le_two_mul_pos {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (hC : C.Bpos = ∅)
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) (hm : 0 < m)
    (hstep : ∀ (x : SignedHom C) {u v}, r u v →
      |x.1.1 u - x.1.1 v| < 2 * m) :
    (planarSignedUniformMeasure C).real
        (absCrossingEvent S A B r (fun h v => h.1.1 v) m) ≤
      2 * (planarSignedUniformMeasure C).real
        (posCrossingEvent S A B r (fun h v => h.1.1 v) m) := by
  apply absCrossing_measureReal_le_two_mul_pos
    (planarSignedUniformMeasure C) S A B r (fun h v => h.1.1 v)
    (signedHomNegEquiv C hC) m hm
  · intro x z
    rfl
  · exact Measurable.of_discrete
  · exact MeasurableSet.of_discrete
  · exact map_planarSignedUniformMeasure_neg C hC
  · exact hstep

/-- Absolute crossings of signed heights are exactly the preimage of the
same genuine crossing on the exterior absolute profile. -/
lemma absCrossingEvent_eq_preimage_profileCrossingEvent {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C]
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) :
    absCrossingEvent S A B r (fun (h : SignedHom C) (v : D) => h.1.1 v) m =
      (absoluteOfSignedHom C) ⁻¹' profileCrossingEvent C S A B r m := by
  ext h
  rfl

/-- The uniform-measure absolute-crossing probability equals the event-level
pushforward probability used in the selection and FKG estimates. -/
theorem planarSignedUniformMeasure_real_abs {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C]
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) :
    (planarSignedUniformMeasure C).real
        (absCrossingEvent S A B r (fun h v => h.1.1 v) m) =
      signedAbsoluteProbability C (profileCrossingEvent C S A B r m) := by
  rw [planarSignedUniformMeasure_real, absCrossingEvent_eq_preimage_profileCrossingEvent]
  rfl

/-- **DCHLRR (3.1), sign half on the actual planar law.**  The absolute profile
crossing probability is at most twice the positive signed-crossing probability,
with no disjointness or independence assertion. -/
theorem signedAbsoluteProbability_le_two_mul_pos {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (hC : C.Bpos = ∅)
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) (hm : 0 < m)
    (hstep : ∀ (x : SignedHom C) {u v}, r u v →
      |x.1.1 u - x.1.1 v| < 2 * m) :
    signedAbsoluteProbability C (profileCrossingEvent C S A B r m) ≤
      2 * (planarSignedUniformMeasure C).real
        (posCrossingEvent S A B r (fun h v => h.1.1 v) m) := by
  rw [← planarSignedUniformMeasure_real_abs]
  exact signedAbsCrossing_measureReal_le_two_mul_pos C hC S A B r m hm hstep

end
end SquareIce.RaySpinka.SignedCrossingSign
