import SquareIce.TorusLimit.E8GeometricCircuitComparison
import SquareIce.TorusLimit.E8PlanarHeightFibre

/-!
# Canonical planar negative-circuit transport on a square-ice exterior fibre

This module exposes the pointwise formula for the height of a periodized
planar completion and identifies a geometric planar negative-circuit witness
with the actual auxiliary event.  The witness uses fundamental-square
representatives, so no equality between arbitrary translates is asserted.

The final theorem transports a *uniform counting lower bound* for those
planar witnesses to the literal `negativeCircuitPreimage` on the full exterior
fibre of the normalized both-zero-winding square-ice law.  It is only the
transport step: no positive or scale-uniform counting bound is supplied here.
-/

set_option warningAsError true

open scoped ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlanarCircuitTransport

open InfiniteVolume GeometricPartialCircuit SurroundingCircuitBridge DKKLMPolarExplored
open SquareIce.PartialCircuitBlocking

noncomputable section

variable {L : ℕ} [NeZero L]

/-- The actual normalized both-zero-winding auxiliary state attached to a
planar completion of the prescribed exterior. -/
noncomputable def completionState [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (f : PlanarHeightFibre D a) :
    ZeroWindingState L :=
  (planarHeightFibreEquiv_squareIceAuxiliaryFibre hD a f).1

/-- Every attached state lies in the prescribed full exterior fibre. -/
theorem completionState_mem_exteriorFibre [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (f : PlanarHeightFibre D a) :
    completionState hD a f ∈ polarExteriorFibre D (squareIceAuxiliaryState a) := by
  exact (planarHeightFibreEquiv_squareIceAuxiliaryFibre hD a f).2.1

/-- Every attached state is in the support of the actual square-ice law. -/
theorem completionState_mem_support [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (f : PlanarHeightFibre D a) :
    completionState hD a f ∈ (zeroWindingPMF L 1 le_rfl).support := by
  exact (planarHeightFibreEquiv_squareIceAuxiliaryFibre hD a f).2.2

/-- The periodized planar height is computed by evaluating the completion at
the representative in the fundamental square. -/
theorem twoGaugeHeight_planarHeightFibreEquiv
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (f : PlanarHeightFibre D a)
    (x : Lattice) :
    twoGaugeHeight (planarHeightFibreEquiv hD a f).1 x =
      f.1 (vertexRep L (vertexMod L x)) := by
  change (zeroWindingHeight (zeroWindingEnvironmentOfHeight L _)).1.1 x +
    twoGaugeOffset a.2 = _
  rw [zeroWindingHeight_environmentOfHeight]
  change f.1 (vertexRep L (vertexMod L x)) - twoGaugeOffset a.2 +
    twoGaugeOffset a.2 = _
  rw [sub_add_cancel]

/-- The same pointwise formula on the actual auxiliary completion state. -/
theorem twoGaugeHeight_completionState [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (f : PlanarHeightFibre D a)
    (x : Lattice) :
    twoGaugeHeight (completionState hD a f).1 x =
      f.1 (vertexRep L (vertexMod L x)) := by
  exact twoGaugeHeight_planarHeightFibreEquiv hD a f x

/-- Inclusion into the E8 carrier retains the literal zero-winding event,
not merely a quotient or renamed winding condition. -/
theorem includeZeroWinding_completionState_mem_zeroWindingEvent
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (f : PlanarHeightFibre D a) :
    includeZeroWinding (completionState hD a f) ∈ zeroWindingEvent L := by
  exact (completionState hD a f).1.1.2

/-- The completion map is injective. -/
theorem completionState_injective [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) :
    Function.Injective (completionState hD a) := by
  intro f g hfg
  apply (planarHeightFibreEquiv_squareIceAuxiliaryFibre hD a).injective
  exact Subtype.ext hfg

/-- Finite uniform planar width has no unexplained infinite-cardinality
normalization: the planar completion type is finite and nonempty. -/
theorem planarHeightFibre_finite_and_nonempty
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) :
    Finite (PlanarHeightFibre D a) ∧ Nonempty (PlanarHeightFibre D a) := by
  let base : ZeroWindingHeightFibre D a := ⟨a, fun _ _ => rfl⟩
  let e := planarHeightFibreEquiv hD a
  exact ⟨Finite.of_equiv _ e.symm, ⟨e.symm base⟩⟩

/-- Planar negative-circuit witnesses in canonical fundamental-square
representatives.  The centre-surrounding, annulus and interior conditions are
literal; no support-only or empty-circuit surrogate is used. -/
def planarNegativeCircuitWitnessEvent {D : PolarDomain L}
    (a : ZeroWindingEnvironment L × Bool) (seed : Lattice) (r R : ℕ) :
    Set (PlanarHeightFibre D a) :=
  {f | ∃ γ : List Lattice, ∃ hγ : 5 ≤ γ.length,
    SignedAgreementCircuit f.1 (-1) γ ∧
    CircuitInAnnulus seed r R γ ∧
    (∀ z ∈ γ, D.Inside z) ∧
    (∀ z ∈ γ, vertexRep L (vertexMod L z) = z) ∧
    Pick.toReal seed ∈ boundedComplementInterior (signedCircuitPolygon γ hγ)}

/-- A canonical planar negative circuit is a literal negative agreement
circuit of the attached actual both-zero-winding state. -/
theorem completionState_mem_surroundingNegativeAnnularCircuitEvent
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (seed : Lattice) (r R : ℕ)
    {f : PlanarHeightFibre D a}
    (hf : f ∈ planarNegativeCircuitWitnessEvent (D := D) a seed r R) :
    completionState hD a f ∈
      surroundingNegativeAnnularCircuitEvent D seed r R := by
  rcases hf with ⟨γ, hγ, C, hann, hinside, hrep, hroot⟩
  refine ⟨γ, hγ, ?_, hann, hinside, hroot⟩
  apply (signedAgreementCircuit_congr_of_evenSpin (h := f.1) ?_).mp C
  intro z hz _he
  have hfg : f.1 z = twoGaugeHeight (completionState hD a f).1 z :=
    (congrArg (fun x => f.1 x) (hrep z hz).symm).trans
      (twoGaugeHeight_completionState hD a f z).symm
  unfold evenSpin
  rw [hfg]

/-- In particular, the canonical planar witness is in the actual auxiliary
negative open-circuit event, with its full exterior retained. -/
theorem completionState_mem_negativeCircuitPreimage
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L)
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (seed : Lattice) (r R : ℕ)
    {f : PlanarHeightFibre D a}
    (hf : f ∈ planarNegativeCircuitWitnessEvent (D := D) a seed r R) :
    completionState hD a f ∈ negativeCircuitPreimage D seed r R := by
  apply (negativeCircuitPreimage_iff_surroundingAgreementEvent_on_support
    hL D seed r R (completionState_mem_support hD a f)).mpr
  exact completionState_mem_surroundingNegativeAnnularCircuitEvent hD a seed r R hf

/-- The image of the planar witness event is contained in the intersection of
the actual negative circuit and the prescribed full exterior fibre. -/
theorem completionState_image_negativeCircuitWitness_subset
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L)
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (seed : Lattice) (r R : ℕ) :
    completionState hD a '' planarNegativeCircuitWitnessEvent (D := D) a seed r R ⊆
      negativeCircuitPreimage D seed r R ∩
        polarExteriorFibre D (squareIceAuxiliaryState a) := by
  rintro b ⟨f, hf, rfl⟩
  exact ⟨completionState_mem_negativeCircuitPreimage hL hD a seed r R hf,
    completionState_mem_exteriorFibre hD a f⟩

/-- **Exact counting-to-square-ice transport.**  If `δ` is a uniform lower
bound for the fraction of planar height completions carrying the canonical
negative-circuit witness, then `δ` also lower-bounds the actual conditional
square-ice probability of `negativeCircuitPreimage` on the full exterior
fibre.  The literal both-zero-winding carrier is used throughout.

This theorem does not prove the required DCKMO/high-height or
intermediate-level counting bound; that probabilistic input remains the
statistical obligation described in the accompanying scope note. -/
theorem zeroWindingPMF_one_exteriorFibre_negativeCircuit_lower_bound_of_counting
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L)
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (seed : Lattice) (r R : ℕ)
    (δ : ℝ≥0∞)
    (hδ : δ * (Nat.card (PlanarHeightFibre D a) : ℝ≥0∞) ≤
      (Nat.card (planarNegativeCircuitWitnessEvent (D := D) a seed r R) : ℝ≥0∞)) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let F := polarExteriorFibre D (squareIceAuxiliaryState a)
    δ ≤ p (negativeCircuitPreimage D seed r R ∩ F) / p F := by
  dsimp only
  let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
  let F := polarExteriorFibre D (squareIceAuxiliaryState a)
  let A := planarNegativeCircuitWitnessEvent (D := D) a seed r R
  let ψ := completionState hD a
  let _ : Nonempty (PlanarHeightFibre D a) :=
    (planarHeightFibre_finite_and_nonempty hD a).2
  let _ : Finite (PlanarHeightFibre D a) :=
    (planarHeightFibre_finite_and_nonempty hD a).1
  have hcard_pos : 0 < Nat.card (PlanarHeightFibre D a) := Nat.card_pos
  have hcard_zero : (Nat.card (PlanarHeightFibre D a) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hcard_pos.ne'
  have hcard_top : (Nat.card (PlanarHeightFibre D a) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.natCast_ne_top _
  have hcount : δ ≤
      (Nat.card A : ℝ≥0∞) / (Nat.card (PlanarHeightFibre D a) : ℝ≥0∞) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hcard_zero) (Or.inl hcard_top)).mpr hδ
  have hprob := zeroWindingPMF_one_exteriorFibre_planar_probability hD a A
  change p (ψ '' A) / p F =
    (Nat.card A : ℝ≥0∞) / (Nat.card (PlanarHeightFibre D a) : ℝ≥0∞) at hprob
  calc
    δ ≤ (Nat.card A : ℝ≥0∞) /
        (Nat.card (PlanarHeightFibre D a) : ℝ≥0∞) := hcount
    _ = p (ψ '' A) / p F := hprob.symm
    _ ≤ p (negativeCircuitPreimage D seed r R ∩ F) / p F := by
      apply ENNReal.div_le_div_right _ _
      exact measure_mono (completionState_image_negativeCircuitWitness_subset
        hL hD a seed r R)

end

end SquareIce.TorusLimit.DKKLMAuxiliary.PlanarCircuitTransport
