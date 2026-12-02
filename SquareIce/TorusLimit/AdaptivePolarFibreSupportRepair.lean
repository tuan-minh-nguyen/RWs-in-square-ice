import SquareIce.TorusLimit.AdaptivePolarFibre

set_option warningAsError true

/-!
# Support-aware protective numerators on adaptive polar fibres

A full polar exterior fibre contains off-support auxiliary states at square
ice.  The canonical lift from the environment carrier, on the other hand, is
contained in the support.  Consequently the event identifications consumed by
`zeroWindingExterior_blocking_of_partialNegativeCircuit_fibre` must be made
after intersecting the geometric events with the actual support.

This file proves that support-aware form.  The circuit lower bound, positive
conditioning mass and geometric boundary hypotheses are unchanged.  The only
change is to the two event identities: their geometric side is intersected
with `(zeroWindingPMF L 1 le_rfl).support`.  No highest-path construction or
uniform circuit estimate is asserted here.
-/

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportRepair

open SquareIce.TorusLimit
open SquareIce.TorusLimit.DKKLMAuxiliary
open InfiniteVolume
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Intersecting an event with the support does not change its PMF measure.
This simple lemma is stated separately because both protective numerators
need it, in opposite rewriting directions. -/
theorem measureReal_inter_support_eq {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : PMF α) (A : Set α) :
    μ.toMeasure.real (A ∩ μ.support) = μ.toMeasure.real A := by
  have hsupport : μ.toOuterMeasure A = μ.toOuterMeasure (A ∩ μ.support) := by
    apply μ.toOuterMeasure_apply_eq_of_inter_support_eq
    rw [Set.inter_assoc, Set.inter_self]
  rw [Measure.real, Measure.real,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.toFinite _).measurableSet,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.toFinite _).measurableSet,
    ← hsupport]

/-- The two measures on opposite sides of an event identity are unchanged when
one side is intersected with the support of the sampling PMF. -/
theorem measureReal_eq_of_support_inter_eq {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : PMF α) (A B : Set α)
    (h : A ∩ μ.support = B) :
    μ.toMeasure.real A = μ.toMeasure.real B := by
  rw [← measureReal_inter_support_eq μ A, h]

/-- Support-aware form of the partial-negative-circuit protective numerator.
The hypotheses `hconditioning` and `hprotective` are genuine support-restricted
identifications with the canonical environment lift.  In particular, neither
an off-support full-fibre state nor an auxiliary-edge flip can be used to
satisfy them. -/
theorem zeroWindingExterior_blocking_of_partialNegativeCircuit_support
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L} {γ : List Lattice}
    (hL : Even L) (hD : InteriorInFundamentalSquare D)
    (G : CircuitBoundaryGeometry D γ) (seed : Lattice) (r R : ℕ)
    (S J : Set (Vertex L))
    (hS : ∀ q ∈ S, D.InsideSquare q ∨ D.CrossingSquare q)
    (hJ : ∀ (q : Vertex L) (u v : Lattice), u ∈ centeredFaceBox seed R →
      v ∈ centeredFaceBox seed R → ObservationEdge q u v → q ∉ J →
        D.InsideSquare q ∨ D.CrossingSquare q)
    (g : Bool) (ω : ZeroWindingEnvironment L)
    (O E P : Set (ZeroWindingEnvironment L)) (δ : ℝ≥0) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let Q := positiveBoundaryPreimage (L := L) γ
    let U := negativeCircuitPreimage D seed r R
    let V := partialNegativeCircuitPreimage seed r R J
    let B := negativeBoundaryPreimage S
    let F := polarExteriorFibre D (squareIceAuxiliaryState (ω, g))
    (δ : ℝ≥0∞) ≤ p (Q ∩ U) / p Q →
      0 < p (Q ∩ (B ∩ F)) →
      (Q ∩ (B ∩ F)) ∩ (zeroWindingPMF L 1 le_rfl).support =
          F ∩ lift g (O ∩ E) →
      (Q ∩ ((V ∩ B) ∩ F)) ∩ (zeroWindingPMF L 1 le_rfl).support =
          F ∩ lift g P →
        (δ : ℝ) *
            (zeroWindingExteriorConditionalLaw L {x | D.Inside x} ω).toMeasure.real
              (O ∩ E) ≤
          (zeroWindingExteriorConditionalLaw L {x | D.Inside x} ω).toMeasure.real P := by
  dsimp only
  intro hcircuit hpos hconditioning hprotective
  apply (zeroWindingExterior_blocking_iff_squareIcePolar
    D g ω O E P (δ : ℝ)).mpr
  have h :=
    zeroWindingPMF_one_partialNegativeCircuit_fibre_mul_le_of_homogeneous_bound
      hL hD G seed r R S J hS hJ (squareIceAuxiliaryState (ω, g)) δ hcircuit hpos
  have hconditioning' :=
    measureReal_eq_of_support_inter_eq (zeroWindingPMF L 1 le_rfl)
      (positiveBoundaryPreimage γ ∩
        (negativeBoundaryPreimage S ∩
          polarExteriorFibre D (squareIceAuxiliaryState (ω, g))))
      (polarExteriorFibre D (squareIceAuxiliaryState (ω, g)) ∩
        lift g (O ∩ E)) hconditioning
  have hprotective' :=
    measureReal_eq_of_support_inter_eq (zeroWindingPMF L 1 le_rfl)
      (positiveBoundaryPreimage γ ∩
        ((partialNegativeCircuitPreimage seed r R J ∩ negativeBoundaryPreimage S) ∩
          polarExteriorFibre D (squareIceAuxiliaryState (ω, g))))
      (polarExteriorFibre D (squareIceAuxiliaryState (ω, g)) ∩
        lift g P) hprotective
  rwa [← hconditioning', ← hprotective']

/-- If a raw geometric conditioning event has an off-support member, it cannot
be identified with an intersection of its fibre and a canonical environment
lift.  This is the exact obstruction to strengthening the support-restricted
hypotheses above back to raw set equalities. -/
theorem raw_conditioning_ne_fibre_inter_lift_of_offSupport
    [Nonempty (ZeroWindingEnvironment L)] {D : PolarDomain L}
    {a b : ZeroWindingState L} (g : Bool)
    (A : Set (ZeroWindingEnvironment L))
    (C : Set (ZeroWindingState L))
    (hb : b ∈ C) (hbnot : b ∉ (zeroWindingPMF L 1 le_rfl).support) :
    C ≠ polarExteriorFibre D a ∩ lift g A := by
  intro heq
  have hb' : b ∈ polarExteriorFibre D a ∩ lift g A := by
    rw [← heq]
    exact hb
  obtain ⟨η, hη, rfl⟩ := hb'.2
  apply hbnot
  rw [PMF.mem_support_iff, zeroWindingPMF_one_apply,
    if_pos (show (squareIceAuxiliaryState (η, g)).2 =
      evenAgreements (squareIceAuxiliaryState (η, g)).1.1.1 from rfl)]
  exact ENNReal.inv_ne_zero.mpr
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _))

end

end SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportRepair
