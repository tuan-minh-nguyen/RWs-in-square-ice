import SquareIce.TorusLimit.DKKLMCrossingScarObstruction
import SquareIce.TorusLimit.ProtectiveFiniteFibre

set_option warningAsError true

/-!
# Concrete nonvacuity for the crossing-scar obstruction

The period-32 protective fibre has a genuine outer contour. This client
certifies one actual crossing square of that contour by Jordan-interior
winding computations, then applies the general incompatibility on the literal
normalized both-zero law and on the actual full exterior fibre. The positive
contour event itself is already known to have positive mass. Thus the
obstruction is not vacuous geometry, while the scarred denominator is proved
to vanish.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.CrossingScarObstruction.Client

open InfiniteVolume DKKLMPolarExplored ProjectedSignedLaw OddSpinCompletion
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.CrossingScarObstruction

/-- Reindex a finite `ZMod` sum by `Fin`, for the explicit winding checks. -/
lemma client_sum_zmod_eq_sum_fin (n : ℕ) [NeZero n] (f : ZMod n → ℤ) :
    (∑ j, f j) = ∑ i : Fin n, f (ZMod.finEquiv n i) :=
  (Equiv.sum_comp (ZMod.finEquiv n).toEquiv f).symm

/-- The explicit square whose even diagonal is the first contour edge. -/
def finiteCrossingSquare : Vertex 32 := vertexMod 32 (27, 16)

lemma finiteCrossingSquare_rep :
    vertexRep 32 finiteCrossingSquare = (27, 16) := by
  exact vertexRep_vertexMod_of_coords 32 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The odd-diagonal point `(27,16)` is strictly inside the outer Jordan
contour. The certificate uses its winding number, not a box estimate. -/
lemma finiteScar_odd_fst_inside : outerDomain.Inside (27, 16) := by
  change Pick.toReal (vertexRep 32 (vertexMod 32 (27, 16))) ∈
    boundedComplementInterior (agreementCircuitPolygon outerCircuit_flatOdd)
  rw [vertexRep_vertexMod_of_coords 32 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [mem_boundedComplementInterior_iff_winding _ (agreementCircuitPolygon_isSimple _)]
  rw [← outerPolygon_eq_circuit]
  constructor
  · apply Pick.not_mem_boundary_of_crossZ_ne
    intro j
    unfold outerPolygon
    dsimp only
    fin_cases j <;> decide
  · rw [Pick.winding_toReal_eq, client_sum_zmod_eq_sum_fin]
    unfold outerPolygon
    dsimp only
    decide

/-- The other odd-diagonal point `(28,17)` has winding zero, hence is not in
the strict interior of the outer contour. -/
lemma finiteScar_odd_snd_not_inside : ¬ outerDomain.Inside (28, 17) := by
  change ¬ Pick.toReal (vertexRep 32 (vertexMod 32 (28, 17))) ∈
    boundedComplementInterior (agreementCircuitPolygon outerCircuit_flatOdd)
  rw [vertexRep_vertexMod_of_coords 32 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [mem_boundedComplementInterior_iff_winding _ (agreementCircuitPolygon_isSimple _)]
  rw [← outerPolygon_eq_circuit]
  rintro ⟨-, hw⟩
  have hz : outerPolygon.winding (Pick.toReal (28, 17)) = 0 := by
    rw [Pick.winding_toReal_eq, client_sum_zmod_eq_sum_fin]
    unfold outerPolygon
    dsimp only
    decide
  exact hw hz

/-- The displayed square genuinely crosses the period-32 polar window. -/
lemma finiteCrossingSquare_crossing : outerDomain.CrossingSquare finiteCrossingSquare := by
  rw [PolarDomain.CrossingSquare, finiteCrossingSquare_rep]
  norm_num [oddDiagonal, EvenFace, Int.even_iff]
  exact iff_of_true finiteScar_odd_fst_inside finiteScar_odd_snd_not_inside

/-- The singleton scar set is nonempty and satisfies the existing adapter's
crossing-scar predicate. -/
lemma finiteScar_crossingBoundaryScars :
    CrossingBoundaryScars outerDomain {finiteCrossingSquare} := by
  intro q hq
  rw [Set.mem_singleton_iff] at hq
  subst q
  exact finiteCrossingSquare_crossing

lemma finiteScar_nonempty : ({finiteCrossingSquare} : Set (Vertex 32)).Nonempty :=
  Set.singleton_nonempty finiteCrossingSquare

/-- The actual full exterior fibre does not change the conclusion: the
scarred conditioning event is empty on the period-32 model. -/
theorem finiteScar_retained_conditioning_eq_empty :
    positiveBoundaryPreimage (L := 32) outerCircuit ∩
      (negativeBoundaryPreimage {finiteCrossingSquare} ∩
        polarExteriorFibre outerDomain finiteState) = ∅ := by
  exact retained_conditioning_eq_empty_of_nonempty (by decide)
    outerDomain_circuitBoundaryGeometry finiteScar_crossingBoundaryScars
    finiteScar_nonempty (polarExteriorFibre outerDomain finiteState)

/-- By contrast, the un-scarred positive contour event has strictly positive
mass on the same actual carrier. The existing positive full-fibre witness is
used without discarding its denominator. -/
theorem finite_positiveBoundary_mass_pos :
    0 < (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
      (positiveBoundaryPreimage outerCircuit) := by
  exact finite_exterior_fibre_conditioning_pos.trans_le
    (measure_mono Set.inter_subset_left)

/-- The normalized unit-weight both-zero law assigns zero mass to that exact
scarred fibre conditioning event. -/
theorem finiteScar_retained_conditioning_mass_zero :
    (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
      (positiveBoundaryPreimage outerCircuit ∩
        (negativeBoundaryPreimage {finiteCrossingSquare} ∩
          polarExteriorFibre outerDomain finiteState)) = 0 := by
  exact zeroWindingPMF_retained_conditioning_eq_zero_of_nonempty (by decide)
    outerDomain_circuitBoundaryGeometry finiteScar_crossingBoundaryScars
    finiteScar_nonempty 1 le_rfl (polarExteriorFibre outerDomain finiteState)

/-- In particular it is impossible to discharge the positive-denominator
premise for this nonempty scar on the actual retained fibre. -/
theorem finiteScar_not_retained_conditioning_pos :
    ¬ 0 < (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
      (positiveBoundaryPreimage outerCircuit ∩
        (negativeBoundaryPreimage {finiteCrossingSquare} ∩
          polarExteriorFibre outerDomain finiteState)) := by
  exact not_retained_conditioning_pos_of_nonempty (by decide)
    outerDomain_circuitBoundaryGeometry finiteScar_crossingBoundaryScars
    finiteScar_nonempty 1 le_rfl (polarExteriorFibre outerDomain finiteState)

end SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.CrossingScarObstruction.Client
