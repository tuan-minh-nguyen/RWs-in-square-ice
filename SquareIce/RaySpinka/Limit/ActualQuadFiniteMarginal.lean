import SquareIce.RaySpinka.Limit.QuadMaxEntropy

set_option warningAsError true
set_option autoImplicit false

/-!
# Exact finite marginals of a fixed-phase four-source reflected law

The one-source signed observation law is identified here with an actual finite
marginal of the four-source `ProperColoring` law at a prescribed phase.  On a
strict cell, the three sources in the other parity cells integrate out exactly.
There is no limiting, stationarity, maximal-entropy, or local-mixing premise.
The theorem is a finite-volume identity; it does not by itself identify a
phase-averaged limit with the intended maximal-entropy plane law.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.TorusLimit SquareIce.TorusLimit.M7
open SquareIce.RaySpinka SquareIce.RaySpinka.QuadReflectedAlternating
open SquareIce.RaySpinka.QuadMaxEntropy

namespace SquareIce.RaySpinka.ActualQuadFiniteMarginal

open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.AlternatingBoundaryCount

noncomputable section

local instance sourceMeasurableSpace (M : ℕ) :
    MeasurableSpace (AlternatingSource M) := ⊤

local instance sourceMeasurableSingletonClass (M : ℕ) :
    MeasurableSingletonClass (AlternatingSource M) := inferInstance

local instance sourceNonempty (M : ℕ) : Nonempty (AlternatingSource M) :=
  squareLatticeColoringNonempty (positiveSquare M) (by decide : (0 : ZMod 3) ≠ 1)

/-- Selecting one parity cell from the uniform four-source family gives exactly
the uniform one-source law.  The fibre cardinal identity is explicit, so this
is not an independence assumption. -/
theorem quadUniformSourcePMF_map_cell (M : ℕ) (cell : QuadCell) :
    (PMF.uniformOfFintype (QuadSources M)).map (fun f => f cell) =
      PMF.uniformOfFintype (AlternatingSource M) := by
  classical
  ext c
  calc
    ((PMF.uniformOfFintype (QuadSources M)).map (fun f => f cell)) c =
        (Measure.map (fun f : QuadSources M => f cell)
          (PMF.uniformOfFintype (QuadSources M)).toMeasure) {c} := by
      rw [PMF.toMeasure_map _ _ (measurable_of_finite _),
        PMF.toMeasure_apply_singleton _ c (measurableSet_singleton c)]
    _ = (PMF.uniformOfFintype (QuadSources M)).toMeasure
          ((fun f : QuadSources M => f cell) ⁻¹' {c}) :=
      Measure.map_apply (measurable_of_finite _) (measurableSet_singleton c)
    _ = (Fintype.card {f : QuadSources M // f cell = c} : ℝ≥0∞) /
          Fintype.card (QuadSources M) := by
      have h := PMF.toMeasure_uniformOfFintype_apply
        ((fun f : QuadSources M => f cell) ⁻¹' {c})
        ((measurableSet_singleton c).preimage (measurable_of_finite _))
      have hset : (fun f : QuadSources M => f cell) ⁻¹' {c} =
          {f | f cell = c} := by
        ext f
        simp
      rwa [hset] at h
    _ = (PMF.uniformOfFintype (AlternatingSource M)) c := by
      rw [PMF.uniformOfFintype_apply]
      have hfiber := card_fiber_funSplitAt (β := AlternatingSource M)
        cell (fun x => x) c
      have hother : Fintype.card {j : QuadCell // j ≠ cell} = 3 := by
        fin_cases cell <;> decide
      have htotal : Fintype.card (QuadSources M) =
          (Fintype.card (AlternatingSource M)) ^ 4 := by
        rw [card_quadSources, ← card_alternatingSource]
      simp only [Fintype.card_subtype_eq, one_mul] at hfiber
      rw [hother] at hfiber
      rw [hfiber, htotal]
      have hA : (Fintype.card (AlternatingSource M) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos :
          0 < Fintype.card (AlternatingSource M)))
      rw [show (Fintype.card (AlternatingSource M)) ^ 4 =
        (Fintype.card (AlternatingSource M)) ^ 3 * Fintype.card (AlternatingSource M) by ring]
      push_cast
      have hA3 : (Fintype.card (AlternatingSource M) : ℝ≥0∞) ^ 3 ≠ 0 :=
        pow_ne_zero _ hA
      calc
        (Fintype.card (AlternatingSource M) : ℝ≥0∞) ^ 3 /
            ((Fintype.card (AlternatingSource M) : ℝ≥0∞) ^ 3 *
              Fintype.card (AlternatingSource M)) =
            ((Fintype.card (AlternatingSource M) : ℝ≥0∞) ^ 3 * 1) /
            ((Fintype.card (AlternatingSource M) : ℝ≥0∞) ^ 3 *
              Fintype.card (AlternatingSource M)) := by rw [mul_one]
        _ = 1 / (Fintype.card (AlternatingSource M) : ℝ≥0∞) :=
          ENNReal.mul_div_mul_left _ _ hA3 (by finiteness)
        _ = (Fintype.card (AlternatingSource M) : ℝ≥0∞)⁻¹ := one_div _

/-- Probability-measure form of the exact selected-source marginal. -/
theorem quadUniformSource_map_cell (M : ℕ) (cell : QuadCell) :
    (quadUniformSource M).map
      (measurable_of_finite (fun f : QuadSources M => f cell)).aemeasurable =
        alternatingSourceProbability M := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun f : QuadSources M => f cell)
    (PMF.uniformOfFintype (QuadSources M)).toMeasure =
      (PMF.uniformOfFintype (AlternatingSource M)).toMeasure
  rw [PMF.toMeasure_map _ _ (measurable_of_finite _), quadUniformSourcePMF_map_cell]

/-- The four-source reflected law with the torus phase fixed, still on the
actual full-plane proper-colouring carrier. -/
noncomputable def fixedPhaseQuadReflectedLaw (M : ℕ) (hM : 0 < M)
    (p : Vertex (2 * M)) : ProbabilityMeasure ProperColoring :=
  (quadUniformSource M).map
    (measurable_of_finite
      (fun f : QuadSources M => quadPhaseMap M hM (f, p))).aemeasurable

/-- Observation of a proper colouring on the signed coordinates after undoing
the cell's axis reflections. -/
def signedCellBoxObservation (N : ℕ) (i j : ℤ) (c : ProperColoring) :
    signedBox N (cellSign i) (cellSign j) → ZMod 3 :=
  (signedBox N (cellSign i) (cellSign j)).restrict
    (axisSignColoring (cellSign i) (cellSign j) c).1

lemma measurable_signedCellBoxObservation (N : ℕ) (i j : ℤ) :
    Measurable (signedCellBoxObservation N i j) := by
  exact ((Finset.measurable_restrict _).comp measurable_subtype_coe).comp
    (measurable_axisSignColoring (cellSign i) (cellSign j))

/-- The fixed-phase law observed on the actual signed finite cell. -/
noncomputable def fixedPhaseSignedBoxLaw (M N : ℕ) (hM : 0 < M) (i j : ℤ)
    (p : Vertex (2 * M)) :
    ProbabilityMeasure (signedBox N (cellSign i) (cellSign j) → ZMod 3) :=
  (fixedPhaseQuadReflectedLaw M hM p).map
    (measurable_signedCellBoxObservation N i j).aemeasurable

/-- On the quad-phase map, the actual proper-colouring observation is the
existing four-source signed observation, definitionally. -/
lemma signedCellBoxObservation_quadPhaseMap (M N : ℕ) (hM : 0 < M)
    (i j : ℤ) (p : Vertex (2 * M)) (f : QuadSources M) :
    signedCellBoxObservation N i j (quadPhaseMap M hM (f, p)) =
      quadSignedObservation M N hM i j p f := rfl

/-- **Exact finite-marginal identification.**  At a strict reflected cell, the
fixed-phase four-source proper-colouring law has the normalized one-source
signed marginal.  In particular all three unobserved sources integrate out,
and both sides are probability measures on the same nonempty finite function
space. -/
theorem fixedPhaseSignedBoxLaw_eq_sourceSignedProbability (M N : ℕ)
    (hM : 0 < M) (i j : ℤ) (p : Vertex (2 * M)) (hg : CellGood M N i j p) :
    fixedPhaseSignedBoxLaw M N hM i j p = sourceSignedProbability M N i j p := by
  apply ProbabilityMeasure.toMeasure_injective
  have hproj := congrArg ProbabilityMeasure.toMeasure
    (quadUniformSource_map_cell M (quadCellAt i j))
  change Measure.map (signedCellBoxObservation N i j)
      (Measure.map (fun f : QuadSources M => quadPhaseMap M hM (f, p))
        (quadUniformSource M : Measure (QuadSources M))) =
    Measure.map (sourceSignedObservation M N i j p)
      (alternatingSourceProbability M : Measure (AlternatingSource M))
  rw [← hproj]
  change Measure.map (signedCellBoxObservation N i j)
      (Measure.map (fun f : QuadSources M => quadPhaseMap M hM (f, p))
        (quadUniformSource M : Measure (QuadSources M))) =
    Measure.map (sourceSignedObservation M N i j p)
      (Measure.map (fun f : QuadSources M => f (quadCellAt i j))
        (quadUniformSource M : Measure (QuadSources M)))
  rw [Measure.map_map (measurable_signedCellBoxObservation N i j)
      (measurable_of_finite _),
    Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  apply Measure.map_congr
  exact Filter.Eventually.of_forall (fun f =>
    (signedCellBoxObservation_quadPhaseMap M N hM i j p f).trans
      (quadSignedObservation_eq_source M N hM i j p hg f))

end

end SquareIce.RaySpinka.ActualQuadFiniteMarginal
