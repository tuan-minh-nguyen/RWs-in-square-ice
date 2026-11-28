/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalNullCompletedCovariation
import SquareIce.Probability.QuenchedJ1StrongCorrectorRemoval

/-!
# Projected and literal bracket convergence under the completed law

On the completed joint natural filtration, the fixed-time projected Hermitian
occupation is the conditional expectation of the literal occupation.  Taking
the symmetric inverse-square real part therefore identifies the conditional
expectation of the literal normalized real covariation with the projected one.
Their completed-law expectations agree, but this does not by itself give a
pathwise or probabilistic bracket limit.

The projected axis brackets and their diagonal sum determine the full Whitt
bracket predicate by exact polarization.  We then use metric Slutsky transport
to pass from the projected distributional bracket limit to the literal one only
when the actual literal/projected discrepancy tends to zero in probability.
That discrepancy condition and the three projected scalar limits remain
explicit statistical inputs.  No predictable bracket, uniform compact-time
limit, normalized identity covariance, tightness, FCLT or QIP is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalCompletedProjectedBracket

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalRealCovariation
open SquareIce.FullPlaneWalk.CorrectedNaturalNullCompletedCovariation
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

set_option autoImplicit false

/-- The named completed quenched law is a probability measure, by the already
proved probability instance for the underlying completed native measure. -/
instance completedIndependentQuenchedLaw_isProbability
    (ω : Environment) (start : Lattice) :
    IsProbabilityMeasure (completedIndependentQuenchedLaw ω start) := by
  change IsProbabilityMeasure (completedMeasure (independentQuenchedLaw ω start))
  infer_instance

/-- The projected covariation of the normalized real `e₁ + e₂` response.  The
factor two multiplies the already symmetrized mixed entry. -/
noncomputable def normalizedProjectedRealDiagonalSumCovariation
    (a : ℝ) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ℝ≥0 → QuenchedSpace → ℝ :=
  fun t z => normalizedProjectedRealCovariation a 0 0 F ω start t z +
    2 * normalizedProjectedRealCovariation a 0 1 F ω start t z +
    normalizedProjectedRealCovariation a 1 1 F ω start t z

/-- On the completed joint natural past, conditional expectation sends the
literal symmetric real covariation exactly to its projected version. -/
theorem condExp_normalizedRealCovariation_completedJoint_eq_projected
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (t : ℝ≥0) :
    (completedIndependentQuenchedLaw ω start)[
      normalizedRealCovariation a i j F ω start t |
        completedJointCorrectedNaturalFiltration F ω start t] =ᵐ[
      completedIndependentQuenchedLaw ω start]
    normalizedProjectedRealCovariation a i j F ω start t := by
  let P := independentQuenchedLaw ω start
  let Pc := completedIndependentQuenchedLaw ω start
  let N := completedJointCorrectedNaturalFiltration F ω start
  let L := normalizedRealPartMap a
  have hint (k l : Axis) : Integrable (fixedTimeHermitianOccupation k l F ω start t) Pc :=
    integrable_completedMeasure P _ (integrable_fixedTimeHermitianOccupation k l F ω start t)
  have hmap (k l : Axis) :
      Pc[fun z => L (fixedTimeHermitianOccupation k l F ω start t z) | N t] =ᵐ[Pc]
        fun z => L (jointNaturalHermitianOccupationProjection k l F ω start t z) := by
    have hcomm := L.comp_condExp_comm (μ := Pc) (m := N t) (hint k l)
    have hproj := condExp_occupation_completedJoint_eq_original k l F ω start t
    filter_upwards [hcomm, hproj] with z hz hzproj
    change L (Pc[fixedTimeHermitianOccupation k l F ω start t | N t] z) =
      Pc[fun z => L (fixedTimeHermitianOccupation k l F ω start t z) | N t] z at hz
    change Pc[fixedTimeHermitianOccupation k l F ω start t | N t] z =
      jointNaturalHermitianOccupationProjection k l F ω start t z at hzproj
    rw [← hz, hzproj]
  have hadd := condExp_add ((L.integrable_comp (hint i j)))
    ((L.integrable_comp (hint j i))) (N t)
  have hsmul := condExp_smul (μ := Pc) (1 / 2 : ℝ)
    (fun z => L (fixedTimeHermitianOccupation i j F ω start t z) +
      L (fixedTimeHermitianOccupation j i F ω start t z)) (N t)
  change Pc[(1 / 2 : ℝ) • (fun z =>
    L (fixedTimeHermitianOccupation i j F ω start t z) +
      L (fixedTimeHermitianOccupation j i F ω start t z)) | N t] =ᵐ[Pc]
    (1 / 2 : ℝ) • (fun z =>
      L (jointNaturalHermitianOccupationProjection i j F ω start t z) +
        L (jointNaturalHermitianOccupationProjection j i F ω start t z))
  filter_upwards [hsmul, hadd, hmap i j, hmap j i] with z hz hza hzij hzji
  change Pc[fun z => L (fixedTimeHermitianOccupation i j F ω start t z) +
    L (fixedTimeHermitianOccupation j i F ω start t z) | N t] z =
    Pc[fun z => L (fixedTimeHermitianOccupation i j F ω start t z) | N t] z +
      Pc[fun z => L (fixedTimeHermitianOccupation j i F ω start t z) | N t] z at hza
  simp only [Pi.smul_apply, smul_eq_mul] at hz ⊢
  rw [hz, hza, hzij, hzji]

/-- In particular, literal and projected covariations have exactly the same
completed-law expectation at every deterministic time and common scale. -/
theorem integral_normalizedRealCovariation_completed_eq_projected
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (t : ℝ≥0) :
    (∫ z, normalizedRealCovariation a i j F ω start t z
      ∂completedIndependentQuenchedLaw ω start) =
    ∫ z, normalizedProjectedRealCovariation a i j F ω start t z
      ∂completedIndependentQuenchedLaw ω start := by
  have hle : completedJointCorrectedNaturalFiltration F ω start t ≤
      completedSpace (independentQuenchedLaw ω start) :=
    completedFiltration_le (jointCorrectedNaturalFiltration F ω start)
      (independentQuenchedLaw ω start) t
  let _ : IsProbabilityMeasure
      ((completedIndependentQuenchedLaw ω start).trim hle) :=
    ⟨by
      rw [trim_measurableSet_eq hle MeasurableSet.univ]
      exact measure_univ⟩
  rw [← integral_condExp (μ := completedIndependentQuenchedLaw ω start)
    (f := normalizedRealCovariation a i j F ω start t) hle]
  exact integral_congr_ae
    (condExp_normalizedRealCovariation_completedJoint_eq_projected a i j F ω start t)

/-- Exact recovery of the projected symmetric mixed entry from the two axis
entries and the projected diagonal-sum entry. -/
theorem two_mul_normalizedProjectedRealCovariation_zero_one
    (a : ℝ) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) (z : QuenchedSpace) :
    2 * normalizedProjectedRealCovariation a 0 1 F ω start t z =
      normalizedProjectedRealDiagonalSumCovariation a F ω start t z -
        normalizedProjectedRealCovariation a 0 0 F ω start t z -
        normalizedProjectedRealCovariation a 1 1 F ω start t z := by
  unfold normalizedProjectedRealDiagonalSumCovariation
  ring

/-- Three almost-sure scalar limits for the projected covariation determine
its full Whitt bracket convergence predicate under the completed law.  The
limits to `t`, `t`, and `2*t` are inputs; no projection limit is proved here. -/
theorem correctedProjectedBracketConvergence_completed_of_axis_and_diagonalSum
    (a : ℕ → ℝ) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (h0 : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂completedIndependentQuenchedLaw ω start,
      Tendsto (fun n => normalizedProjectedRealCovariation (a n) 0 0 F ω start t z)
        atTop (𝓝 (t : ℝ)))
    (h1 : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂completedIndependentQuenchedLaw ω start,
      Tendsto (fun n => normalizedProjectedRealCovariation (a n) 1 1 F ω start t z)
        atTop (𝓝 (t : ℝ)))
    (hplus : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂completedIndependentQuenchedLaw ω start,
      Tendsto (fun n => normalizedProjectedRealDiagonalSumCovariation (a n) F ω start t z)
        atTop (𝓝 (2 * (t : ℝ)))) :
    ∀ (i j : Axis) (t : ℝ≥0), 0 < t → TendstoInDistribution
      (m := fun _ : ℕ => completedSpace (independentQuenchedLaw ω start))
      (fun n z => normalizedProjectedRealCovariation (a n) i j F ω start t z) atTop
      (fun _ : Unit => if i = j then (t : ℝ) else 0)
      (fun _ => completedIndependentQuenchedLaw ω start) (Measure.dirac ()) := by
  let Pc := completedIndependentQuenchedLaw ω start
  have hmeas (n : ℕ) (i j : Axis) (t : ℝ≥0) :
      AEMeasurable (normalizedProjectedRealCovariation (a n) i j F ω start t) Pc :=
    (integrable_normalizedProjectedRealCovariation_completed
      (a n) i j F ω start t).aestronglyMeasurable.aemeasurable
  have htransport {c : ℝ} {X : ℕ → QuenchedSpace → ℝ}
      (hX : ∀ n, AEMeasurable (X n) Pc)
      (hlim : ∀ᵐ z ∂Pc, Tendsto (fun n => X n z) atTop (𝓝 c)) :
      TendstoInDistribution
        (m := fun _ : ℕ => completedSpace (independentQuenchedLaw ω start))
        X atTop (fun _ : Unit => c) (fun _ => Pc) (Measure.dirac ()) := by
    have h := tendstoInDistribution_of_ae_tendsto hX aemeasurable_const hlim
    refine ⟨hX, aemeasurable_const, ?_⟩
    simpa [Measure.map_const] using h.tendsto
  have hoff01 : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂Pc,
      Tendsto (fun n => normalizedProjectedRealCovariation (a n) 0 1 F ω start t z)
        atTop (𝓝 0) := by
    intro t ht
    filter_upwards [hplus t ht, h0 t ht, h1 t ht] with z hp hz0 hz1
    have heq : (fun n => normalizedProjectedRealCovariation (a n) 0 1 F ω start t z) =
        fun n => (normalizedProjectedRealDiagonalSumCovariation (a n) F ω start t z -
          normalizedProjectedRealCovariation (a n) 0 0 F ω start t z -
          normalizedProjectedRealCovariation (a n) 1 1 F ω start t z) / 2 := by
      funext n
      have hpol := two_mul_normalizedProjectedRealCovariation_zero_one
        (a n) F ω start t z
      linarith
    rw [heq]
    have hlim := ((hp.sub hz0).sub hz1).div_const 2
    have hzero : (2 * (t : ℝ) - (t : ℝ) - (t : ℝ)) / 2 = 0 := by ring
    rw [hzero] at hlim
    exact hlim
  have hoff10 : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂Pc,
      Tendsto (fun n => normalizedProjectedRealCovariation (a n) 1 0 F ω start t z)
        atTop (𝓝 0) := by
    intro t ht
    filter_upwards [hoff01 t ht] with z hz
    have heq : (fun n => normalizedProjectedRealCovariation (a n) 1 0 F ω start t z) =
        fun n => normalizedProjectedRealCovariation (a n) 0 1 F ω start t z := by
      funext n
      exact normalizedProjectedRealCovariation_swap (a n) 1 0 F ω start t z
    rw [heq]
    exact hz
  intro i j t ht
  fin_cases i <;> fin_cases j
  · simpa using htransport (fun n => hmeas n 0 0 t) (h0 t ht)
  · simpa using htransport (fun n => hmeas n 0 1 t) (hoff01 t ht)
  · simpa using htransport (fun n => hmeas n 1 0 t) (hoff10 t ht)
  · simpa using htransport (fun n => hmeas n 1 1 t) (h1 t ht)

/-- Vanishing in probability of the actual literal/projected discrepancy
transports a projected Whitt bracket limit to the literal covariation under
one and the same completed law.  Fixed-time conditional-expectation equality
is not used as a substitute for this probabilistic hypothesis. -/
theorem correctedBracketConvergence_completed_of_projected_of_tendstoDistInMeasure
    (a : ℕ → ℝ) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hprojected : ∀ (i j : Axis) (t : ℝ≥0), 0 < t → TendstoInDistribution
      (m := fun _ : ℕ => completedSpace (independentQuenchedLaw ω start))
      (fun n z => normalizedProjectedRealCovariation (a n) i j F ω start t z) atTop
      (fun _ : Unit => if i = j then (t : ℝ) else 0)
      (fun _ => completedIndependentQuenchedLaw ω start) (Measure.dirac ()))
    (hdefect : ∀ (i j : Axis) (t : ℝ≥0), 0 < t →
      TendstoDistInMeasure (completedIndependentQuenchedLaw ω start)
        (fun n z => normalizedRealCovariation (a n) i j F ω start t z)
        (fun n z => normalizedProjectedRealCovariation (a n) i j F ω start t z)
        atTop) :
    ∀ (i j : Axis) (t : ℝ≥0), 0 < t → TendstoInDistribution
      (m := fun _ : ℕ => completedSpace (independentQuenchedLaw ω start))
      (fun n z => normalizedRealCovariation (a n) i j F ω start t z) atTop
      (fun _ : Unit => if i = j then (t : ℝ) else 0)
      (fun _ => completedIndependentQuenchedLaw ω start) (Measure.dirac ()) := by
  let Pc := completedIndependentQuenchedLaw ω start
  intro i j t ht
  refine MeasureTheory.tendstoInDistribution_of_tendstoDistInMeasure_of_aestronglyMeasurable
    (fun n z => normalizedRealCovariation (a n) i j F ω start t z)
    (fun _ : Unit => if i = j then (t : ℝ) else 0)
    (hprojected i j t ht) (hdefect i j t ht) ?_ ?_
  · intro n
    exact (integrable_normalizedProjectedRealCovariation_completed
      (a n) i j F ω start t).aestronglyMeasurable
  · intro n
    exact (integrable_completedMeasure (independentQuenchedLaw ω start) _
      (integrable_normalizedRealCovariation (a n) i j F ω start t)).aestronglyMeasurable

/-- Complete source-faithful bridge: the three projected scalar limits and the
vanishing literal/projected probabilistic discrepancy under the completed law
imply the existing literal Whitt bracket predicate under the original law. -/
theorem correctedBracketConvergence_of_completed_projected_axis_and_diagonalSum_of_defect
    (a : ℕ → ℝ) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (h0 : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂completedIndependentQuenchedLaw ω start,
      Tendsto (fun n => normalizedProjectedRealCovariation (a n) 0 0 F ω start t z)
        atTop (𝓝 (t : ℝ)))
    (h1 : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂completedIndependentQuenchedLaw ω start,
      Tendsto (fun n => normalizedProjectedRealCovariation (a n) 1 1 F ω start t z)
        atTop (𝓝 (t : ℝ)))
    (hplus : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂completedIndependentQuenchedLaw ω start,
      Tendsto (fun n => normalizedProjectedRealDiagonalSumCovariation (a n) F ω start t z)
        atTop (𝓝 (2 * (t : ℝ))))
    (hdefect : ∀ (i j : Axis) (t : ℝ≥0), 0 < t →
      TendstoDistInMeasure (completedIndependentQuenchedLaw ω start)
        (fun n z => normalizedRealCovariation (a n) i j F ω start t z)
        (fun n z => normalizedProjectedRealCovariation (a n) i j F ω start t z)
        atTop) :
    CorrectedBracketConvergence
      (fun n i j t z => normalizedRealCovariation (a n) i j F ω start t z)
      (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let Pc := completedIndependentQuenchedLaw ω start
  have hcompleted :=
    correctedBracketConvergence_completed_of_projected_of_tendstoDistInMeasure
      a F ω start
      (correctedProjectedBracketConvergence_completed_of_axis_and_diagonalSum
        a F ω start h0 h1 hplus) hdefect
  intro i j t ht
  have hdist := hcompleted i j t ht
  have hmeas (n : ℕ) :
      AEMeasurable (normalizedRealCovariation (a n) i j F ω start t) P :=
    (integrable_normalizedRealCovariation (a n) i j F ω start t).aestronglyMeasurable.aemeasurable
  refine ⟨hmeas, aemeasurable_const, ?_⟩
  have hmap (n : ℕ) :
      @Measure.map QuenchedSpace ℝ (completedSpace P) _
        (normalizedRealCovariation (a n) i j F ω start t) Pc =
      @Measure.map QuenchedSpace ℝ _ _
        (normalizedRealCovariation (a n) i j F ω start t) P := by
    have hmapid : @Measure.map QuenchedSpace QuenchedSpace (completedSpace P) _ id Pc = P := by
      change @Measure.map QuenchedSpace QuenchedSpace (completedSpace P) _ id
        (completedMeasure P) = P
      exact completed_map_id P
    have hXmeas : AEMeasurable (normalizedRealCovariation (a n) i j F ω start t)
        (@Measure.map QuenchedSpace QuenchedSpace (completedSpace P) _ id Pc) := by
      rw [hmapid]
      exact hmeas n
    calc
      @Measure.map QuenchedSpace ℝ (completedSpace P) _
          (normalizedRealCovariation (a n) i j F ω start t) Pc =
        @Measure.map QuenchedSpace ℝ (completedSpace P) _
          ((normalizedRealCovariation (a n) i j F ω start t) ∘ id) Pc := by
            rfl
      _ = @Measure.map QuenchedSpace ℝ _ _
          (normalizedRealCovariation (a n) i j F ω start t)
          (@Measure.map QuenchedSpace QuenchedSpace (completedSpace P) _ id Pc) := by
            exact (hXmeas.map_map_of_aemeasurable
              (completed_id_measurable P).aemeasurable).symm
      _ = @Measure.map QuenchedSpace ℝ _ _
          (normalizedRealCovariation (a n) i j F ω start t) P := by
            rw [hmapid]
  change Tendsto (β := ProbabilityMeasure ℝ) _ atTop _
  simpa only [Pc, hmap] using hdist.tendsto

end

end SquareIce.FullPlaneWalk.CorrectedNaturalCompletedProjectedBracket
