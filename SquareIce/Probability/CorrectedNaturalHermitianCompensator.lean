/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalPhysicalHermitianBridge
import SquareIce.Probability.CorrectedNaturalJointRawExitStopped

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Mixed joint-natural Hermitian compensation and its grid law

The completed/holding residual is first transported from the completed-arrival
real-time filtration to the literal joint corrected-natural past. The transport
uses the proved almost-everywhere first-arrival representative of every
pre-stopping test set; it does not identify those two filtrations. Its
conditional projection is then a genuine real-time joint-natural martingale.

If the literal mixed physical occupation is supplied as joint-natural adapted,
the all-count current/unfinished cancellation identifies product minus that
occupation with the projected residual. Consequently product minus occupation
is itself a martingale. The finite-grid Doob covariation has the corresponding
conditional occupation-increment formula, also after inverse-square
normalization. Mixed occupation adaptedness is an explicit remaining input;
no continuous-time predictability, common conditional right version, bounded
variation, mesh limit, normalized bracket convergence or QIP is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalHermitianCompensator

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonOptionalRepresentative
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonOrderedResidual
open SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalHermitianBridge
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.CorrectedNaturalJointRawExitStopped

/-- Joint-natural conditional projection of the actual completed/holding
residual. This is a fixed-time representative at each time, not yet a common
right-continuous selection. -/
noncomputable def jointNaturalHermitianResidualProjection
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : QuenchedSpace → ℂ :=
  (independentQuenchedLaw ω start)[hermitianCompletedHoldingResidual i j F ω start s |
    jointCorrectedNaturalFiltration F ω start s]

/-- Ordered residual integration over any earlier joint-natural test set. The
proof passes through an AE first-arrival test-set representative, rather than
asserting a raw inclusion of the two past sigma-algebras. -/
theorem setIntegral_hermitianCompletedHoldingResidual_jointNatural
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set QuenchedSpace}
    (hA : MeasurableSet[jointCorrectedNaturalFiltration F ω start s] A) :
    (∫ z in A, hermitianCompletedHoldingResidual i j F ω start t z
      ∂independentQuenchedLaw ω start) =
    ∫ z in A, hermitianCompletedHoldingResidual i j F ω start s z
      ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let R := hermitianCompletedHoldingResidual i j F ω start
  have hApre : MeasurableSet[realTimePreStoppingMeasurableSpace s] A :=
    jointCorrectedPastSigma_le_preStopping F ω start s A hA
  obtain ⟨H, hH, hAH⟩ := exists_firstArrivalPast_testSet_eq_ae_of_preStopping
    ω start s hApre
  have hRt : Integrable (R t) P :=
    integrable_hermitianCompletedHoldingResidual i j F ω start t
  have hmσ : firstArrivalPastSigma s ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
    (isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)).measurableSpace_le
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmσ) := isFiniteMeasure_trim hmσ
  let _ : SigmaFinite (P.trim hmσ) := inferInstance
  have hRcond : P[R t | firstArrivalPastSigma s] =ᵐ[P] R s :=
    condExp_hermitianCompletedHoldingResidual i j F ω start hst
  calc
    _ = ∫ z in H, R t z ∂P := setIntegral_congr_set hAH
    _ = ∫ z in H, P[R t | firstArrivalPastSigma s] z ∂P :=
      (setIntegral_condExp hmσ hRt hH).symm
    _ = ∫ z in H, R s z ∂P := integral_congr_ae (ae_restrict_of_ae hRcond)
    _ = _ := setIntegral_congr_set hAH.symm

/-- The completed-arrival residual has the same conditional values on every
ordered pair of joint-natural pasts after projecting its initial value. -/
theorem condExp_hermitianCompletedHoldingResidual_jointNatural
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    let N := jointCorrectedNaturalFiltration F ω start
    P[hermitianCompletedHoldingResidual i j F ω start t | N s] =ᵐ[P]
      P[hermitianCompletedHoldingResidual i j F ω start s | N s] := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let R := hermitianCompletedHoldingResidual i j F ω start
  have hmN : N s ≤ (inferInstance : MeasurableSpace QuenchedSpace) := N.le s
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hmN) := isFiniteMeasure_trim hmN
  let _ : SigmaFinite (P.trim hmN) := inferInstance
  have hRt : Integrable (R t) P :=
    integrable_hermitianCompletedHoldingResidual i j F ω start t
  have hRs : Integrable (R s) P :=
    integrable_hermitianCompletedHoldingResidual i j F ω start s
  have hmain : P[R s | N s] =ᵐ[P] P[R t | N s] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hmN hRt
    · intro A _hA _hμ
      exact integrable_condExp.integrableOn
    · intro A hA _hμ
      calc
        _ = ∫ z in A, R s z ∂P := setIntegral_condExp hmN hRs hA
        _ = _ := (setIntegral_hermitianCompletedHoldingResidual_jointNatural
          i j F ω start hst hA).symm
    · exact (stronglyMeasurable_condExp (μ := P) (f := R s)).aestronglyMeasurable
  exact hmain.symm

/-- The fixed-time joint-natural projections of the completed/holding residual
form a genuine real-indexed martingale. -/
theorem martingale_jointNaturalHermitianResidualProjection
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (jointNaturalHermitianResidualProjection i j F ω start)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let R := hermitianCompletedHoldingResidual i j F ω start
  let Q := jointNaturalHermitianResidualProjection i j F ω start
  have hQadapt : StronglyAdapted N Q := by
    intro t
    exact stronglyMeasurable_condExp
  refine ⟨hQadapt, ?_⟩
  intro s t hst
  have htower : P[P[R t | N t] | N s] =ᵐ[P] P[R t | N s] :=
    condExp_condExp_of_le (N.mono hst) (N.le t)
  have hR := condExp_hermitianCompletedHoldingResidual_jointNatural
    i j F ω start hst
  change P[Q t | N s] =ᵐ[P] Q s
  exact htower.trans hR

/-- Fixed mixed occupation is integrable at every nonnegative time. -/
theorem integrable_fixedTimeHermitianOccupation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    Integrable (fixedTimeHermitianOccupation i j F ω start s)
      (independentQuenchedLaw ω start) := by
  by_cases hs : s = 0
  · subst s
    have heq : fixedTimeHermitianOccupation i j F ω start 0 = fun _ => (0 : ℂ) := by
      funext z
      simp [fixedTimeHermitianOccupation]
    rw [heq]
    exact integrable_zero _ _ _
  · exact integrable_fixedTimeHermitianOccupation_of_pos i j F ω start
      (pos_iff_ne_zero.mpr hs)

/-- The actual two-coordinate Hermitian product is joint-natural adapted. -/
theorem stronglyAdapted_realizedHermitianProduct
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
      (fun t z => realizedCorrectedVectorProcess F ω start t z i *
        conj (realizedCorrectedVectorProcess F ω start t z j)) := by
  intro t
  exact (stronglyAdapted_realizedContinuousCorrectedProcess_joint i F ω start t).mul
    (Complex.continuous_conj.comp_stronglyMeasurable
      (stronglyAdapted_realizedContinuousCorrectedProcess_joint j F ω start t))

/-- With an adapted mixed occupation, product minus occupation is exactly the
joint-natural projection of the completed/holding residual. The proof uses
the full current/unfinished correction and its zero projection; neither term
is omitted from the underlying path decomposition. -/
theorem hermitianProduct_sub_occupation_eq_residualProjection
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hOadapt : StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
      (fixedTimeHermitianOccupation i j F ω start)) (t : ℝ≥0) :
    (fun z => realizedCorrectedVectorProcess F ω start t z i *
      conj (realizedCorrectedVectorProcess F ω start t z j) -
      fixedTimeHermitianOccupation i j F ω start t z) =ᵐ[
      independentQuenchedLaw ω start]
    jointNaturalHermitianResidualProjection i j F ω start t := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let X : QuenchedSpace → ℂ := fun z =>
    realizedCorrectedVectorProcess F ω start t z i *
      conj (realizedCorrectedVectorProcess F ω start t z j)
  let O := fixedTimeHermitianOccupation i j F ω start t
  let R := hermitianCompletedHoldingResidual i j F ω start t
  have hXint : Integrable X P :=
    integrable_realizedCorrectedCoordinate_mul_conj i j F ω start t t
  have hOint : Integrable O P := integrable_fixedTimeHermitianOccupation i j F ω start t
  have hRint : Integrable R P := integrable_hermitianCompletedHoldingResidual i j F ω start t
  have hcond : P[fun z => X z - O z - R z | N t] =ᵐ[P] 0 :=
    condExp_realizedHermitianProduct_sub_occupation_sub_completedResidual_jointNatural
      i j F ω start t
  change P[X - O - R | N t] =ᵐ[P] 0 at hcond
  have hsubXO := condExp_sub hXint hOint (N t)
  have hsubXOR := condExp_sub (hXint.sub hOint) hRint (N t)
  have hXself : P[X | N t] = X := condExp_of_stronglyMeasurable (N.le t)
    (stronglyAdapted_realizedHermitianProduct i j F ω start t) hXint
  have hOself : P[O | N t] = O := condExp_of_stronglyMeasurable (N.le t)
    (hOadapt t) hOint
  change (fun z => X z - O z) =ᵐ[P] P[R | N t]
  filter_upwards [hcond, hsubXO, hsubXOR] with z hz hXO hXOR
  simp only [Pi.sub_apply, Pi.zero_apply] at hz hXO hXOR ⊢
  rw [hXOR, hXO, show P[X | N t] z = X z from congrFun hXself z,
    show P[O | N t] z = O z from congrFun hOself z] at hz
  linear_combination hz

/-- **Mixed physical product compensator.** Under the single explicit
joint-natural adaptedness premise for the literal mixed occupation, the actual
Hermitian product minus that occupation is a genuine continuous-time
martingale. -/
theorem martingale_hermitianProduct_sub_occupation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hOadapt : StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
      (fixedTimeHermitianOccupation i j F ω start)) :
    Martingale (fun (t : ℝ≥0) z => realizedCorrectedVectorProcess F ω start t z i *
      conj (realizedCorrectedVectorProcess F ω start t z j) -
      fixedTimeHermitianOccupation i j F ω start t z)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start) := by
  have hQ := martingale_jointNaturalHermitianResidualProjection i j F ω start
  exact hQ.congr ((stronglyAdapted_realizedHermitianProduct i j F ω start).sub hOadapt)
    (fun t => (hermitianProduct_sub_occupation_eq_residualProjection
      i j F ω start hOadapt t).symm)

/-- The actual mixed product is right-continuous on every nonnegative-time
path, by projection from the càdlàg corrected vector. -/
theorem continuousWithinAt_realizedHermitianProduct_Ici
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) (t : ℝ≥0) :
    ContinuousWithinAt (fun s : ℝ≥0 => realizedCorrectedVectorProcess F ω start s z i *
      conj (realizedCorrectedVectorProcess F ω start s z j)) (Set.Ici t) t := by
  have hv := continuousWithinAt_realizedCorrectedVectorProcess_Ici_jointExit
    F ω start z t
  have hi := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℂ) i).continuous.continuousAt.comp_continuousWithinAt hv
  have hj := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℂ) j).continuous.continuousAt.comp_continuousWithinAt hv
  exact hi.mul (Complex.continuous_conj.continuousAt.comp_continuousWithinAt hj)

/-- A common every-path right-continuous and strongly adapted representative
of the projected residual, under explicit adaptedness and right-continuity of
the mixed occupation. The representative is the literal product minus
occupation. Its version clause is fixed-time AE; no all-time identification
with the separately selected conditional expectations is claimed. -/
theorem exists_rightContinuous_stronglyAdapted_residualProjection_version
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hOadapt : StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
      (fixedTimeHermitianOccupation i j F ω start))
    (hOcont : ∀ z t, ContinuousWithinAt
      (fun u => fixedTimeHermitianOccupation i j F ω start u z) (Set.Ici t) t) :
    ∃ Q : ℝ≥0 → QuenchedSpace → ℂ,
      StronglyAdapted (jointCorrectedNaturalFiltration F ω start) Q ∧
      (∀ z t, ContinuousWithinAt (fun u => Q u z) (Set.Ici t) t) ∧
      (∀ t, Q t =ᵐ[independentQuenchedLaw ω start]
        jointNaturalHermitianResidualProjection i j F ω start t) ∧
      Martingale Q (jointCorrectedNaturalFiltration F ω start)
        (independentQuenchedLaw ω start) := by
  let Q : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    realizedCorrectedVectorProcess F ω start t z i *
      conj (realizedCorrectedVectorProcess F ω start t z j) -
    fixedTimeHermitianOccupation i j F ω start t z
  refine ⟨Q, (stronglyAdapted_realizedHermitianProduct i j F ω start).sub hOadapt,
    ?_, ?_, ?_⟩
  · intro z t
    exact (continuousWithinAt_realizedHermitianProduct_Ici i j F ω start z t).sub
      (hOcont z t)
  · intro t
    exact hermitianProduct_sub_occupation_eq_residualProjection i j F ω start hOadapt t
  · exact martingale_hermitianProduct_sub_occupation i j F ω start hOadapt

/-- The conditional same-block Hermitian increment is exactly the conditional
mixed physical-occupation increment. -/
theorem condExp_hermitianIncrement_eq_occupationIncrement
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hOadapt : StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
      (fixedTimeHermitianOccupation i j F ω start))
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    let N := jointCorrectedNaturalFiltration F ω start
    P[fun z => realizedCorrectedVectorIncrement F ω start s t z i *
      conj (realizedCorrectedVectorIncrement F ω start s t z j) | N s] =ᵐ[P]
    P[fun z => fixedTimeHermitianOccupation i j F ω start t z -
      fixedTimeHermitianOccupation i j F ω start s z | N s] := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let D : QuenchedSpace → ℂ := fun z => realizedCorrectedVectorIncrement F ω start s t z i *
    conj (realizedCorrectedVectorIncrement F ω start s t z j)
  let O := fixedTimeHermitianOccupation i j F ω start
  have hOint (u : ℝ≥0) : Integrable (O u) P :=
    integrable_fixedTimeHermitianOccupation i j F ω start u
  have hmart := martingale_hermitianProduct_sub_occupation i j F ω start hOadapt
  have hlaw := condExp_continuousNaturalBracket_increment O i j F ω start hOint hmart hst
  change P[O t | N s] =ᵐ[P] fun z => O s z + P[D | N s] z at hlaw
  have hsub := condExp_sub (hOint t) (hOint s) (N s)
  have hOself : P[O s | N s] = O s := condExp_of_stronglyMeasurable (N.le s)
    (hOadapt s) (hOint s)
  change P[D | N s] =ᵐ[P] P[O t - O s | N s]
  filter_upwards [hlaw, hsub] with z hz hsubz
  simp only [Pi.sub_apply] at hsubz
  rw [hsubz, show P[O s | N s] z = O s z from congrFun hOself z, hz]
  ring

/-- One exact mixed physical step of the natural-time Doob grid. -/
theorem continuousWindowGridCovariation_add_one_eq_condExp_occupation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hOadapt : StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
      (fixedTimeHermitianOccupation i j F ω start))
    (s δ : ℝ≥0) (n : ℕ) :
    continuousWindowGridCovariation i j F ω start s δ (n + 1) =ᵐ[
      independentQuenchedLaw ω start] fun z =>
      continuousWindowGridCovariation i j F ω start s δ n z +
        (independentQuenchedLaw ω start)[fun w =>
          fixedTimeHermitianOccupation i j F ω start (correctedGridTime s δ (n + 1)) w -
          fixedTimeHermitianOccupation i j F ω start (correctedGridTime s δ n) w |
          jointCorrectedNaturalFiltration F ω start (correctedGridTime s δ n)] z := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let q := correctedGridTime s δ
  have hraw := continuousWindowGridCovariation_add_one i j F ω start s δ n
  have hstep := condExp_hermitianIncrement_eq_occupationIncrement i j F ω start hOadapt
    (monotone_correctedGridTime s δ (Nat.le_succ n))
  change continuousWindowGridCovariation i j F ω start s δ (n + 1) =ᵐ[P]
    fun z => continuousWindowGridCovariation i j F ω start s δ n z +
      P[fun w => fixedTimeHermitianOccupation i j F ω start (q (n + 1)) w -
        fixedTimeHermitianOccupation i j F ω start (q n) w | N (q n)] z
  filter_upwards [hraw, hstep] with z hz hstepz
  rw [hz]
  exact congrArg (fun c : ℂ => continuousWindowGridCovariation i j F ω start s δ n z + c) hstepz

/-- The complete mixed natural-time Doob grid is the sum of conditional
physical-occupation increments. -/
theorem continuousWindowGridCovariation_eq_sum_condExp_occupation
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hOadapt : StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
      (fixedTimeHermitianOccupation i j F ω start))
    (s δ : ℝ≥0) (n : ℕ) :
    continuousWindowGridCovariation i j F ω start s δ n =ᵐ[
      independentQuenchedLaw ω start] fun z => ∑ k ∈ Finset.range n,
        (independentQuenchedLaw ω start)[fun w =>
          fixedTimeHermitianOccupation i j F ω start (correctedGridTime s δ (k + 1)) w -
          fixedTimeHermitianOccupation i j F ω start (correctedGridTime s δ k) w |
          jointCorrectedNaturalFiltration F ω start (correctedGridTime s δ k)] z := by
  induction n with
  | zero =>
      filter_upwards with z
      simp only [continuousWindowGridCovariation_zero, Finset.sum_range_zero]
  | succ n ih =>
      filter_upwards [ih, continuousWindowGridCovariation_add_one_eq_condExp_occupation
        i j F ω start hOadapt s δ n] with z hzn hstep
      rw [hstep, hzn, Finset.sum_range_succ]

/-- Inverse-square normalization of the complete mixed physical grid law. -/
theorem normalizedContinuousWindowGridCovariation_eq_sum_condExp_occupation
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hOadapt : StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
      (fixedTimeHermitianOccupation i j F ω start))
    (s δ : ℝ≥0) (n : ℕ) :
    normalizedContinuousWindowGridCovariation a i j F ω start s δ n =ᵐ[
      independentQuenchedLaw ω start] fun z => ∑ k ∈ Finset.range n,
        (a ^ 2)⁻¹ • (independentQuenchedLaw ω start)[fun w =>
          fixedTimeHermitianOccupation i j F ω start (correctedGridTime s δ (k + 1)) w -
          fixedTimeHermitianOccupation i j F ω start (correctedGridTime s δ k) w |
          jointCorrectedNaturalFiltration F ω start (correctedGridTime s δ k)] z := by
  have hraw := continuousWindowGridCovariation_eq_sum_condExp_occupation
    i j F ω start hOadapt s δ n
  filter_upwards [hraw] with z hz
  change (a ^ 2)⁻¹ • continuousWindowGridCovariation i j F ω start s δ n z = _
  rw [hz, smul_sum]

end

end SquareIce.FullPlaneWalk.CorrectedNaturalHermitianCompensator
