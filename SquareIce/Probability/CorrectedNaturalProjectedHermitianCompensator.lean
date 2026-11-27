/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalHermitianCompensator

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Projected mixed Hermitian compensation without occupation adaptedness

The all-count current/unfinished cancellation determines a joint-natural
compensated product even before the literal mixed physical occupation is known
to be joint-natural adapted. Set `B_t = E[O_t | N_t]`, where `O` is that
literal occupation. Then `B` is strongly adapted and integrable at each fixed
time, and the actual Hermitian product minus `B` is a martingale. It agrees
almost everywhere with the projection of the completed-arrival/holding residual.

The ordered increment formula consequently identifies every finite natural-time
Doob grid with conditional physical-occupation increments, with no
mixed-occupation adaptedness or reconstruction premise. The signed
remaining-current occupation and both unfinished cross terms are retained in
the proof through the all-count identity; they are not deleted pathwise.

This is a fixed-time projected version, not a common predictable or
right-continuous representative. No local bounded variation of `B`, literal
product-minus-occupation martingale, mesh limit, normalized bracket convergence,
tightness, FCLT or QIP is claimed.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensator

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonOptionalRepresentative
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonOrderedResidual
open SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalHermitianBridge
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianCompensator

/-- Joint-natural fixed-time projection of the literal mixed physical
occupation. No pathwise predictability or common modification is built into
this definition. -/
noncomputable def jointNaturalHermitianOccupationProjection
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : QuenchedSpace → ℂ :=
  (independentQuenchedLaw ω start)[fixedTimeHermitianOccupation i j F ω start s |
    jointCorrectedNaturalFiltration F ω start s]

/-- The projected physical occupation starts at zero on every fibre. -/
@[simp] theorem jointNaturalHermitianOccupationProjection_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) :
    jointNaturalHermitianOccupationProjection i j F ω start 0 z = 0 := by
  have hzero : fixedTimeHermitianOccupation i j F ω start 0 = 0 := by
    funext w
    simp [fixedTimeHermitianOccupation]
  unfold jointNaturalHermitianOccupationProjection
  rw [hzero]
  simp

/-- The projected occupation is adapted at every deterministic time. -/
theorem stronglyAdapted_jointNaturalHermitianOccupationProjection
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
      (jointNaturalHermitianOccupationProjection i j F ω start) := by
  intro t
  exact stronglyMeasurable_condExp

/-- Pointwise-in-time integrability of the projected physical occupation. -/
theorem integrable_jointNaturalHermitianOccupationProjection
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    Integrable (jointNaturalHermitianOccupationProjection i j F ω start t)
      (independentQuenchedLaw ω start) := by
  exact integrable_condExp

/-- Product minus projected occupation is a fixed-time version of the
completed/holding residual projection. Only the actual product, not the
literal occupation, needs to be measurable on the joint-natural past. -/
theorem hermitianProduct_sub_occupationProjection_eq_residualProjection
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    (fun z => realizedCorrectedVectorProcess F ω start t z i *
      conj (realizedCorrectedVectorProcess F ω start t z j) -
      jointNaturalHermitianOccupationProjection i j F ω start t z) =ᵐ[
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
  change (fun z => X z - P[O | N t] z) =ᵐ[P] P[R | N t]
  filter_upwards [hcond, hsubXO, hsubXOR] with z hz hXO hXOR
  simp only [Pi.sub_apply, Pi.zero_apply] at hz hXO hXOR ⊢
  rw [hXOR, hXO, show P[X | N t] z = X z from congrFun hXself z] at hz
  linear_combination hz

/-- The actual mixed product compensated by its fixed-time projected physical
occupation is a genuine continuous-time joint-natural martingale. -/
theorem martingale_hermitianProduct_sub_occupationProjection
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (fun (t : ℝ≥0) z => realizedCorrectedVectorProcess F ω start t z i *
      conj (realizedCorrectedVectorProcess F ω start t z j) -
      jointNaturalHermitianOccupationProjection i j F ω start t z)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start) := by
  have hQ := martingale_jointNaturalHermitianResidualProjection i j F ω start
  exact hQ.congr ((stronglyAdapted_realizedHermitianProduct i j F ω start).sub
    (stronglyAdapted_jointNaturalHermitianOccupationProjection i j F ω start))
    (fun t => (hermitianProduct_sub_occupationProjection_eq_residualProjection
      i j F ω start t).symm)

/-- The ordered mixed increment is determined by the projected physical
occupation increment. -/
theorem condExp_hermitianIncrement_eq_occupationProjectionIncrement
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    let N := jointCorrectedNaturalFiltration F ω start
    P[fun z => realizedCorrectedVectorIncrement F ω start s t z i *
      conj (realizedCorrectedVectorIncrement F ω start s t z j) | N s] =ᵐ[P]
    P[fun z => jointNaturalHermitianOccupationProjection i j F ω start t z -
      jointNaturalHermitianOccupationProjection i j F ω start s z | N s] := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let D : QuenchedSpace → ℂ := fun z => realizedCorrectedVectorIncrement F ω start s t z i *
    conj (realizedCorrectedVectorIncrement F ω start s t z j)
  let B := jointNaturalHermitianOccupationProjection i j F ω start
  have hBint (u : ℝ≥0) : Integrable (B u) P :=
    integrable_jointNaturalHermitianOccupationProjection i j F ω start u
  have hmart := martingale_hermitianProduct_sub_occupationProjection i j F ω start
  have hlaw := condExp_continuousNaturalBracket_increment B i j F ω start hBint hmart hst
  change P[B t | N s] =ᵐ[P] fun z => B s z + P[D | N s] z at hlaw
  have hsub := condExp_sub (hBint t) (hBint s) (N s)
  have hBself : P[B s | N s] = B s := condExp_of_stronglyMeasurable (N.le s)
    (stronglyAdapted_jointNaturalHermitianOccupationProjection i j F ω start s) (hBint s)
  change P[D | N s] =ᵐ[P] P[B t - B s | N s]
  filter_upwards [hlaw, hsub] with z hz hsubz
  simp only [Pi.sub_apply] at hsubz
  rw [hsubz, show P[B s | N s] z = B s z from congrFun hBself z, hz]
  ring

/-- The ordered increment identity in terms of the literal physical occupation. -/
theorem condExp_hermitianIncrement_eq_condExp_occupationIncrement_of_all_count
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    let N := jointCorrectedNaturalFiltration F ω start
    P[fun z => realizedCorrectedVectorIncrement F ω start s t z i *
      conj (realizedCorrectedVectorIncrement F ω start s t z j) | N s] =ᵐ[P]
    P[fun z => fixedTimeHermitianOccupation i j F ω start t z -
      fixedTimeHermitianOccupation i j F ω start s z | N s] := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let B := jointNaturalHermitianOccupationProjection i j F ω start
  let O := fixedTimeHermitianOccupation i j F ω start
  have hB := condExp_hermitianIncrement_eq_occupationProjectionIncrement
    i j F ω start hst
  have htower : P[B t | N s] =ᵐ[P] P[O t | N s] := by
    exact condExp_condExp_of_le (N.mono hst) (N.le t)
  have hsproj : P[B s | N s] =ᵐ[P] P[O s | N s] := by
    exact condExp_condExp_of_le (N.mono le_rfl) (N.le s)
  have hOsub := condExp_sub
    (integrable_fixedTimeHermitianOccupation i j F ω start t)
    (integrable_fixedTimeHermitianOccupation i j F ω start s) (N s)
  have hBsub := condExp_sub
    (integrable_jointNaturalHermitianOccupationProjection i j F ω start t)
    (integrable_jointNaturalHermitianOccupationProjection i j F ω start s) (N s)
  change P[O t - O s | N s] =ᵐ[P] P[O t | N s] - P[O s | N s] at hOsub
  change P[B t - B s | N s] =ᵐ[P] P[B t | N s] - P[B s | N s] at hBsub
  change P[fun z => realizedCorrectedVectorIncrement F ω start s t z i *
    conj (realizedCorrectedVectorIncrement F ω start s t z j) | N s] =ᵐ[P]
    P[O t - O s | N s]
  filter_upwards [hB, htower, hsproj, hOsub, hBsub] with z hz htowerz hsprojz hOsubz hBsubz
  simp only [Pi.sub_apply] at hOsubz hBsubz
  calc
    _ = P[B t - B s | N s] z := hz
    _ = P[O t - O s | N s] z := by
      rw [hBsubz, hOsubz, htowerz, hsprojz]

/-- One exact mixed physical step of the natural-time Doob grid, without any
mixed-occupation adaptedness premise. -/
theorem continuousWindowGridCovariation_add_one_eq_condExp_occupation_of_all_count
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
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
  have hstep := condExp_hermitianIncrement_eq_condExp_occupationIncrement_of_all_count
    i j F ω start (monotone_correctedGridTime s δ (Nat.le_succ n))
  change continuousWindowGridCovariation i j F ω start s δ (n + 1) =ᵐ[P]
    fun z => continuousWindowGridCovariation i j F ω start s δ n z +
      P[fun w => fixedTimeHermitianOccupation i j F ω start (q (n + 1)) w -
        fixedTimeHermitianOccupation i j F ω start (q n) w | N (q n)] z
  filter_upwards [hraw, hstep] with z hz hstepz
  rw [hz]
  exact congrArg (fun c : ℂ => continuousWindowGridCovariation i j F ω start s δ n z + c) hstepz

/-- The complete mixed natural-time Doob grid is the sum of conditional
physical-occupation increments. -/
theorem continuousWindowGridCovariation_eq_sum_condExp_occupation_of_all_count
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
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
      filter_upwards [ih,
        continuousWindowGridCovariation_add_one_eq_condExp_occupation_of_all_count
          i j F ω start s δ n] with z hzn hstep
      rw [hstep, hzn, Finset.sum_range_succ]

/-- Inverse-square normalization of the all-count mixed physical grid law. -/
theorem normalizedContinuousWindowGridCovariation_eq_sum_condExp_occupation_of_all_count
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s δ : ℝ≥0) (n : ℕ) :
    normalizedContinuousWindowGridCovariation a i j F ω start s δ n =ᵐ[
      independentQuenchedLaw ω start] fun z => ∑ k ∈ Finset.range n,
        (a ^ 2)⁻¹ • (independentQuenchedLaw ω start)[fun w =>
          fixedTimeHermitianOccupation i j F ω start (correctedGridTime s δ (k + 1)) w -
          fixedTimeHermitianOccupation i j F ω start (correctedGridTime s δ k) w |
          jointCorrectedNaturalFiltration F ω start (correctedGridTime s δ k)] z := by
  have hraw := continuousWindowGridCovariation_eq_sum_condExp_occupation_of_all_count
    i j F ω start s δ n
  filter_upwards [hraw] with z hz
  change (a ^ 2)⁻¹ • continuousWindowGridCovariation i j F ω start s δ n z = _
  rw [hz, smul_sum]

end

end SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensator
