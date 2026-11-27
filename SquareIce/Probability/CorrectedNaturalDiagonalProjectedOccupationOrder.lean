/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalProjectedHermitianCompensator
import SquareIce.Probability.CorrectedNaturalHermitianOccupationRegularity

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Diagonal order and a regular version of the projected occupation

The diagonal mixed occupation is identified with the real physical occupation
on one common almost-everywhere event. Its joint-natural projection is real and
nonnegative at every deterministic time, and its ordered conditional increments
are real and nonnegative. The latter is the conditional squared norm of the
actual corrected-path increment.

Under native prefix reconstruction and null visibility, the literal real
physical occupation is strongly predictable and monotone. Its complex
embedding has continuous, locally bounded variation paths on every fibre and
is a version of the diagonal joint-natural projection at every deterministic
time. The actual Hermitian square minus this version is a joint-natural
martingale.

These are diagonal results. They do not construct reconstruction or null
visibility, an off-diagonal compensator, an accelerated Whitt bracket, a mesh
limit, normalized bracket convergence, tightness, or either main theorem.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalDiagonalProjectedOccupationOrder

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationRegularity
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensator
open SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate
open SquareIce.FullPlaneWalk.PhysicalSecondMomentEnvelope
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation

/-- Fixed-time diagonal projection is the complex embedding of the real
conditional expectation of the literal physical occupation. -/
theorem jointNaturalHermitianOccupationProjection_self_eq_ofReal_condExp
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    jointNaturalHermitianOccupationProjection i i F ω start t =ᵐ[
      independentQuenchedLaw ω start] fun z =>
        ((independentQuenchedLaw ω start)[
          fixedTimePhysicalBracketOccupation i F ω start t |
            jointCorrectedNaturalFiltration F ω start t] z : ℂ) := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let O := fixedTimePhysicalBracketOccupation i F ω start t
  have hOH : fixedTimeHermitianOccupation i i F ω start t =ᵐ[P]
      (Complex.ofRealCLM ∘ O) := by
    filter_upwards [ae_fixedTimeHermitianOccupation_self_eq_ofReal i F ω start]
      with z hz
    exact hz t
  have hcongr := condExp_congr_ae (m := N t) hOH
  have hcomm := Complex.ofRealCLM.comp_condExp_comm (μ := P) (m := N t)
    (integrable_fixedTimePhysicalBracketOccupation i F ω start t)
  unfold jointNaturalHermitianOccupationProjection
  exact hcongr.trans hcomm.symm

/-- Every deterministic diagonal projection is AE real and nonnegative. No
pathwise order between independently selected times follows. -/
theorem ae_jointNaturalHermitianOccupationProjection_self_real_nonneg
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    ∀ᵐ z ∂independentQuenchedLaw ω start,
      0 ≤ (jointNaturalHermitianOccupationProjection i i F ω start t z).re ∧
        (jointNaturalHermitianOccupationProjection i i F ω start t z).im = 0 := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  have heq := jointNaturalHermitianOccupationProjection_self_eq_ofReal_condExp
    i F ω start t
  have hnonneg : 0 ≤ᵐ[P] P[fixedTimePhysicalBracketOccupation i F ω start t | N t] :=
    condExp_nonneg (ae_of_all P fun z =>
      fixedTimePhysicalBracketOccupation_nonneg i F ω start t z)
  filter_upwards [heq, hnonneg] with z hz hnonnegz
  rw [hz]
  exact ⟨hnonnegz, rfl⟩

/-- The real-part mean is exactly the mean literal physical occupation. -/
theorem integral_re_jointNaturalHermitianOccupationProjection_self
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    (∫ z, (jointNaturalHermitianOccupationProjection i i F ω start t z).re
      ∂independentQuenchedLaw ω start) =
    ∫ z, fixedTimePhysicalBracketOccupation i F ω start t z
      ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  have heq := jointNaturalHermitianOccupationProjection_self_eq_ofReal_condExp
    i F ω start t
  calc
    _ = ∫ z, P[fixedTimePhysicalBracketOccupation i F ω start t | N t] z ∂P := by
      apply integral_congr_ae
      filter_upwards [heq] with z hz
      rw [hz]
      rfl
    _ = _ := integral_condExp (N.le t)

/-- The deterministic diagonal projection has zero imaginary mean. -/
theorem integral_im_jointNaturalHermitianOccupationProjection_self
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    (∫ z, (jointNaturalHermitianOccupationProjection i i F ω start t z).im
      ∂independentQuenchedLaw ω start) = 0 := by
  let P := independentQuenchedLaw ω start
  have heq := jointNaturalHermitianOccupationProjection_self_eq_ofReal_condExp
    i F ω start t
  calc
    _ = ∫ _z, (0 : ℝ) ∂P := by
      apply integral_congr_ae
      filter_upwards [heq] with z hz
      rw [hz]
      rfl
    _ = 0 := by simp

/-- The mean diagonal projection is nonnegative. -/
theorem integral_re_jointNaturalHermitianOccupationProjection_self_nonneg
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    0 ≤ ∫ z, (jointNaturalHermitianOccupationProjection i i F ω start t z).re
      ∂independentQuenchedLaw ω start := by
  rw [integral_re_jointNaturalHermitianOccupationProjection_self]
  exact integral_nonneg fun z => fixedTimePhysicalBracketOccupation_nonneg i F ω start t z

/-- Means are nondecreasing in deterministic time. This is weaker than path
monotonicity of the raw fixed-time `condExp` definition. -/
theorem integral_re_jointNaturalHermitianOccupationProjection_self_mono
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ z, (jointNaturalHermitianOccupationProjection i i F ω start s z).re
      ∂independentQuenchedLaw ω start) ≤
    ∫ z, (jointNaturalHermitianOccupationProjection i i F ω start t z).re
      ∂independentQuenchedLaw ω start := by
  rw [integral_re_jointNaturalHermitianOccupationProjection_self,
    integral_re_jointNaturalHermitianOccupationProjection_self]
  exact integral_mono
    (integrable_fixedTimePhysicalBracketOccupation i F ω start s)
    (integrable_fixedTimePhysicalBracketOccupation i F ω start t)
    (fun z => monotone_fixedTimePhysicalBracketOccupation i F ω start z hst)

/-- The mean diagonal projection inherits the physical energy cap. -/
theorem integral_re_jointNaturalHermitianOccupationProjection_self_le_two_energyCap_mul
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    (∫ z, (jointNaturalHermitianOccupationProjection i i F ω start t z).re
      ∂independentQuenchedLaw ω start) ≤
      2 * completedJumpEnergyCap i F ω start * (t : ℝ) := by
  let P := independentQuenchedLaw ω start
  rw [integral_re_jointNaturalHermitianOccupationProjection_self]
  calc
    _ ≤ ∫ _z, 2 * completedJumpEnergyCap i F ω start * (t : ℝ) ∂P :=
      integral_mono (integrable_fixedTimePhysicalBracketOccupation i F ω start t)
        (integrable_const _) (fixedTimePhysicalBracketOccupation_le_two_energyCap_mul
          i F ω start t)
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

private lemma condExp_mul_conj_self_eq_ofReal_diagonal
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} {G : Ω → ℂ}
    (hG : MemLp G 2 P) :
    P[fun z => G z * conj (G z) | m] =ᵐ[P]
      fun z => (P[fun w => Complex.normSq (G w) | m] z : ℂ) := by
  have hGstar : MemLp (fun z => conj (G z)) 2 P := by
    change MemLp (star G) 2 P
    exact hG.star
  have hprod : Integrable (fun z => G z * conj (G z)) P := hG.integrable_mul hGstar
  have hnorm : Integrable (fun z => Complex.normSq (G z)) P := by
    have h := hG.norm.integrable_sq
    simpa only [Complex.normSq_eq_norm_sq] using h
  have hcomm := Complex.ofRealCLM.comp_condExp_comm (μ := P) (m := m) hnorm
  have heq : (fun z => G z * conj (G z)) =
      (Complex.ofRealCLM ∘ fun z => Complex.normSq (G z)) := by
    funext z
    exact Complex.mul_conj (G z)
  rw [heq]
  filter_upwards [hcomm] with z hz
  exact hz.symm

/-- The conditional diagonal projection increment is the real conditional
squared norm of the actual corrected-path increment. -/
theorem condExp_occupationProjectionIncrement_self_eq_ofReal_normSq
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    let N := jointCorrectedNaturalFiltration F ω start
    P[fun z => jointNaturalHermitianOccupationProjection i i F ω start t z -
      jointNaturalHermitianOccupationProjection i i F ω start s z | N s] =ᵐ[P]
    fun z => (P[fun w => Complex.normSq
      (realizedCorrectedVectorIncrement F ω start s t w i) | N s] z : ℂ) := by
  let P := independentQuenchedLaw ω start
  have hraw := (condExp_hermitianIncrement_eq_occupationProjectionIncrement
    i i F ω start hst).symm
  exact hraw.trans (condExp_mul_conj_self_eq_ofReal_diagonal
    (memLp_realizedCorrectedIncrement_two i F ω start s t))

/-- Diagonal conditional increments are AE real and nonnegative. This is not
path monotonicity of independently chosen projected representatives. -/
theorem ae_condExp_occupationProjectionIncrement_self_real_nonneg
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    let N := jointCorrectedNaturalFiltration F ω start
    ∀ᵐ z ∂P,
      0 ≤ (P[fun w => jointNaturalHermitianOccupationProjection i i F ω start t w -
        jointNaturalHermitianOccupationProjection i i F ω start s w | N s] z).re ∧
      (P[fun w => jointNaturalHermitianOccupationProjection i i F ω start t w -
        jointNaturalHermitianOccupationProjection i i F ω start s w | N s] z).im = 0 := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  have heq := condExp_occupationProjectionIncrement_self_eq_ofReal_normSq
    i F ω start hst
  have hnonneg : 0 ≤ᵐ[P] P[fun w => Complex.normSq
      (realizedCorrectedVectorIncrement F ω start s t w i) | N s] :=
    condExp_nonneg (ae_of_all P fun w => Complex.normSq_nonneg _)
  filter_upwards [heq, hnonneg] with z hz hnonnegz
  rw [hz]
  exact ⟨hnonnegz, rfl⟩

/-- Complex embedding of the established real physical occupation. This is an
abbreviation, not a new stochastic candidate. -/
noncomputable def complexPhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) (z : QuenchedSpace) : ℂ :=
  (fixedTimePhysicalBracketOccupation i F ω start t z : ℂ)

@[simp] theorem complexPhysicalBracketOccupation_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) :
    complexPhysicalBracketOccupation i F ω start 0 z = 0 := by
  simp [complexPhysicalBracketOccupation]

/-- The embedded literal physical occupation is continuous on every fibre. -/
theorem continuous_complexPhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) :
    Continuous (fun t : ℝ≥0 => complexPhysicalBracketOccupation i F ω start t z) := by
  exact Complex.continuous_ofReal.comp
    (continuous_fixedTimePhysicalBracketOccupation i F ω start z)

/-- The embedded literal physical occupation has locally bounded variation on
every fibre, not merely on an AE event. -/
theorem locallyBoundedVariationOn_complexPhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) :
    LocallyBoundedVariationOn
      (fun t : ℝ≥0 => complexPhysicalBracketOccupation i F ω start t z) Set.univ := by
  intro a b ha hb
  have hreal := locallyBoundedVariationOn_fixedTimePhysicalBracketOccupation
    i F ω start z a b ha hb
  have hcomp := Complex.ofRealCLM.lipschitz.comp_boundedVariationOn hreal
  simpa only [Function.comp_def, complexPhysicalBracketOccupation,
    Complex.ofRealCLM_apply] using hcomp

/-- Reconstruction and null visibility make the embedded occupation strongly
predictable on the joint corrected-natural filtration. -/
theorem isStronglyPredictable_complexPhysicalBracketOccupation
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration i F ω start s] A) :
    IsStronglyPredictable (jointCorrectedNaturalFiltration F ω start)
      (complexPhysicalBracketOccupation i F ω start) := by
  have hreal := isStronglyPredictable_fixedTimePhysicalBracketOccupation_of_reconstruction
    R hnull
  have hlift : IsStronglyPredictable (jointCorrectedNaturalFiltration F ω start)
      (fixedTimePhysicalBracketOccupation i F ω start) :=
    isStronglyPredictable_mono_filtration
      (correctedPastSigma_le_jointCorrectedPastSigma i F ω start) hreal
  change StronglyMeasurable[(jointCorrectedNaturalFiltration F ω start).predictable]
    (fun p : ℝ≥0 × QuenchedSpace =>
      ((fixedTimePhysicalBracketOccupation i F ω start p.1 p.2 : ℝ) : ℂ))
  exact Complex.continuous_ofReal.comp_stronglyMeasurable hlift

/-- The embedded physical occupation is integrable at every fixed time. -/
theorem integrable_complexPhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    Integrable (complexPhysicalBracketOccupation i F ω start t)
      (independentQuenchedLaw ω start) := by
  exact Complex.ofRealCLM.integrable_comp
    (integrable_fixedTimePhysicalBracketOccupation i F ω start t)

/-- Under `R, hnull`, the literal embedded physical occupation is a fixed-time
version of the projected diagonal Hermitian occupation. -/
theorem jointNaturalHermitianOccupationProjection_self_eq_complexPhysical
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration i F ω start s] A)
    (t : ℝ≥0) :
    jointNaturalHermitianOccupationProjection i i F ω start t =ᵐ[
      independentQuenchedLaw ω start] complexPhysicalBracketOccupation i F ω start t := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let C := complexPhysicalBracketOccupation i F ω start t
  have hOH : fixedTimeHermitianOccupation i i F ω start t =ᵐ[P] C := by
    filter_upwards [ae_fixedTimeHermitianOccupation_self_eq_ofReal i F ω start]
      with z hz
    exact hz t
  have hcongr := condExp_congr_ae (m := N t) hOH
  have hself : P[C | N t] = C := condExp_of_stronglyMeasurable (N.le t)
    ((isStronglyPredictable_complexPhysicalBracketOccupation R hnull).stronglyAdapted t)
    (integrable_complexPhysicalBracketOccupation i F ω start t)
  exact hcongr.trans (ae_of_all P fun z => congrFun hself z)

/-- The actual diagonal Hermitian square minus embedded physical occupation is
a joint-natural martingale under the retained `R, hnull`. -/
theorem martingale_hermitianSquare_sub_complexPhysicalBracketOccupation
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration i F ω start s] A) :
    Martingale (fun (t : ℝ≥0) z =>
      realizedCorrectedVectorProcess F ω start t z i *
        conj (realizedCorrectedVectorProcess F ω start t z i) -
      complexPhysicalBracketOccupation i F ω start t z)
      (jointCorrectedNaturalFiltration F ω start)
      (independentQuenchedLaw ω start) := by
  have hmart := martingale_hermitianProduct_sub_occupationProjection i i F ω start
  apply hmart.congr ((stronglyAdapted_realizedHermitianProduct i i F ω start).sub
    (isStronglyPredictable_complexPhysicalBracketOccupation R hnull).stronglyAdapted)
  intro t
  filter_upwards [jointNaturalHermitianOccupationProjection_self_eq_complexPhysical
    R hnull t] with z hz
  simp only [Pi.sub_apply]
  rw [hz]

/-- Complete diagonal fixed-time-version and every-fibre path package. The
underlying real process is exactly the physical occupation and is monotone. -/
theorem diagonalProjectedOccupation_regularCompensator_package
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration i F ω start s] A) :
    IsStronglyPredictable (jointCorrectedNaturalFiltration F ω start)
        (complexPhysicalBracketOccupation i F ω start) ∧
      (∀ t, Integrable (complexPhysicalBracketOccupation i F ω start t)
        (independentQuenchedLaw ω start)) ∧
      (∀ z, LocallyBoundedVariationOn
        (fun t => complexPhysicalBracketOccupation i F ω start t z) Set.univ) ∧
      (∀ z, Continuous (fun t => complexPhysicalBracketOccupation i F ω start t z)) ∧
      (∀ z, complexPhysicalBracketOccupation i F ω start 0 z = 0) ∧
      (∀ z, Monotone (fun t => fixedTimePhysicalBracketOccupation i F ω start t z)) ∧
      (∀ t, jointNaturalHermitianOccupationProjection i i F ω start t =ᵐ[
        independentQuenchedLaw ω start] complexPhysicalBracketOccupation i F ω start t) ∧
      Martingale (fun (t : ℝ≥0) z =>
        realizedCorrectedVectorProcess F ω start t z i *
          conj (realizedCorrectedVectorProcess F ω start t z i) -
        complexPhysicalBracketOccupation i F ω start t z)
        (jointCorrectedNaturalFiltration F ω start)
        (independentQuenchedLaw ω start) := by
  exact ⟨isStronglyPredictable_complexPhysicalBracketOccupation R hnull,
    integrable_complexPhysicalBracketOccupation i F ω start,
    locallyBoundedVariationOn_complexPhysicalBracketOccupation i F ω start,
    continuous_complexPhysicalBracketOccupation i F ω start,
    complexPhysicalBracketOccupation_zero i F ω start,
    monotone_fixedTimePhysicalBracketOccupation i F ω start,
    jointNaturalHermitianOccupationProjection_self_eq_complexPhysical R hnull,
    martingale_hermitianSquare_sub_complexPhysicalBracketOccupation R hnull⟩

end

end SquareIce.FullPlaneWalk.CorrectedNaturalDiagonalProjectedOccupationOrder
