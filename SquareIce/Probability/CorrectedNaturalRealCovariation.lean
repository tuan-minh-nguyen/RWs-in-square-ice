/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalHermitianOccupationAdaptation
import SquareIce.Probability.WhittCorrectedBrownianApplication

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Symmetrized real covariation of the corrected-natural process

The literal mixed Hermitian occupation has two real symmetric entries obtained
by averaging its two coordinate orders.  Inverse-square normalization makes
this a candidate for the real corrected-natural covariation.  This file proves
its common predictability and every-fibre path regularity, then the compensated
product martingale for real-valued corrected coordinates.  The diagonal-sum
bracket and its polarization determine both off-diagonal entries.

Prefix reconstruction, null visibility, pointwise real-valuedness, and all
normalized statistical limits remain hypotheses.  No reconstruction, bracket
limit, tightness, FCLT, QIP, or main-moment conclusion is supplied here.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalRealCovariation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationRegularity
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensator
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

/-- Real scalar used to map a complex Hermitian compensator to the real
inverse-square normalized covariation. -/
noncomputable def normalizedRealPartMap (a : ℝ) : ℂ →L[ℝ] ℝ :=
  (a ^ 2)⁻¹ • Complex.reCLM

/-- The symmetric inverse-square normalized real covariation.  Symmetrizing
before taking real parts gives exactly the diagonal-sum compensator and avoids
choosing one of two conditional-expectation versions of the mixed entry. -/
noncomputable def normalizedRealCovariation
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) : ℝ≥0 → QuenchedSpace → ℝ :=
  fun t z => (1 / 2 : ℝ) •
    (normalizedRealPartMap a (fixedTimeHermitianOccupation i j F ω start t z) +
      normalizedRealPartMap a (fixedTimeHermitianOccupation j i F ω start t z))

/-- Bounds for sums of real bounded-variation paths.  The proof is the
triangle inequality on every monotone sampling sequence, not a monotone-path
assumption on either summand. -/
theorem locallyBoundedVariationOn_add
    {α : Type*} [LinearOrder α] {f g : α → ℝ} {s : Set α}
    (hf : LocallyBoundedVariationOn f s) (hg : LocallyBoundedVariationOn g s) :
    LocallyBoundedVariationOn (f + g) s := by
  intro a b ha hb
  apply ne_of_lt
  calc
    eVariationOn (f + g) (s ∩ Set.Icc a b) ≤
        eVariationOn f (s ∩ Set.Icc a b) + eVariationOn g (s ∩ Set.Icc a b) := by
      unfold eVariationOn
      refine iSup_le ?_
      rintro ⟨n, u, hu, hus⟩
      calc
        (∑ i ∈ Finset.range n,
            edist ((f + g) (u (i + 1))) ((f + g) (u i))) ≤
            ∑ i ∈ Finset.range n,
              (edist (f (u (i + 1))) (f (u i)) +
                edist (g (u (i + 1))) (g (u i))) := by
          apply Finset.sum_le_sum
          intro i _hi
          exact edist_add_add_le _ _ _ _
        _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
              ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := by
          rw [Finset.sum_add_distrib]
        _ ≤ eVariationOn f (s ∩ Set.Icc a b) +
              eVariationOn g (s ∩ Set.Icc a b) := by
          exact add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨(hf a b ha hb).lt_top, (hg a b ha hb).lt_top⟩

/-- The normalized real covariation is symmetric on every fibre and at every
real time, including at normalization zero. -/
theorem normalizedRealCovariation_swap
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (t : ℝ≥0) (z : QuenchedSpace) :
    normalizedRealCovariation a i j F ω start t z =
      normalizedRealCovariation a j i F ω start t z := by
  unfold normalizedRealCovariation
  rw [add_comm]

/-- Reconstruction and null visibility give one common predictable normalized
real covariation for every ordered pair. -/
theorem isStronglyPredictable_normalizedRealCovariation
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction r F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration r F ω start s] A)
    (a : ℝ) (i j : Axis) :
    IsStronglyPredictable (jointCorrectedNaturalFiltration F ω start)
      (normalizedRealCovariation a i j F ω start) := by
  have hij := (normalizedRealPartMap a).continuous.comp_stronglyMeasurable
    (isStronglyPredictable_fixedTimeHermitianOccupation_of_reconstruction R hnull i j)
  have hji := (normalizedRealPartMap a).continuous.comp_stronglyMeasurable
    (isStronglyPredictable_fixedTimeHermitianOccupation_of_reconstruction R hnull j i)
  exact (hij.add hji).const_smul (1 / 2 : ℝ)

/-- Pointwise-in-time integrability of the common normalized real
covariation. -/
theorem integrable_normalizedRealCovariation
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (t : ℝ≥0) :
    Integrable (normalizedRealCovariation a i j F ω start t)
      (independentQuenchedLaw ω start) := by
  have hij := (normalizedRealPartMap a).integrable_comp
    (integrable_fixedTimeHermitianOccupation i j F ω start t)
  have hji := (normalizedRealPartMap a).integrable_comp
    (integrable_fixedTimeHermitianOccupation j i F ω start t)
  exact (hij.add hji).smul (1 / 2 : ℝ)

/-- The normalized real covariation is continuous on every clock/choice
fibre, not merely on an almost-everywhere event. -/
theorem continuous_normalizedRealCovariation
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (z : QuenchedSpace) :
    Continuous (fun t : ℝ≥0 => normalizedRealCovariation a i j F ω start t z) := by
  unfold normalizedRealCovariation
  exact (continuous_const_smul (1 / 2 : ℝ)).comp
    (((normalizedRealPartMap a).continuous.comp
        (continuous_fixedTimeHermitianOccupation i j F ω start z)).add
      ((normalizedRealPartMap a).continuous.comp
        (continuous_fixedTimeHermitianOccupation j i F ω start z)))

/-- Every normalized real covariation path has locally bounded variation on
its literal nonnegative-time domain. -/
theorem locallyBoundedVariationOn_normalizedRealCovariation
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (z : QuenchedSpace) :
    LocallyBoundedVariationOn
      (fun t : ℝ≥0 => normalizedRealCovariation a i j F ω start t z) Set.univ := by
  have hij : LocallyBoundedVariationOn
      (fun t : ℝ≥0 => normalizedRealPartMap a
        (fixedTimeHermitianOccupation i j F ω start t z)) Set.univ := by
    intro c d hc hd
    simpa only [Function.comp_def] using
      (normalizedRealPartMap a).lipschitz.comp_boundedVariationOn
        (locallyBoundedVariationOn_fixedTimeHermitianOccupation i j F ω start z c d hc hd)
  have hji : LocallyBoundedVariationOn
      (fun t : ℝ≥0 => normalizedRealPartMap a
        (fixedTimeHermitianOccupation j i F ω start t z)) Set.univ := by
    intro c d hc hd
    simpa only [Function.comp_def] using
      (normalizedRealPartMap a).lipschitz.comp_boundedVariationOn
        (locallyBoundedVariationOn_fixedTimeHermitianOccupation j i F ω start z c d hc hd)
  simpa only [normalizedRealCovariation, Pi.add_apply, Function.comp_def] using
    (lipschitzWith_smul (1 / 2 : ℝ)).comp_locallyBoundedVariationOn
      (locallyBoundedVariationOn_add hij hji)

/-- The common normalized real covariation starts at zero on every fibre. -/
@[simp] theorem normalizedRealCovariation_zero
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (z : QuenchedSpace) :
    normalizedRealCovariation a i j F ω start 0 z = 0 := by
  simp [normalizedRealCovariation, normalizedRealPartMap]

/-- For pointwise-real corrected coordinates, the normalized real symmetric
covariation compensates the literal product of the two normalized real
coordinates.  The imaginary-product obstruction is excluded only by `hreal`,
which is deliberately quantified over both axes, all times and all fibres. -/
theorem martingale_normalizedRealCovariation
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction r F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration r F ω start s] A)
    (a : ℝ) (i j : Axis)
    (hreal : ∀ (t : ℝ≥0) (z : QuenchedSpace) (k : Axis),
      (realizedCorrectedVectorProcess F ω start t z k).im = 0) :
    Martingale (fun (t : ℝ≥0) z =>
      (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re) *
        (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z j).re) -
      normalizedRealCovariation a i j F ω start t z)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start) := by
  have hY (k : Axis) (t : ℝ≥0) :
      StronglyMeasurable[jointCorrectedNaturalFiltration F ω start t]
        (fun z => a⁻¹ * (realizedCorrectedVectorProcess F ω start t z k).re) := by
    simpa only [realizedCorrectedVectorProcess] using
      (Complex.continuous_re.comp_stronglyMeasurable
        (stronglyAdapted_realizedContinuousCorrectedProcess_joint k F ω start t)).const_mul a⁻¹
  have hmap {X : ℝ≥0 → QuenchedSpace → ℂ}
      (hX : Martingale X (jointCorrectedNaturalFiltration F ω start)
        (independentQuenchedLaw ω start)) :
      Martingale (fun t z => normalizedRealPartMap a (X t z))
        (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start) := by
    refine ⟨fun t => (normalizedRealPartMap a).continuous.comp_stronglyMeasurable
      (hX.stronglyAdapted t), ?_⟩
    intro s t hst
    have hcomm := (normalizedRealPartMap a).comp_condExp_comm
      (μ := independentQuenchedLaw ω start)
      (m := jointCorrectedNaturalFiltration F ω start s) (hX.integrable t)
    have hm := hX.condExp_ae_eq hst
    change (independentQuenchedLaw ω start)[(normalizedRealPartMap a) ∘ X t |
      jointCorrectedNaturalFiltration F ω start s] =ᵐ[independentQuenchedLaw ω start]
      (normalizedRealPartMap a) ∘ X s
    filter_upwards [hcomm, hm] with z hz hzm
    simp only [Function.comp_apply] at hz ⊢
    rw [← hz, hzm]
  have hrawReal (k l : Axis) :
      Martingale (fun (t : ℝ≥0) z =>
        (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z k).re) *
          (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z l).re) -
        normalizedRealPartMap a (fixedTimeHermitianOccupation k l F ω start t z))
        (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start) := by
    refine (hmap (martingale_hermitianProduct_sub_fixedTimeOccupation_of_reconstruction
      R hnull k l)).congr ?_ ?_
    · intro t
      exact ((hY k t).mul (hY l t)).sub
        ((normalizedRealPartMap a).continuous.comp_stronglyMeasurable
          ((isStronglyPredictable_fixedTimeHermitianOccupation_of_reconstruction
            R hnull k l).stronglyAdapted t))
    · intro t
      filter_upwards with z
      simp only [normalizedRealPartMap, _root_.smul_apply,
        Complex.reCLM_apply, smul_eq_mul, map_sub,
        Complex.mul_re, Complex.conj_re, Complex.conj_im,
        hreal t z k, hreal t z l]
      rw [← inv_pow]
      ring
  have htarget : StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
      (fun t z =>
        (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re) *
          (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z j).re) -
        normalizedRealCovariation a i j F ω start t z) := by
    intro t
    exact ((hY i t).mul (hY j t)).sub
      ((isStronglyPredictable_normalizedRealCovariation R hnull a i j).stronglyAdapted t)
  refine (((hrawReal i j).add (hrawReal j i)).smul (1 / 2 : ℝ)).congr htarget ?_
  intro t
  filter_upwards with z
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, normalizedRealCovariation]
  ring

/-- Complete continuous corrected-natural real covariation package.  Its
continuity clause is stronger than càdlàg regularity, and it uses exactly the
same normalized real process and common joint-natural filtration as the
compensated-product martingale. -/
theorem normalizedRealCovariation_package
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction r F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration r F ω start s] A)
    (a : ℝ) (i j : Axis)
    (hreal : ∀ (t : ℝ≥0) (z : QuenchedSpace) (k : Axis),
      (realizedCorrectedVectorProcess F ω start t z k).im = 0) :
    (∀ t, Integrable (normalizedRealCovariation a i j F ω start t)
        (independentQuenchedLaw ω start)) ∧
    IsStronglyPredictable (jointCorrectedNaturalFiltration F ω start)
      (normalizedRealCovariation a i j F ω start) ∧
    (∀ z, LocallyBoundedVariationOn
      (fun t => normalizedRealCovariation a i j F ω start t z) Set.univ) ∧
    (∀ z, Continuous (fun t => normalizedRealCovariation a i j F ω start t z)) ∧
    (∀ z, normalizedRealCovariation a i j F ω start 0 z = 0) ∧
    Martingale (fun (t : ℝ≥0) z =>
      (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re) *
        (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z j).re) -
      normalizedRealCovariation a i j F ω start t z)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start) := by
  exact ⟨integrable_normalizedRealCovariation a i j F ω start,
    isStronglyPredictable_normalizedRealCovariation R hnull a i j,
    locallyBoundedVariationOn_normalizedRealCovariation a i j F ω start,
    continuous_normalizedRealCovariation a i j F ω start,
    normalizedRealCovariation_zero a i j F ω start,
    martingale_normalizedRealCovariation R hnull a i j hreal⟩

/-- The real covariation of the normalized $e_1+e_2$ response.  The factor
two multiplies the already symmetrized mixed entry, so no conjugate-symmetry
choice is needed. -/
noncomputable def normalizedRealDiagonalSumCovariation
    (a : ℝ) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ℝ≥0 → QuenchedSpace → ℝ :=
  fun t z => normalizedRealCovariation a 0 0 F ω start t z +
    2 * normalizedRealCovariation a 0 1 F ω start t z +
    normalizedRealCovariation a 1 1 F ω start t z

/-- The square of the normalized $e_1+e_2$ corrected response, compensated by
its common real covariation.  This is an actual continuous-time martingale,
not a raw pre-stopping or finite-grid covariance identity. -/
theorem martingale_normalizedRealDiagonalSum
    {r : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction r F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration r F ω start s] A)
    (a : ℝ)
    (hreal : ∀ (t : ℝ≥0) (z : QuenchedSpace) (k : Axis),
      (realizedCorrectedVectorProcess F ω start t z k).im = 0) :
    Martingale (fun (t : ℝ≥0) z =>
      ((a⁻¹ * (realizedCorrectedVectorProcess F ω start t z 0).re) +
        (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z 1).re)) *
      ((a⁻¹ * (realizedCorrectedVectorProcess F ω start t z 0).re) +
        (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z 1).re)) -
      normalizedRealDiagonalSumCovariation a F ω start t z)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start) := by
  have hY (k : Axis) (t : ℝ≥0) :
      StronglyMeasurable[jointCorrectedNaturalFiltration F ω start t]
        (fun z => a⁻¹ * (realizedCorrectedVectorProcess F ω start t z k).re) := by
    simpa only [realizedCorrectedVectorProcess] using
      (Complex.continuous_re.comp_stronglyMeasurable
        (stronglyAdapted_realizedContinuousCorrectedProcess_joint k F ω start t)).const_mul a⁻¹
  have hB (k l : Axis) :
      StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
        (normalizedRealCovariation a k l F ω start) :=
    (isStronglyPredictable_normalizedRealCovariation R hnull a k l).stronglyAdapted
  have htarget : StronglyAdapted (jointCorrectedNaturalFiltration F ω start)
      (fun t z =>
        ((a⁻¹ * (realizedCorrectedVectorProcess F ω start t z 0).re) +
          (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z 1).re)) *
        ((a⁻¹ * (realizedCorrectedVectorProcess F ω start t z 0).re) +
          (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z 1).re)) -
        normalizedRealDiagonalSumCovariation a F ω start t z) := by
    intro t
    convert (((hY 0 t).add (hY 1 t)).mul ((hY 0 t).add (hY 1 t))).sub
      (((hB 0 0 t).add ((hB 0 1 t).const_mul 2)).add (hB 1 1 t)) using 1
    ext z
    rfl
  have h00 := martingale_normalizedRealCovariation R hnull a 0 0 hreal
  have h01 := martingale_normalizedRealCovariation R hnull a 0 1 hreal
  have h11 := martingale_normalizedRealCovariation R hnull a 1 1 hreal
  refine (h00.add ((h01.smul 2).add h11)).congr htarget ?_
  intro t
  filter_upwards with z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    normalizedRealDiagonalSumCovariation]
  ring

/-- Exact polarized recovery of the symmetric off-diagonal entry from the two
axis brackets and the diagonal-sum bracket. -/
theorem two_mul_normalizedRealCovariation_zero_one
    (a : ℝ) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) (z : QuenchedSpace) :
    2 * normalizedRealCovariation a 0 1 F ω start t z =
      normalizedRealDiagonalSumCovariation a F ω start t z -
        normalizedRealCovariation a 0 0 F ω start t z -
        normalizedRealCovariation a 1 1 F ω start t z := by
  unfold normalizedRealDiagonalSumCovariation
  ring

/-- Three almost-sure scalar bracket limits determine the full two-axis Whitt
bracket convergence predicate.  In particular, the off-diagonal limits need
no spatial independence, conditional sign independence, or zero mixed-block
assumption: they follow from the exact diagonal-sum polarization. -/
theorem correctedBracketConvergence_of_ae_axis_and_diagonalSum
    (a : ℕ → ℝ) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hmeas : ∀ (n : ℕ) (i j : Axis) (t : ℝ≥0),
      AEMeasurable (normalizedRealCovariation (a n) i j F ω start t)
        (independentQuenchedLaw ω start))
    (h0 : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂independentQuenchedLaw ω start,
      Tendsto (fun n => normalizedRealCovariation (a n) 0 0 F ω start t z)
        atTop (𝓝 (t : ℝ)))
    (h1 : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂independentQuenchedLaw ω start,
      Tendsto (fun n => normalizedRealCovariation (a n) 1 1 F ω start t z)
        atTop (𝓝 (t : ℝ)))
    (hplus : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂independentQuenchedLaw ω start,
      Tendsto (fun n => normalizedRealDiagonalSumCovariation (a n) F ω start t z)
        atTop (𝓝 (2 * (t : ℝ)))) :
    CorrectedBracketConvergence
      (fun n i j t z => normalizedRealCovariation (a n) i j F ω start t z)
      (independentQuenchedLaw ω start) := by
  have htransport {c : ℝ} {X : ℕ → QuenchedSpace → ℝ}
      (hX : ∀ n, AEMeasurable (X n) (independentQuenchedLaw ω start))
      (hlim : ∀ᵐ z ∂independentQuenchedLaw ω start,
        Tendsto (fun n => X n z) atTop (𝓝 c)) :
      TendstoInDistribution X atTop (fun _ : Unit => c)
        (fun _ => independentQuenchedLaw ω start) (Measure.dirac ()) := by
    have h := tendstoInDistribution_of_ae_tendsto hX aemeasurable_const hlim
    refine ⟨hX, aemeasurable_const, ?_⟩
    simpa [Measure.map_const] using h.tendsto
  have hoff01 : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂independentQuenchedLaw ω start,
      Tendsto (fun n => normalizedRealCovariation (a n) 0 1 F ω start t z)
        atTop (𝓝 0) := by
    intro t ht
    filter_upwards [hplus t ht, h0 t ht, h1 t ht] with z hp hz0 hz1
    have heq : (fun n => normalizedRealCovariation (a n) 0 1 F ω start t z) =
        fun n => (normalizedRealDiagonalSumCovariation (a n) F ω start t z -
          normalizedRealCovariation (a n) 0 0 F ω start t z -
          normalizedRealCovariation (a n) 1 1 F ω start t z) / 2 := by
      funext n
      have hpol := two_mul_normalizedRealCovariation_zero_one (a n) F ω start t z
      linarith
    rw [heq]
    have hlim := ((hp.sub hz0).sub hz1).div_const 2
    have hzero : (2 * (t : ℝ) - (t : ℝ) - (t : ℝ)) / 2 = 0 := by ring
    rw [hzero] at hlim
    exact hlim
  have hoff10 : ∀ (t : ℝ≥0), 0 < t → ∀ᵐ z ∂independentQuenchedLaw ω start,
      Tendsto (fun n => normalizedRealCovariation (a n) 1 0 F ω start t z)
        atTop (𝓝 0) := by
    intro t ht
    filter_upwards [hoff01 t ht] with z hz
    have heq : (fun n => normalizedRealCovariation (a n) 1 0 F ω start t z) =
        fun n => normalizedRealCovariation (a n) 0 1 F ω start t z := by
      funext n
      exact normalizedRealCovariation_swap (a n) 1 0 F ω start t z
    rw [heq]
    exact hz
  intro i j t ht
  fin_cases i <;> fin_cases j
  · simpa using htransport (fun n => hmeas n 0 0 t) (h0 t ht)
  · simpa using htransport (fun n => hmeas n 0 1 t) (hoff01 t ht)
  · simpa using htransport (fun n => hmeas n 1 0 t) (hoff10 t ht)
  · simpa using htransport (fun n => hmeas n 1 1 t) (h1 t ht)

end

end SquareIce.FullPlaneWalk.CorrectedNaturalRealCovariation
