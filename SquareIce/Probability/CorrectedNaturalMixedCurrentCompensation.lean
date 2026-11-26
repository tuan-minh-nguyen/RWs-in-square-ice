/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

All constructions and proofs in this file are native to the pinned SquareIce
source revision. No external compiled artifacts are used.
-/
import SquareIce.Probability.CorrectedNaturalNormalizedGridHermitian
import SquareIce.Probability.CorrectedNaturalProjectedCurrentMartingale

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Mixed conditional compensation of the current/unfinished correction

The next completed-arrival innovation has an exact Hermitian product moment
against its history-dependent clock/choice kernel.  This is the mixed input
needed by the signed real-time current/residue calculation.  No off diagonal
term is assumed to vanish pathwise.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalMixedCurrentCompensation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedCurrentMartingale

/-- Exact mixed second moment of the next completed-arrival innovation.
The choice part retains the actual history-dependent `nextChoiceKernel`; the
quarter is the rate-two holding variance. -/
noncomputable def completedJumpNextHermitianMoment
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {a : ℕ} (p : ((k : ↥(Finset.Iic a)) → ℝ) ×
      ((k : ↥(Finset.Iic a)) → Choice)) : ℂ :=
  (∫ c, nextCorrectedIncrement i F ω start p.2 c *
      conj (nextCorrectedIncrement j F ω start p.2 c)
    ∂nextChoiceKernel ω start a p.2) +
    ((1 / 4 : ℝ) : ℂ) *
      continuousCorrectedDrift i F ω start (prefixChoices p.2) (a + 1) *
      conj (continuousCorrectedDrift j F ω start (prefixChoices p.2) (a + 1))

/-- Exact Hermitian product moment against the next completed-arrival kernel.
Both clock/choice cross terms are integrated and vanish only by centring of
the holding variable, not by independence of the two spatial axes. -/
theorem integral_completedJumpNextInnovation_mul_conj
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {a : ℕ} (p : ((k : ↥(Finset.Iic a)) → ℝ) ×
      ((k : ↥(Finset.Iic a)) → Choice)) :
    (∫ y, completedJumpNextInnovation i F ω start (p, y) *
      conj (completedJumpNextInnovation j F ω start (p, y))
      ∂completedJumpNextKernel ω start a p) =
      completedJumpNextHermitianMoment i j F ω start p := by
  let Ji : Choice → ℂ := nextCorrectedIncrement i F ω start p.2
  let Jj : Choice → ℂ := nextCorrectedIncrement j F ω start p.2
  let di : ℂ := continuousCorrectedDrift i F ω start (prefixChoices p.2) (a + 1)
  let dj : ℂ := continuousCorrectedDrift j F ω start (prefixChoices p.2) (a + 1)
  let μ : Measure ℝ := expMeasure (2 : ℝ)
  let ν : Measure Choice := nextChoiceKernel ω start a p.2
  have hJJ : Integrable (fun y : ℝ × Choice => Ji y.2 * conj (Jj y.2)) (μ.prod ν) :=
    (Integrable.of_finite : Integrable (fun c => Ji c * conj (Jj c)) ν).comp_snd μ
  have hH : Integrable (fun y : ℝ × Choice =>
      Complex.normSq (rateTwoCenteredValue y.1) * (di * conj dj)) (μ.prod ν) :=
    ((integrable_normSq_rateTwoCenteredValue.comp_fst ν).ofReal).mul_const
      (di * conj dj)
  have hC1 : Integrable (fun y : ℝ × Choice =>
      rateTwoCenteredValue y.1 * (Ji y.2 * conj dj)) (μ.prod ν) :=
    integrable_rateTwoCenteredValue.mul_prod
      (Integrable.of_finite : Integrable (fun c => Ji c * conj dj) ν)
  have hC2 : Integrable (fun y : ℝ × Choice =>
      rateTwoCenteredValue y.1 * (di * conj (Jj y.2))) (μ.prod ν) := by
    exact integrable_rateTwoCenteredValue.mul_prod
      (Integrable.of_finite : Integrable (fun c => di * conj (Jj c)) ν)
  have hpoint (y : ℝ × Choice) :
      (Ji y.2 + rateTwoCenteredValue y.1 * di) *
          conj (Jj y.2 + rateTwoCenteredValue y.1 * dj) =
        Ji y.2 * conj (Jj y.2) +
        Complex.normSq (rateTwoCenteredValue y.1) * (di * conj dj) +
        rateTwoCenteredValue y.1 * (Ji y.2 * conj dj) +
        rateTwoCenteredValue y.1 * (di * conj (Jj y.2)) := by
    simp only [map_add, map_mul, rateTwoCenteredValue, Complex.conj_ofReal,
      Complex.normSq_ofReal]
    push_cast
    ring
  simp only [completedJumpNextInnovation, completedJumpNextKernel,
    Kernel.prod_apply, Kernel.const_apply, Kernel.prodMkLeft_apply]
  change (∫ y : ℝ × Choice, (Ji y.2 + rateTwoCenteredValue y.1 * di) *
    conj (Jj y.2 + rateTwoCenteredValue y.1 * dj) ∂μ.prod ν) = _
  simp_rw [hpoint]
  erw [integral_add ((hJJ.add hH).add hC1) hC2]
  erw [integral_add (hJJ.add hH) hC1]
  erw [integral_add hJJ hH]
  have hC1zero : (∫ y : ℝ × Choice,
      rateTwoCenteredValue y.1 * (Ji y.2 * conj dj) ∂μ.prod ν) = 0 := by
    calc
      _ = (∫ r, rateTwoCenteredValue r ∂μ) * ∫ c, (Ji c * conj dj) ∂ν :=
        integral_prod_mul rateTwoCenteredValue (fun c => Ji c * conj dj)
      _ = 0 := by rw [integral_rateTwoCenteredValue, zero_mul]
  have hC2zero : (∫ y : ℝ × Choice,
      rateTwoCenteredValue y.1 * (di * conj (Jj y.2)) ∂μ.prod ν) = 0 := by
    calc
      _ = (∫ r, rateTwoCenteredValue r ∂μ) * ∫ c, (di * conj (Jj c)) ∂ν :=
        integral_prod_mul rateTwoCenteredValue (fun c => di * conj (Jj c))
      _ = 0 := by rw [integral_rateTwoCenteredValue, zero_mul]
  rw [hC1zero, hC2zero]
  have hnorm : (∫ r, (Complex.normSq (rateTwoCenteredValue r) : ℂ) ∂μ) =
      ((1 / 4 : ℝ) : ℂ) := by
    calc
      _ = ((∫ r, Complex.normSq (rateTwoCenteredValue r) ∂μ : ℝ) : ℂ) :=
        integral_complex_ofReal
      _ = _ := by rw [integral_normSq_rateTwoCenteredValue]
  have hHint : (∫ y : ℝ × Choice,
      Complex.normSq (rateTwoCenteredValue y.1) * (di * conj dj) ∂μ.prod ν) =
      ((1 / 4 : ℝ) : ℂ) * (di * conj dj) := by
    calc
      _ = (∫ r, (Complex.normSq (rateTwoCenteredValue r) : ℂ) ∂μ) *
          ∫ _c : Choice, (di * conj dj) ∂ν :=
        integral_prod_mul (fun r => (Complex.normSq (rateTwoCenteredValue r) : ℂ))
          (fun _ => di * conj dj)
      _ = _ := by
        rw [hnorm]
        simp only [integral_const, probReal_univ, one_smul]
  rw [hHint]
  have hJJint : (∫ y : ℝ × Choice, Ji y.2 * conj (Jj y.2) ∂μ.prod ν) =
      ∫ c, Ji c * conj (Jj c) ∂ν := by
    calc
      _ = μ.real Set.univ • ∫ c, Ji c * conj (Jj c) ∂ν :=
        integral_fun_snd (fun c => Ji c * conj (Jj c))
      _ = _ := by rw [probReal_univ, one_smul]
  rw [hJJint]
  unfold completedJumpNextHermitianMoment
  dsimp [Ji, Jj, di, dj, ν]
  ring

/-- Integrability of a mixed raw completed-arrival innovation product. -/
lemma integrable_rawContinuousDynkinInnovation_mul_conj
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) :
    Integrable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      rawContinuousDynkinInnovation z.1 i F ω start z.2 k *
        conj (rawContinuousDynkinInnovation z.1 j F ω start z.2 k))
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  have hj : MemLp (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      conj (rawContinuousDynkinInnovation z.1 j F ω start z.2 k)) 2
      (dynkinQuenchedClockSkeletonLaw ω start) := by
    change MemLp (star (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      rawContinuousDynkinInnovation z.1 j F ω start z.2 k)) 2 _
    exact (memLp_rawContinuousDynkinInnovation j F ω start k).star
  exact (memLp_rawContinuousDynkinInnovation i F ω start k).integrable_mul hj

/-- Conditional mixed second moment of the next actual raw innovation on a
completed clock/choice prefix. -/
theorem condExp_rawContinuousDynkinInnovation_mul_conj_succ
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (a : ℕ) :
    (dynkinQuenchedClockSkeletonLaw ω start)[
      fun z => rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1) *
        conj (rawContinuousDynkinInnovation z.1 j F ω start z.2 (a + 1)) |
        (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE a (X := fun _ : ℕ => Choice))] =ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
      fun z => completedJumpNextHermitianMoment i j F ω start
        (completedJumpPrefix a z) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let X := completedJumpPrefix a
  let Y := completedJumpNext a
  let H := fun q => completedJumpNextInnovation i F ω start (a := a) q *
    conj (completedJumpNextInnovation j F ω start (a := a) q)
  have hXY (z : (ℕ → ℝ) × (ℕ → Choice)) : H (X z, Y z) =
      rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1) *
        conj (rawContinuousDynkinInnovation z.1 j F ω start z.2 (a + 1)) := by
    unfold H
    rw [completedJumpNextInnovation_apply, completedJumpNextInnovation_apply]
  have hfun : (fun z => rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1) *
      conj (rawContinuousDynkinInnovation z.1 j F ω start z.2 (a + 1))) =
      (fun z => H (X z, Y z)) := funext (fun z => (hXY z).symm)
  have hfi : Integrable (fun z => H (X z, Y z)) P := by
    rw [← hfun]
    exact integrable_rawContinuousDynkinInnovation_mul_conj i j F ω start (a + 1)
  have hX : Measurable X := by
    unfold X completedJumpPrefix
    fun_prop
  have hY : Measurable Y := by
    unfold Y completedJumpNext
    fun_prop
  have hH : StronglyMeasurable H :=
    (stronglyMeasurable_completedJumpNextInnovation i F ω start).mul
      (Complex.continuous_conj.comp_stronglyMeasurable
        (stronglyMeasurable_completedJumpNextInnovation j F ω start))
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := P) (X := X) (Y := Y) (f := H) hX hY.aemeasurable hH hfi
  have hdist : condDistrib Y X P =ᵐ[P.map X] completedJumpNextKernel ω start a :=
    condDistrib_completedJumpNext ω start a
  have hdist' : ∀ᵐ z ∂P, condDistrib Y X P (X z) =
      completedJumpNextKernel ω start a (X z) := ae_of_ae_map hX.aemeasurable hdist
  rw [hfun, completedJumpPast_eq_comap_prefix]
  change P[fun z => H (X z, Y z) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
    fun z => completedJumpNextHermitianMoment i j F ω start (X z)
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk]
  exact integral_completedJumpNextInnovation_mul_conj i j F ω start (X z)

private lemma condExp_conj_eq_zero_of_condExp_eq_zero
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (X : Ω → ℂ) (hX : Integrable X P)
    (hzero : P[X | m] =ᵐ[P] 0) :
    P[fun z => conj (X z) | m] =ᵐ[P] 0 := by
  have hcomm := Complex.conjCLE.toContinuousLinearMap.comp_condExp_comm
    (μ := P) (m := m) hX
  filter_upwards [hcomm, hzero] with z hz h0
  change P[fun w => conj (X w) | m] z = 0
  have hfun : (Complex.conjCLE.toContinuousLinearMap ∘ X) =
      (fun w => conj (X w)) := by
    funext w
    rfl
  rw [hfun] at hz
  calc
    _ = conj (P[X | m] z) := hz.symm
    _ = 0 := by rw [h0]; exact map_zero _

/-- Integrability of a mixed product of two finite completed-arrival values. -/
lemma integrable_completedJumpRawProcess_mul_conj
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (n : ℕ) :
    Integrable (fun z => completedJumpRawProcess i F ω start n z *
      conj (completedJumpRawProcess j F ω start n z))
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  have hj : MemLp (fun z => conj (completedJumpRawProcess j F ω start n z)) 2
      (dynkinQuenchedClockSkeletonLaw ω start) := by
    change MemLp (star (completedJumpRawProcess j F ω start n)) 2 _
    exact (memLp_completedJumpRawProcess j F ω start n).star
  exact (memLp_completedJumpRawProcess i F ω start n).integrable_mul hj

/-- The mixed Doob density at a positive completed-arrival index is exactly
the history-dependent kernel moment.  The equality is AE because the Doob
construction uses `condExp` representatives. -/
theorem completedHermitianBracketDensity_succ_ae_eq
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (a : ℕ) :
    completedHermitianBracketDensity i j F ω start (a + 1) =ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
      fun z => completedJumpNextHermitianMoment i j F ω start
        (completedJumpPrefix a z) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let m : MeasurableSpace ((ℕ → ℝ) × (ℕ → Choice)) :=
    (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
      (Filtration.piLE a (X := fun _ : ℕ => Choice))
  let Mi := completedJumpRawProcess i F ω start (a + 1)
  let Mj := completedJumpRawProcess j F ω start (a + 1)
  let Ii := fun z : (ℕ → ℝ) × (ℕ → Choice) =>
    rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1)
  let Ij := fun z : (ℕ → ℝ) × (ℕ → Choice) =>
    rawContinuousDynkinInnovation z.1 j F ω start z.2 (a + 1)
  let Q : ℕ → ((ℕ → ℝ) × (ℕ → Choice)) → ℂ := fun n z =>
    completedJumpRawProcess i F ω start n z *
      conj (completedJumpRawProcess j F ω start n z)
  have hdecomp_i (z : (ℕ → ℝ) × (ℕ → Choice)) :
      completedJumpRawProcess i F ω start (a + 2) z = Mi z + Ii z := by
    simp only [Mi, Ii, completedJumpRawProcess, Finset.sum_range_succ]
  have hdecomp_j (z : (ℕ → ℝ) × (ℕ → Choice)) :
      completedJumpRawProcess j F ω start (a + 2) z = Mj z + Ij z := by
    simp only [Mj, Ij, completedJumpRawProcess, Finset.sum_range_succ]
  have hpoint : (Q (a + 2) - Q (a + 1)) =
      (fun z => Ii z * conj (Ij z)) +
        (fun z => Mi z * conj (Ij z)) + (fun z => Ii z * conj (Mj z)) := by
    funext z
    simp only [Q, Pi.sub_apply, Pi.add_apply]
    rw [show completedJumpRawProcess i F ω start (a + 2) z = Mi z + Ii z from hdecomp_i z,
      show completedJumpRawProcess j F ω start (a + 2) z = Mj z + Ij z from hdecomp_j z]
    change (Mi z + Ii z) * conj (Mj z + Ij z) - Mi z * conj (Mj z) = _
    simp only [map_add]
    ring
  have hMi2 : MemLp Mi 2 P := memLp_completedJumpRawProcess i F ω start (a + 1)
  have hMj2 : MemLp Mj 2 P := memLp_completedJumpRawProcess j F ω start (a + 1)
  have hIi2 : MemLp Ii 2 P := memLp_rawContinuousDynkinInnovation i F ω start (a + 1)
  have hIj2 : MemLp Ij 2 P := memLp_rawContinuousDynkinInnovation j F ω start (a + 1)
  have hII : Integrable (fun z => Ii z * conj (Ij z)) P :=
    integrable_rawContinuousDynkinInnovation_mul_conj i j F ω start (a + 1)
  have hC1 : Integrable (fun z => Mi z * conj (Ij z)) P := by
    have hstar : MemLp (fun z => conj (Ij z)) 2 P := by
      change MemLp (star Ij) 2 P
      exact hIj2.star
    exact hMi2.integrable_mul hstar
  have hC2 : Integrable (fun z => Ii z * conj (Mj z)) P := by
    have hstar : MemLp (fun z => conj (Mj z)) 2 P := by
      change MemLp (star Mj) 2 P
      exact hMj2.star
    exact hIi2.integrable_mul hstar
  have hMi_m : StronglyMeasurable[m] Mi := by
    exact adapted_completedJumpRawProcess i F ω start (a + 1)
  have hMj_m : StronglyMeasurable[m] Mj := by
    exact adapted_completedJumpRawProcess j F ω start (a + 1)
  have hMiInt : Integrable Mi P := hMi2.integrable one_le_two
  have hMjInt : Integrable Mj P := hMj2.integrable one_le_two
  have hIiInt : Integrable Ii P := integrable_rawContinuousDynkinInnovation i F ω start (a + 1)
  have hIjInt : Integrable Ij P := integrable_rawContinuousDynkinInnovation j F ω start (a + 1)
  have hIi0 : P[Ii | m] =ᵐ[P] 0 := condExp_rawContinuousDynkinInnovation_succ i F ω start a
  have hIj0 : P[Ij | m] =ᵐ[P] 0 := condExp_rawContinuousDynkinInnovation_succ j F ω start a
  have hIjc0 : P[fun z => conj (Ij z) | m] =ᵐ[P] 0 :=
    condExp_conj_eq_zero_of_condExp_eq_zero Ij hIjInt hIj0
  have hpull1 := condExp_bilin_of_stronglyMeasurable_left
    (μ := P) (m := m) (ContinuousLinearMap.mul ℝ ℂ) hMi_m hC1
      (by exact hIj2.star.integrable one_le_two)
  have hC10 : P[fun z => Mi z * conj (Ij z) | m] =ᵐ[P] 0 := by
    filter_upwards [hpull1, hIjc0] with z hz h0
    change P[fun w => Mi w * conj (Ij w) | m] z =
      Mi z * P[fun w => conj (Ij w) | m] z at hz
    simp only [Pi.zero_apply] at h0
    calc
      _ = Mi z * P[fun w => conj (Ij w) | m] z := hz
      _ = 0 := by rw [h0, mul_zero]
  have hpull2 := condExp_bilin_of_stronglyMeasurable_right
    (μ := P) (m := m) (ContinuousLinearMap.mul ℝ ℂ)
      (Complex.continuous_conj.comp_stronglyMeasurable hMj_m) hC2 hIiInt
  have hC20 : P[fun z => Ii z * conj (Mj z) | m] =ᵐ[P] 0 := by
    filter_upwards [hpull2, hIi0] with z hz h0
    change P[fun w => Ii w * conj (Mj w) | m] z =
      P[Ii | m] z * conj (Mj z) at hz
    simp only [Pi.zero_apply] at h0
    calc
      _ = P[Ii | m] z * conj (Mj z) := hz
      _ = 0 := by rw [h0, zero_mul]
  have hadd := condExp_add (hII.add hC1) hC2 m
  have hadd' := condExp_add hII hC1 m
  have hpoint_ae : (Q (a + 2) - Q (a + 1)) =ᵐ[P]
      (fun z => Ii z * conj (Ij z)) +
        (fun z => Mi z * conj (Ij z)) + (fun z => Ii z * conj (Mj z)) :=
    Filter.EventuallyEq.of_eq hpoint
  have hchange := condExp_congr_ae (μ := P) (m := m) hpoint_ae
  have hIIcond : P[fun z => Ii z * conj (Ij z) | m] =ᵐ[P]
      fun z => completedJumpNextHermitianMoment i j F ω start (completedJumpPrefix a z) :=
    condExp_rawContinuousDynkinInnovation_mul_conj_succ i j F ω start a
  have hdensity (z : (ℕ → ℝ) × (ℕ → Choice)) :
      completedHermitianBracketDensity i j F ω start (a + 1) z =
        P[Q (a + 2) - Q (a + 1) | m] z := by
    unfold completedHermitianBracketDensity completedJumpHermitianCovariation
    change predictablePart Q completedJumpFiltration P (a + 2) z -
      predictablePart Q completedJumpFiltration P (a + 1) z = _
    rw [predictablePart_add_one]
    change predictablePart Q completedJumpFiltration P (a + 1) z +
        P[Q (a + 2) - Q (a + 1) | m] z -
        predictablePart Q completedJumpFiltration P (a + 1) z = _
    abel
  change completedHermitianBracketDensity i j F ω start (a + 1) =ᵐ[P] _
  filter_upwards [hchange, hadd, hadd', hC10, hC20, hIIcond] with z hch ha hb h1 h2 hIIz
  rw [hdensity]
  rw [hch]
  change P[(fun w => Ii w * conj (Ij w)) + (fun w => Mi w * conj (Ij w)) +
    (fun w => Ii w * conj (Mj w)) | m] z = _
  rw [ha]
  simp only [Pi.add_apply]
  rw [hb]
  simp only [Pi.add_apply]
  rw [h1, h2, hIIz]
  simp

/-- Mixed next-correction moment against the real-time residual/choice kernel.
The two minus signs cancel in the Hermitian product. -/
theorem integral_realTimeNextCorrection_mul_conj
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {a : ℕ} (p : (↥(Finset.range (a + 1)) → ℝ) ×
      ((k : ↥(Finset.Iic a)) → Choice)) :
    (∫ y, realTimeNextCorrection i F ω start (p, y) *
      conj (realTimeNextCorrection j F ω start (p, y))
      ∂realTimeNextKernel ω start a p) =
      completedJumpNextHermitianMoment i j F ω start
        ((fun _ : ↥(Finset.Iic a) => (0 : ℝ)), p.2) := by
  let dummy : ((k : ↥(Finset.Iic a)) → ℝ) × ((k : ↥(Finset.Iic a)) → Choice) :=
    (fun _ => 0, p.2)
  have hK : realTimeNextKernel ω start a p = completedJumpNextKernel ω start a dummy := by
    rw [realTimeNextKernel, completedJumpNextKernel]
    simp only [Kernel.prod_apply, Kernel.const_apply, Kernel.prodMkLeft_apply]
    rfl
  rw [hK]
  have hfun : (fun y => realTimeNextCorrection i F ω start (p, y) *
      conj (realTimeNextCorrection j F ω start (p, y))) =
      (fun y => completedJumpNextInnovation i F ω start (dummy, y) *
        conj (completedJumpNextInnovation j F ω start (dummy, y))) := by
    funext y
    unfold realTimeNextCorrection completedJumpNextInnovation
    dsimp [dummy]
    simp only [map_sub, map_neg, map_add]
    ring
  rw [hfun, integral_completedJumpNextInnovation_mul_conj]

private lemma memLp_cond_of_memLp_mixed {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {A : Set Ω} {f : Ω → E} {p : ℝ≥0∞}
    (hA : P A ≠ 0) (hf : MemLp f p P) : MemLp f p (P[|A]) := by
  unfold ProbabilityTheory.cond
  exact (hf.restrict A).smul_measure (by simp [hA])

/-- On a positive-count real-time stratum, the mixed unfinished-correction
product has conditional mean exactly the completed mixed Doob density. -/
theorem condExp_unfinishedStraddleCorrection_mul_conj_succ
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (a : ℕ) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
    Q[(fun z => unfinishedStraddleCorrection i F ω start (s : ℝ) (a + 1) z *
        conj (unfinishedStraddleCorrection j F ω start (s : ℝ) (a + 1) z)) |
      realTimeStratumPast (a + 1)] =ᵐ[Q]
      completedHermitianBracketDensity i j F ω start (a + 1) := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) (a + 1)]
  let X := realTimePast a
  let Y := realTimeNext (s : ℝ) a
  let H := fun q => realTimeNextCorrection i F ω start (a := a) q *
    conj (realTimeNextCorrection j F ω start (a := a) q)
  let Ri := unfinishedStraddleCorrection i F ω start (s : ℝ) (a + 1)
  let Rj := unfinishedStraddleCorrection j F ω start (s : ℝ) (a + 1)
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) (a + 1))
  have hfun : (fun z => Ri z * conj (Rj z)) = fun z => H (X z, Y z) := by
    funext z
    dsimp [H, Ri, Rj]
    rw [← realTimeNextCorrection_apply i F ω start z,
      ← realTimeNextCorrection_apply j F ω start z]
  have hRimem : MemLp Ri 2 Q := by
    apply (memLp_two_iff_integrable_sq_norm
      (measurable_unfinishedStraddleCorrection i F ω start (s : ℝ) (a + 1)).aestronglyMeasurable).2
    simpa only [Complex.normSq_eq_norm_sq] using
      integrable_normSq_unfinishedStraddleCorrection_cond i F ω start (s.coe_pos.mpr hs) (a + 1)
  have hRjmem : MemLp Rj 2 Q := by
    apply (memLp_two_iff_integrable_sq_norm
      (measurable_unfinishedStraddleCorrection j F ω start (s : ℝ) (a + 1)).aestronglyMeasurable).2
    simpa only [Complex.normSq_eq_norm_sq] using
      integrable_normSq_unfinishedStraddleCorrection_cond j F ω start (s.coe_pos.mpr hs) (a + 1)
  have hfi : Integrable (fun z => H (X z, Y z)) Q := by
    rw [← hfun]
    have hstar : MemLp (fun z => conj (Rj z)) 2 Q := by
      change MemLp (star Rj) 2 Q
      exact hRjmem.star
    exact hRimem.integrable_mul hstar
  have hHm : StronglyMeasurable H :=
    (stronglyMeasurable_realTimeNextCorrection i F ω start).mul
      (Complex.continuous_conj.comp_stronglyMeasurable
        (stronglyMeasurable_realTimeNextCorrection j F ω start))
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := Q) (X := X) (Y := Y) (f := H)
    (measurable_realTimePast a) (measurable_realTimeNext (s : ℝ) a).aemeasurable
    hHm hfi
  have hdist : condDistrib Y X Q =ᵐ[Q.map X] realTimeNextKernel ω start a :=
    condDistrib_realTimeNext_succ ω start (s.coe_pos.mpr hs) a
  have hdist' : ∀ᵐ z ∂Q, condDistrib Y X Q (X z) = realTimeNextKernel ω start a (X z) :=
    ae_of_ae_map (measurable_realTimePast a).aemeasurable hdist
  have hkernel : Q[fun z => Ri z * conj (Rj z) | realTimeStratumPast (a + 1)] =ᵐ[Q]
      fun z => completedJumpNextHermitianMoment i j F ω start
        ((fun _ : ↥(Finset.Iic a) => (0 : ℝ)), (realTimePast a z).2) := by
    rw [hfun]
    change Q[fun z => H (X z, Y z) | MeasurableSpace.comap X inferInstance] =ᵐ[Q] _
    filter_upwards [hcond, hdist'] with z hz hk
    rw [hz, hk, integral_realTimeNextCorrection_mul_conj]
  have hbracketP : completedHermitianBracketDensity i j F ω start (a + 1) =ᵐ[P]
      fun z => completedJumpNextHermitianMoment i j F ω start (completedJumpPrefix a z) := by
    simpa only [P, independentQuenchedLaw_eq_dynkin] using
      completedHermitianBracketDensity_succ_ae_eq i j F ω start a
  have hbracketQ : completedHermitianBracketDensity i j F ω start (a + 1) =ᵐ[Q]
      fun z => completedJumpNextHermitianMoment i j F ω start (completedJumpPrefix a z) :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le hbracketP
  change Q[fun z => Ri z * conj (Rj z) | realTimeStratumPast (a + 1)] =ᵐ[Q]
    completedHermitianBracketDensity i j F ω start (a + 1)
  filter_upwards [hkernel, hbracketQ] with z hz hb
  rw [hz]
  change completedJumpNextHermitianMoment i j F ω start
    ((fun _ : ↥(Finset.Iic a) => (0 : ℝ)), (realTimePast a z).2) = _
  rw [hb]
  rfl

private lemma condExp_unfinishedHermitianResidue_sub
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (Xi Xj Ri Rj B : Ω → ℂ) (hXi : StronglyMeasurable[m] Xi)
    (hXj : StronglyMeasurable[m] Xj) (hXimem : MemLp Xi 2 P)
    (hXjmem : MemLp Xj 2 P) (hRimem : MemLp Ri 2 P) (hRjmem : MemLp Rj 2 P)
    (hRiint : Integrable Ri P) (hRjint : Integrable Rj P)
    (hRizero : P[Ri | m] =ᵐ[P] 0) (hRjzero : P[Rj | m] =ᵐ[P] 0)
    (hRR : P[fun z => Ri z * conj (Rj z) | m] =ᵐ[P] B) :
    P[fun z => unfinishedHermitianResidue (Xi z - Ri z) (Xj z - Rj z)
      (Ri z) (Rj z) | m] =ᵐ[P] -B := by
  let _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  let _ : SigmaFinite (P.trim hm) := inferInstance
  have hRRint : Integrable (fun z => Ri z * conj (Rj z)) P := by
    have hstar : MemLp (fun z => conj (Rj z)) 2 P := by
      change MemLp (star Rj) 2 P
      exact hRjmem.star
    exact hRimem.integrable_mul hstar
  have hC1int : Integrable (fun z => Xi z * conj (Rj z)) P := by
    have hstar : MemLp (fun z => conj (Rj z)) 2 P := by
      change MemLp (star Rj) 2 P
      exact hRjmem.star
    exact hXimem.integrable_mul hstar
  have hC2int : Integrable (fun z => Ri z * conj (Xj z)) P := by
    have hstar : MemLp (fun z => conj (Xj z)) 2 P := by
      change MemLp (star Xj) 2 P
      exact hXjmem.star
    exact hRimem.integrable_mul hstar
  have hRjcint : Integrable (fun z => conj (Rj z)) P := by
    exact hRjmem.star.integrable one_le_two
  have hRjc0 : P[fun z => conj (Rj z) | m] =ᵐ[P] 0 :=
    condExp_conj_eq_zero_of_condExp_eq_zero Rj hRjint hRjzero
  have hpull1 := condExp_bilin_of_stronglyMeasurable_left
    (μ := P) (m := m) (ContinuousLinearMap.mul ℝ ℂ) hXi hC1int hRjcint
  have hC10 : P[fun z => Xi z * conj (Rj z) | m] =ᵐ[P] 0 := by
    filter_upwards [hpull1, hRjc0] with z hz h0
    change P[fun w => Xi w * conj (Rj w) | m] z =
      Xi z * P[fun w => conj (Rj w) | m] z at hz
    simp only [Pi.zero_apply] at h0
    change P[fun w => Xi w * conj (Rj w) | m] z = 0
    rw [hz, h0, mul_zero]
  have hpull2 := condExp_bilin_of_stronglyMeasurable_right
    (μ := P) (m := m) (ContinuousLinearMap.mul ℝ ℂ)
      (Complex.continuous_conj.comp_stronglyMeasurable hXj) hC2int hRiint
  have hC20 : P[fun z => Ri z * conj (Xj z) | m] =ᵐ[P] 0 := by
    filter_upwards [hpull2, hRizero] with z hz h0
    change P[fun w => Ri w * conj (Xj w) | m] z =
      P[Ri | m] z * conj (Xj z) at hz
    simp only [Pi.zero_apply] at h0
    change P[fun w => Ri w * conj (Xj w) | m] z = 0
    rw [hz, h0, zero_mul]
  have hpoint : (fun z => unfinishedHermitianResidue (Xi z - Ri z) (Xj z - Rj z)
      (Ri z) (Rj z)) = -(fun z => Ri z * conj (Rj z)) +
        (fun z => Xi z * conj (Rj z)) + (fun z => Ri z * conj (Xj z)) := by
    funext z
    simp only [Pi.add_apply, Pi.neg_apply]
    unfold unfinishedHermitianResidue
    simp only [map_sub]
    ring
  have hchange := condExp_congr_ae (μ := P) (m := m) hpoint.eventuallyEq
  have hadd := condExp_add (hRRint.neg.add hC1int) hC2int m
  have hadd' := condExp_add hRRint.neg hC1int m
  have hneg := condExp_neg (fun z => Ri z * conj (Rj z)) m (μ := P)
  filter_upwards [hchange, hadd, hadd', hneg, hC10, hC20, hRR]
    with z hch ha hb hn h1 h2 hRRz
  change P[fun w => unfinishedHermitianResidue (Xi w - Ri w) (Xj w - Rj w)
    (Ri w) (Rj w) | m] z = (-B) z
  rw [hch]
  change P[-(fun w => Ri w * conj (Rj w)) + (fun w => Xi w * conj (Rj w)) +
    (fun w => Ri w * conj (Xj w)) | m] z = (-B) z
  rw [ha]
  simp only [Pi.add_apply]
  rw [hb]
  simp only [Pi.add_apply, Pi.neg_apply] at hn ⊢
  rw [hn]
  rw [h1, h2]
  simp only [Pi.zero_apply, add_zero]
  rw [hRRz]

private lemma stronglyMeasurable_realTimeAgeDriftCorrection_mixed
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) (k : ℕ) :
    StronglyMeasurable[realTimeStratumPast k]
      (realTimeAgeDriftCorrection i F ω start s k) := by
  cases k with
  | zero =>
      change StronglyMeasurable[⊥] (fun z : QuenchedSpace =>
        (s : ℂ) * continuousCorrectedDrift i F ω start z.2 0)
      have heq : (fun z : QuenchedSpace => (s : ℂ) *
          continuousCorrectedDrift i F ω start z.2 0) =
          (fun _ : QuenchedSpace => (s : ℂ) *
            (drift i (translate start ω) +
              complexEnvironmentGenerator F.toFun (translate start ω))) := by
        funext z
        simp [continuousCorrectedDrift, environmentSeen]
      rw [heq]
      exact stronglyMeasurable_const
  | succ a =>
      let m := realTimeStratumPast (a + 1)
      have hp : Measurable[m] (realTimePast a) := Measurable.of_comap_le le_rfl
      have hage : Measurable[m] (fun z => realTimeCurrentAge s (realTimePast a z).1) :=
        (measurable_realTimeCurrentAge s a).comp (measurable_fst.comp hp)
      have hdrift : Measurable[m] (fun z : QuenchedSpace =>
          continuousCorrectedDrift i F ω start
            (prefixChoices (frestrictLe a z.2)) (a + 1)) :=
        (measurable_of_countable (fun h : (j : ↥(Finset.Iic a)) → Choice =>
          continuousCorrectedDrift i F ω start (prefixChoices h) (a + 1))).comp
            (measurable_snd.comp hp)
      exact (Complex.measurable_ofReal.comp hage).stronglyMeasurable.mul
        hdrift.stronglyMeasurable

/-- Signed conditional mean of the complete mixed unfinished residue on a
positive-count stratum.  It is minus the mixed Doob density, with both
self/cross terms retained. -/
theorem condExp_unfinishedHermitianResidue_succ
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (a : ℕ) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
    Q[(fun z => unfinishedHermitianResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (s : ℝ)) z)
        (stoppedValue (completedJumpRawProcess j F ω start)
          (firstArrivalAfter (s : ℝ)) z)
        (unfinishedStraddleCorrection i F ω start (s : ℝ) (a + 1) z)
        (unfinishedStraddleCorrection j F ω start (s : ℝ) (a + 1) z)) |
      realTimeStratumPast (a + 1)] =ᵐ[Q]
      -(completedHermitianBracketDensity i j F ω start (a + 1)) := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) (a + 1)]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) (a + 1))
  let Mi := stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ))
  let Mj := stoppedValue (completedJumpRawProcess j F ω start) (firstArrivalAfter (s : ℝ))
  let Ri := unfinishedStraddleCorrection i F ω start (s : ℝ) (a + 1)
  let Rj := unfinishedStraddleCorrection j F ω start (s : ℝ) (a + 1)
  let Xi : QuenchedSpace → ℂ := fun z => completedJumpRawProcess i F ω start (a + 1) z -
    realTimeAgeDriftCorrection i F ω start (s : ℝ) (a + 1) z
  let Xj : QuenchedSpace → ℂ := fun z => completedJumpRawProcess j F ω start (a + 1) z -
    realTimeAgeDriftCorrection j F ω start (s : ℝ) (a + 1) z
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  have hmem (l : Axis) : MemLp (unfinishedStraddleCorrection l F ω start (s : ℝ) (a + 1)) 2 Q := by
    apply (memLp_two_iff_integrable_sq_norm
      (measurable_unfinishedStraddleCorrection l F ω start (s : ℝ) (a + 1)).aestronglyMeasurable).2
    simpa only [Complex.normSq_eq_norm_sq] using
      integrable_normSq_unfinishedStraddleCorrection_cond l F ω start (s.coe_pos.mpr hs) (a + 1)
  have hdec (l : Axis) :
      (stoppedValue (completedJumpRawProcess l F ω start) (firstArrivalAfter (s : ℝ))) =ᵐ[Q]
        (fun z => completedJumpRawProcess l F ω start (a + 1) z -
          realTimeAgeDriftCorrection l F ω start (s : ℝ) (a + 1) z) -
        unfinishedStraddleCorrection l F ω start (s : ℝ) (a + 1) := by
    filter_upwards [hgood, ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) (a + 1))]
      with z hg hz
    rw [stoppedValue_completedJumpRawProcess_straddle z hg l F ω start hz]
    have hsum : completedJumpRawProcess l F ω start (a + 2) z =
        completedJumpRawProcess l F ω start (a + 1) z +
          rawContinuousDynkinInnovation z.1 l F ω start z.2 (a + 1) := by
      simp [completedJumpRawProcess, Finset.sum_range_succ]
    rw [hsum, raw_eq_neg_unfinished_sub_ageCorrection]
    change _ = (completedJumpRawProcess l F ω start (a + 1) z -
      realTimeAgeDriftCorrection l F ω start (s : ℝ) (a + 1) z) -
      unfinishedStraddleCorrection l F ω start (s : ℝ) (a + 1) z
    ring
  have hMi : Mi =ᵐ[Q] Xi - Ri := hdec i
  have hMj : Mj =ᵐ[Q] Xj - Rj := hdec j
  have hMX_i : (fun z => Mi z + Ri z) =ᵐ[Q] Xi := by
    filter_upwards [hMi] with z hz
    change Mi z = Xi z - Ri z at hz
    rw [hz]
    ring
  have hMX_j : (fun z => Mj z + Rj z) =ᵐ[Q] Xj := by
    filter_upwards [hMj] with z hz
    change Mj z = Xj z - Rj z at hz
    rw [hz]
    ring
  have hMimem : MemLp Mi 2 Q := memLp_cond_of_memLp_mixed
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) (a + 1))
    (memLp_completedJumpRawProcess_firstArrivalAfter_two_independent i F ω start s)
  have hMjmem : MemLp Mj 2 Q := memLp_cond_of_memLp_mixed
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) (a + 1))
    (memLp_completedJumpRawProcess_firstArrivalAfter_two_independent j F ω start s)
  have hXimem : MemLp Xi 2 Q := (hMimem.add (hmem i)).ae_eq hMX_i
  have hXjmem : MemLp Xj 2 Q := (hMjmem.add (hmem j)).ae_eq hMX_j
  have hXimeas : StronglyMeasurable[realTimeStratumPast (a + 1)] Xi := by
    apply StronglyMeasurable.sub
    · exact stronglyMeasurable_completedJumpRawProcess_realTimePast i F ω start a
    · exact stronglyMeasurable_realTimeAgeDriftCorrection_mixed i F ω start (s : ℝ) (a + 1)
  have hXjmeas : StronglyMeasurable[realTimeStratumPast (a + 1)] Xj := by
    apply StronglyMeasurable.sub
    · exact stronglyMeasurable_completedJumpRawProcess_realTimePast j F ω start a
    · exact stronglyMeasurable_realTimeAgeDriftCorrection_mixed j F ω start (s : ℝ) (a + 1)
  have hRiint : Integrable Ri Q :=
    integrable_unfinishedStraddleCorrection_cond i F ω start (s.coe_pos.mpr hs) (a + 1)
  have hRjint : Integrable Rj Q :=
    integrable_unfinishedStraddleCorrection_cond j F ω start (s.coe_pos.mpr hs) (a + 1)
  have hRizero : Q[Ri | realTimeStratumPast (a + 1)] =ᵐ[Q] 0 :=
    condExp_unfinishedStraddleCorrection_succ i F ω start (s.coe_pos.mpr hs) a
  have hRjzero : Q[Rj | realTimeStratumPast (a + 1)] =ᵐ[Q] 0 :=
    condExp_unfinishedStraddleCorrection_succ j F ω start (s.coe_pos.mpr hs) a
  have hRR := condExp_unfinishedStraddleCorrection_mul_conj_succ i j F ω start hs a
  have hmain := condExp_unfinishedHermitianResidue_sub
    (realTimeStratumPast_le (a + 1)) Xi Xj Ri Rj
      (completedHermitianBracketDensity i j F ω start (a + 1))
      hXimeas hXjmeas hXimem hXjmem (hmem i) (hmem j) hRiint hRjint
      hRizero hRjzero hRR
  have hrep : (fun z => unfinishedHermitianResidue (Mi z) (Mj z) (Ri z) (Rj z)) =ᵐ[Q]
      (fun z => unfinishedHermitianResidue (Xi z - Ri z) (Xj z - Rj z) (Ri z) (Rj z)) := by
    filter_upwards [hMi, hMj] with z hi hj
    rw [show Mi z = Xi z - Ri z from hi, show Mj z = Xj z - Rj z from hj]
  have hchange := condExp_congr_ae (m := realTimeStratumPast (a + 1)) hrep
  change Q[fun z => unfinishedHermitianResidue (Mi z) (Mj z) (Ri z) (Rj z) |
    realTimeStratumPast (a + 1)] =ᵐ[Q] _
  exact hchange.trans hmain

/-- A uniform norm cap for the mixed kernel moment, using the existing scalar
jump and drift envelopes. -/
theorem norm_completedJumpNextHermitianMoment_le
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {a : ℕ} (p : ((k : ↥(Finset.Iic a)) → ℝ) ×
      ((k : ↥(Finset.Iic a)) → Choice)) :
    ‖completedJumpNextHermitianMoment i j F ω start p‖ ≤
      completedJumpEnergyCap i F ω start := by
  let S : ℝ := completedJumpScalarBound F
  let D : ℝ := 1 + 8 * F.bound
  let Ji : Choice → ℂ := nextCorrectedIncrement i F ω start p.2
  let Jj : Choice → ℂ := nextCorrectedIncrement j F ω start p.2
  let di : ℂ := continuousCorrectedDrift i F ω start (prefixChoices p.2) (a + 1)
  let dj : ℂ := continuousCorrectedDrift j F ω start (prefixChoices p.2) (a + 1)
  have hF : 0 ≤ F.bound := (norm_nonneg (F.toFun (translate start ω))).trans (F.norm_le _)
  have hS : 0 ≤ S := by dsimp [S, completedJumpScalarBound]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hJ : ‖∫ c, Ji c * conj (Jj c) ∂nextChoiceKernel ω start a p.2‖ ≤ S ^ 2 := by
    have h := norm_integral_le_of_norm_le_const
      (μ := nextChoiceKernel ω start a p.2)
      (f := fun c => Ji c * conj (Jj c)) (C := S ^ 2) (by
        filter_upwards with c
        rw [norm_mul, Complex.norm_conj]
        calc
          ‖Ji c‖ * ‖Jj c‖ ≤ S * S :=
            mul_le_mul (norm_nextCorrectedIncrement_le' i F ω start p.2 c)
              (norm_nextCorrectedIncrement_le' j F ω start p.2 c) (norm_nonneg _) hS
          _ = S ^ 2 := by ring)
    simpa only [probReal_univ, mul_one] using h
  have hdrift : ‖((1 / 4 : ℝ) : ℂ) * di * conj dj‖ ≤ (1 / 4 : ℝ) * D ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    calc
      (1 / 4 : ℝ) * ‖di‖ * ‖dj‖ ≤ (1 / 4 : ℝ) * D * D := by
        apply mul_le_mul _ (norm_continuousCorrectedDrift_le j F ω start _ _)
          (norm_nonneg _) (mul_nonneg (by norm_num) hD)
        exact mul_le_mul_of_nonneg_left
          (norm_continuousCorrectedDrift_le i F ω start _ _) (by norm_num)
      _ = (1 / 4 : ℝ) * D ^ 2 := by ring
  have hmain : ‖completedJumpNextHermitianMoment i j F ω start p‖ ≤
      S ^ 2 + (1 / 4 : ℝ) * D ^ 2 := by
    unfold completedJumpNextHermitianMoment
    exact (norm_add_le _ _).trans (add_le_add hJ hdrift)
  have hI : 0 ≤ completedJumpInitialSecondMoment i F ω start := by
    unfold completedJumpInitialSecondMoment
    exact integral_nonneg fun _ => Complex.normSq_nonneg _
  apply hmain.trans
  unfold completedJumpEnergyCap
  dsimp [S, D]
  linarith

private lemma stronglyMeasurable_completedHermitianBracketDensity_succ
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (a : ℕ) :
    StronglyMeasurable[realTimeStratumPast (a + 1)]
      (completedHermitianBracketDensity i j F ω start (a + 1)) := by
  have hD : StronglyMeasurable[completedJumpFiltration (a + 1)]
      (completedHermitianBracketDensity i j F ω start (a + 1)) := by
    unfold completedHermitianBracketDensity completedJumpHermitianCovariation
    rw [predictablePart_add_one]
    exact ((stronglyAdapted_predictablePart' (a + 1)).add stronglyMeasurable_condExp).sub
      (stronglyAdapted_predictablePart' (a + 1))
  apply hD.mono
  change ((Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
    (Filtration.piLE a (X := fun _ : ℕ => Choice))) ≤
      MeasurableSpace.comap (realTimePast a) inferInstance
  rw [completedJumpPast_eq_comap_prefix, completedJumpPrefix_eq_realTimePastToCompletedPrefix]
  exact ((measurable_realTimePastToCompletedPrefix a).comp
    (Measurable.of_comap_le le_rfl)).comap_le

private lemma memLp_overshoot_complex_cond
    (ω : Environment) (start : Lattice) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    MemLp (fun z => ((quenchedOvershoot s k z : ℝ) : ℂ)) 2
      ((independentQuenchedLaw ω start)[|quenchedStraddle s k]) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle s k]
  let O : QuenchedSpace → ℂ := fun z => ((quenchedOvershoot s k z : ℝ) : ℂ)
  have hRlaw := hasLaw_quenchedOvershoot_cond_straddle ω start hs k
  have hexp : Integrable (fun r : ℝ => Complex.normSq ((r : ℂ))) (expMeasure (2 : ℝ)) := by
    simpa only [Complex.normSq_ofReal, pow_two] using
      (SquareIce.Probability.integrable_pow_expMeasure_of_pos (r := (2 : ℝ)) (by norm_num) 2)
  have hV : Integrable (fun z => Complex.normSq (O z)) Q := by
    change Integrable ((fun r : ℝ => Complex.normSq ((r : ℂ))) ∘
      quenchedOvershoot s k) Q
    exact (hRlaw.measurePreserving (measurable_quenchedOvershoot s k)).integrable_comp
      hexp.1 |>.2 hexp
  change MemLp O 2 Q
  apply (memLp_two_iff_integrable_sq_norm (f := O) (μ := Q)
    (Complex.measurable_ofReal.comp (measurable_quenchedOvershoot s k)).aestronglyMeasurable).2
  simpa only [Complex.normSq_eq_norm_sq] using hV

/-- The real-time remaining mixed occupation is the residual overshoot times
the actual mixed occupation density. -/
theorem integral_hermitianOccupationDensity_remaining
    (clock : JumpClock) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : (ℕ → ℝ) × (ℕ → Choice)) (s : ℝ) :
    (∫ u in s..clock.jumpTime (clock.count s),
      hermitianOccupationDensity i j F ω start (clock.count u) z) =
    ((clock.jumpTime (clock.count s) - s : ℝ) : ℂ) *
      hermitianOccupationDensity i j F ω start (clock.count s) z := by
  calc
    _ = ∫ _u in s..clock.jumpTime (clock.count s),
        hermitianOccupationDensity i j F ω start (clock.count s) z := by
      apply intervalIntegral.integral_congr_Ioo_of_le (clock.lt_jumpTime_count s).le
      intro u hu
      have hc : clock.count u = clock.count s := by
        apply le_antisymm
        · exact clock.count_le_of_lt hu.2
        · exact clock.monotone_count hu.1.le
      change hermitianOccupationDensity i j F ω start (clock.count u) z = _
      rw [hc]
    _ = _ := by
      simp only [intervalIntegral.integral_const, RCLike.real_smul_eq_coe_mul]
      rfl

/-- On a good straddle, the mixed current occupation is the complex overshoot
times the mixed occupation density. -/
theorem currentJumpHermitianOccupation_eq_overshoot_straddle
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {k : ℕ} (hk : z ∈ quenchedStraddle (s : ℝ) k) :
    currentJumpHermitianOccupation i j F ω start s z =
      ((quenchedOvershoot (s : ℝ) k z : ℝ) : ℂ) *
        hermitianOccupationDensity i j F ω start k z := by
  have hcount := goodJumpClock_count_eq_of_quenchedStraddle z hg hk
  unfold currentJumpHermitianOccupation
  rw [realizedJumpClock_of_good z.1 hg,
    integral_hermitianOccupationDensity_remaining, hcount]
  rfl

private lemma condExp_overshoot_complex_succ
    (ω : Environment) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) (a : ℕ) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
    Q[(fun z => ((quenchedOvershoot (s : ℝ) (a + 1) z : ℝ) : ℂ)) |
      realTimeStratumPast (a + 1)] =ᵐ[Q] fun _ => (1 / 2 : ℂ) := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) (a + 1)]
  let X := realTimePast a
  let Y := realTimeNext (s : ℝ) a
  let H := fun q : ((↥(Finset.range (a + 1)) → ℝ) ×
      ((k : ↥(Finset.Iic a)) → Choice)) × (ℝ × Choice) => ((q.2.1 : ℝ) : ℂ)
  let O : QuenchedSpace → ℂ := fun z => ((quenchedOvershoot (s : ℝ) (a + 1) z : ℝ) : ℂ)
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) (a + 1))
  have hfun : O = fun z => H (X z, Y z) := by
    funext z
    rfl
  have hOmem : MemLp O 2 Q := memLp_overshoot_complex_cond ω start (s.coe_pos.mpr hs) (a + 1)
  have hfi : Integrable (fun z => H (X z, Y z)) Q := by
    rw [← hfun]
    exact hOmem.integrable one_le_two
  have hHm : StronglyMeasurable H :=
    (Complex.measurable_ofReal.comp (measurable_fst.comp measurable_snd)).stronglyMeasurable
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := Q) (X := X) (Y := Y) (f := H)
    (measurable_realTimePast a) (measurable_realTimeNext (s : ℝ) a).aemeasurable hHm hfi
  have hdist : condDistrib Y X Q =ᵐ[Q.map X] realTimeNextKernel ω start a :=
    condDistrib_realTimeNext_succ ω start (s.coe_pos.mpr hs) a
  have hdist' : ∀ᵐ z ∂Q, condDistrib Y X Q (X z) = realTimeNextKernel ω start a (X z) :=
    ae_of_ae_map (measurable_realTimePast a).aemeasurable hdist
  change Q[O | realTimeStratumPast (a + 1)] =ᵐ[Q] fun _ => (1 / 2 : ℂ)
  rw [hfun]
  change Q[fun z => H (X z, Y z) | MeasurableSpace.comap X inferInstance] =ᵐ[Q] _
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk]
  let μ : Measure ℝ := expMeasure (2 : ℝ)
  let ν : Measure Choice := nextChoiceKernel ω start a (X z).2
  have hK : realTimeNextKernel ω start a (X z) = μ.prod ν := by
    rw [realTimeNextKernel, Kernel.prod_apply]
    rfl
  rw [hK]
  change (∫ y : ℝ × Choice, ((y.1 : ℝ) : ℂ) ∂μ.prod ν) = (1 / 2 : ℂ)
  calc
    _ = ν.real Set.univ • ∫ r : ℝ, ((r : ℂ)) ∂μ := integral_fun_fst (fun r : ℝ => ((r : ℂ)))
    _ = _ := by
      rw [probReal_univ, one_smul, integral_complex_ofReal,
        SquareIce.Probability.integral_id_expMeasure_two]
      norm_num

/-- Conditional mean of the mixed remaining-current occupation on a
positive-count stratum. -/
theorem condExp_currentJumpHermitianOccupation_succ
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (a : ℕ) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
    Q[currentJumpHermitianOccupation i j F ω start s |
      realTimeStratumPast (a + 1)] =ᵐ[Q]
      completedHermitianBracketDensity i j F ω start (a + 1) := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) (a + 1)]
  let D := completedHermitianBracketDensity i j F ω start (a + 1)
  let H := hermitianOccupationDensity i j F ω start (a + 1)
  let O : QuenchedSpace → ℂ := fun z => ((quenchedOvershoot (s : ℝ) (a + 1) z : ℝ) : ℂ)
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) (a + 1))
  have hbracketP : D =ᵐ[P] fun z => completedJumpNextHermitianMoment i j F ω start
      (completedJumpPrefix a z) := by
    simpa only [P, D, independentQuenchedLaw_eq_dynkin] using
      completedHermitianBracketDensity_succ_ae_eq i j F ω start a
  have hbracketQ : D =ᵐ[Q] fun z => completedJumpNextHermitianMoment i j F ω start
      (completedJumpPrefix a z) := ProbabilityTheory.cond_absolutelyContinuous.ae_le hbracketP
  have hDbound : ∀ᵐ z ∂Q, ‖D z‖ ≤ completedJumpEnergyCap i F ω start := by
    filter_upwards [hbracketQ] with z hz
    rw [hz]
    exact norm_completedJumpNextHermitianMoment_le i j F ω start (completedJumpPrefix a z)
  have hDmeas : StronglyMeasurable[realTimeStratumPast (a + 1)] D :=
    stronglyMeasurable_completedHermitianBracketDensity_succ i j F ω start a
  have hDmem : MemLp D 2 Q := MemLp.of_bound
    (hDmeas.mono (realTimeStratumPast_le (a + 1))).aestronglyMeasurable
      (completedJumpEnergyCap i F ω start) hDbound
  have hHmem : MemLp H 2 Q := by
    change MemLp (fun z => 2 * D z) 2 Q
    exact hDmem.const_mul (2 : ℂ)
  have hOmem : MemLp O 2 Q := memLp_overshoot_complex_cond ω start (s.coe_pos.mpr hs) (a + 1)
  have hUint : Integrable (fun z => O z * H z) Q := hOmem.integrable_mul hHmem
  have hOint : Integrable O Q := hOmem.integrable one_le_two
  have hHmeas : StronglyMeasurable[realTimeStratumPast (a + 1)] H := by
    change StronglyMeasurable[realTimeStratumPast (a + 1)] (fun z => 2 * D z)
    exact hDmeas.const_mul (2 : ℂ)
  have hpull := condExp_bilin_of_stronglyMeasurable_right
    (μ := Q) (m := realTimeStratumPast (a + 1)) (ContinuousLinearMap.mul ℝ ℂ)
      hHmeas hUint hOint
  have hOmean := condExp_overshoot_complex_succ ω start hs a
  have hmean : Q[fun z => O z * H z | realTimeStratumPast (a + 1)] =ᵐ[Q] D := by
    filter_upwards [hpull, hOmean] with z hz hO
    change Q[fun w => O w * H w | realTimeStratumPast (a + 1)] z = D z
    change Q[fun w => O w * H w | realTimeStratumPast (a + 1)] z =
      Q[O | realTimeStratumPast (a + 1)] z * H z at hz
    rw [hz]
    rw [hO]
    change (1 / 2 : ℂ) * hermitianOccupationDensity i j F ω start (a + 1) z = D z
    unfold hermitianOccupationDensity
    change (1 / 2 : ℂ) * (2 * D z) = D z
    ring
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  have hrep : currentJumpHermitianOccupation i j F ω start s =ᵐ[Q]
      (fun z => O z * H z) := by
    filter_upwards [hgood, ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) (a + 1))]
      with z hg hz
    exact currentJumpHermitianOccupation_eq_overshoot_straddle z hg i j F ω start hz
  have hchange := condExp_congr_ae (m := realTimeStratumPast (a + 1)) hrep
  exact hchange.trans hmean

private lemma integrable_currentJumpHermitianOccupation_succ
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (a : ℕ) :
    Integrable (currentJumpHermitianOccupation i j F ω start s)
      ((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]) := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) (a + 1)]
  let D := completedHermitianBracketDensity i j F ω start (a + 1)
  let H := hermitianOccupationDensity i j F ω start (a + 1)
  let O : QuenchedSpace → ℂ := fun z => ((quenchedOvershoot (s : ℝ) (a + 1) z : ℝ) : ℂ)
  have hbracketP : D =ᵐ[P] fun z => completedJumpNextHermitianMoment i j F ω start
      (completedJumpPrefix a z) := by
    simpa only [P, D, independentQuenchedLaw_eq_dynkin] using
      completedHermitianBracketDensity_succ_ae_eq i j F ω start a
  have hbracketQ : D =ᵐ[Q] fun z => completedJumpNextHermitianMoment i j F ω start
      (completedJumpPrefix a z) := ProbabilityTheory.cond_absolutelyContinuous.ae_le hbracketP
  have hDbound : ∀ᵐ z ∂Q, ‖D z‖ ≤ completedJumpEnergyCap i F ω start := by
    filter_upwards [hbracketQ] with z hz
    rw [hz]
    exact norm_completedJumpNextHermitianMoment_le i j F ω start (completedJumpPrefix a z)
  have hDmeas : StronglyMeasurable[realTimeStratumPast (a + 1)] D :=
    stronglyMeasurable_completedHermitianBracketDensity_succ i j F ω start a
  have hDmem : MemLp D 2 Q := MemLp.of_bound
    (hDmeas.mono (realTimeStratumPast_le (a + 1))).aestronglyMeasurable
      (completedJumpEnergyCap i F ω start) hDbound
  have hHmem : MemLp H 2 Q := by
    change MemLp (fun z => 2 * D z) 2 Q
    exact hDmem.const_mul (2 : ℂ)
  have hOmem : MemLp O 2 Q := memLp_overshoot_complex_cond ω start (s.coe_pos.mpr hs) (a + 1)
  have hInt : Integrable (fun z => O z * H z) Q := hOmem.integrable_mul hHmem
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  apply hInt.congr
  filter_upwards [hgood, ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) (a + 1))]
    with z hg hz
  exact (currentJumpHermitianOccupation_eq_overshoot_straddle z hg i j F ω start hz).symm

/-- **Mixed signed current/residue cancellation.**  On every positive-count
real-time stratum, the complete mixed current occupation plus the unfinished
self/cross residue has conditional mean zero. -/
theorem condExp_hermitianCurrentResidueCorrection_succ
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (a : ℕ) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
    Q[hermitianCurrentResidueCorrection i j F ω start s |
      realTimeStratumPast (a + 1)] =ᵐ[Q] 0 := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) (a + 1)]
  let U := currentJumpHermitianOccupation i j F ω start s
  let Mi := stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ))
  let Mj := stoppedValue (completedJumpRawProcess j F ω start) (firstArrivalAfter (s : ℝ))
  let Ri := unfinishedStraddleCorrection i F ω start (s : ℝ) (a + 1)
  let Rj := unfinishedStraddleCorrection j F ω start (s : ℝ) (a + 1)
  let V := fun z => unfinishedHermitianResidue (Mi z) (Mj z) (Ri z) (Rj z)
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) (a + 1))
  have hmem (l : Axis) : MemLp (unfinishedStraddleCorrection l F ω start (s : ℝ) (a + 1)) 2 Q := by
    apply (memLp_two_iff_integrable_sq_norm
      (measurable_unfinishedStraddleCorrection l F ω start (s : ℝ) (a + 1)).aestronglyMeasurable).2
    simpa only [Complex.normSq_eq_norm_sq] using
      integrable_normSq_unfinishedStraddleCorrection_cond l F ω start (s.coe_pos.mpr hs) (a + 1)
  have hMimem : MemLp Mi 2 Q := memLp_cond_of_memLp_mixed
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) (a + 1))
    (memLp_completedJumpRawProcess_firstArrivalAfter_two_independent i F ω start s)
  have hMjmem : MemLp Mj 2 Q := memLp_cond_of_memLp_mixed
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) (a + 1))
    (memLp_completedJumpRawProcess_firstArrivalAfter_two_independent j F ω start s)
  have hVint : Integrable V Q := by
    have hRR : Integrable (fun z => Ri z * conj (Rj z)) Q := by
      exact (hmem i).integrable_mul (hmem j).star
    have hMR : Integrable (fun z => Mi z * conj (Rj z)) Q := hMimem.integrable_mul (hmem j).star
    have hRM : Integrable (fun z => Ri z * conj (Mj z)) Q := (hmem i).integrable_mul hMjmem.star
    exact (hRR.add hMR).add hRM
  have hUint : Integrable U Q := integrable_currentJumpHermitianOccupation_succ i j F ω start hs a
  have hU := condExp_currentJumpHermitianOccupation_succ i j F ω start hs a
  have hV := condExp_unfinishedHermitianResidue_succ i j F ω start hs a
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  have hrep : hermitianCurrentResidueCorrection i j F ω start s =ᵐ[Q] U + V := by
    filter_upwards [hgood, ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) (a + 1))]
      with z hg hz
    unfold hermitianCurrentResidueCorrection
    rw [realizedUnfinishedCorrection_eq_of_good_straddle i F ω start z hg hz,
      realizedUnfinishedCorrection_eq_of_good_straddle j F ω start z hg hz]
    rfl
  have hchange := condExp_congr_ae (m := realTimeStratumPast (a + 1)) hrep
  have hadd := condExp_add hUint hVint (realTimeStratumPast (a + 1))
  change Q[hermitianCurrentResidueCorrection i j F ω start s |
    realTimeStratumPast (a + 1)] =ᵐ[Q] 0
  filter_upwards [hchange, hadd, hU, hV] with z hch ha hUz hVz
  change Q[hermitianCurrentResidueCorrection i j F ω start s |
    realTimeStratumPast (a + 1)] z = 0
  rw [hch]
  rw [ha]
  simp only [Pi.add_apply]
  rw [hUz, hVz]
  simp

/-- Equivalent mixed product equation retaining the literal fixed occupation
and completed-holding residual.  Nothing in the holding residual is set to
zero or renamed as current cancellation. -/
theorem condExp_realizedHermitianProduct_sub_fixedOccupation_sub_completedResidual_succ
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (a : ℕ) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
    Q[(fun z => realizedCorrectedVectorProcess F ω start s z i *
        conj (realizedCorrectedVectorProcess F ω start s z j) -
      fixedTimeHermitianOccupation i j F ω start s z -
      hermitianCompletedHoldingResidual i j F ω start s z) |
      realTimeStratumPast (a + 1)] =ᵐ[Q] 0 := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) (a + 1)]
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  have hrep : (fun z => realizedCorrectedVectorProcess F ω start s z i *
      conj (realizedCorrectedVectorProcess F ω start s z j) -
      fixedTimeHermitianOccupation i j F ω start s z -
      hermitianCompletedHoldingResidual i j F ω start s z) =ᵐ[Q]
      hermitianCurrentResidueCorrection i j F ω start s := by
    filter_upwards [hgood, ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) (a + 1))]
      with z hg hz
    have hprod := realizedHermitianProduct_eq_fixedOccupation_currentResidue_add_residual_of_good
      z hg i j F ω start hz
      (firstArrivalHermitianOccupation_eq_fixed_add_current_of_good z hg i j F ω start s)
    rw [hprod]
    ring
  have hchange := condExp_congr_ae (m := realTimeStratumPast (a + 1)) hrep
  exact hchange.trans (condExp_hermitianCurrentResidueCorrection_succ i j F ω start hs a)

end

end SquareIce.FullPlaneWalk.CorrectedNaturalMixedCurrentCompensation
