/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.FiniteGridCompensatedProduct
import SquareIce.Probability.FiniteGridNormalizedCompensatedSquare
import Mathlib.Algebra.QuadraticDiscriminant

set_option maxHeartbeats 1000000

/-!
# Cauchy--Schwarz bounds for finite-grid predictable covariation

Conditional Cauchy--Schwarz is proved by expanding the conditional second
moment of `f - r g` for every rational scalar `r`.  Density of the rationals
and nonpositivity of the discriminant then give the squared cross-moment
bound, including the zero-variance cases.  A finite-sum application controls
the explicit real grid covariation by the geometric mean of its two scalar
quadratic variations.  The actual normalized corrected path is an immediate
square-integrable instance.

These are finite-grid bounds only.  They construct no continuous bracket and
make no mesh-limit, covariance-identification, tightness or FCLT claim.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableConvergence

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma sq_le_mul_of_rat_quadratic_nonneg {A B C : ℝ}
    (h : ∀ r : ℚ, 0 ≤ A - 2 * (r : ℝ) * C + (r : ℝ) ^ 2 * B) :
    C ^ 2 ≤ A * B := by
  have hreal : ∀ x : ℝ, 0 ≤ B * (x * x) + (-2 * C) * x + A := by
    intro x
    refine Rat.denseRange_cast.induction_on
      (p := fun x : ℝ => 0 ≤ B * (x * x) + (-2 * C) * x + A) x ?_ ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · intro r
      convert h r using 1
      ring
  have hd := discrim_le_zero (a := B) (b := -2 * C) (c := A) hreal
  simp only [discrim] at hd
  nlinarith

/-- Conditional Cauchy--Schwarz for two real square-integrable random
variables.  No nondegeneracy or nonzero conditional variance is assumed. -/
lemma condExp_mul_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (fun z => (P[fun w => f w * g w | m] z) ^ 2) ≤ᵐ[P]
      fun z => P[fun w => (f w) ^ 2 | m] z * P[fun w => (g w) ^ 2 | m] z := by
  have hf2 : Integrable (fun z => (f z) ^ 2) P := hf.integrable_sq
  have hg2 : Integrable (fun z => (g z) ^ 2) P := hg.integrable_sq
  have hfg : Integrable (fun z => f z * g z) P := hf.integrable_mul hg
  have hquad (r : ℚ) :
      0 ≤ᵐ[P] fun z =>
        P[fun w => (f w) ^ 2 | m] z -
          2 * (r : ℝ) * P[fun w => f w * g w | m] z +
          (r : ℝ) ^ 2 * P[fun w => (g w) ^ 2 | m] z := by
    have hnonneg : 0 ≤ᵐ[P] P[fun z => (f z - (r : ℝ) * g z) ^ 2 | m] :=
      condExp_nonneg (ae_of_all P fun z => sq_nonneg _)
    have hexpand : (fun z => (f z - (r : ℝ) * g z) ^ 2) = fun z =>
        ((f z) ^ 2 - (2 * (r : ℝ)) * (f z * g z)) +
          (r : ℝ) ^ 2 * (g z) ^ 2 := by
      funext z
      ring
    have hchange := Filter.EventuallyEq.of_eq (l := ae P)
      (congrArg (fun q : Ω → ℝ => P[q | m]) hexpand)
    have hsum := condExp_add
      (hf2.sub (hfg.const_mul (2 * (r : ℝ))))
      (hg2.const_mul ((r : ℝ) ^ 2)) m
    have hsub := condExp_sub hf2 (hfg.const_mul (2 * (r : ℝ))) m
    have hmulfg := condExp_smul (μ := P) (m := m)
      (c := 2 * (r : ℝ)) (f := fun z => f z * g z)
    have hmulg := condExp_smul (μ := P) (m := m)
      (c := (r : ℝ) ^ 2) (f := fun z => (g z) ^ 2)
    filter_upwards [hnonneg, hchange, hsum, hsub, hmulfg, hmulg]
      with z hnonnegz hchangez hsumz hsubz hmulfgz hmulgz
    simp only [Pi.zero_apply] at hnonnegz
    change P[fun w => f w ^ 2 - 2 * (r : ℝ) * (f w * g w) +
        (r : ℝ) ^ 2 * g w ^ 2 | m] z =
      P[fun w => f w ^ 2 - 2 * (r : ℝ) * (f w * g w) | m] z +
        P[fun w => (r : ℝ) ^ 2 * g w ^ 2 | m] z at hsumz
    change P[fun w => f w ^ 2 - 2 * (r : ℝ) * (f w * g w) | m] z =
      P[fun w => f w ^ 2 | m] z -
        P[fun w => 2 * (r : ℝ) * (f w * g w) | m] z at hsubz
    change P[fun w => 2 * (r : ℝ) * (f w * g w) | m] z =
      2 * (r : ℝ) * P[fun w => f w * g w | m] z at hmulfgz
    change P[fun w => (r : ℝ) ^ 2 * g w ^ 2 | m] z =
      (r : ℝ) ^ 2 * P[fun w => g w ^ 2 | m] z at hmulgz
    rw [hchangez, hsumz, hsubz, hmulfgz, hmulgz] at hnonnegz
    change 0 ≤ P[fun w => (f w) ^ 2 | m] z -
      2 * (r : ℝ) * P[fun w => f w * g w | m] z +
      (r : ℝ) ^ 2 * P[fun w => (g w) ^ 2 | m] z
    convert hnonnegz using 1
  have hall : ∀ᵐ z ∂P, ∀ r : ℚ,
      0 ≤ P[fun w => (f w) ^ 2 | m] z -
        2 * (r : ℝ) * P[fun w => f w * g w | m] z +
        (r : ℝ) ^ 2 * P[fun w => (g w) ^ 2 | m] z :=
    ae_all_iff.mpr hquad
  filter_upwards [hall] with z hz
  exact sq_le_mul_of_rat_quadratic_nonneg hz

/-- The absolute cumulative predictable covariation is bounded by the
geometric mean of the two literal scalar grid variations. -/
lemma gridPredictableCovariation_abs_le {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Filtration ℕ m0} {X Y : ℕ → Ω → ℝ}
    (hX2 : ∀ n, MemLp (X n) 2 P) (hY2 : ∀ n, MemLp (Y n) 2 P) (n : ℕ) :
    (fun z => |gridPredictableCovariation P N X Y n z|) ≤ᵐ[P]
      fun z => Real.sqrt (gridPredictableQuadraticVariation P N X n z) *
        Real.sqrt (gridPredictableQuadraticVariation P N Y n z) := by
  have hstep (k : ℕ) :
      (fun z => |P[fun w =>
        (X (k + 1) w - X k w) * (Y (k + 1) w - Y k w) | N k] z|) ≤ᵐ[P]
      fun z => Real.sqrt (P[fun w => (X (k + 1) w - X k w) ^ 2 | N k] z) *
        Real.sqrt (P[fun w => (Y (k + 1) w - Y k w) ^ 2 | N k] z) := by
    have hsquare := condExp_mul_sq_le (m := N k)
      ((hX2 (k + 1)).sub (hX2 k)) ((hY2 (k + 1)).sub (hY2 k))
    have hnonneg : 0 ≤ᵐ[P] P[fun w => (X (k + 1) w - X k w) ^ 2 | N k] :=
      condExp_nonneg (ae_of_all P fun w => sq_nonneg _)
    filter_upwards [hsquare, hnonneg] with z hsquarez hnonnegz
    calc
      |P[fun w => (X (k + 1) w - X k w) * (Y (k + 1) w - Y k w) | N k] z|
          ≤ Real.sqrt (P[fun w => (X (k + 1) w - X k w) ^ 2 | N k] z *
              P[fun w => (Y (k + 1) w - Y k w) ^ 2 | N k] z) :=
        Real.abs_le_sqrt hsquarez
      _ = _ := Real.sqrt_mul hnonnegz _
  have hnonnegX : ∀ᵐ z ∂P, ∀ k : ℕ,
      0 ≤ P[fun w => (X (k + 1) w - X k w) ^ 2 | N k] z :=
    ae_all_iff.mpr fun k => condExp_nonneg (ae_of_all P fun w => sq_nonneg _)
  have hnonnegY : ∀ᵐ z ∂P, ∀ k : ℕ,
      0 ≤ P[fun w => (Y (k + 1) w - Y k w) ^ 2 | N k] z :=
    ae_all_iff.mpr fun k => condExp_nonneg (ae_of_all P fun w => sq_nonneg _)
  filter_upwards [ae_all_iff.mpr hstep, hnonnegX, hnonnegY]
    with z hstepz hnonnegXz hnonnegYz
  simp only [gridPredictableCovariation, gridPredictableQuadraticVariation]
  calc
    |∑ k ∈ range n, P[fun w =>
        (X (k + 1) w - X k w) * (Y (k + 1) w - Y k w) | N k] z|
        ≤ ∑ k ∈ range n, |P[fun w =>
          (X (k + 1) w - X k w) * (Y (k + 1) w - Y k w) | N k] z| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range n,
        Real.sqrt (P[fun w => (X (k + 1) w - X k w) ^ 2 | N k] z) *
          Real.sqrt (P[fun w => (Y (k + 1) w - Y k w) ^ 2 | N k] z) := by
      exact Finset.sum_le_sum fun k _ => hstepz k
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _ (fun k => hnonnegXz k) (fun k => hnonnegYz k)

/-- One-step conditional Cauchy--Schwarz for arbitrary real observations of
the actual normalized corrected path over the same grid interval. -/
theorem condExp_normalizedContinuousWindowGridRealPath_realizedIncrement_mul_sq_le
    (a : ℝ) (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) (n : ℕ) :
    (fun z => ((independentQuenchedLaw ω start)[fun z =>
        L ((a : ℂ)⁻¹ * realizedCorrectedVectorIncrement F ω start
            (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z i) *
        K ((a : ℂ)⁻¹ * realizedCorrectedVectorIncrement F ω start
            (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z j) |
        correctedGridFiltration F ω start s δ n] z) ^ 2) ≤ᵐ[
      independentQuenchedLaw ω start]
    fun z =>
      (independentQuenchedLaw ω start)[fun z =>
        (L ((a : ℂ)⁻¹ * realizedCorrectedVectorIncrement F ω start
          (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z i)) ^ 2 |
        correctedGridFiltration F ω start s δ n] z *
      (independentQuenchedLaw ω start)[fun z =>
        (K ((a : ℂ)⁻¹ * realizedCorrectedVectorIncrement F ω start
          (correctedGridTime s δ n) (correctedGridTime s δ (n + 1)) z j)) ^ 2 |
        correctedGridFiltration F ω start s δ n] z := by
  have hL := (memLp_normalizedContinuousWindowGridRealPath_two a L i F ω start s δ
    (n + 1)).sub (memLp_normalizedContinuousWindowGridRealPath_two a L i F ω start s δ n)
  have hK := (memLp_normalizedContinuousWindowGridRealPath_two a K j F ω start s δ
    (n + 1)).sub (memLp_normalizedContinuousWindowGridRealPath_two a K j F ω start s δ n)
  simpa only [Pi.sub_apply, normalizedContinuousWindowGridRealPath_sub] using
    (condExp_mul_sq_le (m := correctedGridFiltration F ω start s δ n) hL hK)

/-- The actual normalized real covariation entry is controlled by the
geometric mean of the two corresponding scalar grid variations. -/
theorem normalizedContinuousWindowGridRealCovariation_abs_le
    (a : ℝ) (L K : ℂ →L[ℝ] ℝ) (i j : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s δ : ℝ≥0) (n : ℕ) :
    (fun z => |normalizedContinuousWindowGridRealCovariation
      a L K i j F ω start s δ n z|) ≤ᵐ[independentQuenchedLaw ω start]
    fun z => Real.sqrt (normalizedContinuousWindowGridRealPredictableVariation
        a L i F ω start s δ n z) *
      Real.sqrt (normalizedContinuousWindowGridRealPredictableVariation
        a K j F ω start s δ n z) := by
  exact gridPredictableCovariation_abs_le
    (memLp_normalizedContinuousWindowGridRealPath_two a L i F ω start s δ)
    (memLp_normalizedContinuousWindowGridRealPath_two a K j F ω start s δ) n

end

end SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableConvergence
