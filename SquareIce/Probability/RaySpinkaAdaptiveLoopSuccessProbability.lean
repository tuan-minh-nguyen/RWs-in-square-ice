import SquareIce.Probability.RaySpinkaAdaptiveCommonInteriorCoupling

/-!
# Quantitative successful-loop mass for the adaptive common-zero splice

A common-fibre certificate consists of an adaptive base colouring and two
extensions of its observed pattern whose associated heights satisfy the
literal `CommonZeroHeightLoop` predicate.  This module computes the exact
conditional mass of that ordered extension pair, inserts it as one summand of
the adaptive mixture, and transports it to the flag of the Wave-70 splice.
The resulting lower bound is the reciprocal of the number of colourings times
two reciprocal common-fibre cardinalities.

This is a finite-volume, certificate-dependent lower bound.  It does not
construct a loop certificate, prove a scale-uniform positive lower bound, or
assert almost-sure success.  Nor does it identify the first post-splice height
marginal; that remains open, as do nested coupling and power-law mixing.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {V K : Type*} [Fintype V] [Fintype K]

/-- On one common fibre, independent conditional sampling is the product of
its two reveal-and-resampling laws. -/
private lemma conditionalCouplingAt_eq_independent_same
    (M : FiniteColoringModel V) (ι : K → V)
    (f : JointlyFeasible M M ι ι) :
    conditionalCouplingAt M M ι ι f =
      independentColoringCoupling
        (fiberResamplingLaw M ι ⟨f.1, f.2.1⟩)
        (fiberResamplingLaw M ι ⟨f.1, f.2.1⟩) := by
  classical
  let _ : Nonempty (Extension M ι f.1) := f.2.1
  simp only [conditionalCouplingAt, independentColoringCoupling, fiberResamplingLaw,
    PMF.bind_map, PMF.map_comp, Function.comp_def]

/-- A member of its own feasible extension fibre has the exact reciprocal
fibre cardinality as its conditional point mass. -/
private lemma fiberResamplingLaw_apply_extension
    (M : FiniteColoringModel V) (ι : K → V)
    (f : FeasiblePattern M ι) (a : Extension M ι f.1) :
    fiberResamplingLaw M ι f a.1 =
      (Fintype.card (Extension M ι f.1) : ℝ≥0∞)⁻¹ := by
  classical
  let _ : Nonempty (Extension M ι f.1) := f.2
  rw [fiberResamplingLaw]
  change (PMF.map (fun e : Extension M ι f.1 => (e.1 : Coloring M))
    (PMF.uniformOfFintype (Extension M ι f.1))) a.1 = _
  rw [PMF.map_apply, tsum_eq_single a]
  · rw [if_pos rfl]
    exact PMF.uniformOfFintype_apply a
  · intro b hb
    have hne : a.1 ≠ b.1 := by
      intro h
      exact hb (Subtype.ext h.symm)
    simp [hne]

/-- The exact conditional mass of an ordered pair of extensions of one common
feasible pattern. -/
theorem conditionalCouplingAt_extension_pair_apply
    (M : FiniteColoringModel V) (ι : K → V)
    (f : JointlyFeasible M M ι ι) (a b : Extension M ι f.1) :
    conditionalCouplingAt M M ι ι f (a.1, b.1) =
      (Fintype.card (Extension M ι f.1) : ℝ≥0∞)⁻¹ *
        (Fintype.card (Extension M ι f.1) : ℝ≥0∞)⁻¹ := by
  rw [conditionalCouplingAt_eq_independent_same, independentColoringCoupling_apply]
  exact congrArg₂ (· * ·) (fiberResamplingLaw_apply_extension M ι ⟨f.1, f.2.1⟩ a)
    (fiberResamplingLaw_apply_extension M ι ⟨f.1, f.2.1⟩ b)

/-- The private adaptive pattern is reproduced locally so that dependent
extension arguments can be exposed in the public certificate statements. -/
private def certifiedBasePattern {H : Type*} {M : FiniteColoringModel V}
    (ι : H → K → V) (τ : Coloring M → H) (c : Coloring M) :
    JointlyFeasible M M (ι (τ c)) (ι (τ c)) :=
  ⟨(observedPattern M (ι (τ c)) c).1,
    (observedPattern M (ι (τ c)) c).2,
    (observedPattern M (ι (τ c)) c).2⟩

/-- One chosen adaptive base and ordered common-fibre pair supplies this exact
lower bound on its point mass under the adaptive common-interior coupling. -/
theorem adaptiveCommonInteriorCoupling_extension_pair_apply_lowerBound
    {H : Type*} (M : FiniteColoringModel V) (ι : H → K → V)
    (τ : Coloring M → H) [Nonempty (Coloring M)] (c : Coloring M)
    (a b : Extension M (ι (τ c)) (observedPattern M (ι (τ c)) c).1) :
    (Fintype.card (Coloring M) : ℝ≥0∞)⁻¹ *
        ((Fintype.card (Extension M (ι (τ c))
          (observedPattern M (ι (τ c)) c).1) : ℝ≥0∞)⁻¹ *
        (Fintype.card (Extension M (ι (τ c))
          (observedPattern M (ι (τ c)) c).1) : ℝ≥0∞)⁻¹) ≤
      adaptiveCommonInteriorCoupling M ι τ (τ c, (a.1, b.1)) := by
  classical
  rw [adaptiveCommonInteriorCoupling, PMF.bind_apply, tsum_fintype]
  refine le_trans ?_ (Finset.single_le_sum
    (fun c0 _ => bot_le) (Finset.mem_univ c))
  apply le_of_eq
  rw [PMF.uniformOfFintype_apply]
  congr 1
  rw [PMF.map_apply, tsum_eq_single (a.1, b.1)]
  · rw [if_pos rfl]
    symm
    change conditionalCouplingAt M M (ι (τ c)) (ι (τ c))
      (certifiedBasePattern ι τ c) (a.1, b.1) = _
    exact conditionalCouplingAt_extension_pair_apply M (ι (τ c))
      (certifiedBasePattern ι τ c) a b
  · intro p hp
    have hne : (τ c, (a.1, b.1)) ≠ (τ c, p) := by
      intro h
      exact hp (Prod.mk.inj h).2.symm
    rw [if_neg hne]

/-- The probability that the flagged splice applies is exactly the adaptive
coupling mass of the literal common-zero-loop event. -/
theorem adaptiveCommonZeroHeightSplice_success_outerMeasure
    {H : Type*} {v : ℤ × ℤ} (M : FiniteColoringModel V) (ι : H → K → V)
    (τ : Coloring M → H) [Nonempty (Coloring M)]
    (new : H → AdaptiveLoopState v)
    (height height' : Coloring M → ℤ × ℤ → ℤ) :
    (adaptiveCommonZeroHeightSplice M ι τ new height height').toOuterMeasure
        {q | q.1 = true} =
      (adaptiveCommonInteriorCoupling M ι τ).toOuterMeasure
        {q | CommonZeroHeightLoop (new q.1) (height q.2.1) (height' q.2.2)} := by
  classical
  calc
    _ = ((adaptiveCommonZeroHeightSplice M ι τ new height height').map
        Prod.fst).toOuterMeasure {b : Bool | b = true} := by
      rw [PMF.toOuterMeasure_map_apply]
      rfl
    _ = ((adaptiveCommonInteriorCoupling M ι τ).map fun q =>
        (if CommonZeroHeightLoop (new q.1) (height q.2.1) (height' q.2.2)
          then true else false)).toOuterMeasure {b : Bool | b = true} := by
      rw [adaptiveCommonZeroHeightSplice_applied]
    _ = _ := by
      rw [PMF.toOuterMeasure_map_apply]
      congr 1
      ext q
      simp

/-- A successful-loop certificate gives an explicit quantitative lower bound
on the probability that the actual adaptive flagged splice succeeds. -/
theorem adaptiveCommonZeroHeightSplice_success_lowerBound
    {H : Type*} {v : ℤ × ℤ} (M : FiniteColoringModel V) (ι : H → K → V)
    (τ : Coloring M → H) [Nonempty (Coloring M)]
    (new : H → AdaptiveLoopState v)
    (height height' : Coloring M → ℤ × ℤ → ℤ) (c : Coloring M)
    (a b : Extension M (ι (τ c)) (observedPattern M (ι (τ c)) c).1)
    (hsuccess : CommonZeroHeightLoop (new (τ c)) (height a.1) (height' b.1)) :
    (Fintype.card (Coloring M) : ℝ≥0∞)⁻¹ *
        ((Fintype.card (Extension M (ι (τ c))
          (observedPattern M (ι (τ c)) c).1) : ℝ≥0∞)⁻¹ *
        (Fintype.card (Extension M (ι (τ c))
          (observedPattern M (ι (τ c)) c).1) : ℝ≥0∞)⁻¹) ≤
      (adaptiveCommonZeroHeightSplice M ι τ new height height').toOuterMeasure
        {q | q.1 = true} := by
  let μ := adaptiveCommonInteriorCoupling M ι τ
  let q : H × (Coloring M × Coloring M) := (τ c, (a.1, b.1))
  calc
    _ ≤ μ q := adaptiveCommonInteriorCoupling_extension_pair_apply_lowerBound
      M ι τ c a b
    _ = μ.toOuterMeasure {q} := (PMF.toOuterMeasure_apply_singleton μ q).symm
    _ ≤ μ.toOuterMeasure {p | CommonZeroHeightLoop
        (new p.1) (height p.2.1) (height' p.2.2)} :=
      μ.toOuterMeasure.mono (Set.singleton_subset_iff.mpr hsuccess)
    _ = _ := (adaptiveCommonZeroHeightSplice_success_outerMeasure
      M ι τ new height height').symm

/-- In particular, one explicit successful common-fibre certificate forces
strictly positive one-step success probability in the finite volume. -/
theorem adaptiveCommonZeroHeightSplice_success_pos
    {H : Type*} {v : ℤ × ℤ} (M : FiniteColoringModel V) (ι : H → K → V)
    (τ : Coloring M → H) [Nonempty (Coloring M)]
    (new : H → AdaptiveLoopState v)
    (height height' : Coloring M → ℤ × ℤ → ℤ) (c : Coloring M)
    (a b : Extension M (ι (τ c)) (observedPattern M (ι (τ c)) c).1)
    (hsuccess : CommonZeroHeightLoop (new (τ c)) (height a.1) (height' b.1)) :
    0 < (adaptiveCommonZeroHeightSplice M ι τ new height height').toOuterMeasure
      {q | q.1 = true} := by
  have hcard : 0 < (Fintype.card (Coloring M) : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hfiber : 0 < (Fintype.card (Extension M (ι (τ c))
      (observedPattern M (ι (τ c)) c).1) : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hpos : 0 < (Fintype.card (Coloring M) : ℝ≥0∞)⁻¹ *
      ((Fintype.card (Extension M (ι (τ c))
        (observedPattern M (ι (τ c)) c).1) : ℝ≥0∞)⁻¹ *
      (Fintype.card (Extension M (ι (τ c))
        (observedPattern M (ι (τ c)) c).1) : ℝ≥0∞)⁻¹) :=
    ENNReal.mul_pos hcard.ne' (ENNReal.mul_pos hfiber.ne' hfiber.ne').ne'
  exact hpos.trans_le (adaptiveCommonZeroHeightSplice_success_lowerBound
    M ι τ new height height' c a b hsuccess)

end

end SquareIce.RaySpinka
