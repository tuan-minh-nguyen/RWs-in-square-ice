import SquareIce.InfiniteVolume.Basic
import SquareIce.Probability.RaySpinkaProtectedEventCore
import SquareIce.Probability.RaySpinkaEssentialLoops
import SquareIce.Probability.RaySpinkaEquation47ConditionalKernelM5
import SquareIce.Probability.RaySpinkaEquation47UniformTailM5

set_option warningAsError true

/-! Development candidate. Use the conditional decrement and two-iteration
success assertions proved in Ray--Spinka, Section 4.2, pp. 17--18, as cited
inputs. The internal protected whole-region argument is independent of the
choice of an implementation of their adaptive exploration. -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real
namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.ProtectedIteration.ProcessInputs

noncomputable section
variable {Ω : Type*}

/-- The source exponent plus one. Zero also covers a surviving domain
too small to contain the radius-one box. -/
noncomputable def sourceScale (v : Lattice) :
    Option (Finset Lattice) → ℕ
  | none => 0
  | some D => if vertexBox v (2 ^ 0) ⊆ D then enclosedDyadicExponent D v + 1 else 0

lemma sourceScale_gate_of_le {v : Lattice} {D : Option (Finset Lattice)}
    {C₀ r q : ℕ} (hq : C₀ * r ≤ 2 ^ q)
    (h : q + 1 ≤ sourceScale v D) :
    DyadicScaleGate v C₀ r D := by
  classical
  cases D with
  | none => simp [sourceScale] at h
  | some E =>
      by_cases h0 : vertexBox v (2 ^ 0) ⊆ E
      · simp only [sourceScale, if_pos h0] at h
        have hle : q ≤ enclosedDyadicExponent E v := by omega
        exact ⟨q, hq, (vertexBox_subset_vertexBox v
          (Nat.pow_le_pow_right (by omega) hle)).trans
          (vertexBox_enclosedDyadicExponent h0)⟩
      · simp only [sourceScale, if_neg h0] at h
        omega

lemma sourceScale_le_of_gate {v : Lattice} {D : Finset Lattice} {q : ℕ}
    (h : vertexBox v (2 ^ q) ⊆ D) :
    q + 1 ≤ sourceScale v (some D) := by
  classical
  have h0 : vertexBox v (2 ^ 0) ⊆ D :=
    (vertexBox_subset_vertexBox v
      (Nat.pow_le_pow_right (by omega) (Nat.zero_le q))).trans h
  simp only [sourceScale, if_pos h0]
  exact Nat.succ_le_succ (le_enclosedDyadicExponent h)

/-- Actual domain inclusion makes the encoded source exponent monotone,
including when the smaller domain contains no unit box. -/
lemma sourceScale_mono_of_subset {v : Lattice} {D E : Finset Lattice}
    (hDE : D ⊆ E) : sourceScale v (some D) ≤ sourceScale v (some E) := by
  classical
  by_cases hD : vertexBox v (2 ^ 0) ⊆ D
  · have hE := hD.trans hDE
    simp only [sourceScale, if_pos hD, if_pos hE]
    exact Nat.succ_le_succ (enclosedDyadicExponent_mono hDE v)
  · simp only [sourceScale, if_neg hD]
    exact Nat.zero_le _

/-- The source loss is zero after stopping. No unit-box hypothesis is
required when a current domain is too small. -/
noncomputable def sourceLoss (v : Lattice)
    (prime : ℕ → Ω → Option (Finset Lattice)) (i : ℕ) (ω : Ω) : ℕ :=
  sourceScale v (prime i ω) - sourceScale v (prime (i+1) ω)

lemma sourceScale_add_sum_loss {v : Lattice}
    {prime : ℕ → Ω → Option (Finset Lattice)}
    (hmono : ∀ i ω, sourceScale v (prime (i+1) ω) ≤ sourceScale v (prime i ω))
    (ω : Ω) (m : ℕ) :
    sourceScale v (prime m ω) + ∑ i ∈ Finset.range m, sourceLoss v prime i ω =
      sourceScale v (prime 0 ω) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have hs := hmono m ω
      simp only [sourceLoss] at ih ⊢
      omega

/-- Deterministic protection of a positive scale gap; no raw-loop
selection specification or zero-scale enclosure is assumed. -/
theorem scaleExit_subset_sourceLoss {v : Lattice}
    {prime : ℕ → Ω → Option (Finset Lattice)}
    {success : ℕ → Ω → Prop} {C₀ r q L m : ℕ}
    (hmono : ∀ i ω, sourceScale v (prime (i+1) ω) ≤ sourceScale v (prime i ω))
    (hinit : ∀ ω, ∃ D, prime 0 ω = some D ∧ vertexBox v (2 ^ (q+L)) ⊆ D)
    (hq : C₀ * r ≤ 2 ^ q) :
    protectedScaleExitEvent v prime success C₀ r m ⊆
      {ω | L ≤ ∑ i ∈ Finset.range m, sourceLoss v prime i ω} := by
  intro ω hw
  obtain ⟨D, hD, hbox⟩ := hinit ω
  have hstart := sourceScale_le_of_gate hbox
  rw [← hD] at hstart
  let j := protectedZeta v prime C₀ r m ω
  have hj : j ≤ m ∧ ¬ DyadicScaleGate v C₀ r (prime j ω) :=
    firstWithin_spec_of_le hw.1
  have hsmall : sourceScale v (prime j ω) ≤ q := by
    by_contra hn
    exact hj.2 (sourceScale_gate_of_le hq (by omega))
  have ht := sourceScale_add_sum_loss hmono ω j
  have hprefix : L ≤ ∑ i ∈ Finset.range j, sourceLoss v prime i ω := by omega
  exact hprefix.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hj.1) (fun i _ _ => Nat.zero_le _))

/-- Direct internal consequence of the literal conditional scale decrement
assertion from the proof of (4.7). Its odd-threshold version is weaker
than the published exponential tail. No annulus estimates on an empty
annulus, and no internal proof of Corollary 4.3, are needed here. -/
theorem measureReal_scaleExit_le_of_cited_decrement
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : Lattice}
    {prime : ℕ → Ω → Option (Finset Lattice)}
    {success : ℕ → Ω → Prop} {C₀ r q L m : ℕ}
    {C c theta ell : ℝ}
    (hmono : ∀ i ω, sourceScale v (prime (i+1) ω) ≤ sourceScale v (prime i ω))
    (hinit : ∀ ω, ∃ D, prime 0 ω = some D ∧ vertexBox v (2 ^ (q+L)) ⊆ D)
    (hq : C₀ * r ≤ 2 ^ q) (hell : ell ≤ (L : ℝ))
    (hΔ : ∀ i, StronglyMeasurable[ℱ (i+1)]
      (fun ω => (sourceLoss v prime i ω : ℝ)))
    (hC : 1 ≤ C) (hc : 0 < c) (hθ : 0 < theta) (hθc : theta < c/4)
    (hsource : ∀ i, ∀ᵐ ω ∂(μ.trim (ℱ.le i)), ∀ u : ℕ,
      (condExpKernel (mΩ := mΩ) μ (ℱ i) ω).real
        {ω' | 2*u+1 ≤ sourceLoss v prime i ω'} ≤ C * Real.exp (-c*u)) :
    μ.real (protectedScaleExitEvent v prime success C₀ r m) ≤
      Real.exp (-theta*ell) *
        (1 + (2*C*Real.exp c)*theta/(c/4-theta)) ^ m := by
  have hcond : ∀ i, Equation47M5.HasCondMGFBound (ℱ i) (ℱ.le i)
      (fun ω => (sourceLoss v prime i ω : ℝ)) theta
      (1 + (2*C*Real.exp c)*theta/(c/4-theta)) μ := by
    intro i
    exact Equation47M5.hasCondMGFBound_of_nat_odd_threshold (ℱ.le i)
      (((hΔ i).mono (ℱ.le (i+1))).measurable) hC hc hθ hθc (hsource i)
  have hsub : protectedScaleExitEvent v prime success C₀ r m ⊆
      {ω | ell ≤ ∑ i ∈ Finset.range m, (sourceLoss v prime i ω : ℝ)} := by
    intro ω hw
    have hn := scaleExit_subset_sourceLoss hmono hinit hq hw
    have hr : (L : ℝ) ≤ ∑ i ∈ Finset.range m, (sourceLoss v prime i ω : ℝ) := by
      exact_mod_cast hn
    exact hell.trans hr
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (Equation47M5.measureReal_sum_loss_le_exp_mul_pow hΔ hcond ell hθ m)

end
end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
