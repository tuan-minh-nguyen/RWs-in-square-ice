import SquareIce.Analysis.O2NativeCelwideVariance

/-!
# Fixed-ratio dyadic shells and logarithmic native spectral assembly

The native dyadic level `k` is the radius interval `(2^(k-1), 2^k]`.
Seven consecutive levels therefore make one ratio-`128` shell.  This file
sums lower bounds for those shells using the actual conditional-sign
orthogonality of the native regularized bands.  It then retains a separate
regularization error and the integrated Dirichlet term in the nonperiodic
transverse sandwich.

The fixed-shell lower bound and the regularization estimate are hypotheses.
No circuit probability, `celwide.variance`, or `celwide` conclusion is proved.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2NativeCelwideLogAssembly

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2SpectralTraceLimit
open SquareIce.Analysis.O2NativeCelwideSpectral
open SquareIce.Analysis.O2NativeCelwideVariance

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Seven consecutive native binary levels, beginning at level `n + 7*j`.
Their radial interval is exactly
`(dyadicScale (n+7*j), dyadicScale (n+7*(j+1))]`, of ratio `128`. -/
def fixedRatioBlock (n j : ℕ) : Finset ℕ :=
  Finset.Ico (n + 7 * j) (n + 7 * (j + 1))

/-- Distinct ratio-`128` blocks are disjoint already at the level-index
finset; no geometric disjointness assumption is added. -/
theorem fixedRatioBlock_pairwiseDisjoint (n N : ℕ) :
    (↑(Finset.range N) : Set ℕ).PairwiseDisjoint (fixedRatioBlock n) := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro k hki hkj
  simp only [fixedRatioBlock, Finset.mem_Ico] at hki hkj
  rcases lt_or_gt_of_ne hij with h | h <;> omega

/-- The union of the first `N` blocks lies in the uninterrupted dyadic
interval `Ico n (n+7*N)`. -/
theorem fixedRatioBlock_biUnion_subset (n N : ℕ) :
    (Finset.range N).biUnion (fixedRatioBlock n) ⊆
      Finset.Ico n (n + 7 * N) := by
  intro k hk
  simp only [Finset.mem_biUnion, Finset.mem_range] at hk
  obtain ⟨j, hj, hk⟩ := hk
  simp only [fixedRatioBlock, Finset.mem_Ico] at hk ⊢
  omega

/-- Squared second moments of native regularized cutoffs are monotone in the
set of retained dyadic levels.  This follows from exact orthogonality, not
from discarding a signed cross term. -/
theorem norm_regularizedCutoff_sq_mono
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {I J : Finset ℕ} (hIJ : I ⊆ J) (s : ℕ → Finset Lattice)
    (η : ℕ → Lattice → ℝ) :
    ‖regularizedCutoff D hfinite I s η‖ ^ 2 ≤
      ‖regularizedCutoff D hfinite J s η‖ ^ 2 := by
  rw [norm_regularizedCutoff_sq_eq_sum S hfinite,
    norm_regularizedCutoff_sq_eq_sum S hfinite]
  exact Finset.sum_le_sum_of_subset_of_nonneg hIJ
    (fun k _hk _hnot => sq_nonneg ‖regularizedBand D hfinite s η k‖)

/-- Sum fixed-shell lower bounds over disjoint blocks.  The nonnegativity
hypothesis is used only to enlarge the final index finset. -/
theorem fixedRatioBlock_sum_lower (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k)
    (n N : ℕ) (c : ℝ)
    (hshell : ∀ j < N, c ≤ ∑ k ∈ fixedRatioBlock n j, b k) :
    (N : ℝ) * c ≤ ∑ k ∈ Finset.Ico n (n + 7 * N), b k := by
  calc
    (N : ℝ) * c = ∑ _j ∈ Finset.range N, c := by simp [nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range N, ∑ k ∈ fixedRatioBlock n j, b k := by
      exact Finset.sum_le_sum (fun j hj => hshell j (Finset.mem_range.mp hj))
    _ = ∑ k ∈ (Finset.range N).biUnion (fixedRatioBlock n), b k :=
      (Finset.sum_biUnion (fixedRatioBlock_pairwiseDisjoint n N)).symm
    _ ≤ ∑ k ∈ Finset.Ico n (n + 7 * N), b k :=
      Finset.sum_le_sum_of_subset_of_nonneg (fixedRatioBlock_biUnion_subset n N)
        (fun k _hk _hnot => hb k)

/-- Exact squared-mass additivity of the unaveraged native dyadic field. -/
theorem norm_unregularizedCutoff_sq_eq_sum
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) :
    ‖∑ n ∈ I, dyadicObservable D hfinite n‖ ^ 2 =
      ∑ n ∈ I, ‖dyadicObservable D hfinite n‖ ^ 2 := by
  rw [← regularizedCutoff_zeroAverage D hfinite I,
    norm_regularizedCutoff_sq_eq_sum S hfinite]
  apply Finset.sum_congr rfl
  intro n _hn
  rw [regularizedBand_zeroAverage]

/-- The `N`-block second-moment lower bound on the literal unaveraged native
field.  Each shell premise is a physical squared `L²` moment, not an event
probability or a generic covariance estimate. -/
theorem unregularized_fixedRatioBlock_secondMoment_lower
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n N : ℕ) (c : ℝ)
    (hshell : ∀ j < N, c ≤
      ‖∑ k ∈ fixedRatioBlock n j, dyadicObservable D hfinite k‖ ^ 2) :
    (N : ℝ) * c ≤
      ‖∑ k ∈ Finset.Ico n (n + 7 * N), dyadicObservable D hfinite k‖ ^ 2 := by
  rw [norm_unregularizedCutoff_sq_eq_sum S hfinite]
  apply fixedRatioBlock_sum_lower _ (fun k => sq_nonneg ‖dyadicObservable D hfinite k‖)
  intro j hj
  have h := hshell j hj
  rwa [norm_unregularizedCutoff_sq_eq_sum S hfinite] at h

/-- Radius-scale conversion for native dyadic levels. -/
lemma log_dyadicScale_ratio_add (n d : ℕ) :
    Real.log (dyadicScale (n + d) / dyadicScale n) =
      (d : ℝ) * Real.log 2 := by
  have hn : dyadicScale n ≠ 0 := (dyadicScale_pos n).ne'
  have hscale : dyadicScale (n + d) = (2 : ℝ) ^ d * dyadicScale n := by
    unfold dyadicScale
    rw [pow_add]
    ring
  rw [hscale, mul_div_cancel_right₀ _ hn, Real.log_pow]

/-- Logarithmic form of the exact `N`-block estimate. -/
theorem unregularized_fixedRatioBlock_log_lower
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n N : ℕ) (c : ℝ)
    (hshell : ∀ j < N, c ≤
      ‖∑ k ∈ fixedRatioBlock n j, dyadicObservable D hfinite k‖ ^ 2) :
    (c / Real.log 128) *
        Real.log (dyadicScale (n + 7 * N) / dyadicScale n) ≤
      ‖∑ k ∈ Finset.Ico n (n + 7 * N), dyadicObservable D hfinite k‖ ^ 2 := by
  have hmain := unregularized_fixedRatioBlock_secondMoment_lower S hfinite n N c hshell
  have hlog : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
    norm_num
  rw [log_dyadicScale_ratio_add, hlog]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  calc
    c / (7 * Real.log 2) * (((7 * N : ℕ) : ℝ) * Real.log 2) =
        (N : ℝ) * c := by
      push_cast
      field_simp [hlog2]
    _ ≤ _ := hmain

/-- Complete blocks selected inside an arbitrary integer number of binary
levels give `(c/log 128)*log(rho/R)-c`.  The constant is the possible loss
from the incomplete terminal ratio-`128` block. -/
theorem unregularized_log_secondMoment_lower
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n m : ℕ) (hnm : n ≤ m) (c : ℝ) (hc : 0 ≤ c)
    (hshell : ∀ j < (m - n) / 7, c ≤
      ‖∑ k ∈ fixedRatioBlock n j, dyadicObservable D hfinite k‖ ^ 2) :
    (c / Real.log 128) * Real.log (dyadicScale m / dyadicScale n) - c ≤
      ‖∑ k ∈ Finset.Ico n m, dyadicObservable D hfinite k‖ ^ 2 := by
  let N := (m - n) / 7
  have hN : n + 7 * N ≤ m := by
    have hdiv := Nat.div_add_mod (m - n) 7
    have hmod := Nat.mod_lt (m - n) (by omega : 0 < 7)
    dsimp only [N]
    omega
  have hsub : Finset.Ico n (n + 7 * N) ⊆ Finset.Ico n m := by
    intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  have hmain := unregularized_fixedRatioBlock_secondMoment_lower S hfinite n N c hshell
  have hmono := norm_regularizedCutoff_sq_mono S hfinite hsub
    (fun _ => ({0} : Finset Lattice)) (fun _ _ => (1 : ℝ))
  simp only [regularizedCutoff_zeroAverage] at hmono
  have hcount : ((m - n : ℕ) : ℝ) ≤ 7 * (N : ℝ) + 7 := by
    have hdiv := Nat.div_add_mod (m - n) 7
    have hmod := Nat.mod_lt (m - n) (by omega : 0 < 7)
    have hnat : m - n ≤ 7 * N + 7 := by
      dsimp only [N]
      omega
    exact_mod_cast hnat
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog128 : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
    norm_num
  have hlog : Real.log (dyadicScale m / dyadicScale n) =
      ((m - n : ℕ) : ℝ) * Real.log 2 := by
    calc
      _ = Real.log (dyadicScale (n + (m - n)) / dyadicScale n) :=
        congrArg (fun k : ℕ => Real.log (dyadicScale k / dyadicScale n))
          (by omega : m = n + (m - n))
      _ = _ := log_dyadicScale_ratio_add n (m - n)
  rw [hlog, hlog128]
  have hmul := mul_le_mul_of_nonneg_right hcount hc
  have hmul7 : (((m - n : ℕ) : ℝ) / 7) * c ≤ ((N : ℝ) + 1) * c := by
    nlinarith
  calc
    c / (7 * Real.log 2) * (((m - n : ℕ) : ℝ) * Real.log 2) - c =
        (((m - n : ℕ) : ℝ) / 7) * c - c := by
      field_simp [hlog2.ne']
    _ ≤ ((N : ℝ) + 1) * c - c := sub_le_sub_right hmul7 _
    _ = (N : ℝ) * c := by ring
    _ ≤ ‖∑ k ∈ Finset.Ico n (n + 7 * N), dyadicObservable D hfinite k‖ ^ 2 := hmain
    _ ≤ ‖∑ k ∈ Finset.Ico n m, dyadicObservable D hfinite k‖ ^ 2 := hmono

/-- Young comparison between the unaveraged and regularized native fields.
No nonnegative-cross-covariance assertion is made: the squared approximation
error is retained explicitly. -/
theorem regularized_secondMoment_lower_of_unregularized
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    {M δ : ℝ}
    (hraw : M ≤ ‖∑ k ∈ I, dyadicObservable D hfinite k‖ ^ 2)
    (hclose : ‖(∑ k ∈ I, dyadicObservable D hfinite k) -
      regularizedCutoff D hfinite I s η‖ ^ 2 ≤ δ) :
    M / 2 - δ ≤ ‖regularizedCutoff D hfinite I s η‖ ^ 2 := by
  let U := ∑ k ∈ I, dyadicObservable D hfinite k
  let V := regularizedCutoff D hfinite I s η
  have htri : ‖U‖ ≤ ‖V‖ + ‖U - V‖ := by
    calc
      ‖U‖ = ‖V + (U - V)‖ := by
        congr 1
        abel
      _ ≤ ‖V‖ + ‖U - V‖ := norm_add_le _ _
  have hsq : ‖U‖ ^ 2 ≤ (‖V‖ + ‖U - V‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hyoung : (‖V‖ + ‖U - V‖) ^ 2 ≤
      2 * ‖V‖ ^ 2 + 2 * ‖U - V‖ ^ 2 := by
    nlinarith [sq_nonneg (‖V‖ - ‖U - V‖)]
  change M / 2 - δ ≤ ‖V‖ ^ 2
  change M ≤ ‖U‖ ^ 2 at hraw
  change ‖U - V‖ ^ 2 ≤ δ at hclose
  nlinarith

/-- Native fixed-ratio logarithmic/spectral client.  The unaveraged input is
one uniform lower bound for every complete ratio-`128` shell.  `δ` is the
squared unaveraged-to-regularized approximation defect on the whole selected
interval.  The conclusion retains the original `4‖V‖²-(∫λdν)/2` lower line,
its logarithmic consequence (with both errors), and the logarithmic upper
bound.  Here `P` is the sum of the two transverse projection energies, hence
`P/2` is the scalar variance variable `V` of the manuscript. -/
theorem exists_native_fixedRatio_transverse_log_sandwich
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (n m N A : ℕ) (hnm : n ≤ m)
    (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hI : ∀ k ∈ Finset.Ico n m, k ≤ N)
    (hs : ∀ k ∈ Finset.Ico n m, ∀ a ∈ s k, lInfinityDist a 0 ≤ A)
    (hη : ∀ k ∈ Finset.Ico n m, ∀ a ∈ s k, 0 ≤ η k a)
    (hsum : ∀ k ∈ Finset.Ico n m, ∑ a ∈ s k, η k a = 1)
    (c δ : ℝ) (hc : 0 ≤ c)
    (hshell : ∀ j < (m - n) / 7, c ≤
      ‖∑ k ∈ fixedRatioBlock n j,
        dyadicObservable D (actualOddFiniteField D E hradius) k‖ ^ 2)
    (hclose : ‖(∑ k ∈ Finset.Ico n m,
        dyadicObservable D (actualOddFiniteField D E hradius) k) -
      regularizedCutoff D (actualOddFiniteField D E hradius)
        (Finset.Ico n m) s η‖ ^ 2 ≤ δ) :
    let hfinite := actualOddFiniteField D E hradius
    let V := regularizedCutoff D hfinite (Finset.Ico n m) s η
    let P := ‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentOne D V)‖ ^ 2 +
      ‖(forwardGradient D).range.topologicalClosure.starProjection
        (streamCurrentTwo D V)‖ ^ 2
    let L := Real.log (dyadicScale m / dyadicScale n)
    ∃ K : ℝ, 0 < K ∧ ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ) ∧
      4 * ‖V‖ ^ 2 - (∫ x, lambda x ∂ν) / 2 ≤ P ∧
      (c / Real.log 128 * L - c) - 2 * δ - (∫ x, lambda x ∂ν) / 4 ≤ P / 2 ∧
      P / 2 ≤ (2 * K / Real.log 2) * L := by
  dsimp only
  let hfinite := actualOddFiniteField D E hradius
  let V := regularizedCutoff D hfinite (Finset.Ico n m) s η
  let P := ‖(forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrentOne D V)‖ ^ 2 +
    ‖(forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrentTwo D V)‖ ^ 2
  let L := Real.log (dyadicScale m / dyadicScale n)
  obtain ⟨K, hK, ν, hνfin, _hνdensity, _hAC, hchar, _hbounds, hlow, hupp⟩ :=
    exists_native_regularizedCutoff_transverseVarianceUpper D E hradius hcross S
      (Finset.Ico n m) s η N A hI hs hη hsum
  let _ : IsFiniteMeasure ν := hνfin
  have hraw := unregularized_log_secondMoment_lower S hfinite n m hnm c hc hshell
  have hreg := regularized_secondMoment_lower_of_unregularized D hfinite
    (Finset.Ico n m) s η hraw hclose
  have hlog : L = ((m - n : ℕ) : ℝ) * Real.log 2 := by
    dsimp only [L]
    calc
      _ = Real.log (dyadicScale (n + (m - n)) / dyadicScale n) :=
        congrArg (fun k : ℕ => Real.log (dyadicScale k / dyadicScale n))
          (by omega : m = n + (m - n))
      _ = _ := log_dyadicScale_ratio_add n (m - n)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloglower : (c / Real.log 128 * L - c) - 2 * δ -
      (∫ x, lambda x ∂ν) / 4 ≤ P / 2 := by
    dsimp only [P, V]
    nlinarith
  have hcard : ((Finset.Ico n m).card : ℝ) = ((m - n : ℕ) : ℝ) := by
    simp
  rw [hcard] at hupp
  have hlogupper : P / 2 ≤ (2 * K / Real.log 2) * L := by
    rw [hlog]
    dsimp only [P, V] at hupp ⊢
    calc
      P / 2 ≤ 2 * ((m - n : ℕ) : ℝ) * K := by nlinarith
      _ = (2 * K / Real.log 2) * (((m - n : ℕ) : ℝ) * Real.log 2) := by
        field_simp [hlog2.ne']
  exact ⟨K, hK, ν, hνfin, hchar, hlow, hloglower, hlogupper⟩

/-- Final scalar absorption step: a bound on the combined regularization and
Dirichlet defects, followed by a sufficiently wide logarithmic window, gives
a two-sided linear-in-`L` estimate.  This theorem does not supply either the
defect bound or the window condition. -/
theorem transverse_linear_growth_of_error_budget
    {P L c δ Λ K Cerr : ℝ} (hc : 0 < c)
    (hlow : (c / Real.log 128 * L - c) - 2 * δ - Λ / 4 ≤ P)
    (hupp : P ≤ (2 * K / Real.log 2) * L)
    (herrors : 2 * δ + Λ / 4 ≤ Cerr)
    (hlarge : 2 * (c + Cerr) ≤ (c / Real.log 128) * L) :
    0 < c / (2 * Real.log 128) ∧
      (c / (2 * Real.log 128)) * L ≤ P ∧
      P ≤ (2 * K / Real.log 2) * L := by
  have hlog128 : 0 < Real.log 128 := Real.log_pos (by norm_num)
  refine ⟨div_pos hc (mul_pos (by norm_num) hlog128), ?_, hupp⟩
  have hmain : (c / Real.log 128) * L - (c + Cerr) ≤ P := by
    nlinarith
  have hcoef : c / (2 * Real.log 128) * L =
      ((c / Real.log 128) * L) / 2 := by ring
  rw [hcoef]
  nlinarith

end

end SquareIce.Analysis.O2NativeCelwideLogAssembly
