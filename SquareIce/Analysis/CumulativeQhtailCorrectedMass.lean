import SquareIce.Analysis.CumulativeNormalizedQhtail
import SquareIce.Analysis.CumulativeNonperiodicSpectral
import SquareIce.Probability.PaperTransverseScaleBridge

/-!
# Original-height second moment from the cumulative `qhtail` series

The cumulative qhtail package identifies the original normalized-height
increment with an orthogonal sum of dyadic shell increments in `L²`.  This file
performs the remaining norm calculation: the original increment second moment
is the sum of the shell second moments.  The manuscript specialization retains
its factor two and its `floor r • e₁` evaluation point.

The final comparison concerns the actual cumulative nonperiodic observable in
a supplied periodic resolution of the same translation action.  Its corrected
mass keeps the cumulative zero atom.  The corrected-mass identification and
the gradient-mass estimate are explicit remaining inputs; no nonperiodic
spectral measure, geometric `qhcomp`, or full O1 conclusion is asserted.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.Analysis.CumulativeQhtailCorrectedMass

open SquareIce SquareIce.InfiniteVolume
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNormalizedQhtail
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

/-- Squared norms are additive on a convergent orthogonal real Hilbert series. -/
private lemma norm_tsum_sq_eq_tsum_norm_sq_of_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ℕ → E) (hsum : Summable f)
    (horth : ∀ {m n : ℕ}, m ≠ n → inner ℝ (f m) (f n) = 0)
    (hnorm : Summable (fun j => ‖f j‖ ^ 2)) :
    ‖∑' j, f j‖ ^ 2 = ∑' j, ‖f j‖ ^ 2 := by
  have hfin : ∀ N : ℕ, ‖∑ j ∈ Finset.range N, f j‖ ^ 2 =
      ∑ j ∈ Finset.range N, ‖f j‖ ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        have hcross : inner ℝ (∑ j ∈ Finset.range N, f j) (f N) = 0 := by
          rw [sum_inner]
          apply Finset.sum_eq_zero
          intro j hj
          exact horth (Nat.ne_of_lt (Finset.mem_range.mp hj))
        rw [Finset.sum_range_succ, Finset.sum_range_succ, norm_add_sq_real,
          hcross, ih]
        ring
  have hleft : Tendsto (fun N : ℕ => ‖∑ j ∈ Finset.range N, f j‖ ^ 2) atTop
      (𝓝 (‖∑' j, f j‖ ^ 2)) := by
    exact (continuous_norm.pow 2).continuousAt.tendsto.comp hsum.tendsto_sum_tsum_nat
  have hright : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, ‖f j‖ ^ 2) atTop
      (𝓝 (∑' j, ‖f j‖ ^ 2)) := hnorm.tendsto_sum_tsum_nat
  simp_rw [hfin] at hleft
  exact tendsto_nhds_unique hleft hright

private lemma memLp_normalizedIncrementBetween_open
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x y : Lattice) : MemLp (normalizedIncrementBetween B x y) 2 D.π :=
  (memLp_normalizedValue B x 2).sub (memLp_normalizedValue B y 2)

/-- The squared `L²` norm of a shell increment is its literal second moment. -/
private lemma norm_dyadicIncrementBetweenLp_sq_open
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x y : Lattice) :
    ‖dyadicIncrementBetweenLp D hfinite j x y‖ ^ 2 = ∫ ω,
      normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite j) x y ω ^ 2 ∂D.π := by
  let f := normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite j) x y
  have hf : MemLp f 2 D.π := memLp_normalizedIncrementBetween_open _ _ _
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ω hω
  unfold dyadicIncrementBetweenLp
  rw [hω]
  simpa only [Real.norm_eq_abs, sq_abs] using
    (real_inner_self_eq_norm_sq (f ω))

private lemma inner_dyadicIncrementBetweenLp_eq_zero_open
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (x y : Lattice) :
    inner ℝ (dyadicIncrementBetweenLp D hfinite m x y)
      (dyadicIncrementBetweenLp D hfinite n x y) = 0 := by
  rw [MeasureTheory.L2.inner_def]
  let fm := normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite m) x y
  let fn := normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite n) x y
  have hm : MemLp fm 2 D.π := memLp_normalizedIncrementBetween_open _ _ _
  have hn : MemLp fn 2 D.π := memLp_normalizedIncrementBetween_open _ _ _
  calc
    (∫ ω, inner ℝ (dyadicIncrementBetweenLp D hfinite m x y ω)
      (dyadicIncrementBetweenLp D hfinite n x y ω) ∂D.π) =
        ∫ ω, fm ω * fn ω ∂D.π := by
      apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp, hn.coeFn_toLp] with ω hωm hωn
      unfold dyadicIncrementBetweenLp
      rw [hωm, hωn]
      change fn ω * fm ω = fm ω * fn ω
      ring
    _ = 0 := integral_dyadicIncrementBetween_mul_of_ne S hfinite hmn x y

/-- **Qhtail second-moment decomposition.**  Under the same E3 and summable
shell-energy hypotheses as `qhtail_l2_generation`, the literal original
height-increment second moment is exactly the sum of its dyadic shell second
moments.  This is an equality, not merely convergence of finite partial sums. -/
theorem qhtail_integral_originalHeightIncrement_sq_eq_tsum
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {x : Lattice} (p : ComponentFacePath 0 x)
    (hsecond : Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j x ω ^ 2 ∂D.π)) :
    (∫ ω, ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) ^ 2 ∂D.π) =
      ∑' j, ∫ ω, dyadicIncrement D hfinite j x ω ^ 2 ∂D.π := by
  have hsecondBetween : Summable (fun j => ∫ ω,
      normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite j) x 0 ω ^ 2 ∂D.π) := by
    simpa only [normalizedIncrementBetween, dyadicIncrement, normalizedIncrement] using hsecond
  let f := fun j => dyadicIncrementBetweenLp D hfinite j x 0
  let g : Lp ℝ 2 D.π := ∑' j, f j
  have hsum : Summable f := summable_dyadicIncrementBetweenLp S hfinite x 0 hsecondBetween
  have horth : ∀ {m n : ℕ}, m ≠ n → inner ℝ (f m) (f n) = 0 := by
    intro m n hmn
    exact inner_dyadicIncrementBetweenLp_eq_zero_open S hfinite hmn x 0
  have hnormSummable : Summable (fun j => ‖f j‖ ^ 2) := by
    simpa only [f, norm_dyadicIncrementBetweenLp_sq_open] using hsecondBetween
  have hnorm := norm_tsum_sq_eq_tsum_norm_sq_of_orthogonal f hsum horth hnormSummable
  obtain ⟨_hmem, hheight, _hremainder⟩ := qhtail_l2_generation S hfinite p hsecond
  have hga : (fun ω => ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ)) =ᵐ[D.π]
      (fun ω => g ω) := by
    simpa only [g, f] using hheight
  calc
    (∫ ω, ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) ^ 2 ∂D.π) = ‖g‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hga] with ω hω
      rw [hω]
      simpa only [Real.norm_eq_abs, sq_abs] using
        (real_inner_self_eq_norm_sq (g ω)).symm
    _ = ∑' j, ‖f j‖ ^ 2 := hnorm
    _ = ∑' j, ∫ ω, dyadicIncrement D hfinite j x ω ^ 2 ∂D.π := by
      apply tsum_congr
      intro j
      simpa only [f, normalizedIncrementBetween, dyadicIncrement, normalizedIncrement] using
        (norm_dyadicIncrementBetweenLp_sq_open D hfinite j x 0)

/-- The qhtail decomposition at the exact point and with the exact factor two
used by `manuscriptHeightEnergy` in the paper's `qhcomp` comparison. -/
theorem qhtail_manuscriptHeightEnergy_eq_two_tsum
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (r : ℝ) (p : ComponentFacePath 0 ((⌊r⌋, 0) : Lattice))
    (hsecond : Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j ((⌊r⌋, 0) : Lattice) ω ^ 2 ∂D.π)) :
    manuscriptHeightEnergy (D.π : Measure Environment) r =
      2 * ∑' j, ∫ ω,
        dyadicIncrement D hfinite j ((⌊r⌋, 0) : Lattice) ω ^ 2 ∂D.π := by
  have h := qhtail_integral_originalHeightIncrement_sq_eq_tsum S hfinite p hsecond
  unfold manuscriptHeightEnergy SquareIce.TorusLimit.heightSecondMoment
    SquareIce.TorusLimit.heightSecondFunction SquareIce.TorusLimit.heightDifferenceFunction
  rw [← h]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ω
  simp only [Int.cast_sub]

/-- The omitted dyadic levels after the base cutoff `level`.  With base levels
`0, …, level`, this is exactly the tail whose sum is bounded by `qhtail` in the
manuscript. -/
noncomputable def qhtailTailEnergy (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (level : ℕ) (x : Lattice) : ℝ :=
  ∑' j, ∫ ω, dyadicIncrement D hfinite (level + 1 + j) x ω ^ 2 ∂D.π

/-- Corrected-mass comparison for the **actual cumulative nonperiodic
observable**.  The hypothesis `hmass` is the manuscript's native mass equation
`H = 2M + T`, stated before using qhtail to replace the original increment
second moment by the total shell-energy sum.  It is not the desired `qhcomp`
inequality under another name.

The supplied `TranslationPeriod` is only a periodic resolution of the genuine
nonperiodic translation action.  The conclusion retains both the omitted tail
and the zero atom: if `G ≤ 2K`, then the error is at most `K + 2T + 4Z`.
Setting `Z = 0` requires the separate finite-covariance-range argument; it is
not inferred here. -/
theorem cumulativeSpectralEnergy_manuscriptHeightEnergy_abs_le_of_qhtail
    (D : StationaryModel) (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period]
    (P : TranslationPeriod D period) (level : ℕ) (r : ℝ)
    (p : ComponentFacePath 0 ((⌊r⌋, 0) : Lattice))
    (hsecond : Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j ((⌊r⌋, 0) : Lattice) ω ^ 2 ∂D.π))
    {K : ℝ}
    (hmass : 2 * ‖cumulativeObservable D hfinite level‖ ^ 2 +
        qhtailTailEnergy D hfinite level ((⌊r⌋, 0) : Lattice) =
      ∑' j, ∫ ω,
        dyadicIncrement D hfinite j ((⌊r⌋, 0) : Lattice) ω ^ 2 ∂D.π)
    (hgradient : spectralGradientMass (n := period) D
      (cumulativeObservable D hfinite level) ≤ 2 * K) :
    |spectralEnergy (n := period) D (cumulativeObservable D hfinite level) -
      manuscriptHeightEnergy (D.π : Measure Environment) r| ≤
        K + 2 * qhtailTailEnergy D hfinite level ((⌊r⌋, 0) : Lattice) +
          4 * cumulativeZeroAtom D hfinite period level := by
  have hs := cumulative_spectralEnergy_bounds D hfinite P level
  have hmass' : manuscriptHeightEnergy (D.π : Measure Environment) r =
      4 * ‖cumulativeObservable D hfinite level‖ ^ 2 +
        2 * qhtailTailEnergy D hfinite level ((⌊r⌋, 0) : Lattice) := by
    rw [qhtail_manuscriptHeightEnergy_eq_two_tsum S hfinite r p hsecond, ← hmass]
    ring
  have htail : 0 ≤ qhtailTailEnergy D hfinite level ((⌊r⌋, 0) : Lattice) := by
    unfold qhtailTailEnergy
    apply tsum_nonneg
    intro j
    exact integral_nonneg fun ω => sq_nonneg _
  have hzero := cumulativeZeroAtom_nonneg D hfinite period level
  rw [abs_le]
  constructor <;> nlinarith [hs.1, hs.2, hgradient, hmass', htail, hzero]

end
end SquareIce.Analysis.CumulativeQhtailCorrectedMass
