import SquareIce.Analysis.RawConvolutionYoung
import SquareIce.Analysis.DiscreteMikhlin3

/-!
# Fatou reassembly for raw lattice convolutions

Physical square cutoffs of an absolutely summable kernel converge at every
point after convolution with a counting-measure `MemLp` input.  Consequently,
a uniform strong bound for all square cutoffs passes to the untruncated raw
convolution with the same constant.  No action or phase operator is used.
-/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory Set

namespace SquareIce.Transference.Untruncated

open MassiveMultiplier
open SquareIce.Transference

noncomputable section

/-- A physical-support cutoff of raw convolution is the corresponding finite
sum of translated input values. -/
theorem kernelConvolution_cutoffCoefficient_eq_sum
    (K f : TwoIndex → ℂ) (s : Finset TwoIndex) (n : TwoIndex) :
    kernelConvolution (cutoffCoefficient s K) f n =
      ∑ z ∈ s, K z * f (n - z) := by
  unfold kernelConvolution
  rw [← (Equiv.subLeft n).tsum_eq
    (fun m => cutoffCoefficient s K (n - m) * f m)]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  calc
    (∑' z, cutoffCoefficient s K z * f (n - z)) =
        ∑ z ∈ s, cutoffCoefficient s K z * f (n - z) :=
      tsum_eq_sum (s := s) fun z hz => by simp [cutoffCoefficient, hz]
    _ = ∑ z ∈ s, K z * f (n - z) := by
      apply Finset.sum_congr rfl
      intro z hz
      simp [cutoffCoefficient, hz]

/-- The full raw convolution is the unconditional series of translated input
values, whether or not that series is summable. -/
theorem kernelConvolution_eq_tsum_translate
    (K f : TwoIndex → ℂ) (n : TwoIndex) :
    kernelConvolution K f n = ∑' z, K z * f (n - z) := by
  unfold kernelConvolution
  rw [← (Equiv.subLeft n).tsum_eq (fun m => K (n - m) * f m)]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]

/-- For an absolutely summable kernel and a nonzero-exponent `MemLp` input,
physical cutoff convolutions converge pointwise along all finite sets. -/
theorem tendsto_kernelConvolution_cutoffCoefficient
    {p : ℝ≥0∞} (hp : p ≠ 0) {K : TwoIndex → ℂ} (hK : Summable K)
    {f : TwoIndex → ℂ} (hf : MemLp f p Measure.count) (n : TwoIndex) :
    Tendsto (fun s : Finset TwoIndex =>
      kernelConvolution (cutoffCoefficient s K) f n) atTop
      (𝓝 (kernelConvolution K f n)) := by
  have hKf : Summable (fun m => K (n - m) * f m) :=
    summable_kernelConvolution_terms_of_memLp_or hp hp hK (Or.inl hf) n
  have hg : Summable (fun z => K z * f (n - z)) := by
    have h := (Equiv.subLeft n).summable_iff.mpr hKf
    simpa only [Function.comp_def, Equiv.subLeft_apply, sub_sub_cancel] using h
  rw [kernelConvolution_eq_tsum_translate]
  have hsum := hg.hasSum
  simpa only [HasSum, SummationFilter.unconditional_filter,
    kernelConvolution_cutoffCoefficient_eq_sum] using hsum

/-- The centered square windows are cofinal in finite subsets of `TwoIndex`. -/
theorem tendsto_squareWindow_atTop :
    Tendsto squareWindow atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro a b hab z hz
    rw [squareWindow, Finset.mem_Icc] at hz ⊢
    have hab' : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hab
    exact ⟨fun i => (neg_le_neg hab').trans (hz.1 i),
      fun i => (hz.2 i).trans hab'⟩
  · intro z
    refine ⟨Int.natAbs (z 0) + Int.natAbs (z 1), ?_⟩
    rw [squareWindow, Finset.mem_Icc]
    have h0lo : -(Int.natAbs (z 0) : ℤ) ≤ z 0 := by rw [Int.natCast_natAbs]; exact neg_abs_le _
    have h0hi : z 0 ≤ (Int.natAbs (z 0) : ℤ) := Int.le_natAbs
    have h1lo : -(Int.natAbs (z 1) : ℤ) ≤ z 1 := by rw [Int.natCast_natAbs]; exact neg_abs_le _
    have h1hi : z 1 ≤ (Int.natAbs (z 1) : ℤ) := Int.le_natAbs
    constructor <;> intro i <;> fin_cases i <;> dsimp <;> omega

/-- **Raw lattice Fatou reassembly.**  Uniform cutoff bounds along the
centered squares imply the untruncated strong bound with the same constant.
The absolute-summability and `MemLp` hypotheses are used to prove pointwise
convergence; no weak limit or cutoff-dependent bound is assumed. -/
theorem hasStrongType_kernelConvolution_of_uniform_squareWindow
    (p : ℝ≥0∞) (hp : p ≠ 0) {K : TwoIndex → ℂ} (hK : Summable K)
    {C : ℝ≥0∞}
    (hfinite : ∀ N : ℕ, HasStrongType
      (kernelConvolution (cutoffCoefficient (squareWindow N) K))
      p p Measure.count Measure.count C) :
    HasStrongType (kernelConvolution K) p p
      Measure.count Measure.count C := by
  intro f hf
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  apply Lp.eLpNorm_le_of_ae_tendsto
    (u := atTop)
    (f := fun N : ℕ => kernelConvolution (cutoffCoefficient (squareWindow N) K) f)
    (g := kernelConvolution K f) (C := C * eLpNorm f p Measure.count)
  · exact Eventually.of_forall fun N => (hfinite N f hf).2
  · exact fun _ => (measurable_of_countable _).aestronglyMeasurable
  · rw [Measure.ae_count_iff]
    intro n
    exact (tendsto_kernelConvolution_cutoffCoefficient hp hK hf n).comp
      tendsto_squareWindow_atTop

/-- Reassembly specialized to the root's regular two-dimensional periodic
Fourier coefficients.  The derivative tower and its three period-rectangle
bounds prove the required absolute summability; the strong finite-cutoff
estimate remains an explicit hypothesis. -/
theorem hasStrongType_kernelConvolution_periodicKernel2_of_uniform_squareWindow
    {m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3 : ℝ → ℝ → ℂ}
    (h : DiscreteMikhlin.PeriodicMixedThird
      m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3)
    (Cx Cy Cxy : ℝ)
    (hCx : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖mx3 x y‖ ≤ Cx)
    (hCy : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖my3 x y‖ ≤ Cy)
    (hCxy : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖mxy3 x y‖ ≤ Cxy)
    (p : ℝ≥0∞) (hp : p ≠ 0) {C : ℝ≥0∞}
    (hfinite : ∀ N : ℕ, HasStrongType
      (kernelConvolution (cutoffCoefficient (squareWindow N)
        (DiscreteMikhlin.periodicKernel2 m)))
      p p Measure.count Measure.count C) :
    HasStrongType (kernelConvolution (DiscreteMikhlin.periodicKernel2 m))
      p p Measure.count Measure.count C :=
  hasStrongType_kernelConvolution_of_uniform_squareWindow p hp
    (DiscreteMikhlin.summable_periodicKernel2 h Cx Cy Cxy hCx hCy hCxy) hfinite

/-- Reassembly for the actual massive first-family kernel.  If `C` is chosen
independently of `μ`, the same mass uniformity is retained exactly; no new
mass dependence is introduced by the limiting argument. -/
theorem hasStrongType_kernelConvolution_massiveB1A2_of_uniform_squareWindow
    {μ : ℝ} (hμ : 0 < μ) (p : ℝ≥0∞) (hp : p ≠ 0) {C : ℝ≥0∞}
    (hfinite : ∀ N : ℕ, HasStrongType
      (kernelConvolution (cutoffCoefficient (squareWindow N)
        (massiveB1A2Kernel μ))) p p Measure.count Measure.count C) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ))
      p p Measure.count Measure.count C :=
  hasStrongType_kernelConvolution_of_uniform_squareWindow p hp
    (summable_massiveB1A2Kernel hμ) hfinite

end

end SquareIce.Transference.Untruncated
