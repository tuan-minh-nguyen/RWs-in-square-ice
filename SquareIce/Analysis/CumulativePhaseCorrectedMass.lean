import SquareIce.Analysis.CumulativeQhtailCorrectedMass
import SquareIce.Analysis.CumulativePhysicalCovarianceRange
import SquareIce.Components.ActualCrossingArmIncrementTail

/-!
# Phase-averaged corrected mass for the cumulative physical cutoff

The qhtail Parseval identity is generalized to arbitrary endpoints and then
transported through both stationary checkerboard anchors.  The original-height
second moment is therefore also the total shell second moment on the augmented
law.  Finite covariance range gives `E_j = 2 * ‖V_j‖²` beyond the cutoff
radius, proving the exact base-plus-tail identity.  The periodic comparison
retains the zero atom.  No gradient bound or nonperiodic spectral limit is
asserted here.
-/

open scoped BigOperators ENNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Classical
open ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.Analysis.CumulativePhaseCorrectedMass

open SquareIce SquareIce.InfiniteVolume
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNormalizedQhtail
open SquareIce.Analysis.CumulativeQhtailCorrectedMass
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.CumulativePhysicalCovarianceRange
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.PeriodicPhysicalSpectral
open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented

noncomputable section

private def shiftPath {u v : Lattice} (z : Lattice) :
    ComponentFacePath u v → ComponentFacePath (u + z) (v + z)
  | .refl _ => .refl _
  | .tail p h => .tail (shiftPath z p) (ComponentTranslation.adjacent_add z h)

private lemma memLp_normalizedIncrementBetween_pcm
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x y : Lattice) : MemLp (normalizedIncrementBetween B x y) 2 D.π :=
  (memLp_normalizedValue B x 2).sub (memLp_normalizedValue B y 2)

private lemma norm_dyadicIncrementBetweenLp_sq_pcm
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x y : Lattice) :
    ‖dyadicIncrementBetweenLp D hfinite j x y‖ ^ 2 = ∫ ω,
      normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite j) x y ω ^ 2 ∂D.π := by
  let f := normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite j) x y
  have hf : MemLp f 2 D.π := memLp_normalizedIncrementBetween_pcm _ _ _
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ω hω
  unfold dyadicIncrementBetweenLp
  rw [hω]
  simpa only [Real.norm_eq_abs, sq_abs] using
    (real_inner_self_eq_norm_sq (f ω))

private lemma inner_dyadicIncrementBetweenLp_eq_zero_pcm
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (x y : Lattice) :
    inner ℝ (dyadicIncrementBetweenLp D hfinite m x y)
      (dyadicIncrementBetweenLp D hfinite n x y) = 0 := by
  rw [MeasureTheory.L2.inner_def]
  let fm := normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite m) x y
  let fn := normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite n) x y
  have hm : MemLp fm 2 D.π := memLp_normalizedIncrementBetween_pcm _ _ _
  have hn : MemLp fn 2 D.π := memLp_normalizedIncrementBetween_pcm _ _ _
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

private lemma norm_tsum_sq_eq_tsum_norm_sq_pcm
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

/-- Arbitrary-endpoint qhtail Parseval, using the original band increments. -/
theorem qhtail_integral_heightIncrementBetween_sq_eq_tsum
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {x y : Lattice} (p : ComponentFacePath y x)
    (hsecond : Summable (fun j => ∫ ω,
      normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite j) x y ω ^ 2 ∂D.π)) :
    (∫ ω, ((normalizedHeight ω x - normalizedHeight ω y : ℤ) : ℝ) ^ 2 ∂D.π) =
      ∑' j, ∫ ω, normalizedIncrementBetween
        (AEActualBandData.dyadicBand D hfinite j) x y ω ^ 2 ∂D.π := by
  have hsum : Summable (fun j => dyadicIncrementBetweenLp D hfinite j x y) :=
    summable_dyadicIncrementBetweenLp S hfinite x y hsecond
  let f := fun j => dyadicIncrementBetweenLp D hfinite j x y
  let g : Lp ℝ 2 D.π := ∑' j, f j
  let S₁ : ℕ → Lp ℝ 2 D.π := fun N => ∑ j ∈ Finset.range (N + 1), f j
  have hlim : Tendsto S₁ atTop (𝓝 g) := by
    have hnat := hsum.tendsto_sum_tsum_nat
    have hshift := hnat.comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun N => ∑ j ∈ Finset.range (N + 1), f j) atTop
      (𝓝 (∑' j, f j)) at hshift
    exact hshift
  have hmeasure := tendstoInMeasure_of_tendsto_Lp hlim
  obtain ⟨ns, hns, hnsae⟩ := hmeasure.exists_seq_tendsto_ae
  have hraw : ∀ N, (fun ω => S₁ N ω) =ᵐ[D.π]
      (fun ω => cumulativeNormalizedPathSum N ω p) := by
    intro N
    have hcoe := Lp.coeFn_fun_finsetSum (Finset.range (N + 1)) f
    have hto : ∀ j, (fun ω => f j ω) =ᵐ[D.π]
        (fun ω => normalizedIncrementBetween
          (AEActualBandData.dyadicBand D hfinite j) x y ω) := by
      intro j
      exact (memLp_normalizedIncrementBetween_pcm
        (AEActualBandData.dyadicBand D hfinite j) x y).coeFn_toLp
    filter_upwards [hcoe, ae_all_iff.mpr hto, ae_all_iff.mpr hfinite]
      with ω hcoeω htoω hω
    calc
      S₁ N ω = ∑ j ∈ Finset.range (N + 1), f j ω := hcoeω
      _ = ∑ j ∈ Finset.range (N + 1), normalizedIncrementBetween
          (AEActualBandData.dyadicBand D hfinite j) x y ω := by
        apply Finset.sum_congr rfl
        intro j _hj
        exact htoω j
      _ = cumulativeNormalizedPathSum N ω p :=
        (cumulativeNormalizedPathSum_eq_sum_dyadicIncrementBetween
          D hfinite N p hω).symm
  have hheight : ∀ᵐ ω ∂D.π, Tendsto (fun N => cumulativeNormalizedPathSum N ω p) atTop
      (𝓝 (((normalizedHeight ω x - normalizedHeight ω y : ℤ) : ℝ))) := by
    filter_upwards [ae_tendsto_cumulativeNormalizedPathSum_height D hfinite] with ω hω
    exact hω p
  have hga : (fun ω => g ω) =ᵐ[D.π]
      (fun ω => ((normalizedHeight ω x - normalizedHeight ω y : ℤ) : ℝ)) := by
    filter_upwards [hnsae, ae_all_iff.mpr hraw, hheight] with ω hlimω hrawω hheightω
    have hlim' : Tendsto (fun i => cumulativeNormalizedPathSum (ns i) ω p) atTop
        (𝓝 (g ω)) := by
      apply hlimω.congr'
      filter_upwards [] with i
      exact hrawω (ns i)
    exact tendsto_nhds_unique hlim' (hheightω.comp hns.tendsto_atTop)
  have horth : ∀ {m n : ℕ}, m ≠ n → inner ℝ (f m) (f n) = 0 := by
    intro m n hmn
    exact inner_dyadicIncrementBetweenLp_eq_zero_pcm S hfinite hmn x y
  have hnormSummable : Summable (fun j => ‖f j‖ ^ 2) := by
    simpa only [f, norm_dyadicIncrementBetweenLp_sq_pcm] using hsecond
  have hnorm := norm_tsum_sq_eq_tsum_norm_sq_pcm f hsum horth hnormSummable
  calc
    (∫ ω, ((normalizedHeight ω x - normalizedHeight ω y : ℤ) : ℝ) ^ 2 ∂D.π) = ‖g‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hga] with ω hω
      rw [hω]
      simpa only [Real.norm_eq_abs, sq_abs] using
        (real_inner_self_eq_norm_sq
          (((normalizedHeight ω x - normalizedHeight ω y : ℤ) : ℝ))).symm
    _ = ∑' j, ‖f j‖ ^ 2 := hnorm
    _ = ∑' j, ∫ ω, normalizedIncrementBetween
        (AEActualBandData.dyadicBand D hfinite j) x y ω ^ 2 ∂D.π := by
      apply tsum_congr
      intro j
      exact norm_dyadicIncrementBetweenLp_sq_pcm D hfinite j x y

private lemma integrable_normalizedIncrement_sq_pcm
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι) (x : Lattice) :
    Integrable (fun ω => normalizedIncrement B x ω ^ 2) D.π :=
  ((memLp_normalizedValue B x 2).sub (memLp_normalizedValue B 0 2)).integrable_sq

private lemma integral_normalizedIncrementBetween_sq_le_pcm
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι) (x y : Lattice) :
    (∫ ω, normalizedIncrementBetween B x y ω ^ 2 ∂D.π) ≤
      2 * (∫ ω, normalizedIncrement B x ω ^ 2 ∂D.π) +
        2 * (∫ ω, normalizedIncrement B y ω ^ 2 ∂D.π) := by
  have hix := integrable_normalizedIncrement_sq_pcm B x
  have hiy := integrable_normalizedIncrement_sq_pcm B y
  have hi : Integrable (fun ω => normalizedIncrementBetween B x y ω ^ 2) D.π :=
    (memLp_normalizedIncrementBetween_pcm B x y).integrable_sq
  calc
    (∫ ω, normalizedIncrementBetween B x y ω ^ 2 ∂D.π) ≤
        ∫ ω, (2 * normalizedIncrement B x ω ^ 2 +
          2 * normalizedIncrement B y ω ^ 2) ∂D.π := by
      apply integral_mono hi ((hix.const_mul 2).add (hiy.const_mul 2))
      intro ω
      simp only [Pi.add_apply]
      rw [show normalizedIncrementBetween B x y ω =
        normalizedIncrement B x ω - normalizedIncrement B y ω by
        unfold normalizedIncrementBetween normalizedIncrement
        ring]
      nlinarith [sq_nonneg (normalizedIncrement B x ω + normalizedIncrement B y ω)]
    _ = 2 * (∫ ω, normalizedIncrement B x ω ^ 2 ∂D.π) +
        2 * (∫ ω, normalizedIncrement B y ω ^ 2 ∂D.π) := by
      rw [integral_add (hix.const_mul 2) (hiy.const_mul 2),
        integral_const_mul, integral_const_mul]

/-- Summability at arbitrary endpoints follows from the two origin-increment
shell series; no independence or extra tail law is introduced. -/
theorem summable_integral_dyadicIncrementBetween_sq_of_origin
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (x y : Lattice)
    (hx : Summable (fun j => ∫ ω, dyadicIncrement D hfinite j x ω ^ 2 ∂D.π))
    (hy : Summable (fun j => ∫ ω, dyadicIncrement D hfinite j y ω ^ 2 ∂D.π)) :
    Summable (fun j => ∫ ω, normalizedIncrementBetween
      (AEActualBandData.dyadicBand D hfinite j) x y ω ^ 2 ∂D.π) := by
  apply Summable.of_nonneg_of_le
    (f := fun j => 2 * (∫ ω, dyadicIncrement D hfinite j x ω ^ 2 ∂D.π) +
      2 * (∫ ω, dyadicIncrement D hfinite j y ω ^ 2 ∂D.π))
    (fun j => integral_nonneg (fun ω => sq_nonneg _)) ?_
    ((hx.mul_left 2).add (hy.mul_left 2))
  intro j
  exact integral_normalizedIncrementBetween_sq_le_pcm
    (AEActualBandData.dyadicBand D hfinite j) x y

/-- One fixed-phase shell second moment is an original two-endpoint moment. -/
theorem integral_normalizedPhaseIncrement_sq_eq_originalBetween
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (σ : Phase) (j : ℕ) (x : Lattice) :
    (∫ ω, normalizedPhaseIncrement (AEActualBandData.dyadicBand D hfinite j)
      σ x ω ^ 2 ∂D.π) =
      ∫ ω, normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite j)
        (x - phaseAnchor σ) (0 - phaseAnchor σ) ω ^ 2 ∂D.π := by
  let B := AEActualBandData.dyadicBand D hfinite j
  exact MeasurePreserving.integral_comp' (f := translateEquiv (phaseAnchor σ))
    (D.stationary (phaseAnchor σ))
    (fun ω => normalizedIncrementBetween B (x - phaseAnchor σ)
      (0 - phaseAnchor σ) ω ^ 2)

/-- Fixed-phase qhtail Parseval.  The full-height left side is independent of
phase, although its finite shell approximants are anchored at different faces. -/
theorem qhtail_integral_originalHeightIncrement_sq_eq_fixedPhase_tsum
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (σ : Phase) {x : Lattice} (p : ComponentFacePath 0 x)
    (hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π)) :
    (∫ ω, ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) ^ 2 ∂D.π) =
      ∑' j, ∫ ω, normalizedPhaseIncrement
        (AEActualBandData.dyadicBand D hfinite j) σ x ω ^ 2 ∂D.π := by
  let a := phaseAnchor σ
  let u := x - a
  let v := 0 - a
  have hp : ComponentFacePath v u := by
    simpa only [u, v, sub_eq_add_neg] using shiftPath (-a) p
  have hb : Summable (fun j => ∫ ω, normalizedIncrementBetween
      (AEActualBandData.dyadicBand D hfinite j) u v ω ^ 2 ∂D.π) :=
    summable_integral_dyadicIncrementBetween_sq_of_origin D hfinite u v
      (hsecond u) (hsecond v)
  have hparseval := qhtail_integral_heightIncrementBetween_sq_eq_tsum
    S hfinite hp hb
  have hleft : (∫ ω, ((normalizedHeight ω u - normalizedHeight ω v : ℤ) : ℝ) ^ 2 ∂D.π) =
      ∫ ω, ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) ^ 2 ∂D.π := by
    have hstat := MeasurePreserving.integral_comp' (f := translateEquiv a)
      (D.stationary a) (fun ω =>
        ((normalizedHeight ω u - normalizedHeight ω v : ℤ) : ℝ) ^ 2)
    calc
      (∫ ω, ((normalizedHeight ω u - normalizedHeight ω v : ℤ) : ℝ) ^ 2 ∂D.π) =
          ∫ ω, ((normalizedHeight (translate a ω) u -
            normalizedHeight (translate a ω) v : ℤ) : ℝ) ^ 2 ∂D.π := hstat.symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        rw [normalizedHeight_translate]
        dsimp only
        rw [show u + a = x by dsimp [u]; abel,
          show v + a = 0 by dsimp [v]; abel]
        norm_cast
        ring
  calc
    (∫ ω, ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) ^ 2 ∂D.π) =
        ∑' j, ∫ ω, normalizedIncrementBetween
          (AEActualBandData.dyadicBand D hfinite j) u v ω ^ 2 ∂D.π :=
      hleft.symm.trans hparseval
    _ = ∑' j, ∫ ω, normalizedPhaseIncrement
        (AEActualBandData.dyadicBand D hfinite j) σ x ω ^ 2 ∂D.π := by
      apply tsum_congr
      intro j
      exact (integral_normalizedPhaseIncrement_sq_eq_originalBetween
        D hfinite σ j x).symm

/-- The original shell energy integrated at one fixed checkerboard phase. -/
noncomputable def fixedPhaseShellEnergy (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (σ : Phase) (j : ℕ) (x : Lattice) : ℝ :=
  ∫ ω, normalizedPhaseIncrement (AEActualBandData.dyadicBand D hfinite j)
    σ x ω ^ 2 ∂D.π

/-- The same shell energy on the actual phase-augmented probability law. -/
noncomputable def phaseShellEnergy (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x : Lattice) : ℝ :=
  ∫ a, normalizedPhaseIncrement (AEActualBandData.dyadicBand D hfinite j)
    a.2 x a.1 ^ 2 ∂PhaseAugmented.law D

private lemma integral_phaseLaw_average (f : Phase → ℝ) :
    (∫ σ, f σ ∂phaseLaw) = (f 0 + f 1) / 2 := by
  rw [phaseLaw, PMF.integral_eq_sum]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp [PMF.uniformOfFintype_apply, Finset.sum_insert, Finset.mem_singleton]
  ring

private lemma integrable_phaseShell_augmented
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x : Lattice) :
    Integrable (fun a : PhaseAugmented.Ω =>
      normalizedPhaseIncrement (AEActualBandData.dyadicBand D hfinite j)
        a.2 x a.1 ^ 2) (PhaseAugmented.law D) := by
  have hmem : MemLp (fun a : PhaseAugmented.Ω =>
      normalizedPhaseIncrement (AEActualBandData.dyadicBand D hfinite j)
        a.2 x a.1) 2 (PhaseAugmented.law D) :=
    (memLp_normalizedPhaseIncrement_augmented_four
      (AEActualBandData.dyadicBand D hfinite j) x).mono_exponent (by norm_num)
  exact hmem.integrable_sq

/-- Phase-averaging is literally the average of the two anchored shell series. -/
theorem phaseShellEnergy_eq_average
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x : Lattice) :
    phaseShellEnergy D hfinite j x =
      (fixedPhaseShellEnergy D hfinite 0 j x +
        fixedPhaseShellEnergy D hfinite 1 j x) / 2 := by
  unfold phaseShellEnergy fixedPhaseShellEnergy
  rw [integral_prod_symm _ (integrable_phaseShell_augmented D hfinite j x),
    integral_phaseLaw_average]

/-- Both anchored shell series are summable under the uniform origin-increment
hypothesis. -/
theorem summable_fixedPhaseShellEnergy
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (σ : Phase) (x : Lattice)
    (hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π)) :
    Summable (fun j => fixedPhaseShellEnergy D hfinite σ j x) := by
  have hb := summable_integral_dyadicIncrementBetween_sq_of_origin D hfinite
    (x - phaseAnchor σ) (0 - phaseAnchor σ)
    (hsecond (x - phaseAnchor σ)) (hsecond (0 - phaseAnchor σ))
  unfold fixedPhaseShellEnergy
  simp_rw [integral_normalizedPhaseIncrement_sq_eq_originalBetween]
  exact hb

/-- The augmented shell energies are summable, with no extra protective or
independence assumption beyond the two transported origin series. -/
theorem summable_phaseShellEnergy
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (x : Lattice)
    (hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π)) :
    Summable (fun j => phaseShellEnergy D hfinite j x) := by
  have h0 := summable_fixedPhaseShellEnergy D hfinite 0 x hsecond
  have h1 := summable_fixedPhaseShellEnergy D hfinite 1 x hsecond
  simpa only [phaseShellEnergy_eq_average, div_eq_mul_inv, add_mul] using
    ((h0.add h1).mul_right (2 : ℝ)⁻¹)

/-- **Augmented qhtail Parseval.**  It has exactly the same original-height
left side as the accepted phase-zero identity. -/
theorem qhtail_integral_originalHeightIncrement_sq_eq_phase_tsum
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {x : Lattice} (p : ComponentFacePath 0 x)
    (hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π)) :
    (∫ ω, ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) ^ 2 ∂D.π) =
      ∑' j, phaseShellEnergy D hfinite j x := by
  have h0sum := summable_fixedPhaseShellEnergy D hfinite 0 x hsecond
  have h1sum := summable_fixedPhaseShellEnergy D hfinite 1 x hsecond
  have h0 := qhtail_integral_originalHeightIncrement_sq_eq_fixedPhase_tsum
    S hfinite 0 p hsecond
  have h1 := qhtail_integral_originalHeightIncrement_sq_eq_fixedPhase_tsum
    S hfinite 1 p hsecond
  calc
    (∫ ω, ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) ^ 2 ∂D.π) =
        ((∫ ω, ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) ^ 2 ∂D.π) +
          (∫ ω, ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) ^ 2 ∂D.π)) / 2 := by ring
    _ = ((∑' j, fixedPhaseShellEnergy D hfinite 0 j x) +
        (∑' j, fixedPhaseShellEnergy D hfinite 1 j x)) / 2 := by
      change (∫ ω, ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) ^ 2 ∂D.π) =
        ∑' j, fixedPhaseShellEnergy D hfinite 0 j x at h0
      change (∫ ω, ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) ^ 2 ∂D.π) =
        ∑' j, fixedPhaseShellEnergy D hfinite 1 j x at h1
      rw [← h0, ← h1]
    _ = (∑' j, (fixedPhaseShellEnergy D hfinite 0 j x +
        fixedPhaseShellEnergy D hfinite 1 j x)) / 2 := by rw [h0sum.tsum_add h1sum]
    _ = ∑' j, (fixedPhaseShellEnergy D hfinite 0 j x +
        fixedPhaseShellEnergy D hfinite 1 j x) / 2 := by
      rw [div_eq_mul_inv, ← tsum_mul_right]
      apply tsum_congr
      intro j
      ring
    _ = ∑' j, phaseShellEnergy D hfinite j x := by
      apply tsum_congr
      intro j
      exact (phaseShellEnergy_eq_average D hfinite j x).symm

/-- The exact manuscript factor two applied to augmented Parseval. -/
theorem qhtail_manuscriptHeightEnergy_eq_two_phase_tsum
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (r : ℝ) (p : ComponentFacePath 0 ((⌊r⌋, 0) : Lattice))
    (hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π)) :
    manuscriptHeightEnergy (D.π : Measure Environment) r =
      2 * ∑' j, phaseShellEnergy D hfinite j ((⌊r⌋, 0) : Lattice) := by
  have h := qhtail_integral_originalHeightIncrement_sq_eq_phase_tsum
    S hfinite p hsecond
  unfold manuscriptHeightEnergy SquareIce.TorusLimit.heightSecondMoment
    SquareIce.TorusLimit.heightSecondFunction SquareIce.TorusLimit.heightDifferenceFunction
  rw [← h]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ω
  simp only [Int.cast_sub]

/-- Shell energy strictly after `level`, on the actual augmented law. -/
noncomputable def phaseTailEnergy (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (level : ℕ) (x : Lattice) : ℝ :=
  ∑' j, phaseShellEnergy D hfinite (level + 1 + j) x

@[simp] theorem phaseShellEnergy_nonneg
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x : Lattice) : 0 ≤ phaseShellEnergy D hfinite j x := by
  unfold phaseShellEnergy
  exact integral_nonneg (fun a => sq_nonneg _)

@[simp] theorem phaseTailEnergy_nonneg
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (level : ℕ) (x : Lattice) : 0 ≤ phaseTailEnergy D hfinite level x := by
  unfold phaseTailEnergy
  exact tsum_nonneg (fun j => phaseShellEnergy_nonneg D hfinite _ x)

/-- Exact finite-base/tail splitting of augmented Parseval. -/
theorem phase_base_add_tail_eq_tsum
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (level : ℕ) (x : Lattice)
    (hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π)) :
    (∑ j ∈ Finset.range (level + 1), phaseShellEnergy D hfinite j x) +
      phaseTailEnergy D hfinite level x = ∑' j, phaseShellEnergy D hfinite j x := by
  have hs := (summable_phaseShellEnergy D hfinite x hsecond).sum_add_tsum_nat_add
    (level + 1)
  simpa only [phaseTailEnergy, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs

private lemma coeFn_dyadicObservable_zero_pcm
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) :
    dyadicObservable D hfinite j =ᵐ[PhaseAugmented.law D]
      fun a => (normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite j)
        a.2 0 a.1 : ℂ) := by
  have h := translateLp_fieldObservable D
    (dyadicNormalizedPhaseField D hfinite j) 0
  rw [PhaseAugmented.translateLp_zero] at h
  exact h

/-- The augmented shell increment is exactly the Hilbert-space difference of
its translated and unraised observables. -/
theorem norm_translate_sub_dyadic_sq_eq_phaseShellEnergy
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x : Lattice) :
    ‖PhaseAugmented.translateLp D 2 x (dyadicObservable D hfinite j) -
      dyadicObservable D hfinite j‖ ^ 2 = phaseShellEnergy D hfinite j x := by
  let V := dyadicObservable D hfinite j
  let g : H D := PhaseAugmented.translateLp D 2 x V - V
  have hcoe : (fun a : PhaseAugmented.Ω => inner ℂ (g a) (g a)) =ᵐ[PhaseAugmented.law D]
      fun a => ((normalizedPhaseIncrement (AEActualBandData.dyadicBand D hfinite j)
        a.2 x a.1 ^ 2 : ℝ) : ℂ) := by
    dsimp only [g, V]
    filter_upwards [Lp.coeFn_sub (PhaseAugmented.translateLp D 2 x (dyadicObservable D hfinite j))
      (dyadicObservable D hfinite j),
      translateLp_fieldObservable D (dyadicNormalizedPhaseField D hfinite j) x,
      coeFn_dyadicObservable_zero_pcm D hfinite j] with a hsub hx h0
    change (PhaseAugmented.translateLp D 2 x (dyadicObservable D hfinite j)) a =
      (normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite j)
        a.2 x a.1 : ℂ) at hx
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hx, h0]
    simp only [RCLike.inner_apply, normalizedPhaseIncrement]
    norm_cast
    rw [Complex.conj_ofReal]
    norm_cast
    ring
  calc
    ‖PhaseAugmented.translateLp D 2 x (dyadicObservable D hfinite j) -
        dyadicObservable D hfinite j‖ ^ 2 = re ⟪g, g⟫_ℂ :=
      (inner_self_eq_norm_sq g).symm
    _ = re (∫ a, inner ℂ (g a) (g a) ∂PhaseAugmented.law D) := by
      rw [MeasureTheory.L2.inner_def]
    _ = re (∫ a, ((normalizedPhaseIncrement
        (AEActualBandData.dyadicBand D hfinite j) a.2 x a.1 ^ 2 : ℝ) : ℂ)
        ∂PhaseAugmented.law D) := congrArg re (integral_congr_ae hcoe)
    _ = re (((∫ a, normalizedPhaseIncrement
        (AEActualBandData.dyadicBand D hfinite j) a.2 x a.1 ^ 2
          ∂PhaseAugmented.law D : ℝ) : ℂ)) :=
      congrArg re (integral_ofReal (μ := PhaseAugmented.law D) (f := fun a =>
        normalizedPhaseIncrement (AEActualBandData.dyadicBand D hfinite j)
          a.2 x a.1 ^ 2))
    _ = phaseShellEnergy D hfinite j x := by
      unfold phaseShellEnergy
      exact RCLike.ofReal_re _

/-- **Finite covariance range with the exact factor two.** -/
theorem phaseShellEnergy_eq_two_norm_of_lInfinityDist
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) {x : Lattice} (hsep : (2 : ℝ) ^ j ≤ lInfinityDist x 0) :
    phaseShellEnergy D hfinite j x = 2 * ‖dyadicObservable D hfinite j‖ ^ 2 := by
  rw [← norm_translate_sub_dyadic_sq_eq_phaseShellEnergy]
  have hcov := inner_translate_dyadic_eq_zero_of_lInfinityDist
    S hfinite j hsep
  rw [PhaseAugmented.translateLp_zero] at hcov
  rw [norm_sub_sq (𝕜 := ℂ), PhaseAugmented.norm_translateLp, hcov]
  simp only [map_zero, mul_zero, sub_zero]
  ring

/-- The finite base is exactly twice the cumulative augmented mass when the
observation separation reaches the full cutoff radius. -/
theorem phaseBase_eq_two_cumulative_norm_of_lInfinityDist
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (level : ℕ) {x : Lattice} (hsep : (2 : ℝ) ^ level ≤ lInfinityDist x 0) :
    (∑ j ∈ Finset.range (level + 1), phaseShellEnergy D hfinite j x) =
      2 * ‖cumulativeObservable D hfinite level‖ ^ 2 := by
  calc
    (∑ j ∈ Finset.range (level + 1), phaseShellEnergy D hfinite j x) =
        ∑ j ∈ Finset.range (level + 1), 2 * ‖dyadicObservable D hfinite j‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      apply phaseShellEnergy_eq_two_norm_of_lInfinityDist S hfinite
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans hsep
    _ = 2 * ∑ j ∈ Finset.range (level + 1), ‖dyadicObservable D hfinite j‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ = 2 * ‖cumulativeObservable D hfinite level‖ ^ 2 :=
      congrArg (fun A : ℝ => 2 * A) (cumulative_secondMoment_eq_sum S hfinite level).symm

/-- The manuscript base-plus-tail mass identity, with `M = ‖V‖²` and
`T = phaseTailEnergy`. -/
theorem cumulative_phase_mass_eq_two_norm_add_tail
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (level : ℕ) {x : Lattice} (hsep : (2 : ℝ) ^ level ≤ lInfinityDist x 0)
    (hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π)) :
    2 * ‖cumulativeObservable D hfinite level‖ ^ 2 +
      phaseTailEnergy D hfinite level x = ∑' j, phaseShellEnergy D hfinite j x := by
  have hs := phase_base_add_tail_eq_tsum D hfinite level x hsecond
  have hb := phaseBase_eq_two_cumulative_norm_of_lInfinityDist S hfinite level hsep
  rw [← hb]
  exact hs

/-- Factored manuscript form `H = 2M + T`, where `M = 2‖V‖²` and
`T = 2 * phaseTailEnergy`. -/
theorem manuscriptHeightEnergy_eq_four_norm_add_two_phaseTail
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (r : ℝ) (level : ℕ)
    (p : ComponentFacePath 0 ((⌊r⌋, 0) : Lattice))
    (hsep : (2 : ℝ) ^ level ≤ lInfinityDist ((⌊r⌋, 0) : Lattice) 0)
    (hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π)) :
    manuscriptHeightEnergy (D.π : Measure Environment) r =
      4 * ‖cumulativeObservable D hfinite level‖ ^ 2 +
        2 * phaseTailEnergy D hfinite level ((⌊r⌋, 0) : Lattice) := by
  have ht := qhtail_manuscriptHeightEnergy_eq_two_phase_tsum S hfinite r p hsecond
  have hm := cumulative_phase_mass_eq_two_norm_add_tail S hfinite level hsep hsecond
  rw [ht, ← hm]
  ring

/-- Zero-mode-aware finite periodic comparison for the actual cumulative
physical field.  The only spectral estimate still assumed is the displayed
gradient bound; the zero atom is never set to zero. -/
theorem cumulativeSpectralEnergy_manuscriptHeightEnergy_abs_le_phase
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period) (level : ℕ) (r : ℝ)
    (p : ComponentFacePath 0 ((⌊r⌋, 0) : Lattice))
    (hsep : (2 : ℝ) ^ level ≤ lInfinityDist ((⌊r⌋, 0) : Lattice) 0)
    (hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π))
    {K : ℝ}
    (hgradient : spectralGradientMass (n := period) D
      (cumulativeObservable D hfinite level) ≤ 2 * K) :
    |spectralEnergy (n := period) D (cumulativeObservable D hfinite level) -
      manuscriptHeightEnergy (D.π : Measure Environment) r| ≤
        K + 2 * phaseTailEnergy D hfinite level ((⌊r⌋, 0) : Lattice) +
          4 * cumulativeZeroAtom D hfinite period level := by
  have hs := cumulative_spectralEnergy_bounds D hfinite P level
  have hmass := manuscriptHeightEnergy_eq_four_norm_add_two_phaseTail
    S hfinite r level p hsep hsecond
  have htail := phaseTailEnergy_nonneg D hfinite level ((⌊r⌋, 0) : Lattice)
  have hzero := cumulativeZeroAtom_nonneg D hfinite period level
  rw [abs_le]
  constructor <;> nlinarith [hs.1, hs.2, hgradient, hmass, htail, hzero]

/-- The actual crossing-arm tail supplies every origin series used by the
phase assembly whenever `10 < β`. -/
theorem cumulativeSpectralEnergy_manuscriptHeightEnergy_abs_le_of_crossingArmTails
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (S : E3PhysicalComponentSignInput D) (hβ : 10 < E.beta)
    {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period) (level : ℕ) (r : ℝ)
    (p : ComponentFacePath 0 ((⌊r⌋, 0) : Lattice))
    (hsep : (2 : ℝ) ^ level ≤ lInfinityDist ((⌊r⌋, 0) : Lattice) 0)
    {K : ℝ}
    (hgradient : spectralGradientMass (n := period) D
      (cumulativeObservable D (actualOddFiniteField D E hradius) level) ≤ 2 * K) :
    |spectralEnergy (n := period) D
        (cumulativeObservable D (actualOddFiniteField D E hradius) level) -
      manuscriptHeightEnergy (D.π : Measure Environment) r| ≤
        K + 2 * phaseTailEnergy D (actualOddFiniteField D E hradius)
          level ((⌊r⌋, 0) : Lattice) +
        4 * cumulativeZeroAtom D (actualOddFiniteField D E hradius) period level := by
  let hfinite := actualOddFiniteField D E hradius
  have hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π) := fun z =>
    summable_integral_dyadicIncrement_sq_of_crossingArmTails D E hradius hβ z
  exact cumulativeSpectralEnergy_manuscriptHeightEnergy_abs_le_phase
    S hfinite P level r p hsep hsecond hgradient

/-- The omitted tail is bounded by the total augmented shell energy. -/
theorem phaseTailEnergy_le_phase_tsum
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (level : ℕ) (x : Lattice)
    (hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π)) :
    phaseTailEnergy D hfinite level x ≤ ∑' j, phaseShellEnergy D hfinite j x := by
  have hs := phase_base_add_tail_eq_tsum D hfinite level x hsecond
  have hb : 0 ≤ ∑ j ∈ Finset.range (level + 1), phaseShellEnergy D hfinite j x :=
    Finset.sum_nonneg (fun j _ => phaseShellEnergy_nonneg D hfinite j x)
  linarith

/-- Increasing the cutoff sends the augmented omitted-tail energy to zero. -/
theorem tendsto_phaseTailEnergy_atTop
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (x : Lattice)
    (hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π)) :
    Tendsto (fun level => phaseTailEnergy D hfinite level x) atTop (𝓝 0) := by
  let f := fun j => phaseShellEnergy D hfinite j x
  have hs : Summable f := summable_phaseShellEnergy D hfinite x hsecond
  have hnat := hs.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  have heq : (fun level => phaseTailEnergy D hfinite level x) =
      fun level => (∑' j, f j) - ∑ j ∈ Finset.range (level + 1), f j := by
    funext level
    have hsplit := phase_base_add_tail_eq_tsum D hfinite level x hsecond
    change (∑' j, f (level + 1 + j)) = (∑' j, f j) -
      ∑ j ∈ Finset.range (level + 1), f j
    change (∑ j ∈ Finset.range (level + 1), f j) +
      ∑' j, f (level + 1 + j) = ∑' j, f j at hsplit
    linarith
  rw [heq]
  have hlim : Tendsto (fun level => (∑' j, f j) -
      ∑ j ∈ Finset.range (level + 1), f j) atTop
      (𝓝 ((∑' j, f j) - (∑' j, f j))) := tendsto_const_nhds.sub hnat
  simpa using hlim

/-- The crossing-arm hypotheses therefore also give an actual vanishing tail. -/
theorem tendsto_phaseTailEnergy_atTop_of_crossingArmTails
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (x : Lattice) :
    Tendsto (fun level => phaseTailEnergy D (actualOddFiniteField D E hradius)
      level x) atTop (𝓝 0) := by
  let hfinite := actualOddFiniteField D E hradius
  apply tendsto_phaseTailEnergy_atTop D hfinite x
  intro z
  exact summable_integral_dyadicIncrement_sq_of_crossingArmTails D E hradius hβ z

end
end SquareIce.Analysis.CumulativePhaseCorrectedMass
