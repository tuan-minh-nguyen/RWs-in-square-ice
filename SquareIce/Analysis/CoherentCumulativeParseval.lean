import SquareIce.Analysis.CoherentIncrementOrthogonality
import SquareIce.Components.CoherentPhysicalSignObservables
import SquareIce.Analysis.CumulativeNonperiodicQhcomp
import SquareIce.Analysis.CumulativeSelectedCutoffPhaseTail
import SquareIce.Analysis.O2CoherentBandMoments

set_option warningAsError true

/-!
# Coherent two-endpoint Parseval and nonperiodic finite-cutoff comparison

This module replaces the unrestricted physical sign premise in the original
height Parseval chain by `CoherentE3Input`. The carriers, shell increments,
finite paths, augmented phase law, and nonperiodic spectral measure are the
existing definitions. In particular, the spectral theorem below retains its
pointwise covariance representation and its zero-atom conclusion.
-/

open scoped BigOperators ENNReal Topology InnerProduct ComplexConjugate ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter ComplexConjugate InnerProductSpace RCLike UnitAddTorus
open scoped Classical

namespace SquareIce.Analysis.CoherentCumulativeParseval

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNormalizedQhtail
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.CumulativePhaseCorrectedMass
open SquareIce.Analysis.CumulativeUniformQhcomp
open SquareIce.Analysis.CumulativeQaddUpper
open SquareIce.Analysis.CumulativeNonperiodicQhcomp
open SquareIce.Analysis.CumulativeSelectedCutoffPhaseTail
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.O2CoherentBandMoments
open SquareIce.Analysis.O2NativeCelwideSpectral
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2SpectralTraceLimit
open SquareIce.ComponentBandBridge.O1O3ProtectiveBatch
open SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private lemma coherent_memLp_normalizedIncrementBetween
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x y : Lattice) : MemLp (normalizedIncrementBetween B x y) 2 D.π :=
  (memLp_normalizedValue B x 2).sub (memLp_normalizedValue B y 2)

private lemma coherent_norm_dyadicIncrementBetweenLp_sq
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) (x y : Lattice) :
    ‖dyadicIncrementBetweenLp D hfinite j x y‖ ^ 2 = ∫ ω,
      normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite j) x y ω ^ 2 ∂D.π := by
  let f := normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite j) x y
  have hf : MemLp f 2 D.π := coherent_memLp_normalizedIncrementBetween _ _ _
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ω hω
  unfold dyadicIncrementBetweenLp
  rw [hω]
  simpa only [Real.norm_eq_abs, sq_abs] using
    (real_inner_self_eq_norm_sq (f ω))

/-- The existing four-product coherent cancellation lifted to real `L²`. -/
theorem coherent_inner_dyadicIncrementBetweenLp_eq_zero_of_ne
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (x y : Lattice) :
    inner ℝ (dyadicIncrementBetweenLp D hfinite m x y)
      (dyadicIncrementBetweenLp D hfinite n x y) = 0 := by
  rw [MeasureTheory.L2.inner_def]
  let fm := normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite m) x y
  let fn := normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite n) x y
  have hm : MemLp fm 2 D.π := coherent_memLp_normalizedIncrementBetween _ _ _
  have hn : MemLp fn 2 D.π := coherent_memLp_normalizedIncrementBetween _ _ _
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
    _ = 0 := integral_normalizedIncrementBetween_dyadic_mul_of_ne S hfinite hmn x y

/-- Summable shell second moments give an orthogonal series under the actual
coherent sign law; no unrestricted legacy sign premise is used. -/
theorem coherent_summable_dyadicIncrementBetweenLp
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (x y : Lattice)
    (hsecond : Summable (fun j => ∫ ω,
      normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite j) x y ω ^ 2 ∂D.π)) :
    Summable (fun j => dyadicIncrementBetweenLp D hfinite j x y) := by
  let f := fun j => dyadicIncrementBetweenLp D hfinite j x y
  let G : ℕ → Type _ := fun j => ℝ ∙ f j
  let V : ∀ j, G j →ₗᵢ[ℝ] Lp ℝ 2 D.π := fun j => (ℝ ∙ f j).subtypeₗᵢ
  have hcross : ∀ {m n : ℕ}, m ≠ n → inner ℝ (f m) (f n) = 0 := by
    intro m n hmn
    exact coherent_inner_dyadicIncrementBetweenLp_eq_zero_of_ne S hfinite hmn x y
  have hV : OrthogonalFamily ℝ G V := by
    intro m n hmn v w
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp v.property
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp w.property
    change inner ℝ (v : Lp ℝ 2 D.π) (w : Lp ℝ 2 D.π) = 0
    rw [← ha, ← hb, real_inner_smul_left, real_inner_smul_right, hcross hmn]
    ring
  let fv : ∀ j, G j := fun j => ⟨f j, Submodule.mem_span_singleton_self (f j)⟩
  have hnorm : Summable (fun j => ‖fv j‖ ^ 2) := by
    change Summable (fun j => ‖f j‖ ^ 2)
    simpa only [f, coherent_norm_dyadicIncrementBetweenLp_sq] using hsecond
  have hs := (hV.summable_iff_norm_sq_summable fv).mpr hnorm
  change Summable (fun j => f j) at hs
  exact hs

private lemma coherent_norm_tsum_sq_eq_tsum_norm_sq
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

/-- Arbitrary-endpoint original-height Parseval with the corrected coherent
sign law. The left side is the literal integer height increment squared. -/
theorem coherent_qhtail_integral_heightIncrementBetween_sq_eq_tsum
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {x y : Lattice} (p : ComponentFacePath y x)
    (hsecond : Summable (fun j => ∫ ω,
      normalizedIncrementBetween (AEActualBandData.dyadicBand D hfinite j) x y ω ^ 2 ∂D.π)) :
    (∫ ω, ((normalizedHeight ω x - normalizedHeight ω y : ℤ) : ℝ) ^ 2 ∂D.π) =
      ∑' j, ∫ ω, normalizedIncrementBetween
        (AEActualBandData.dyadicBand D hfinite j) x y ω ^ 2 ∂D.π := by
  have hsum : Summable (fun j => dyadicIncrementBetweenLp D hfinite j x y) :=
    coherent_summable_dyadicIncrementBetweenLp S hfinite x y hsecond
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
      exact (coherent_memLp_normalizedIncrementBetween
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
    exact coherent_inner_dyadicIncrementBetweenLp_eq_zero_of_ne S hfinite hmn x y
  have hnormSummable : Summable (fun j => ‖f j‖ ^ 2) := by
    simpa only [f, coherent_norm_dyadicIncrementBetweenLp_sq] using hsecond
  have hnorm := coherent_norm_tsum_sq_eq_tsum_norm_sq f hsum horth hnormSummable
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
      exact coherent_norm_dyadicIncrementBetweenLp_sq D hfinite j x y

/-- Distinct augmented native bands are orthogonal at the origin under the
coherent law. -/
theorem coherent_inner_dyadic_eq_zero_of_ne
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) :
    ⟪dyadicObservable D hfinite m, dyadicObservable D hfinite n⟫_ℂ = 0 := by
  have h := coherent_inner_translate_dyadic_eq_zero_of_ne
    S hfinite hmn (0 : Lattice) (0 : Lattice)
  simpa only [PhaseAugmented.translateLp_zero] using h

private lemma coherent_norm_add_sq_re (D : StationaryModel) (x y : H D) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * re ⟪x, y⟫_ℂ := by
  calc
    ‖x + y‖ ^ 2 = re ⟪x + y, x + y⟫_ℂ := (inner_self_eq_norm_sq _).symm
    _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * re ⟪x, y⟫_ℂ := by
      simp only [inner_add_left, inner_add_right, map_add]
      rw [inner_re_symm y x, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
      ring

private lemma coherent_norm_sum_sq_eq_sum_of_pairwise (D : StationaryModel)
    (s : Finset ℕ) (f : ℕ → H D)
    (horth : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ⟪f m, f n⟫_ℂ = 0) :
    ‖∑ n ∈ s, f n‖ ^ 2 = ∑ n ∈ s, ‖f n‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, coherent_norm_add_sq_re]
      have hcross : ⟪f a, ∑ n ∈ s, f n⟫_ℂ = 0 := by
        rw [inner_sum]
        apply Finset.sum_eq_zero
        intro n hn
        exact horth a (Finset.mem_insert_self a s) n (Finset.mem_insert_of_mem hn)
          (by intro h; subst n; exact ha hn)
      rw [hcross]
      have htail : ‖∑ n ∈ s, f n‖ ^ 2 = ∑ n ∈ s, ‖f n‖ ^ 2 := by
        apply ih
        intro m hm n hn hmn
        exact horth m (Finset.mem_insert_of_mem hm) n (Finset.mem_insert_of_mem hn) hmn
      rw [htail]
      simp

/-- The finite cumulative second moment is additive without the unrestricted
legacy sign law. -/
theorem coherent_cumulative_secondMoment_eq_sum
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) :
    ‖cumulativeObservable D hfinite N‖ ^ 2 =
      ∑ n ∈ Finset.range (N + 1), ‖dyadicObservable D hfinite n‖ ^ 2 := by
  rw [cumulativeObservable_eq_sum]
  apply coherent_norm_sum_sq_eq_sum_of_pairwise
  intro m _hm n _hn hmn
  exact coherent_inner_dyadic_eq_zero_of_ne S hfinite hmn

private def coherent_shiftPath {u v : Lattice} (z : Lattice) :
    ComponentFacePath u v → ComponentFacePath (u + z) (v + z)
  | .refl _ => .refl _
  | .tail p h => .tail (coherent_shiftPath z p) (ComponentTranslation.adjacent_add z h)

/-- Fixed-phase original-height Parseval, including the checkerboard shift. -/
theorem coherent_qhtail_integral_originalHeightIncrement_sq_eq_fixedPhase_tsum
    {D : StationaryModel} (S : CoherentE3Input D)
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
    simpa only [u, v, sub_eq_add_neg] using coherent_shiftPath (-a) p
  have hb : Summable (fun j => ∫ ω, normalizedIncrementBetween
      (AEActualBandData.dyadicBand D hfinite j) u v ω ^ 2 ∂D.π) :=
    summable_integral_dyadicIncrementBetween_sq_of_origin D hfinite u v
      (hsecond u) (hsecond v)
  have hparseval := coherent_qhtail_integral_heightIncrementBetween_sq_eq_tsum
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

/-- Augmented Parseval is the average of the two genuine checkerboard-phase
identities. -/
theorem coherent_qhtail_integral_originalHeightIncrement_sq_eq_phase_tsum
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {x : Lattice} (p : ComponentFacePath 0 x)
    (hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π)) :
    (∫ ω, ((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) ^ 2 ∂D.π) =
      ∑' j, phaseShellEnergy D hfinite j x := by
  have h0sum := summable_fixedPhaseShellEnergy D hfinite 0 x hsecond
  have h1sum := summable_fixedPhaseShellEnergy D hfinite 1 x hsecond
  have h0 := coherent_qhtail_integral_originalHeightIncrement_sq_eq_fixedPhase_tsum
    S hfinite 0 p hsecond
  have h1 := coherent_qhtail_integral_originalHeightIncrement_sq_eq_fixedPhase_tsum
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

/-- The exact manuscript factor two for the real-radius east displacement. -/
theorem coherent_qhtail_manuscriptHeightEnergy_eq_two_phase_tsum
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (r : ℝ) (p : ComponentFacePath 0 ((⌊r⌋, 0) : Lattice))
    (hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π)) :
    manuscriptHeightEnergy (D.π : Measure Environment) r =
      2 * ∑' j, phaseShellEnergy D hfinite j ((⌊r⌋, 0) : Lattice) := by
  have h := coherent_qhtail_integral_originalHeightIncrement_sq_eq_phase_tsum
    S hfinite p hsecond
  unfold manuscriptHeightEnergy SquareIce.TorusLimit.heightSecondMoment
    SquareIce.TorusLimit.heightSecondFunction SquareIce.TorusLimit.heightDifferenceFunction
  rw [← h]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ω
  simp only [Int.cast_sub]

/-- Finite covariance range on an augmented shell, using the coherent
same-band cancellation already proved in `O2CoherentBandMoments`. -/
theorem coherent_phaseShellEnergy_eq_two_norm_of_lInfinityDist
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (j : ℕ) {x : Lattice} (hsep : (2 : ℝ) ^ j ≤ lInfinityDist x 0) :
    phaseShellEnergy D hfinite j x = 2 * ‖dyadicObservable D hfinite j‖ ^ 2 := by
  rw [← norm_translate_sub_dyadic_sq_eq_phaseShellEnergy]
  have hcov := coherent_inner_translate_dyadic_eq_zero_of_lInfinityDist
    S hfinite j hsep
  rw [PhaseAugmented.translateLp_zero] at hcov
  rw [norm_sub_sq (𝕜 := ℂ), PhaseAugmented.norm_translateLp, hcov]
  simp only [map_zero, mul_zero, sub_zero]
  ring

/-- The finite base is twice the cumulative augmented mass. -/
theorem coherent_phaseBase_eq_two_cumulative_norm_of_lInfinityDist
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (level : ℕ) {x : Lattice} (hsep : (2 : ℝ) ^ level ≤ lInfinityDist x 0) :
    (∑ j ∈ Finset.range (level + 1), phaseShellEnergy D hfinite j x) =
      2 * ‖cumulativeObservable D hfinite level‖ ^ 2 := by
  calc
    (∑ j ∈ Finset.range (level + 1), phaseShellEnergy D hfinite j x) =
        ∑ j ∈ Finset.range (level + 1), 2 * ‖dyadicObservable D hfinite j‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      apply coherent_phaseShellEnergy_eq_two_norm_of_lInfinityDist S hfinite
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans hsep
    _ = 2 * ∑ j ∈ Finset.range (level + 1), ‖dyadicObservable D hfinite j‖ ^ 2 := by
      rw [Finset.mul_sum]
    _ = 2 * ‖cumulativeObservable D hfinite level‖ ^ 2 :=
      congrArg (fun A : ℝ => 2 * A) (coherent_cumulative_secondMoment_eq_sum S hfinite level).symm

/-- The base-plus-tail identity in factored manuscript form, with no legacy
sign premise. -/
theorem coherent_manuscriptHeightEnergy_eq_four_norm_add_two_phaseTail
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (r : ℝ) (level : ℕ)
    (p : ComponentFacePath 0 ((⌊r⌋, 0) : Lattice))
    (hsep : (2 : ℝ) ^ level ≤ lInfinityDist ((⌊r⌋, 0) : Lattice) 0)
    (hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π)) :
    manuscriptHeightEnergy (D.π : Measure Environment) r =
      4 * ‖cumulativeObservable D hfinite level‖ ^ 2 +
        2 * phaseTailEnergy D hfinite level ((⌊r⌋, 0) : Lattice) := by
  have ht := coherent_qhtail_manuscriptHeightEnergy_eq_two_phase_tsum S hfinite r p hsecond
  have hs := phase_base_add_tail_eq_tsum D hfinite level ((⌊r⌋, 0) : Lattice) hsecond
  have hb := coherent_phaseBase_eq_two_cumulative_norm_of_lInfinityDist S hfinite level hsep
  rw [ht, ← hs, hb]
  ring

/-- Genuine nonperiodic finite-cutoff comparison. The witness is obtained from
`exists_cumulative_nonperiodic_spectralSandwich`, so its covariance identity
holds at every translate and its zero atom is zero. -/
theorem coherent_exists_cumulative_nonperiodic_qhcomp
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (S : CoherentE3Input D)
    (level : ℕ) (K : ℝ)
    (hK : ∀ n, ‖dyadicObservable D hfinite n‖ ^ 2 ≤ K)
    (hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π))
    (r : ℝ) (p : ComponentFacePath 0 ((⌊r⌋, 0) : Lattice))
    (hsep : (2 : ℝ) ^ level ≤ lInfinityDist ((⌊r⌋, 0) : Lattice) 0) :
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) =
        ⟪cumulativeObservable D hfinite level,
          translateLp D 2 z (cumulativeObservable D hfinite level)⟫_ℂ) ∧
      ν {0} = 0 ∧
      |(∫ x, transverseSymbol x ∂ν) - manuscriptHeightEnergy D.π r| ≤
        1 + 2 * phaseTailEnergy D hfinite level ((⌊r⌋, 0) : Lattice) := by
  obtain ⟨ν, hνfin, hchar, hzero, hlo, hupp⟩ :=
    exists_cumulative_nonperiodic_spectralSandwich D hfinite S level K hK
  refine ⟨ν, hνfin, hchar, hzero, ?_⟩
  have hm := coherent_manuscriptHeightEnergy_eq_four_norm_add_two_phaseTail
    S hfinite r level p hsep hsecond
  have ht := phaseTailEnergy_nonneg D hfinite level ((⌊r⌋, 0) : Lattice)
  rw [abs_le]
  constructor <;> nlinarith [hlo, hupp, hm, ht]

/-- Crossing-arm tails give the same comparison with the existing explicit
phase-tail majorant. -/
theorem coherent_exists_cumulative_nonperiodic_qhcomp_uniform
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (hβ : 10 < E.beta)
    (level : ℕ) (r : ℝ)
    (p : ComponentFacePath 0 ((⌊r⌋, 0) : Lattice))
    (hsep : (2 : ℝ) ^ level ≤ lInfinityDist ((⌊r⌋, 0) : Lattice) 0) :
    let hfinite := actualOddFiniteField D E hradius
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) =
        ⟪cumulativeObservable D hfinite level,
          translateLp D 2 z (cumulativeObservable D hfinite level)⟫_ℂ) ∧
      ν {0} = 0 ∧
      |(∫ x, transverseSymbol x ∂ν) - manuscriptHeightEnergy D.π r| ≤
        1 + 2 * crossingArmPhaseTailBound E.beta level := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨K, _hKpos, hK⟩ := exists_native_dyadic_secondMoment_bound D E hradius hcross S
  have hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π) := fun z =>
    summable_integral_dyadicIncrement_sq_of_crossingArmTails D E hradius hβ z
  obtain ⟨ν, hνfin, hchar, hzero, hmain⟩ :=
    coherent_exists_cumulative_nonperiodic_qhcomp D hfinite S level K hK hsecond r p hsep
  refine ⟨ν, hνfin, hchar, hzero, hmain.trans ?_⟩
  have ht := phaseTailEnergy_le_crossingArmPhaseTailBound
    D E hradius hβ level ((⌊r⌋, 0) : Lattice)
  linarith

private lemma coherent_two_pow_log_le_eastDist {k : ℤ} (hk : k ≠ 0) :
    (2 : ℝ) ^ Nat.log 2 k.natAbs ≤ lInfinityDist ((k, 0) : Lattice) 0 := by
  have hn : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk
  have h := Nat.pow_log_le_self 2 hn
  have hc : ((2 ^ Nat.log 2 k.natAbs : ℕ) : ℝ) ≤ (k.natAbs : ℝ) := by
    exact_mod_cast h
  simpa [lInfinityDist, Int.cast_abs] using hc

/-- Uniform integer east-axis comparison at the scale-relative cutoff. All
radii, first-defect events and tail constants are unchanged; only `SL` is
removed from the legacy theorem. -/
theorem coherent_exists_uniform_nonperiodic_qhcomp_east_nat
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D E)
    (S : CoherentE3Input D)
    {β : ℝ} (hβ : 0 < β)
    (hfirst : ∀ (a : Lattice) (r R : ℝ), 4 ≤ r → r ≤ R / 2 →
      D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ β)) :
    let hfinite := actualOddFiniteField D E hradius
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n →
      ∀ _p : ComponentFacePath 0 ((n : ℤ), 0),
      ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
        (∀ z : Lattice, (∫ x, character z x ∂ν) =
          ⟪cumulativeObservable D hfinite (Nat.log 2 n),
            translateLp D 2 z (cumulativeObservable D hfinite (Nat.log 2 n))⟫_ℂ) ∧
        ν {0} = 0 ∧
        |(∫ x, transverseSymbol x ∂ν) - manuscriptHeightEnergy D.π (n : ℝ)| ≤ C := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨T, hT0, htail⟩ := exists_uniform_phaseTailEnergy_east_log
    D E hradius hcross S hβ hfirst
  obtain ⟨K, _hKpos, hKbound⟩ := coherent_exists_uniform_originalEvenMoment_allLevels_bound_ae
    D E hradius hcross S 1
  have hK : ∀ n, ‖dyadicObservable D hfinite n‖ ^ 2 ≤ K := by
    intro n
    apply dyadic_norm_sq_le_of_originalSecondMoment_bound
    intro x
    simpa only [mul_one] using (hKbound n x).2
  have hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π) := by
    intro z
    exact summable_integral_dyadicIncrement_sq_of_small_arm_exponent
      D E hradius hcross S z hβ hfirst
  let C : ℝ := 1 + 2 * T
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n hn p
  have hp : ComponentFacePath 0 ((⌊(n : ℝ)⌋, 0) : Lattice) := by
    norm_num
    exact p
  have hsep : (2 : ℝ) ^ Nat.log 2 n ≤
      lInfinityDist ((⌊(n : ℝ)⌋, 0) : Lattice) 0 := by
    have hk : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h := coherent_two_pow_log_le_eastDist hk
    norm_num at h ⊢
    exact h
  obtain ⟨ν, hνfin, hchar, hzero, hmain⟩ := coherent_exists_cumulative_nonperiodic_qhcomp
    D hfinite S (Nat.log 2 n) K hK hsecond (n : ℝ) hp hsep
  refine ⟨ν, hνfin, hchar, hzero, hmain.trans ?_⟩
  have hk4 : 4 ≤ (n : ℤ).natAbs := by norm_num; omega
  have ht := htail n hk4
  norm_num at ht ⊢
  dsimp [C]
  linarith

/-- The normalized first-defect package reaches the east-axis comparison with
no unrestricted sign input and no source-ensemble wrapper. -/
theorem coherent_inputs_exists_uniform_nonperiodic_qhcomp_east_nat
    {D : StationaryModel} (A : O1FirstDefect.Inputs D)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D A.toAuxiliaryTails)
    (S : CoherentE3Input D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n →
      ∀ _p : ComponentFacePath 0 ((n : ℤ), 0),
      ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
        (∀ z : Lattice, (∫ x, character z x ∂ν) =
          ⟪cumulativeObservable D (actualOddFiniteField D A.toAuxiliaryTails A.radiusInterface)
            (Nat.log 2 n), translateLp D 2 z (cumulativeObservable D
              (actualOddFiniteField D A.toAuxiliaryTails A.radiusInterface)
                (Nat.log 2 n))⟫_ℂ) ∧
        ν {0} = 0 ∧
        |(∫ x, transverseSymbol x ∂ν) - manuscriptHeightEnergy D.π (n : ℝ)| ≤ C := by
  exact coherent_exists_uniform_nonperiodic_qhcomp_east_nat
    D A.toAuxiliaryTails A.radiusInterface hcross S A.beta_pos
      (fun a r R hr hrR => A.firstDefect a R r hr hrR)

end

end SquareIce.Analysis.CoherentCumulativeParseval