import SquareIce.Analysis.O3WideCorrectorBoundaryStatisticsClient
import SquareIce.Analysis.O3CelwideScalarTrialClient

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.Analysis.O3WideCorrectorMacroMoments

open SquareIce SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.TorusLimit
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2StationaryComparison
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.Analysis.O3CelwideScalarTrial
open SquareIce.Analysis.O3CelwideScalarCutoffMoments
open SquareIce.Analysis.O3CelwideScalarTrialClient
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2ActualComparisonAssembly
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundaryStatistics

noncomputable section

local instance fact_one_le_four : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance fact_one_le_four_real : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The fourth power of a real `L⁴` norm is the physical fourth moment. -/
theorem norm_toLp_pow_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) (hf : MemLp f 4 μ) :
    ‖hf.toLp f‖ ^ 4 = ∫ x, f x ^ 4 ∂μ := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm
    (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  let I : ℝ := ∫ x, ‖f x‖ ^ 4 ∂μ
  have hI : 0 ≤ I := integral_nonneg fun x => by positivity
  have hr : 0 ≤ I ^ (4 : ℝ)⁻¹ := Real.rpow_nonneg hI _
  change (ENNReal.ofReal (I ^ (4 : ℝ)⁻¹)).toReal ^ 4 = ∫ x, f x ^ 4 ∂μ
  rw [ENNReal.toReal_ofReal hr, ← Real.rpow_natCast, ← Real.rpow_mul hI]
  norm_num
  apply integral_congr_ae
  filter_upwards [] with x
  rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]

/-- A uniform real `L⁴` estimate gives the corresponding fourth-moment bound. -/
theorem integral_pow_four_le_of_toReal_eLpNorm
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) (hf : MemLp f 4 μ) {A : ℝ}
    (hfA : (eLpNorm f 4 μ).toReal ≤ A) :
    (∫ x, f x ^ 4 ∂μ) ≤ A ^ 4 := by
  rw [← norm_toLp_pow_four f hf]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 4
  simpa only [Lp.norm_toLp] using hfA

/-- The real part of a spatial `Lp` realization has no larger real `Lp` norm. -/
theorem norm_spatialReal_toLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (D : StationaryModel) (u : Lp ℂ p (law D)) (z : Lattice) :
    ‖(memLp_spatialReal D u z).toLp (spatialReal D u z)‖ ≤ ‖u‖ := by
  rw [Lp.norm_toLp]
  change (eLpNorm (spatialReal D u z) p (law D)).toReal ≤
    (eLpNorm (u : Ω → ℂ) p (law D)).toReal
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
  rw [← Lp.enorm_def u]
  exact eLpNorm_spatialReal_le D u z

local instance nonemptyCellEdge (U : Rect) : Nonempty (Edge U) :=
  ⟨Sum.inl (⟨0, U.hm⟩, ⟨0, Nat.zero_lt_succ U.n⟩)⟩

/-- Exact finite-set maximum bound with no independence hypothesis. -/
theorem cellEdgeMaxSq_sq_le_sum (U : Rect) (F : EdgeField U) :
    cellEdgeMaxSq U F ^ 2 ≤ ∑ e : Edge U, F e ^ 4 := by
  classical
  obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty (fun e : Edge U => F e ^ 2)
  unfold cellEdgeMaxSq
  rw [hmax, ← pow_mul]
  exact Finset.single_le_sum
    (fun w _ => Even.pow_nonneg ⟨2, by omega⟩ (F w)) he

/-- Orientation of a positive rectangular edge. -/
def edgeDirection {U : Rect} : Edge U → Fin 2
  | Sum.inl _ => 0
  | Sum.inr _ => 1

/-- Base lattice vertex of a positive rectangular edge. -/
def edgeBase {U : Rect} : Edge U → Lattice
  | Sum.inl e => (e.1.val, e.2.val)
  | Sum.inr e => (e.1.val, e.2.val)

/-- Exact evaluation of the native primal trial before using an `Lp`
representative for the cutoff-gradient expression. -/
theorem nativeTrialF_apply
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (U : Rect) (a : ℕ) (μ scoef : ℝ) (q : Fin 2 → ℝ) (ω : Ω)
    (e : Edge U) :
    nativeTrialF D hfinite I s η U a μ scoef q ω e =
      scoef ^ (-1 / 2 : ℝ) * q (edgeDirection e) +
        scoef ^ (-3 / 2 : ℝ) *
          (latticePlateauCutoff U a (edgeBase e + step (edgeDirection e)) *
              spatialReal D (nativeV D hfinite I s η μ q)
                (edgeBase e + step (edgeDirection e)) ω -
            latticePlateauCutoff U a (edgeBase e) *
              spatialReal D (nativeV D hfinite I s η μ q) (edgeBase e) ω) := by
  cases e with
  | inl e =>
      have hs : (e.1.succ.val : ℤ) = e.1.val + 1 := by simp
      have hc : (e.1.castSucc.val : ℤ) = e.1.val := rfl
      simp only [nativeTrialF, trialF, edgeField_add_apply, edgeField_smul_apply,
        constantField_h, gradient_h, restrictVertex, edgeDirection, edgeBase,
        step_zero, Prod.mk_add_mk, add_zero, hs, hc]
  | inr e =>
      have hs : (e.2.succ.val : ℤ) = e.2.val + 1 := by simp
      have hc : (e.2.castSucc.val : ℤ) = e.2.val := rfl
      simp only [nativeTrialF, trialF, edgeField_add_apply, edgeField_smul_apply,
        constantField_v, gradient_v, restrictVertex, edgeDirection, edgeBase,
        step_one, Prod.mk_add_mk, add_zero, hs, hc]

/-- Every coordinate of the actual native primal trial is in real `L⁴`. -/
theorem memLp_nativeTrialF_apply
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (U : Rect) (a : ℕ) (μ scoef : ℝ) (q : Fin 2 → ℝ) (e : Edge U) :
    MemLp (fun ω => nativeTrialF D hfinite I s η U a μ scoef q ω e) 4 (law D) := by
  have h₁ := memLp_spatialReal D (nativeV D hfinite I s η μ q)
    (edgeBase e + step (edgeDirection e)) (p := (4 : ℝ≥0∞))
  have h₂ := memLp_spatialReal D (nativeV D hfinite I s η μ q)
    (edgeBase e) (p := (4 : ℝ≥0∞))
  have hdiff := (h₁.const_mul
    (latticePlateauCutoff U a (edgeBase e + step (edgeDirection e)))).sub
      (h₂.const_mul (latticePlateauCutoff U a (edgeBase e)))
  have hadd := (memLp_const
    (c := scoef ^ (-1 / 2 : ℝ) * q (edgeDirection e)) (μ := law D) (p := (4 : ℝ≥0∞))).add
      (hdiff.const_mul (scoef ^ (-3 / 2 : ℝ)))
  exact (memLp_congr_ae (ae_of_all _ (fun ω =>
    nativeTrialF_apply D hfinite I s η U a μ scoef q ω e))).2 hadd

/-- Real part of an `Lp` observable, without a second spatial translation. -/
def lpRealPart (D : StationaryModel) {p : ℝ≥0∞} (u : Lp ℂ p (law D)) : Ω → ℝ :=
  fun ω => (u ω).re

lemma memLp_lpRealPart (D : StationaryModel) {p : ℝ≥0∞} (u : Lp ℂ p (law D)) :
    MemLp (lpRealPart D u) p (law D) := (Lp.memLp u).re

lemma eLpNorm_lpRealPart_le (D : StationaryModel) {p : ℝ≥0∞} (u : Lp ℂ p (law D)) :
    eLpNorm (lpRealPart D u) p (law D) ≤ ‖u‖ₑ := by
  rw [Lp.enorm_def]
  apply eLpNorm_mono_enorm
  intro ω
  simpa only [lpRealPart, enorm_le_iff_norm_le, Real.norm_eq_abs] using
    Complex.abs_re_le_norm (u ω)

lemma norm_lpRealPart_toLp_le (D : StationaryModel) {p : ℝ≥0∞} (u : Lp ℂ p (law D)) :
    ‖(memLp_lpRealPart D u).toLp (lpRealPart D u)‖ ≤ ‖u‖ := by
  rw [Lp.norm_toLp]
  change (eLpNorm (lpRealPart D u) p (law D)).toReal ≤
    (eLpNorm (u : Ω → ℂ) p (law D)).toReal
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
  rw [← Lp.enorm_def u]
  exact eLpNorm_lpRealPart_le D u

/-- The actual cutoff-gradient `Lp` representative is almost everywhere the
same product-rule scalar used in `nativeTrialF_apply`.  No `.re` is taken of
an unrelated or twice-translated field. -/
theorem lpRealPart_cutoffForwardGradientLp_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (D : StationaryModel) (χ : Lattice → ℝ) (u : Lp ℂ p (law D))
    (i : Fin 2) (z : Lattice) :
    lpRealPart D (cutoffForwardGradientLp D χ u i z) =ᵐ[law D]
      (fun ω => χ (z + step i) * spatialReal D u (z + step i) ω -
        χ z * spatialReal D u z ω) := by
  rw [show cutoffForwardGradientLp D χ u i z =
      χ (z + step i) • (spatialLp D u (z + step i) - spatialLp D u z) +
        (χ (z + step i) - χ z) • spatialLp D u z by
    unfold cutoffForwardGradientLp
    rw [spatialLp_forwardDifference]]
  filter_upwards [
    Lp.coeFn_add
      (χ (z + step i) • (spatialLp D u (z + step i) - spatialLp D u z))
      ((χ (z + step i) - χ z) • spatialLp D u z),
    Lp.coeFn_smul (χ (z + step i))
      (spatialLp D u (z + step i) - spatialLp D u z),
    Lp.coeFn_smul (χ (z + step i) - χ z) (spatialLp D u z),
    Lp.coeFn_sub (spatialLp D u (z + step i)) (spatialLp D u z),
    MemLp.coeFn_toLp (memLp_spatial D u (z + step i)),
    MemLp.coeFn_toLp (memLp_spatial D u z)] with ω hadd hsmul₁ hsmul₂ hsub hnext hbase
  change (spatialLp D u (z + step i) : Ω → ℂ) ω =
    spatial D u (z + step i) ω at hnext
  change (spatialLp D u z : Ω → ℂ) ω = spatial D u z ω at hbase
  simp only [lpRealPart, Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at hadd hsmul₁ hsmul₂ hsub ⊢
  rw [hadd, hsmul₁, hsmul₂, hsub, hnext, hbase]
  simp only [Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul,
    spatialReal, spatial]
  ring

/-- The native trial coordinate is the datum plus the scaled real part of
its accepted cutoff-gradient `Lp` representative. -/
theorem nativeTrialF_ae_eq_cutoff
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (U : Rect) (a : ℕ) (μ scoef : ℝ) (q : Fin 2 → ℝ) (e : Edge U) :
    (fun ω => nativeTrialF D hfinite I s η U a μ scoef q ω e) =ᵐ[law D]
      (fun ω => scoef ^ (-1 / 2 : ℝ) * q (edgeDirection e) +
        scoef ^ (-3 / 2 : ℝ) * lpRealPart D
          (cutoffForwardGradientLp D (latticePlateauCutoff U a)
            (nativeV D hfinite I s η μ q) (edgeDirection e) (edgeBase e)) ω) := by
  filter_upwards [lpRealPart_cutoffForwardGradientLp_ae D
    (latticePlateauCutoff U a) (nativeV D hfinite I s η μ q)
    (edgeDirection e) (edgeBase e)] with ω hω
  rw [nativeTrialF_apply D hfinite I s η U a μ scoef q ω e, hω]

/-- The real trial `L⁴` norm is bounded by its datum and any complex `L⁴`
bound for the cutoff-gradient representative. -/
theorem norm_nativeTrialF_toLp_le_of_gradient_bound
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (U : Rect) (a : ℕ) (μ scoef : ℝ) (q : Fin 2 → ℝ) (e : Edge U) (B : ℝ)
    (hB : ‖cutoffForwardGradientLp D (latticePlateauCutoff U a)
      (nativeV D hfinite I s η μ q) (edgeDirection e) (edgeBase e)‖ ≤ B) :
    ‖(memLp_nativeTrialF_apply D hfinite I s η U a μ scoef q e).toLp
      (fun ω => nativeTrialF D hfinite I s η U a μ scoef q ω e)‖ ≤
        |scoef ^ (-1 / 2 : ℝ) * q (edgeDirection e)| +
          |scoef ^ (-3 / 2 : ℝ)| * B := by
  let G := cutoffForwardGradientLp D (latticePlateauCutoff U a)
    (nativeV D hfinite I s η μ q) (edgeDirection e) (edgeBase e)
  let c := scoef ^ (-1 / 2 : ℝ) * q (edgeDirection e)
  let z := scoef ^ (-3 / 2 : ℝ)
  let hf := memLp_nativeTrialF_apply D hfinite I s η U a μ scoef q e
  let hg := memLp_lpRealPart D G (p := (4 : ℝ≥0∞))
  let hc : MemLp (fun _ : Ω => c) 4 (law D) := memLp_const c
  have htoLp : hf.toLp (fun ω => nativeTrialF D hfinite I s η U a μ scoef q ω e) =
      (hc.add (hg.const_smul z)).toLp ((fun _ : Ω => c) + z • lpRealPart D G) := by
    apply (MemLp.toLp_eq_toLp_iff hf (hc.add (hg.const_smul z))).2
    filter_upwards [nativeTrialF_ae_eq_cutoff D hfinite I s η U a μ scoef q e] with ω hω
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, G, c, z] using hω
  rw [htoLp, MemLp.toLp_add, MemLp.toLp_const_smul, MemLp.toLp_const]
  calc
    ‖Lp.const 4 (law D) c + z • hg.toLp (lpRealPart D G)‖ ≤
        ‖Lp.const 4 (law D) c‖ + ‖z • hg.toLp (lpRealPart D G)‖ := norm_add_le _ _
    _ = |c| + |z| * ‖hg.toLp (lpRealPart D G)‖ := by
      rw [norm_smul, Lp.norm_const' (p := (4 : ℝ≥0∞)) (μ := law D) (c := c)
        (by norm_num) (by norm_num)]
      simp [Real.norm_eq_abs]
    _ ≤ |c| + |z| * ‖G‖ :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (norm_lpRealPart_toLp_le D G) (abs_nonneg z)) _
    _ ≤ |c| + |z| * B := by
      dsimp only [G]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hB (abs_nonneg z)) _
  all_goals first | assumption | exact hg.const_smul z

/-- Uniform fourth moments of the actual native macro trial on every cell
edge.  The constant datum, inverse-square-root cutoff-width contribution,
native `sqrt(I.card)` factor, and both components of the datum are retained. -/
theorem native_trial_edge_fourth_moment
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℕ) (s : ℕ → Finset Lattice)
      (η : ℕ → Lattice → ℝ),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      ∀ (U : Rect) (a : ℕ) (_ha : 0 < a) (scoef : ℝ) (q : Fin 2 → ℝ) (e : Edge U),
        (∫ ω, nativeTrialF D hfinite I s η U a μ scoef q ω e ^ 4 ∂law D) ≤
          (|scoef ^ (-1 / 2 : ℝ) * q (edgeDirection e)| +
            |scoef ^ (-3 / 2 : ℝ)| *
              (((‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
                  streamGradientMassUniformConstant 4 +
                (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ / a) * C) *
                Real.sqrt (I.card : ℝ) * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖))) ^ 4 := by
  obtain ⟨C, hC, hbound⟩ := native_cutoffForwardGradient_fourth_moment
    D S E hcross hfinite hμ
  refine ⟨C, hC, ?_⟩
  intro I s η hI hη hsum U a ha scoef q e
  let B := (((‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
      streamGradientMassUniformConstant 4 +
    (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ / a) * C) *
      Real.sqrt (I.card : ℝ) * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖))
  have hB : ‖cutoffForwardGradientLp D (latticePlateauCutoff U a)
      (nativeV D hfinite I s η μ q) (edgeDirection e) (edgeBase e)‖ ≤ B := by
    exact hbound I s η hI hη hsum U a ha q (edgeBase e) (edgeDirection e)
  apply integral_pow_four_le_of_toReal_eLpNorm _
    (memLp_nativeTrialF_apply D hfinite I s η U a μ scoef q e)
  simpa only [Lp.norm_toLp, B] using
    (norm_nativeTrialF_toLp_le_of_gradient_bound
      D hfinite I s η U a μ scoef q e B hB)

/-- Integrability of the squared edge maximum follows from coordinate `L⁴`
membership, including for infinite-convolution fields that are not finite
range. -/
theorem integrable_cellEdgeMaxSq_sq_of_memLp
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (U : Rect) (F : α → EdgeField U)
    (hF : ∀ e, MemLp (fun a => F a e) 4 μ) :
    Integrable (fun a => cellEdgeMaxSq U (F a) ^ 2) μ := by
  have hpow (e : Edge U) : Integrable (fun a => F a e ^ 4) μ := by
    convert (hF e).integrable_norm_pow (p := 4) (by norm_num) using 1
    ext a
    rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]
  have hsum : Integrable (fun a => ∑ e : Edge U, F a e ^ 4) μ :=
    integrable_finsetSum Finset.univ (fun e _ => hpow e)
  have hmax : AEStronglyMeasurable
      (Finset.univ.sup' Finset.univ_nonempty (fun e (a : α) => F a e ^ 2)) μ := by
    refine Finset.sup'_induction (p := fun g : α → ℝ => AEStronglyMeasurable g μ)
      Finset.univ_nonempty (fun e (a : α) => F a e ^ 2) ?_ ?_
    · intro f hf g hg
      exact hf.sup hg
    · intro e _he
      exact (hF e).aestronglyMeasurable.pow 2
  have hmeas : AEStronglyMeasurable (fun a => cellEdgeMaxSq U (F a) ^ 2) μ := by
    have hm : AEStronglyMeasurable (fun a => cellEdgeMaxSq U (F a)) μ := by
      unfold cellEdgeMaxSq
      rw [show (fun a => Finset.univ.sup' Finset.univ_nonempty
          (fun e : Edge U => F a e ^ 2)) =
        Finset.univ.sup' Finset.univ_nonempty (fun e (a : α) => F a e ^ 2) by
          funext a
          exact (Finset.sup'_apply Finset.univ_nonempty
            (fun e (a : α) => F a e ^ 2) a).symm]
      exact hmax
    exact hm.pow 2
  apply hsum.mono hmeas
  filter_upwards [] with a
  have hnonneg : 0 ≤ ∑ e : Edge U, F a e ^ 4 :=
    Finset.sum_nonneg (fun e _ => by positivity)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hnonneg]
  exact cellEdgeMaxSq_sq_le_sum U (F a)

/-- The exact finite-set edge-maximum moment inequality, with all sums and
integrals proved rather than hidden in a finite-range assumption. -/
theorem integral_cellEdgeMaxSq_sq_le_sum_of_memLp
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (U : Rect) (F : α → EdgeField U)
    (hF : ∀ e, MemLp (fun a => F a e) 4 μ) :
    (∫ a, cellEdgeMaxSq U (F a) ^ 2 ∂μ) ≤
      ∑ e : Edge U, ∫ a, F a e ^ 4 ∂μ := by
  have hpow (e : Edge U) : Integrable (fun a => F a e ^ 4) μ := by
    convert (hF e).integrable_norm_pow (p := 4) (by norm_num) using 1
    ext a
    rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]
  have hsum : Integrable (fun a => ∑ e : Edge U, F a e ^ 4) μ :=
    integrable_finsetSum Finset.univ (fun e _ => hpow e)
  calc
    (∫ a, cellEdgeMaxSq U (F a) ^ 2 ∂μ) ≤
        ∫ a, ∑ e : Edge U, F a e ^ 4 ∂μ :=
      integral_mono (integrable_cellEdgeMaxSq_sq_of_memLp μ U F hF) hsum
        (fun a => cellEdgeMaxSq_sq_le_sum U (F a))
    _ = ∑ e : Edge U, ∫ a, F a e ^ 4 ∂μ := by
      rw [integral_finsetSum Finset.univ]
      intro e _he
      exact hpow e

/-- Actual `cellEdgeMaxSq` second moment of the native macro trial.  The RHS
is a concrete admissible `A₄` budget; it is not asserted to be the final
sharp `hscale` estimate. -/
theorem native_trial_cellEdgeMaxSq_second_moment
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℕ) (s : ℕ → Finset Lattice)
      (η : ℕ → Lattice → ℝ),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      ∀ (U : Rect) (a : ℕ) (_ha : 0 < a) (scoef : ℝ) (q : Fin 2 → ℝ),
        (∫ ω, cellEdgeMaxSq U (nativeTrialF D hfinite I s η U a μ scoef q ω) ^ 2
          ∂law D) ≤
          ∑ e : Edge U,
            (|scoef ^ (-1 / 2 : ℝ) * q (edgeDirection e)| +
              |scoef ^ (-3 / 2 : ℝ)| *
                (((‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ *
                    streamGradientMassUniformConstant 4 +
                  (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ / a) * C) *
                  Real.sqrt (I.card : ℝ) * (‖(q 0 : ℂ)‖ + ‖(q 1 : ℂ)‖))) ^ 4 := by
  obtain ⟨C, hC, hbound⟩ := native_trial_edge_fourth_moment D S E hcross hfinite hμ
  refine ⟨C, hC, ?_⟩
  intro I s η hI hη hsum U a ha scoef q
  calc
    (∫ ω, cellEdgeMaxSq U (nativeTrialF D hfinite I s η U a μ scoef q ω) ^ 2
        ∂law D) ≤
        ∑ e : Edge U, ∫ ω, nativeTrialF D hfinite I s η U a μ scoef q ω e ^ 4
          ∂law D :=
      integral_cellEdgeMaxSq_sq_le_sum_of_memLp (law D) U _
        (fun e => memLp_nativeTrialF_apply D hfinite I s η U a μ scoef q e)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro e _he
      exact hbound I s η hI hη hsum U a ha scoef q e

end

end SquareIce.Analysis.O3WideCorrectorMacroMoments
