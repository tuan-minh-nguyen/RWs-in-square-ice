import SquareIce.Analysis.O2MassZeroFirstRawMatrix
import SquareIce.Analysis.O2MassZeroFaceEqMul3Lp
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Strong finite-exponent limits of the first physical face length

The raw first-corrector matrix has a strong product-`L²` Hodge limit.  At a
bounded input, the positive-mass `eq:mul1` estimate also supplies a uniform
bound in every finite `L^r`.  We use these two facts, with an explicit
higher-moment Vitali argument, to obtain strong `L^p` convergence of the
physical Euclidean face length at every finite `1 < p < ∞`.

This is not operator-norm convergence, a raw `L^p` convolution theorem, or a
summable mass-zero-kernel substitute.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLengthLp

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul3
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2PhysicalFaceLp
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ProjectionFatou
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ManuscriptMultiplier

noncomputable section

/-- A uniform finite higher-exponent bound gives uniform absolute continuity
at every lower finite exponent.  The estimate is Hölder on each restricted
set, with exponent `1/p - 1/r`; no probability or bounded-input assumption is
needed in this measure-theoretic lemma. -/
theorem unifIntegrable_of_uniform_eLpNorm_lt
    {ι X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {P : Measure X} {p r : ℝ≥0∞}
    (hp : 1 ≤ p) (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    (hpr : p < r) (hrt : r ≠ ∞)
    (f : ι → X → E) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hfmeas : ∀ i, AEStronglyMeasurable (f i) P)
    (hfbound : ∀ i, eLpNorm (f i) r P ≤ C) :
    UnifIntegrable f p P := by
  have hppos : 0 < p := zero_lt_one.trans_le hp
  have hr0 : r ≠ 0 := (hppos.trans hpr).ne'
  have hpR : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hrR : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
  have hprR : p.toReal < r.toReal := (ENNReal.toReal_lt_toReal hpt hrt).2 hpr
  have ha : 0 < 1 / p.toReal - 1 / r.toReal := by
    have hinv := one_div_lt_one_div_of_lt hpR hprR
    linarith
  intro ε hε
  have hεEN : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have htend : Tendsto (fun x : ℝ≥0∞ => C * x ^
      (1 / p.toReal - 1 / r.toReal)) (𝓝 0) (𝓝 0) :=
    ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC ha
  rcases ENNReal.nhds_zero_basis_Iic.eventually_iff.1
      (htend.eventually (gt_mem_nhds hεEN)) with ⟨δ, hδ, hbound⟩
  let η := min δ 1
  have hη : 0 < η := lt_min hδ (by norm_num)
  have hηtop : η ≠ ∞ := by
    apply ne_of_lt
    exact (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨η.toReal, ENNReal.toReal_pos hη.ne' hηtop, fun i s hs hμs => ?_⟩
  have hηeq : ENNReal.ofReal η.toReal = η := ENNReal.ofReal_toReal hηtop
  have hmeasure : P s ≤ δ := by
    rw [hηeq] at hμs
    exact (hμs.trans (min_le_left _ _))
  have htail : C * P s ^ (1 / p.toReal - 1 / r.toReal) < ENNReal.ofReal ε :=
    hbound hmeasure
  calc
    eLpNorm (s.indicator (f i)) p P =
        eLpNorm (f i) p (P.restrict s) := eLpNorm_indicator_eq_eLpNorm_restrict hs
    _ ≤ eLpNorm (f i) r (P.restrict s) *
        (P.restrict s) Set.univ ^ (1 / p.toReal - 1 / r.toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpr.le (hfmeas i).restrict
    _ = eLpNorm (f i) r (P.restrict s) *
        P s ^ (1 / p.toReal - 1 / r.toReal) := by rw [Measure.restrict_apply_univ]
    _ ≤ eLpNorm (f i) r P * P s ^ (1 / p.toReal - 1 / r.toReal) :=
      mul_le_mul_of_nonneg_right (eLpNorm_restrict_le (f i) r P s) (by positivity)
    _ ≤ C * P s ^ (1 / p.toReal - 1 / r.toReal) :=
      mul_le_mul_of_nonneg_right (hfbound i) (by positivity)
    _ ≤ ENNReal.ofReal ε := htail.le

/-- Vitali convergence from a genuine `L²` limit and a uniform higher-moment
bound.  The conclusion concerns the functions themselves, not an operator norm. -/
theorem tendsto_eLpNorm_of_tendsto_two_of_uniform
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {P : Measure X} [IsFiniteMeasure P] {p r : ℝ≥0∞}
    (hp : 1 ≤ p) (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    (hpr : p < r) (hrt : r ≠ ∞)
    (f : ℕ → X → E) (g : X → E) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hfmeas : ∀ n, AEStronglyMeasurable (f n) P) (hg : MemLp g p P)
    (hfbound : ∀ n, eLpNorm (f n) r P ≤ C)
    (hlim : Tendsto (fun n => eLpNorm (f n - g) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n - g) p P) atTop (𝓝 0) := by
  have hui : UnifIntegrable f p P :=
    unifIntegrable_of_uniform_eLpNorm_lt hp hp0 hpt hpr hrt f C hC hfmeas hfbound
  have hmeasure : TendstoInMeasure P f atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      hfmeas hg.aestronglyMeasurable hlim
  exact tendsto_Lp_finite_of_tendstoInMeasure hp hpt hfmeas hg hui hmeasure

/-- Pointwise representatives of the physical face vector subtract almost
 everywhere. -/
private lemma physicalFaceVector_sub_ae (D : StationaryModel)
    (Y Z : PiLp 2 (fun _ : Fin 4 => phaseH D)) :
    (fun ω => physicalFaceVector D (Y - Z) ω) =ᵐ[law D]
      fun ω => physicalFaceVector D Y ω - physicalFaceVector D Z ω := by
  have hrows : ∀ᵐ ω ∂law D, ∀ k : Fin 4,
      (Y - Z) k ω = Y k ω - Z k ω := by
    apply ae_all_iff.mpr
    intro k
    filter_upwards [Lp.coeFn_sub (Y k) (Z k)] with ω hω
    exact hω
  filter_upwards [hrows] with ω hω
  apply PiLp.ext
  intro k
  change (Y - Z) k ω = Y k ω - Z k ω
  exact hω k

/-- The reverse triangle inequality controls the difference of physical face
lengths by four times the product-`L²` matrix norm. -/
theorem faceLength_sub_eLpNorm_two_le (D : StationaryModel)
    (Y Z : PiLp 2 (fun _ : Fin 4 => phaseH D)) :
    eLpNorm (faceLength D 2 Y - faceLength D 2 Z) 2 (law D) ≤
      ENNReal.ofReal (4 * ‖Y - Z‖) := by
  have hrows (k : Fin 4) :
      MemLp ((Y - Z) k) 2 (law D) ∧
        eLpNorm ((Y - Z) k) 2 (law D) ≤ ENNReal.ofReal ‖Y - Z‖ := by
    exact ⟨Lp.memLp _, eLpNorm_le_of_norm_le 2 ((Y - Z) k)
      (PiLp.norm_apply_le (Y - Z) k)⟩
  have hvec := memLp_physicalFaceVector_of_rows D 2 (Y - Z)
    (ENNReal.ofReal ‖Y - Z‖) hrows
  calc
    eLpNorm (faceLength D 2 Y - faceLength D 2 Z) 2 (law D) ≤
        eLpNorm (fun ω => ‖physicalFaceVector D (Y - Z) ω‖) 2 (law D) := by
      apply eLpNorm_mono_ae_real
      filter_upwards [physicalFaceVector_sub_ae D Y Z] with ω hω
      rw [Pi.sub_apply, Real.norm_eq_abs,
        faceLength_eq_norm_physicalFaceVector D Y ω,
        faceLength_eq_norm_physicalFaceVector D Z ω, hω]
      exact abs_norm_sub_norm_le _ _
    _ = eLpNorm (physicalFaceVector D (Y - Z)) 2 (law D) := by
      rw [eLpNorm_norm]
    _ ≤ 4 * ENNReal.ofReal ‖Y - Z‖ := hvec.2
    _ = ENNReal.ofReal (4 * ‖Y - Z‖) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num

/-- The literal raw first-corrector face length converges in physical `L²`
to the face length of its established Hodge matrix limit. -/
theorem tendsto_rawFirstCorrectorMatrix_faceLength_two
    (D : StationaryModel) (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n)
    (hμ : Tendsto μ atTop (𝓝 0)) (V : phaseH D) :
    Tendsto (fun n => eLpNorm
      (faceLength D 2 (rawFirstCorrectorMatrix D (μ n) V) -
        faceLength D 2 (massZeroFirstCorrectorMatrix D V)) 2 (law D))
      atTop (𝓝 0) := by
  have hraw := tendsto_massZeroFirstCorrectorMatrix D μ hμpos hμ V
  have hconst : Tendsto (fun _ : ℕ => massZeroFirstCorrectorMatrix D V) atTop
      (𝓝 (massZeroFirstCorrectorMatrix D V)) := tendsto_const_nhds
  have hz : Tendsto (fun n => rawFirstCorrectorMatrix D (μ n) V -
      massZeroFirstCorrectorMatrix D V) atTop (𝓝 0) := by
    simpa using hraw.sub hconst
  have hnorm : Tendsto (fun n => ‖rawFirstCorrectorMatrix D (μ n) V -
      massZeroFirstCorrectorMatrix D V‖) atTop (𝓝 0) := by
    simpa using hz.norm
  have hof : Tendsto (fun n => ENNReal.ofReal
      (4 * ‖rawFirstCorrectorMatrix D (μ n) V -
        massZeroFirstCorrectorMatrix D V‖)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (hnorm.const_mul 4)
    simpa using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0) from tendsto_const_nhds)
    hof
  · exact Filter.Eventually.of_forall fun _ => bot_le
  · exact Filter.Eventually.of_forall fun n =>
      faceLength_sub_eLpNorm_two_le D
        (rawFirstCorrectorMatrix D (μ n) V) (massZeroFirstCorrectorMatrix D V)

/-- **Strong physical finite-`Lᵖ` face-length limit.**  Let `1 < p < r < ∞`.
For an input with a finite `r`-moment, the literal raw first-corrector face
length converges in `Lᵖ` to the face length of the same nonperiodic Hodge
matrix limit.  Uniformity comes from `eq:mul1` at `r`, while convergence comes
from the accepted product-`L²` matrix theorem. -/
theorem tendsto_rawFirstCorrectorMatrix_faceLength
    (D : StationaryModel) (p r : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (r : ℝ≥0∞))]
    (hp : 1 < p) (hpr : p < r)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfr : MemLp f r (law D)) :
    Tendsto (fun n => eLpNorm
      (faceLength D 2 (rawFirstCorrectorMatrix D (μ n) (hf2.toLp f)) -
        faceLength D 2 (massZeroFirstCorrectorMatrix D (hf2.toLp f))) p (law D))
      atTop (𝓝 0) := by
  have hr : 1 < r := hp.trans hpr
  have hprEN : (p : ℝ≥0∞) < (r : ℝ≥0∞) := by exact_mod_cast hpr
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast zero_lt_one.trans hp)
  have hfp : MemLp f p (law D) := hfr.mono_exponent hprEN.le
  let C : ℝ := (4 * streamGradientMassUniformConstant r) * (eLpNorm f r (law D)).toReal
  have hC : 0 ≤ C := by
    exact mul_nonneg (mul_nonneg (by norm_num)
      (streamGradientMassUniformConstant_nonneg r)) ENNReal.toReal_nonneg
  have hrawMem (n : ℕ) : MemLp
      (faceLength D 2 (rawFirstCorrectorMatrix D (μ n) (hf2.toLp f))) r (law D) := by
    rw [rawFirstCorrectorMatrix_eq_phaseFaceMap D (hμpos n), ← phaseFaceMapLp_two]
    exact memLp_faceLengthOne_onL2 D r (hμpos n) f hf2 hfr
  have hrawBound (n : ℕ) : eLpNorm
      (faceLength D 2 (rawFirstCorrectorMatrix D (μ n) (hf2.toLp f))) r (law D) ≤
        ENNReal.ofReal C := by
    apply (ENNReal.toReal_le_toReal (hrawMem n).eLpNorm_lt_top.ne
      ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal hC, rawFirstCorrectorMatrix_eq_phaseFaceMap D (hμpos n),
      ← phaseFaceMapLp_two]
    simpa only [C] using eqMul1One_onL2 D r hr (hμpos n) f hf2 hfr
  have hmass : MemLp
      (faceLength D 2 (massZeroFirstCorrectorMatrix D (hf2.toLp f))) p (law D) := by
    rw [massZeroFirstCorrectorMatrix_eq_face]
    exact (memLp_massZeroFaceOne_length D p hp μ hμpos hμ f hf2 hfp).1
  exact tendsto_eLpNorm_of_tendsto_two_of_uniform Fact.out hp0 ENNReal.coe_ne_top
    hprEN ENNReal.coe_ne_top _ _ (ENNReal.ofReal C) ENNReal.ofReal_ne_top
    (fun n => (hrawMem n).aestronglyMeasurable) hmass hrawBound
    (tendsto_rawFirstCorrectorMatrix_faceLength_two D μ hμpos hμ (hf2.toLp f))

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLengthLp
