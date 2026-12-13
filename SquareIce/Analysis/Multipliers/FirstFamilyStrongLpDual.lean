import SquareIce.Analysis.Multipliers.RawAdjointPairing
import SquareIce.Analysis.Multipliers.DualWeight

open scoped BigOperators ENNReal NNReal ComplexConjugate
open MeasureTheory Set

namespace SquareIce.MassiveMultiplier

noncomputable section

/-- A counting-measure norm with a finite-support representative reduces to
that finite sum, with no change of raw representative. -/
lemma eLpNorm_count_eq_sum_of_support {u : TwoIndex → ℂ} {r : ℝ≥0∞}
    (hr0 : r ≠ 0) (hrTop : r ≠ ∞) (s : Finset TwoIndex)
    (hu : ∀ n, n ∉ s → u n = 0) :
    eLpNorm u r Measure.count =
      (∑ n ∈ s, ‖u n‖ₑ ^ r.toReal) ^ (1 / r.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hrTop,
    MeasureTheory.lintegral_count]
  congr 1
  have hr : 0 < r.toReal := ENNReal.toReal_pos hr0 hrTop
  exact tsum_eq_sum (fun n hn => by simp [hu n hn, hr])

lemma enorm_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

lemma coe_sum_rpow (s : Finset TwoIndex) (a : TwoIndex → ℝ≥0)
    {r : ℝ} (hr : 0 ≤ r) :
    (((∑ n ∈ s, a n) ^ r : ℝ≥0) : ℝ≥0∞) =
      (∑ n ∈ s, (a n : ℝ≥0∞)) ^ r := by
  rw [ENNReal.coe_rpow_of_nonneg _ hr]
  norm_cast

end
end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

/-- Dual bound on every finite coordinate truncation of a raw convolution.
Only the strong `(q,q)` estimate for the literal reversed-conjugate kernel is
needed. -/
lemma finite_dual_bound_kernelConvolution {K Ka f : TwoIndex → ℂ}
    (hK : Summable K) (hKa : ∀ k, Ka k = conj (K (-k)))
    {p q C : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞)
    (hpq : p⁻¹ + q⁻¹ = 1)
    (hStrong : HasStrongType (kernelConvolution Ka) q q
      Measure.count Measure.count C)
    (hf : MemLp f p Measure.count) (s : Finset TwoIndex) :
    (∑ n ∈ s, ‖kernelConvolution K f n‖ₑ ^ p.toReal) ^ (1 / p.toReal) ≤
      C * eLpNorm f p Measure.count := by
  letI : ENNReal.HolderConjugate p q := ⟨by simpa using hpq⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpReal : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpTop).mpr hp
  have hpqReal : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal hpReal
  have hqReal : 0 < q.toReal := hpqReal.symm.pos
  have hq0 : q ≠ 0 := (ENNReal.toReal_pos_iff.mp hqReal).1.ne'
  have hqTop : q ≠ ∞ := (ENNReal.toReal_pos_iff.mp hqReal).2.ne
  let z := kernelConvolution K f
  let mag : TwoIndex → ℝ≥0 := fun n => ‖z n‖₊
  obtain ⟨a, ha, hEq⟩ := (NNReal.isGreatest_Lp s mag hpqReal).1
  change (∑ i ∈ s, a i ^ q.toReal ≤ 1) at ha
  change (∑ i ∈ s, mag i * a i) =
    (∑ i ∈ s, mag i ^ p.toReal) ^ (1 / p.toReal) at hEq
  let g : TwoIndex → ℂ := Set.indicator (↑s : Set TwoIndex)
    (fun n => phaseDualWeight (a n) (z n))
  have hg0 : ∀ n, n ∉ s → g n = 0 := by
    intro n hn
    simp [g, hn]
  have hgnorm (n : TwoIndex) : ‖g n‖ ≤ (a n : ℝ) := by
    by_cases hn : n ∈ s
    · simp only [g, Set.indicator_of_mem hn]
      exact norm_phaseDualWeight_le (a n) (z n)
    · simp [g, hn]
  have hgnorm_enn (n : TwoIndex) : ‖g n‖ₑ ≤ (a n : ℝ≥0∞) := by
    rw [enorm_eq_nnnorm]
    exact_mod_cast hgnorm n
  have hsumg : ∑ n ∈ s, ‖g n‖ₑ ^ q.toReal ≤
      ∑ n ∈ s, (a n : ℝ≥0∞) ^ q.toReal := by
    exact Finset.sum_le_sum (fun n _ =>
      ENNReal.rpow_le_rpow (hgnorm_enn n) hqReal.le)
  have haENN : ∑ n ∈ s, (a n : ℝ≥0∞) ^ q.toReal ≤ 1 := by
    have hacast : (((∑ n ∈ s, a n ^ q.toReal : ℝ≥0)) : ℝ≥0∞) ≤ 1 := by
      exact_mod_cast ha
    simpa [ENNReal.coe_rpow_of_nonneg _ hqReal.le] using hacast
  have hgNorm_le1 : eLpNorm g q Measure.count ≤ 1 := by
    rw [eLpNorm_count_eq_sum_of_support hq0 hqTop s hg0]
    calc
      (∑ n ∈ s, ‖g n‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤
          (∑ n ∈ s, (a n : ℝ≥0∞) ^ q.toReal) ^ (1 / q.toReal) :=
        ENNReal.rpow_le_rpow hsumg (by positivity)
      _ ≤ 1 := by
        have h := ENNReal.rpow_le_rpow haENN
          (show 0 ≤ 1 / q.toReal by positivity)
        simpa using h
  have hgMem : MemLp g q Measure.count :=
    ⟨(measurable_of_countable _).aestronglyMeasurable,
      hgNorm_le1.trans_lt ENNReal.one_lt_top⟩
  have hAdj : eLpNorm (kernelConvolution Ka g) q Measure.count ≤ C := by
    calc
      eLpNorm (kernelConvolution Ka g) q Measure.count ≤
          C * eLpNorm g q Measure.count := (hStrong g hgMem).2
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hgNorm_le1 (by positivity)
      _ = C := mul_one C
  have hHolder :
      (∑' m, ‖conj (f m) * kernelConvolution Ka g m‖ₑ) ≤
        eLpNorm f p Measure.count *
          eLpNorm (kernelConvolution Ka g) q Measure.count := by
    calc
      (∑' m, ‖conj (f m) * kernelConvolution Ka g m‖ₑ) =
          ∫⁻ m, ‖f m‖ₑ * ‖kernelConvolution Ka g m‖ₑ ∂Measure.count := by
        rw [MeasureTheory.lintegral_count]
        apply tsum_congr
        intro m
        simp [enorm_mul]
      _ ≤ eLpNorm f p Measure.count *
          eLpNorm (kernelConvolution Ka g) q Measure.count := by
        have h := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hpqReal
          hf.1.nnnorm.aemeasurable.coe_nnreal_ennreal
          (hStrong g hgMem).1.nnnorm.aemeasurable.coe_nnreal_ennreal
        simpa only [Pi.mul_apply, enorm_eq_nnnorm,
          eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpTop,
          eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqTop] using h
  have hPair : ‖∑ n ∈ s, conj (z n) * g n‖ₑ ≤
      C * eLpNorm f p Measure.count := by
    have hraw : ∑ n ∈ s, conj (z n) * g n =
        ∑' m, conj (f m) * kernelConvolution Ka g m := by
      simpa only [z] using kernelConvolution_pairing_finset hK
        (norm_le_toReal_eLpNorm_count hp0 hf) hKa s g hg0
    rw [hraw]
    calc
      ‖∑' m, conj (f m) * kernelConvolution Ka g m‖ₑ ≤
          ∑' m, ‖conj (f m) * kernelConvolution Ka g m‖ₑ :=
        enorm_tsum_le_tsum_enorm
      _ ≤ eLpNorm f p Measure.count *
          eLpNorm (kernelConvolution Ka g) q Measure.count := hHolder
      _ ≤ eLpNorm f p Measure.count * C :=
        mul_le_mul_of_nonneg_left hAdj (by positivity)
      _ = C * eLpNorm f p Measure.count := mul_comm _ _
  have hpositive : ∑ n ∈ s, conj (z n) * g n =
      (((∑ n ∈ s, mag n * a n : ℝ≥0) : ℂ)) := by
    calc
      ∑ n ∈ s, conj (z n) * g n =
          ∑ n ∈ s, (((mag n * a n : ℝ≥0) : ℂ)) := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [g, Set.indicator_of_mem hn, mag]
        exact conj_mul_phaseDualWeight (a n) (z n)
      _ = (((∑ n ∈ s, mag n * a n : ℝ≥0) : ℂ)) := by simp
  rw [hpositive] at hPair
  have hnormpos : ‖(((∑ n ∈ s, mag n * a n : ℝ≥0) : ℂ))‖ₑ =
      ((∑ n ∈ s, mag n * a n : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using (enorm_ofReal_nonneg
      (r := (((∑ n ∈ s, mag n * a n : ℝ≥0) : ℝ))) (NNReal.coe_nonneg _))
  rw [hnormpos, hEq] at hPair
  rw [coe_sum_rpow s (fun n => mag n ^ p.toReal)
    (show 0 ≤ 1 / p.toReal by positivity)] at hPair
  simp only [ENNReal.coe_rpow_of_nonneg _ hpqReal.nonneg] at hPair
  simpa only [enorm_eq_nnnorm, mag, z] using hPair

end
end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

/-- Strong type at a conjugate exponent, obtained from the actual strong
estimate for the reversed-conjugate raw kernel. -/
theorem hasStrongType_kernelConvolution_of_adjoint {K Ka : TwoIndex → ℂ}
    (hK : Summable K) (hKa : ∀ k, Ka k = conj (K (-k)))
    {p q C : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞)
    (hpq : p⁻¹ + q⁻¹ = 1)
    (hStrong : HasStrongType (kernelConvolution Ka) q q
      Measure.count Measure.count C) :
    HasStrongType (kernelConvolution K) p p
      Measure.count Measure.count C := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpRpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
  intro f hf
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  apply ENNReal.le_of_rpow_le hpRpos
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpTop,
    MeasureTheory.lintegral_count, ← ENNReal.rpow_mul,
    one_div_mul_cancel hpRpos.ne', ENNReal.rpow_one,
    ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have h := finite_dual_bound_kernelConvolution hK hKa hp hpTop hpq hStrong hf s
  have hpow := ENNReal.rpow_le_rpow h hpRpos.le
  simpa only [← ENNReal.rpow_mul, one_div_mul_cancel hpRpos.ne',
    ENNReal.rpow_one] using hpow

end
end SquareIce.MassiveMultiplier

namespace SquareIce.MassiveMultiplier

noncomputable section

/-- The concrete Marcinkiewicz bridge on the adjoint side, with exactly the
same endpoints, parameter, and constant as on the primal side. -/
theorem hasStrongType_kernelConvolution_massiveAdjointB1A2_of_weak_one_one'
    {μ : ℝ} (hμ : 0 < μ) {C₁ : ℝ≥0} (hC₁ : 0 < C₁)
    {q : ℝ≥0∞} (hq : q ∈ Set.Ioo 1 2)
    (hweak : HasWeakType (kernelConvolution (massiveAdjointB1A2Kernel μ)) 1 1
      Measure.count Measure.count (C₁ : ℝ≥0∞)) :
    HasStrongType (kernelConvolution (massiveAdjointB1A2Kernel μ)) q q
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 q C₁ 2 1
        (interpolationParameterOneTwo q) : ℝ≥0) : ℝ≥0∞) := by
  refine exists_hasStrongType_real_interpolation
    (T := kernelConvolution (massiveAdjointB1A2Kernel μ))
    (p₀ := 1) (p₁ := 2) (q₀ := 1) (q₁ := 2) (p := q) (q := q)
    (A := 1) (t := interpolationParameterOneTwo q)
    ⟨zero_lt_one, le_rfl⟩ ⟨by norm_num, le_rfl⟩ (by norm_num) le_rfl
    (interpolationParameterOneTwo_mem_Ioo hq) hC₁ (by norm_num)
    (interpolationParameterOneTwo_spec hq)
    (interpolationParameterOneTwo_spec hq)
    (fun f _ => (measurable_of_countable _).aestronglyMeasurable)
    (subadditiveOn_kernelConvolution (p₀ := 1) (p₁ := 2)
      (by norm_num) (by norm_num) (summable_massiveAdjointB1A2Kernel hμ)).aeSubadditiveOn
    hweak (hasWeakType_two_kernelConvolution_massiveAdjointB1A2 hμ)

lemma conjExponent_mem_Ioo_of_two_lt {p : ℝ≥0∞}
    (hp : 2 < p) (hpTop : p ≠ ∞) : ENNReal.conjExponent p ∈ Set.Ioo 1 2 := by
  have hp1 : 1 < p := lt_trans (by norm_num) hp
  have hsubTop : p - 1 ≠ ∞ := ENNReal.sub_ne_top hpTop
  have hsub : 1 < p - 1 := by
    rw [← ENNReal.add_lt_add_iff_right (a := 1) ENNReal.one_ne_top,
      tsub_add_cancel_of_le hp1.le]
    simpa only [one_add_one_eq_two] using hp
  have hinvPos : 0 < (p - 1)⁻¹ := ENNReal.inv_pos.mpr hsubTop
  have hinvLt : (p - 1)⁻¹ < 1 := ENNReal.inv_lt_one.mpr hsub
  unfold ENNReal.conjExponent
  constructor
  · exact ENNReal.lt_add_right ENNReal.one_ne_top hinvPos.ne'
  · have h := ENNReal.add_lt_add_left ENNReal.one_ne_top hinvLt
    simpa only [one_add_one_eq_two] using h

/-- The high-exponent assembly, conditional only on the actual adjoint weak
endpoint with a positive finite constant.  Its constant is precisely the
adjoint `(1,2)` real-interpolation constant at `ENNReal.conjExponent p`. -/
theorem hasStrongType_kernelConvolution_massiveB1A2_two_lt_of_adjoint_weak
    {μ : ℝ} (hμ : 0 < μ) {C₁ : ℝ≥0} (hC₁ : 0 < C₁)
    {p : ℝ≥0∞} (hp : 2 < p) (hpTop : p ≠ ∞)
    (hweak : HasWeakType (kernelConvolution (massiveAdjointB1A2Kernel μ)) 1 1
      Measure.count Measure.count (C₁ : ℝ≥0∞)) :
    HasStrongType (kernelConvolution (massiveB1A2Kernel μ)) p p
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 (ENNReal.conjExponent p) C₁ 2 1
        (interpolationParameterOneTwo (ENNReal.conjExponent p)) : ℝ≥0) : ℝ≥0∞) := by
  let q := ENNReal.conjExponent p
  have hq : q ∈ Set.Ioo 1 2 := conjExponent_mem_Ioo_of_two_lt hp hpTop
  have hStrongAdjoint :
      HasStrongType (kernelConvolution (massiveAdjointB1A2Kernel μ)) q q
        Measure.count Measure.count
        ((C_realInterpolation 1 2 1 2 q C₁ 2 1
          (interpolationParameterOneTwo q) : ℝ≥0) : ℝ≥0∞) :=
    hasStrongType_kernelConvolution_massiveAdjointB1A2_of_weak_one_one'
      hμ hC₁ hq hweak
  have hpq : p⁻¹ + q⁻¹ = 1 := by
    exact (ENNReal.HolderConjugate.conjExponent
      (show 1 ≤ p from (ENNReal.one_lt_two.trans hp).le)).inv_add_inv_eq_one
  exact hasStrongType_kernelConvolution_of_adjoint
    (summable_massiveB1A2Kernel hμ) (fun _ => rfl) (ENNReal.one_lt_two.trans hp) hpTop hpq
    hStrongAdjoint

end
end SquareIce.MassiveMultiplier
