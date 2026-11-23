import SquareIce.Analysis.DiscreteMikhlin

/-!
# A genuinely singular one-dimensional Fourier cutoff

The singular sawtooth multiplier and its reciprocal Fourier kernel.  The
 Calderón--Zygmund estimate below uses the actual kernel `1 / n`, not an
`ℓ¹` majorant.  Original Lean code; mathematical reference Amri--Kerfaf,
arXiv:1901.02924v1, Theorem 2.8 and its display (2.7).
-/

open scoped BigOperators Topology Real ComplexConjugate ContDiff
open Filter MeasureTheory Set
open Complex

namespace DiscreteMikhlin

noncomputable section

/-- The reciprocal kernel with its removable value at zero set to zero. -/
def reciprocalKernel (n : ℤ) : ℝ := if n = 0 then 0 else (n : ℝ)⁻¹

@[simp] lemma reciprocalKernel_zero : reciprocalKernel 0 = 0 := by
  simp [reciprocalKernel]

lemma reciprocalKernel_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    reciprocalKernel n = (n : ℝ)⁻¹ := by simp [reciprocalKernel, hn]

/-- The quadratic tail on natural numbers, unchanged by its zero cutoff. -/
def natQuadraticTail (N n : ℕ) : ℝ :=
  if N ≤ n then ((n : ℝ) ^ 2)⁻¹ else 0

lemma natQuadraticTail_nonneg (N n : ℕ) : 0 ≤ natQuadraticTail N n := by
  rw [natQuadraticTail]
  split_ifs <;> positivity

lemma summable_natQuadraticTail (N : ℕ) : Summable (natQuadraticTail N) := by
  apply Summable.of_norm_bounded
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  intro n
  rw [Real.norm_of_nonneg (natQuadraticTail_nonneg N n)]
  rw [natQuadraticTail]
  split_ifs <;> simp [one_div]

/-- An explicit finite-tail proof gives `∑' n ≥ N, n⁻² ≤ (N-1)⁻¹`.
The hypothesis `2 ≤ N` makes all denominators in the telescoping bound safe. -/
lemma tsum_natQuadraticTail_le {N : ℕ} (hN : 2 ≤ N) :
    (∑' n, natQuadraticTail N n) ≤ ((N - 1 : ℕ) : ℝ)⁻¹ := by
  apply tsum_le_of_sum_le' (by positivity)
  intro s
  let M := max N (s.sup id)
  have hNM : N ≤ M := le_max_left _ _
  have hN0 : N - 1 ≠ 0 := by omega
  calc
    ∑ n ∈ s, natQuadraticTail N n =
        ∑ n ∈ s.filter (N ≤ ·), ((n : ℝ) ^ 2)⁻¹ := by
      simp only [natQuadraticTail, Finset.sum_filter]
    _ ≤ ∑ n ∈ Finset.Ioc (N - 1) M, ((n : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        simp only [Finset.mem_filter] at hn
        simp only [Finset.mem_Ioc]
        refine ⟨?_, ?_⟩
        · omega
        · exact le_trans (Finset.le_sup (f := id) hn.1) (le_max_right _ _)
      · intro i _ _
        positivity
    _ ≤ ((N - 1 : ℕ) : ℝ)⁻¹ - (M : ℝ)⁻¹ := by
      exact sum_Ioc_inv_sq_le_sub hN0 (by omega)
    _ ≤ ((N - 1 : ℕ) : ℝ)⁻¹ := by
      simp only [sub_le_self_iff, inv_nonneg, Nat.cast_nonneg]

/-- The corresponding two-sided quadratic tail on the integers. -/
def intQuadraticTail (N : ℕ) (r : ℤ) : ℝ :=
  if N ≤ r.natAbs then ((r : ℝ) ^ 2)⁻¹ else 0

lemma intQuadraticTail_ofNat (N n : ℕ) :
    intQuadraticTail N (n : ℤ) = natQuadraticTail N n := by
  simp [intQuadraticTail, natQuadraticTail]

lemma intQuadraticTail_neg_ofNat (N n : ℕ) :
    intQuadraticTail N (-(n : ℤ)) = natQuadraticTail N n := by
  simp [intQuadraticTail, natQuadraticTail, sq]

lemma summable_intQuadraticTail (N : ℕ) : Summable (intQuadraticTail N) := by
  apply Summable.of_norm_bounded
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2))
  intro r
  have hnonneg : 0 ≤ intQuadraticTail N r := by
    rw [intQuadraticTail]
    split_ifs <;> positivity
  rw [Real.norm_of_nonneg hnonneg, intQuadraticTail]
  split_ifs <;> simp [one_div] <;> positivity

/-- The two-sided quadratic tail has at most twice the one-sided mass. -/
lemma tsum_intQuadraticTail_le {N : ℕ} (hN : 2 ≤ N) :
    (∑' r, intQuadraticTail N r) ≤ 2 * ((N - 1 : ℕ) : ℝ)⁻¹ := by
  let A := ∑' n, natQuadraticTail N n
  have hp : HasSum (fun n : ℕ => intQuadraticTail N (n : ℤ)) A := by
    simpa only [intQuadraticTail_ofNat] using (summable_natQuadraticTail N).hasSum
  have hn : HasSum (fun n : ℕ => intQuadraticTail N (-(n : ℤ))) A := by
    simpa only [intQuadraticTail_neg_ofNat] using (summable_natQuadraticTail N).hasSum
  have h := hp.of_nat_of_neg hn
  have hzero : intQuadraticTail N (0 : ℤ) = 0 := by
    simp [intQuadraticTail, show N ≠ 0 by omega]
  have hA : A ≤ ((N - 1 : ℕ) : ℝ)⁻¹ := tsum_natQuadraticTail_le hN
  rw [h.tsum_eq, hzero]
  dsimp only [A]
  linarith

/-- The affine representative of the singular sawtooth on its fundamental
interval.  Its two one-sided limits at the period boundary are different. -/
def sawtoothBase (x : ℝ) : ℂ := ((Real.pi * (1 - 2 * x) : ℝ) : ℂ) * Complex.I

/-- The genuine one-periodic singular multiplier.  At each integer its value is
`π i`; this irrelevant point value agrees with the right-handed representative. -/
def singularSawtooth (x : ℝ) : ℂ := sawtoothBase (Int.fract x)

/-- Its constant slope away from the integers. -/
def sawtoothSlope : ℂ := ((-2 * Real.pi : ℝ) : ℂ) * Complex.I

lemma hasDerivAt_sawtoothBase (x : ℝ) :
    HasDerivAt sawtoothBase sawtoothSlope x := by
  have h := (((hasDerivAt_id x).const_mul (-2 * Real.pi)).const_add Real.pi)
  have hr : HasDerivAt (fun y : ℝ => Real.pi * (1 - 2 * y)) (-2 * Real.pi) x := by
    rw [show (fun y : ℝ => Real.pi * (1 - 2 * y)) =
      (fun y => Real.pi + (-2 * Real.pi) * y) by funext y; ring]
    simpa only [zero_add, mul_one, id_eq] using h
  change HasDerivAt (fun y : ℝ => ((Real.pi * (1 - 2 * y) : ℝ) : ℂ) * Complex.I)
    sawtoothSlope x
  simpa only [sawtoothSlope, map_mul, map_neg, map_ofNat] using
    hr.ofReal_comp.mul_const Complex.I

lemma continuous_sawtoothBase : Continuous sawtoothBase := by
  rw [continuous_iff_continuousAt]
  exact fun x => (hasDerivAt_sawtoothBase x).continuousAt

lemma periodic_singularSawtooth : Function.Periodic singularSawtooth 1 := by
  intro x
  simp [singularSawtooth, Int.fract_add_one]

lemma norm_singularSawtooth_le (x : ℝ) : ‖singularSawtooth x‖ ≤ Real.pi := by
  have hf0 := Int.fract_nonneg x
  have hf1 := Int.fract_lt_one x
  have habs : |1 - 2 * Int.fract x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [singularSawtooth, sawtoothBase, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]
  calc
    Real.pi * |1 - 2 * Int.fract x| ≤ Real.pi * 1 :=
      mul_le_mul_of_nonneg_left habs Real.pi_pos.le
    _ = Real.pi := mul_one _

/-- Off-lattice points are exactly those not equal to their own lower integer. -/
def OffLattice (x : ℝ) : Prop := ∀ z : ℤ, x ≠ (z : ℝ)

lemma offLattice_iff_ne_floor {x : ℝ} : OffLattice x ↔ x ≠ (⌊x⌋ : ℝ) := by
  constructor
  · intro h hf
    exact h ⌊x⌋ hf
  · intro h z hz
    subst x
    simp at h

/-- A whole neighborhood of an off-lattice point lies in the same unit integer
interval, so the fractional part is affine there. -/
lemma singularSawtooth_eventually_eq {x : ℝ} (hx : OffLattice x) :
    singularSawtooth =ᶠ[𝓝 x]
      (fun y => sawtoothBase (y - (⌊x⌋ : ℝ))) := by
  have hx' : x ≠ (⌊x⌋ : ℝ) := offLattice_iff_ne_floor.mp hx
  filter_upwards [Ico_mem_nhds ((Int.floor_le x).lt_of_ne hx'.symm)
    (Int.lt_floor_add_one x)] with y hy
  have hfloor : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_on_Ico ⌊x⌋ y hy
  simp [singularSawtooth, Int.fract, hfloor]

lemma contDiffAt_singularSawtooth {x : ℝ} (hx : OffLattice x) :
    ContDiffAt ℝ 2 singularSawtooth x := by
  have hb : ContDiff ℝ ∞ (fun y => sawtoothBase (y - (⌊x⌋ : ℝ))) := by
    apply ContDiff.mul
    · apply ofRealCLM.contDiff.comp
      exact contDiff_const.mul (contDiff_const.sub
        (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    · exact contDiff_const
  exact (hb.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).congr_of_eventuallyEq
    (singularSawtooth_eventually_eq hx)

lemma hasDerivAt_singularSawtooth {x : ℝ} (hx : OffLattice x) :
    HasDerivAt singularSawtooth sawtoothSlope x := by
  have hr : HasDerivAt (fun y : ℝ => Real.pi * (1 - 2 * (y - (⌊x⌋ : ℝ))))
      (-2 * Real.pi) x := by
    have h := (((hasDerivAt_id x).sub_const ((⌊x⌋ : ℝ))).const_mul
      (-2 * Real.pi)).const_add Real.pi
    rw [show (fun y : ℝ => Real.pi * (1 - 2 * (y - (⌊x⌋ : ℝ)))) =
      (fun y => Real.pi + (-2 * Real.pi) * (y - (⌊x⌋ : ℝ))) by
        funext y; ring]
    simpa only [zero_add, mul_one, id_eq] using h
  have hc := hr.ofReal_comp.mul_const Complex.I
  have hb : HasDerivAt (fun y => sawtoothBase (y - (⌊x⌋ : ℝ)))
      sawtoothSlope x := by
    simpa [sawtoothBase, sawtoothSlope] using hc
  exact hb.congr_of_eventuallyEq (singularSawtooth_eventually_eq hx)

/-- The multiplier is genuinely `C²` at every point required by Theorem 2.8. -/
lemma contDiffOn_singularSawtooth : ContDiffOn ℝ 2 singularSawtooth OffLattice := by
  intro x hx
  exact (contDiffAt_singularSawtooth hx).contDiffWithinAt

/-- The second derivative witness is exactly zero off the lattice. -/
lemma hasDerivAt_sawtoothSlope (x : ℝ) :
    HasDerivAt (fun _ : ℝ => sawtoothSlope) 0 x := hasDerivAt_const x _

/-- The zeroth, first and second Mikhlin bounds on the punctured symmetric
unit interval, with one common constant `π`. -/
lemma norm_sawtoothSlope_le {x : ℝ} (hx : x ≠ 0) (hxhalf : |x| ≤ 2⁻¹) :
    ‖sawtoothSlope‖ ≤ Real.pi * |x|⁻¹ := by
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have hinv : 2 ≤ |x|⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hxpos).mpr
    linarith
  rw [sawtoothSlope, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
  norm_num
  calc
    2 * Real.pi = Real.pi * 2 := by ring
    _ ≤ Real.pi * |x|⁻¹ := mul_le_mul_of_nonneg_left hinv Real.pi_pos.le

lemma norm_second_derivative_sawtooth_le (x : ℝ) :
    ‖(0 : ℂ)‖ ≤ Real.pi * |x|⁻¹ ^ 2 := by simp; positivity

/-- A nonzero Fourier character integrates to zero against a constant. -/
lemma periodicKernel_const {c : ℂ} {n : ℤ} (hn : n ≠ 0) :
    periodicKernel (fun _ : ℝ => c) n = 0 := by
  rw [periodicKernel_eq_integral, intervalIntegral.integral_mul_const]
  let F : ℝ → ℂ := fun y =>
    (1 : ℂ) / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
      fourier (-n) (y : AddCircle (1 : ℝ))
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F
      (fourier (-n) (x : AddCircle (1 : ℝ))) x := by
    intro x _
    exact has_antideriv_at_fourier_neg (T := (1 : ℝ))
      (Fact.mk (show (0 : ℝ) < 1 by norm_num)) hn x
  have hcont : Continuous (fun x : ℝ => fourier (-n) (x : AddCircle (1 : ℝ))) :=
    (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (hcont.intervalIntegrable 0 1)
  change (∫ x in (0 : ℝ)..1, fourier (-n) (x : AddCircle (1 : ℝ))) * c = 0
  rw [hi]
  have hperiod : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    exact AddCircle.coe_period 1
  have heval : F 1 = F 0 := by
    unfold F
    rw [hperiod]
    norm_num
  rw [heval, sub_self, zero_mul]

/-- The singular periodic multiplier agrees almost everywhere with its affine
fundamental representative, hence has the same Fourier coefficients. -/
lemma periodicKernel_singularSawtooth_eq_base (n : ℤ) :
    periodicKernel singularSawtooth n = periodicKernel sawtoothBase n := by
  unfold periodicKernel
  have heq : singularSawtooth =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] sawtoothBase := by
    change ∀ᵐ x : ℝ ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      singularSawtooth x = sawtoothBase x
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ (1 : ℝ) by
      simp [ae_iff, measure_singleton]] with x hx
    intro hxI
    have hxlt : x < 1 := lt_of_le_of_ne hxI.2 hx
    rw [singularSawtooth, Int.fract_eq_self.mpr ⟨hxI.1.le, hxlt⟩]
  exact congrFun (fourierCoeffOn_congr_ae (show (0 : ℝ) < 1 by norm_num) heq) n

/-- Zero mode: the integral over the fundamental period vanishes exactly. -/
lemma periodicKernel_singularSawtooth_zero :
    periodicKernel singularSawtooth 0 = 0 := by
  rw [periodicKernel_singularSawtooth_eq_base, periodicKernel_eq_exp_integral]
  norm_num only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  let F : ℝ → ℂ := fun y => ((Real.pi * (y - y ^ 2) : ℝ) : ℂ) * Complex.I
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (sawtoothBase x) x := by
    intro x _
    have h := ((hasDerivAt_id x).sub ((hasDerivAt_id x).pow 2)).const_mul Real.pi
    have hr : HasDerivAt (fun y : ℝ => Real.pi * (y - y ^ 2))
        (Real.pi * (1 - 2 * x)) x := by
      simpa [id_eq, pow_two] using h
    change HasDerivAt F (sawtoothBase x) x
    simpa only [F, sawtoothBase, map_mul, map_sub, map_one, map_ofNat] using
      hr.ofReal_comp.mul_const Complex.I
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (continuous_sawtoothBase.intervalIntegrable 0 1)
  change (∫ x in (0 : ℝ)..1, sawtoothBase x) = 0
  rw [hi]
  simp [F]

/-- Every nonzero normalized Fourier coefficient of the singular sawtooth is
exactly `1/n`; the singular boundary jump supplies the entire value. -/
lemma periodicKernel_singularSawtooth_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    periodicKernel singularSawtooth n = (n : ℂ)⁻¹ := by
  rw [periodicKernel_singularSawtooth_eq_base]
  unfold periodicKernel
  have h := fourierCoeffOn_of_hasDerivAt (show (0 : ℝ) < 1 by norm_num) hn
    (fun x _ => hasDerivAt_sawtoothBase x)
    (continuous_const.intervalIntegrable 0 1)
  rw [h]
  change _ = (n : ℂ)⁻¹
  have hc : fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (fun _ : ℝ => sawtoothSlope) n = 0 := by
    exact periodicKernel_const hn
  rw [hc]
  norm_num [sawtoothBase]
  field_simp
  rw [Complex.I_sq]
  ring

/-- The exact complex reciprocal-kernel identification, including zero. -/
lemma periodicKernel_singularSawtooth (n : ℤ) :
    periodicKernel singularSawtooth n = (reciprocalKernel n : ℂ) := by
  by_cases hn : n = 0
  · subst n
    simp [periodicKernel_singularSawtooth_zero]
  · rw [periodicKernel_singularSawtooth_of_ne_zero hn, reciprocalKernel_of_ne_zero hn]
    simp

/-- The real algebraic form of the reciprocal cancellation estimate. -/
lemma abs_inv_sub_inv_le {R S : ℝ} (hR : R ≠ 0) (hRS : R - S ≠ 0)
    (h : 2 * |S| ≤ |R|) :
    |(R - S)⁻¹ - R⁻¹| ≤ 2 * |S| * (R ^ 2)⁻¹ := by
  have hRpos : 0 < |R| := abs_pos.mpr hR
  have hRSpos : 0 < |R - S| := abs_pos.mpr hRS
  have htriangle : |R| - |S| ≤ |R - S| :=
    abs_sub_abs_le_abs_sub R S
  have hlarge : |R| / 2 ≤ |R - S| := by linarith
  have hprod : |R| ^ 2 / 2 ≤ |R - S| * |R| := by
    have hmul := mul_nonneg (sub_nonneg.mpr hlarge) (abs_nonneg R)
    nlinarith
  have hid : (R - S)⁻¹ - R⁻¹ = S / ((R - S) * R) := by
    field_simp
    <;> ring
  rw [hid, abs_div, abs_mul]
  calc
    |S| / (|R - S| * |R|) ≤ |S| / (|R| ^ 2 / 2) :=
      div_le_div_of_nonneg_left (abs_nonneg S) (by positivity) hprod
    _ = 2 * |S| * (R ^ 2)⁻¹ := by
      rw [sq_abs]
      field_simp
      <;> ring

/-- The Hörmander tail of the genuine reciprocal kernel, with the range
`2 |s| ≤ |r|` expressed using natural absolute values. -/
def hoermanderTail (s r : ℤ) : ℝ :=
  if 2 * s.natAbs ≤ r.natAbs then |reciprocalKernel (r - s) - reciprocalKernel r| else 0

lemma hoermanderTail_nonneg (s r : ℤ) : 0 ≤ hoermanderTail s r := by
  rw [hoermanderTail]
  split_ifs <;> positivity

/-- Pointwise domination by the two-sided quadratic tail. -/
lemma hoermanderTail_le (s r : ℤ) :
    hoermanderTail s r ≤ 2 * (s.natAbs : ℝ) * intQuadraticTail (2 * s.natAbs) r := by
  rw [hoermanderTail, intQuadraticTail]
  split_ifs with h
  · by_cases hs : s = 0
    · subst s
      simp [reciprocalKernel]
    have hr : r ≠ 0 := by
      intro hr
      subst r
      simp only [Int.natAbs_zero] at h
      have : 0 < s.natAbs := Int.natAbs_pos.mpr hs
      omega
    have hrs : r - s ≠ 0 := by
      intro hrs
      have heq : r = s := sub_eq_zero.mp hrs
      subst r
      have : 0 < s.natAbs := Int.natAbs_pos.mpr hs
      omega
    have hint : 2 * |s| ≤ |r| := by
      have hh : (2 : ℤ) * (s.natAbs : ℤ) ≤ (r.natAbs : ℤ) := by exact_mod_cast h
      simpa using hh
    have hreal : 2 * |(s : ℝ)| ≤ |(r : ℝ)| := by exact_mod_cast hint
    have hr' : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr
    have hrs' : (r : ℝ) - (s : ℝ) ≠ 0 := by
      exact_mod_cast hrs
    rw [reciprocalKernel_of_ne_zero hrs, reciprocalKernel_of_ne_zero hr]
    rw [Int.cast_sub]
    calc
      |((r : ℝ) - (s : ℝ))⁻¹ - (r : ℝ)⁻¹| ≤
          2 * |(s : ℝ)| * ((r : ℝ) ^ 2)⁻¹ :=
        abs_inv_sub_inv_le hr' hrs' hreal
      _ = 2 * (s.natAbs : ℝ) * ((r : ℝ) ^ 2)⁻¹ := by simp
  · simp

lemma summable_hoermanderTail (s : ℤ) : Summable (hoermanderTail s) := by
  apply Summable.of_norm_bounded
    ((summable_intQuadraticTail (2 * s.natAbs)).mul_left (2 * (s.natAbs : ℝ)))
  intro r
  rw [Real.norm_of_nonneg (hoermanderTail_nonneg s r)]
  exact hoermanderTail_le s r

/-- **Uniform integral Hörmander estimate for the reciprocal kernel.**
This is Amri--Kerfaf's condition (2.7) for `K(r) = 1/r`, with the harmless
value `K(0) = 0`.  No absolute summability of the kernel is assumed. -/
lemma tsum_hoermanderTail_le_aux {s : ℤ} (hs : s ≠ 0) :
    (∑' r, hoermanderTail s r) ≤ 4 := by
  let N := 2 * s.natAbs
  have hN : 2 ≤ N := by
    dsimp [N]
    have : 1 ≤ s.natAbs := Int.natAbs_pos.mpr hs
    omega
  have hNden : (s.natAbs : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
    dsimp [N]
    have hs1 : 1 ≤ s.natAbs := Int.natAbs_pos.mpr hs
    have hn : s.natAbs ≤ N - 1 := by omega
    exact_mod_cast hn
  have htail := tsum_intQuadraticTail_le hN
  calc
    ∑' r, hoermanderTail s r ≤
        ∑' r, 2 * (s.natAbs : ℝ) * intQuadraticTail N r := by
      exact (summable_hoermanderTail s).tsum_le_tsum
        (fun r => hoermanderTail_le s r)
        ((summable_intQuadraticTail N).mul_left _)
    _ = 2 * (s.natAbs : ℝ) * ∑' r, intQuadraticTail N r := by
      rw [tsum_mul_left]
    _ ≤ 2 * (s.natAbs : ℝ) * (2 * ((N - 1 : ℕ) : ℝ)⁻¹) := by
      exact mul_le_mul_of_nonneg_left htail (by positivity)
    _ ≤ 4 := by
      have hkpos : 0 < (s.natAbs : ℝ) := by
        exact_mod_cast Int.natAbs_pos.mpr hs
      have hdpos : 0 < ((N - 1 : ℕ) : ℝ) := by
        have : 0 < N - 1 := by omega
        exact_mod_cast this
      have hinv : ((N - 1 : ℕ) : ℝ)⁻¹ ≤ (s.natAbs : ℝ)⁻¹ :=
        (inv_le_inv₀ hdpos hkpos).mpr hNden
      calc
        2 * (s.natAbs : ℝ) * (2 * ((N - 1 : ℕ) : ℝ)⁻¹) ≤
            2 * (s.natAbs : ℝ) * (2 * (s.natAbs : ℝ)⁻¹) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinv (by norm_num)) (by positivity)
        _ = 4 := by field_simp; norm_num

lemma tsum_hoermanderTail_le (s : ℤ) : (∑' r, hoermanderTail s r) ≤ 4 := by
  by_cases hs : s = 0
  · subst s
    have hzero : hoermanderTail 0 = 0 := by
      funext r
      simp [hoermanderTail]
    rw [hzero]
    simp
  · exact tsum_hoermanderTail_le_aux hs

/-- The amplitude, regularity, derivative witnesses, and punctured Mikhlin
bounds for the singular sawtooth.  This is exactly the `d = 1`, second-order
input scope of Amri--Kerfaf Theorem 2.8; it is not a claim of its `ℓᵖ`
conclusion. -/
theorem singularSawtooth_mikhlin_hypotheses :
    Function.Periodic singularSawtooth 1 ∧
    (∀ x, ‖singularSawtooth x‖ ≤ Real.pi) ∧
    ContDiffOn ℝ 2 singularSawtooth OffLattice ∧
    (∀ x, OffLattice x → HasDerivAt singularSawtooth sawtoothSlope x) ∧
    (∀ x, HasDerivAt (fun _ : ℝ => sawtoothSlope) 0 x) ∧
    (∀ x ∈ Set.Ioo (-(2 : ℝ)⁻¹) (2 : ℝ)⁻¹, x ≠ 0 →
      ‖sawtoothSlope‖ ≤ Real.pi * |x|⁻¹ ∧
      ‖(0 : ℂ)‖ ≤ Real.pi * |x|⁻¹ ^ 2) := by
  refine ⟨periodic_singularSawtooth, norm_singularSawtooth_le,
    contDiffOn_singularSawtooth, (fun x hx => hasDerivAt_singularSawtooth (x := x) hx),
    hasDerivAt_sawtoothSlope, ?_⟩
  intro x hx hx0
  have habs : |x| ≤ (2 : ℝ)⁻¹ := by
    rw [abs_le]
    exact ⟨hx.1.le, hx.2.le⟩
  exact ⟨norm_sawtoothSlope_le hx0 habs, norm_second_derivative_sawtooth_le x⟩

/-- The set of summation sites in the integral Hörmander condition. -/
def hoermanderSites (s : ℤ) : Set ℤ := {r | 2 * s.natAbs ≤ r.natAbs}

/-- **Restricted-sum Hörmander condition (2.7)**, exactly for convolution by
`reciprocalKernel`. -/
theorem tsum_reciprocalKernel_hoermander (s : ℤ) :
    (∑' r : hoermanderSites s,
      |reciprocalKernel ((r : ℤ) - s) - reciprocalKernel r|) ≤ 4 := by
  let f : ℤ → ℝ := fun z => |reciprocalKernel (z - s) - reciprocalKernel z|
  have hi : (hoermanderSites s).indicator f = hoermanderTail s := by
    funext r
    simp only [Set.indicator, hoermanderSites, Set.mem_setOf_eq, hoermanderTail, f]
  change (∑' r : hoermanderSites s, f r) ≤ 4
  calc
    (∑' r : hoermanderSites s, f r) = ∑' z : ℤ, (hoermanderSites s).indicator f z :=
      tsum_subtype (hoermanderSites s) f
    _ = ∑' z : ℤ, hoermanderTail s z := by rw [hi]
    _ ≤ 4 := tsum_hoermanderTail_le s

#print axioms DiscreteMikhlin.singularSawtooth_mikhlin_hypotheses
#print axioms DiscreteMikhlin.periodicKernel_singularSawtooth
#print axioms DiscreteMikhlin.summable_hoermanderTail
#print axioms DiscreteMikhlin.tsum_hoermanderTail_le
#print axioms DiscreteMikhlin.tsum_reciprocalKernel_hoermander

end

end DiscreteMikhlin
