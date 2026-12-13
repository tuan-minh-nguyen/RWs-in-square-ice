import SquareIce.Analysis.Occupation.ActualPhaseCurrent
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-!
# The scalar massive occupation on the actual phase-augmented path

The divergence part of the qlow8 path estimate is already proved in
`O2ActualPhaseCurrent`.  This file supplies the complementary scalar term.
Nonnegative occupations are first identified exactly for bounded observables
and then extended by one simultaneous monotone cap on the path and on the
stationary law.  Thus the final statement is valid for the actual unbounded
`L⁸` corrector, not merely for a bounded replacement.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.Analysis.O2ActualScalarOccupation

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments

noncomputable section

/-- The common cap used on both sides of the annealed occupation identity. -/
private def cap {α : Type*} (Φ : α → ℝ) (n : ℕ) (a : α) : ℝ := min (Φ a) n

private lemma measurable_cap {α : Type*} [MeasurableSpace α] {Φ : α → ℝ}
    (hΦ : Measurable Φ) (n : ℕ) : Measurable (cap Φ n) := hΦ.min measurable_const

private lemma cap_nonneg {α : Type*} {Φ : α → ℝ} (hΦ : ∀ a, 0 ≤ Φ a)
    (n : ℕ) (a : α) : 0 ≤ cap Φ n a :=
  le_min (hΦ a) (Nat.cast_nonneg n)

private lemma norm_cap_le {α : Type*} {Φ : α → ℝ} (hΦ : ∀ a, 0 ≤ Φ a)
    (n : ℕ) (a : α) : ‖cap Φ n a‖ ≤ (n : ℝ) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (cap_nonneg hΦ n a)]
  exact min_le_right _ _

private lemma cap_mono {α : Type*} (Φ : α → ℝ) :
    Monotone (fun n => cap Φ n) := by
  intro n m hnm a
  exact min_le_min le_rfl (Nat.cast_le.mpr hnm)

private lemma tendsto_cap {α : Type*} (Φ : α → ℝ) (a : α) :
    Tendsto (fun n => cap Φ n a) atTop (𝓝 (Φ a)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (Φ a)
  apply tendsto_atTop_of_eventually_const (i₀ := N)
  intro n hn
  exact min_eq_left (hN.trans (Nat.cast_le.mpr hn))

private lemma qfbCurrentOccupation_nonneg {U : Rect}
    {Φ : Environment × GridOffset U → ℝ} (hΦ : ∀ a, 0 ≤ Φ a)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ)
    (z : QuenchedSpace) : 0 ≤ qfbCurrentOccupation U Φ a start T z := by
  unfold qfbCurrentOccupation
  exact integral_nonneg fun u => hΦ _

private lemma qfbCurrentOccupation_mono {U : Rect}
    {Φ Ψ : Environment × GridOffset U → ℝ} (h : ∀ a, Φ a ≤ Ψ a)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ)
    (z : QuenchedSpace) :
    qfbCurrentOccupation U Φ a start T z ≤ qfbCurrentOccupation U Ψ a start T z := by
  unfold qfbCurrentOccupation
  exact integral_mono (integrableOn_qfbCurrentOccupand U Φ a start z)
    (integrableOn_qfbCurrentOccupand U Ψ a start z) (fun u => h _)

/-- Exact annealed occupation for a bounded nonnegative observable.  This is
only the bootstrap statement for the unbounded theorem below. -/
private lemma lintegral_qfbCurrentOccupation_ofReal_annealed_of_bounded
    (D : StationaryModel) (U : Rect) (Φ : Environment × GridOffset U → ℝ)
    (hΦ : Measurable Φ) (hΦ0 : ∀ a, 0 ≤ Φ a) {B : ℝ}
    (hB : ∀ a, ‖Φ a‖ ≤ B) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
      ENNReal.ofReal (qfbCurrentOccupation U Φ q.1 start T q.2)
      ∂tiledAugmentedQuenchedLaw D U start) =
      ENNReal.ofReal T * ∫⁻ a, ENNReal.ofReal (Φ a) ∂jointLaw D U := by
  let Φc : Environment × GridOffset U → ℂ := fun a => (Φ a : ℂ)
  have hΦc : Measurable Φc := Complex.measurable_ofReal.comp hΦ
  have hBc : ∀ a, ‖Φc a‖ ≤ B := by
    intro a
    simpa only [Φc, Complex.norm_real] using hB a
  have heq := integral_qfbForwardBracketOccupation_annealed D U Φ hΦ hB start hT
  rw [tiledAnnealedOccupation_eq D U Φc hΦc hBc start T] at heq
  have hreal : (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      qfbCurrentOccupation U Φ q.1 start T q.2 ∂tiledAugmentedQuenchedLaw D U start) =
      T * ∫ a, Φ a ∂jointLaw D U := by
    simpa [Φc, RCLike.real_smul_eq_coe_mul, integral_complex_ofReal,
      Complex.mul_re] using heq
  have hOm : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbCurrentOccupation U Φ q.1 start T q.2) :=
    measurable_qfbCurrentOccupation Φ hΦ start hT
  have hOi : Integrable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbCurrentOccupation U Φ q.1 start T q.2)
      (tiledAugmentedQuenchedLaw D U start) := by
    apply Integrable.of_bound hOm.aestronglyMeasurable (B * max T 0)
    exact ae_of_all _ fun q => norm_qfbCurrentOccupation_le Φ q.1 start T q.2 hB
  have hΦi : Integrable Φ (jointLaw D U) :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  calc
    _ = ENNReal.ofReal (∫ q : (Environment × GridOffset U) × QuenchedSpace,
        qfbCurrentOccupation U Φ q.1 start T q.2
        ∂tiledAugmentedQuenchedLaw D U start) :=
      (ofReal_integral_eq_lintegral_ofReal hOi
        (ae_of_all _ fun q => qfbCurrentOccupation_nonneg hΦ0 q.1 start T q.2)).symm
    _ = ENNReal.ofReal (T * ∫ a, Φ a ∂jointLaw D U) := congrArg ENNReal.ofReal hreal
    _ = ENNReal.ofReal T * ENNReal.ofReal (∫ a, Φ a ∂jointLaw D U) :=
      ENNReal.ofReal_mul hT
    _ = _ := by rw [ofReal_integral_eq_lintegral_ofReal hΦi (ae_of_all _ hΦ0)]

/-- The capped path occupations converge on every original clock/choice path. -/
private lemma tendsto_ofReal_qfbCurrentOccupation_cap
    {U : Rect} (Φ : Environment × GridOffset U → ℝ) (hΦ0 : ∀ a, 0 ≤ Φ a)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ)
    (z : QuenchedSpace) :
    Tendsto (fun n => ENNReal.ofReal (qfbCurrentOccupation U (cap Φ n) a start T z))
      atTop (𝓝 (ENNReal.ofReal (qfbCurrentOccupation U Φ a start T z))) := by
  let path : ℝ → Environment × GridOffset U := fun u =>
    tiledClockSkeletonState U a start ((realizedJumpClock z.1).count u, z.2)
  let ν := volume.restrict (Set.Ioc 0 T)
  have hint (n : ℕ) : Integrable (fun u => cap Φ n (path u)) ν :=
    integrableOn_qfbCurrentOccupand U (cap Φ n) a start z
  have hlim : Tendsto (fun n => ∫⁻ u, ENNReal.ofReal (cap Φ n (path u)) ∂ν) atTop
      (𝓝 (∫⁻ u, ENNReal.ofReal (Φ (path u)) ∂ν)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n
      exact (hint n).1.aemeasurable.ennreal_ofReal
    · exact ae_of_all _ fun u n m hnm =>
        ENNReal.ofReal_le_ofReal (cap_mono Φ hnm (path u))
    · exact ae_of_all _ fun u =>
        (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_cap Φ (path u))
  have hleft (n : ℕ) : ENNReal.ofReal (∫ u, cap Φ n (path u) ∂ν) =
      ∫⁻ u, ENNReal.ofReal (cap Φ n (path u)) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal (hint n)
      (ae_of_all _ fun u => cap_nonneg hΦ0 n (path u))
  have hright : ENNReal.ofReal (∫ u, Φ (path u) ∂ν) =
      ∫⁻ u, ENNReal.ofReal (Φ (path u)) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal
      (integrableOn_qfbCurrentOccupand U Φ a start z)
      (ae_of_all _ fun u => hΦ0 (path u))
  simp_rw [← hleft] at hlim
  rw [← hright] at hlim
  exact hlim

/-- **Unbounded nonnegative annealed occupation.**  Both sides use the actual
path and the actual stationary augmented law.  No bounded-observable premise
survives the monotone-cap argument. -/
theorem lintegral_qfbCurrentOccupation_ofReal_annealed
    (D : StationaryModel) (U : Rect) (Φ : Environment × GridOffset U → ℝ)
    (hΦ : Measurable Φ) (hΦ0 : ∀ a, 0 ≤ Φ a)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
      ENNReal.ofReal (qfbCurrentOccupation U Φ q.1 start T q.2)
      ∂tiledAugmentedQuenchedLaw D U start) =
      ENNReal.ofReal T * ∫⁻ a, ENNReal.ofReal (Φ a) ∂jointLaw D U := by
  have hleft : Tendsto (fun n => ∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
      ENNReal.ofReal (qfbCurrentOccupation U (cap Φ n) q.1 start T q.2)
      ∂tiledAugmentedQuenchedLaw D U start) atTop
      (𝓝 (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
        ENNReal.ofReal (qfbCurrentOccupation U Φ q.1 start T q.2)
        ∂tiledAugmentedQuenchedLaw D U start)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n
      exact (ENNReal.measurable_ofReal.comp
        (measurable_qfbCurrentOccupation (cap Φ n) (measurable_cap hΦ n) start hT)).aemeasurable
    · exact ae_of_all _ fun q n m hnm => ENNReal.ofReal_le_ofReal
        (qfbCurrentOccupation_mono (cap_mono Φ hnm) q.1 start T q.2)
    · exact ae_of_all _ fun q =>
        tendsto_ofReal_qfbCurrentOccupation_cap Φ hΦ0 q.1 start T q.2
  have hbase : Tendsto (fun n => ∫⁻ a, ENNReal.ofReal (cap Φ n a) ∂jointLaw D U)
      atTop (𝓝 (∫⁻ a, ENNReal.ofReal (Φ a) ∂jointLaw D U)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n
      exact (ENNReal.measurable_ofReal.comp (measurable_cap hΦ n)).aemeasurable
    · exact ae_of_all _ fun a n m hnm =>
        ENNReal.ofReal_le_ofReal (cap_mono Φ hnm a)
    · exact ae_of_all _ fun a =>
        (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_cap Φ a)
  have heq (n : ℕ) := lintegral_qfbCurrentOccupation_ofReal_annealed_of_bounded
    D U (cap Φ n) (measurable_cap hΦ n) (cap_nonneg hΦ0 n)
    (norm_cap_le hΦ0 n) start hT
  simp_rw [heq] at hleft
  exact tendsto_nhds_unique hleft
    (ENNReal.Tendsto.const_mul hbase (Or.inr ENNReal.ofReal_ne_top))

/-- Jensen on the literal `(0,t]` occupation window.  The finite-window mass
contributes exactly `t^7`; no terminal-time or bounded-current estimate is used. -/
private lemma qfbCurrentOccupation_pow_eight_le {U : Rect}
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {t : ℝ} (ht : 0 ≤ t)
    (z : QuenchedSpace) :
    qfbCurrentOccupation U Φ a start t z ^ 8 ≤
      t ^ 7 * qfbCurrentOccupation U (fun a => Φ a ^ 8) a start t z := by
  by_cases ht0 : t = 0
  · subst t
    simp [qfbCurrentOccupation]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let path : ℝ → Environment × GridOffset U := fun u =>
    tiledClockSkeletonState U a start ((realizedJumpClock z.1).count u, z.2)
  let ν := volume.restrict (Set.Ioc 0 t)
  have hν0 : ν Set.univ ≠ 0 := by
    simp [ν, Real.volume_Ioc, ENNReal.ofReal_eq_zero]
    exact htpos
  let _ : NeZero ν := ⟨Measure.measure_univ_ne_zero.mp hν0⟩
  have hfi : Integrable (fun u => Φ (path u)) ν :=
    integrableOn_qfbCurrentOccupand U Φ a start z
  have hgi : Integrable (fun u => Φ (path u) ^ 8) ν :=
    integrableOn_qfbCurrentOccupand U (fun a => Φ a ^ 8) a start z
  have hj : (⨍ u, Φ (path u) ∂ν) ^ 8 ≤ ⨍ u, Φ (path u) ^ 8 ∂ν :=
    (Even.convexOn_pow (𝕜 := ℝ) (n := 8) ⟨4, rfl⟩).map_average_le (continuousOn_pow 8)
      isClosed_univ (ae_of_all _ fun u => Set.mem_univ _) hfi hgi
  have hreal : ν.real Set.univ = t := by
    simp [ν, Real.volume_real_Ioc_of_le ht]
  rw [average_eq, average_eq, hreal] at hj
  simp only [smul_eq_mul] at hj
  have hm := mul_le_mul_of_nonneg_left hj (pow_nonneg ht 8)
  have hfactor : t ^ 8 * (t⁻¹ * ∫ u, Φ (path u) ∂ν) ^ 8 =
      (∫ u, Φ (path u) ∂ν) ^ 8 := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, one_mul]
  have htime : t ^ 8 * t⁻¹ = t ^ 7 := by
    rw [show 8 = 7 + 1 by norm_num, pow_succ, mul_assoc, mul_inv_cancel₀ ht0, mul_one]
  change (∫ u, Φ (path u) ∂ν) ^ 8 ≤ t ^ 7 * ∫ u, Φ (path u) ^ 8 ∂ν
  calc
    _ = t ^ 8 * (t⁻¹ * ∫ u, Φ (path u) ∂ν) ^ 8 := hfactor.symm
    _ ≤ t ^ 8 * (t⁻¹ * ∫ u, Φ (path u) ^ 8 ∂ν) := hm
    _ = _ := by rw [← mul_assoc, htime]

private lemma qfbCurrentOccupation_pow_eight_le_of_mem_Icc {U : Rect}
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {t T : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) (z : QuenchedSpace) :
    qfbCurrentOccupation U Φ a start t z ^ 8 ≤
      T ^ 7 * qfbCurrentOccupation U (fun a => Φ a ^ 8) a start T z := by
  have htime : qfbCurrentOccupation U (fun a => Φ a ^ 8) a start t z ≤
      qfbCurrentOccupation U (fun a => Φ a ^ 8) a start T z := by
    unfold qfbCurrentOccupation
    exact setIntegral_mono_set (integrableOn_qfbCurrentOccupand U (fun a => Φ a ^ 8)
      a start z) (ae_of_all _ fun u => by positivity)
      (Set.Ioc_subset_Ioc_right ht.2).eventuallyLE
  calc
    _ ≤ t ^ 7 * qfbCurrentOccupation U (fun a => Φ a ^ 8) a start t z :=
      qfbCurrentOccupation_pow_eight_le Φ a start ht.1 z
    _ ≤ t ^ 7 * qfbCurrentOccupation U (fun a => Φ a ^ 8) a start T z :=
      mul_le_mul_of_nonneg_left htime (pow_nonneg ht.1 7)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 7)
      (qfbCurrentOccupation_nonneg (fun a => by positivity) a start T z)

/-- The whole-horizon eighth-power scalar occupation bound on the original
annealed square-ice path. -/
theorem lintegral_iSup_qfbCurrentOccupation_pow_eight_le
    (D : StationaryModel) (U : Rect) (Φ : Environment × GridOffset U → ℝ)
    (hΦ : Measurable Φ) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
      ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
        (qfbCurrentOccupation U Φ q.1 start t.val q.2 ^ 8)
      ∂tiledAugmentedQuenchedLaw D U start) ≤
      ENNReal.ofReal (T ^ 8) * ∫⁻ a, ENNReal.ofReal (Φ a ^ 8) ∂jointLaw D U := by
  have hpow : Measurable (fun a => Φ a ^ 8) := hΦ.pow_const 8
  calc
    _ ≤ ∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
        ENNReal.ofReal (T ^ 7 * qfbCurrentOccupation U (fun a => Φ a ^ 8)
          q.1 start T q.2) ∂tiledAugmentedQuenchedLaw D U start := by
      apply lintegral_mono
      intro q
      exact iSup_le fun t => ENNReal.ofReal_le_ofReal
        (qfbCurrentOccupation_pow_eight_le_of_mem_Icc Φ q.1 start t.property q.2)
    _ = ENNReal.ofReal (T ^ 7) * ∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
        ENNReal.ofReal (qfbCurrentOccupation U (fun a => Φ a ^ 8) q.1 start T q.2)
        ∂tiledAugmentedQuenchedLaw D U start := by
      simp_rw [ENNReal.ofReal_mul (pow_nonneg hT 7)]
      rw [lintegral_const_mul]
      exact ENNReal.measurable_ofReal.comp (measurable_qfbCurrentOccupation _ hpow start hT)
    _ = ENNReal.ofReal (T ^ 7) * (ENNReal.ofReal T *
        ∫⁻ a, ENNReal.ofReal (Φ a ^ 8) ∂jointLaw D U) := by
      rw [lintegral_qfbCurrentOccupation_ofReal_annealed D U _ hpow
        (fun a => by positivity) start hT]
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hT 7), ← pow_succ]

/-- Real-moment form of the whole-horizon scalar estimate. -/
theorem lintegral_iSup_qfbCurrentOccupation_pow_eight_le_of_integrable
    (D : StationaryModel) (U : Rect) (Φ : Environment × GridOffset U → ℝ)
    (hΦ : Measurable Φ) (hI : Integrable (fun a => Φ a ^ 8) (jointLaw D U))
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
      ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
        (qfbCurrentOccupation U Φ q.1 start t.val q.2 ^ 8)
      ∂tiledAugmentedQuenchedLaw D U start) ≤
      ENNReal.ofReal (T ^ 8 * ∫ a, Φ a ^ 8 ∂jointLaw D U) := by
  calc
    _ ≤ ENNReal.ofReal (T ^ 8) * ∫⁻ a, ENNReal.ofReal (Φ a ^ 8) ∂jointLaw D U :=
      lintegral_iSup_qfbCurrentOccupation_pow_eight_le D U Φ hΦ start hT
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hI
        (ae_of_all _ fun a => by positivity), ← ENNReal.ofReal_mul (pow_nonneg hT 8)]

/-- The real part of the common measurable representative used by the actual
phase-augmented scalar and current components. -/
def phaseScalarRep (D : StationaryModel) (w : Lp ℂ 8 (law D)) : Ω → ℝ := fun x =>
  (O2ActualPhaseCurrent.potentialRep D w x).re

private theorem ae_phaseScalarRep (D : StationaryModel) (w : Lp ℂ 8 (law D)) :
    (fun x => (w x).re) =ᵐ[law D] phaseScalarRep D w := by
  have h : (w : Ω → ℂ) =ᵐ[law D] (Lp.aestronglyMeasurable w).aemeasurable.mk w :=
    (Lp.aestronglyMeasurable w).aemeasurable.ae_eq_mk
  filter_upwards [h] with x hx
  simpa only [phaseScalarRep, O2ActualPhaseCurrent.potentialRep] using
    congrArg Complex.re hx

private theorem measurable_phaseScalarRep (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) : Measurable (phaseScalarRep D w) := by
  unfold phaseScalarRep O2ActualPhaseCurrent.potentialRep
  exact Complex.measurable_re.comp (Lp.aestronglyMeasurable w).aemeasurable.measurable_mk

private theorem memLp_phaseScalarRep (D : StationaryModel) (w : Lp ℂ 8 (law D)) :
    MemLp (phaseScalarRep D w) 8 (law D) := by
  have hcomplex : MemLp ((Lp.aestronglyMeasurable w).aemeasurable.mk w) 8 (law D) :=
    (memLp_congr_ae (Lp.aestronglyMeasurable w).aemeasurable.ae_eq_mk).mp (Lp.memLp w)
  unfold phaseScalarRep O2ActualPhaseCurrent.potentialRep
  exact hcomplex.re

/-- The literal massive scalar observable `T⁻¹ w` on the same phase offset
state used by the accepted divergence-current client. -/
def massivePhaseScalar (D : StationaryModel) (w : Lp ℂ 8 (law D)) (T : ℝ)
    (a : Environment × GridOffset phaseRect) : ℝ :=
  T⁻¹ * phaseScalarRep D w (phaseStateOfOffset a)

private theorem measurable_massivePhaseScalar (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (T : ℝ) : Measurable (massivePhaseScalar D w T) :=
  measurable_const.mul ((measurable_phaseScalarRep D w).comp
    (measurePreserving_phaseStateOfOffset D).measurable)

private theorem memLp_massivePhaseScalar (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (T : ℝ) : MemLp (massivePhaseScalar D w T) 8
      (jointLaw D phaseRect) := by
  exact ((memLp_phaseScalarRep D w).comp_measurePreserving
    (measurePreserving_phaseStateOfOffset D)).const_mul T⁻¹

private theorem integral_massivePhaseScalar_eight (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (T : ℝ) :
    (∫ a, massivePhaseScalar D w T a ^ 8 ∂jointLaw D phaseRect) =
      (T⁻¹) ^ 8 * ∫ x, phaseScalarRep D w x ^ 8 ∂law D := by
  have htransport :
      (∫ a, phaseScalarRep D w (phaseStateOfOffset a) ^ 8 ∂jointLaw D phaseRect) =
        ∫ x, phaseScalarRep D w x ^ 8 ∂law D := by
    have hm := integral_map (μ := jointLaw D phaseRect)
      (measurePreserving_phaseStateOfOffset D).measurable.aemeasurable
      (f := fun x => phaseScalarRep D w x ^ 8)
      (((measurable_phaseScalarRep D w).pow_const 8).aestronglyMeasurable)
    rw [(measurePreserving_phaseStateOfOffset D).map_eq] at hm
    exact hm.symm
  unfold massivePhaseScalar
  simp_rw [mul_pow]
  rw [integral_const_mul, htransport]

/-- **Actual qlow8 scalar massive occupation.**  The supremum is over the
whole horizon and the observable is literally `T⁻¹` times the real part of the
same phase-augmented `L⁸` corrector.  The `T⁸` time-window factor and the
`(T⁻¹)⁸` mass factor cancel exactly. -/
theorem massivePhaseScalar_occupation_eighth_moment_le
    (D : StationaryModel) (w : Lp ℂ 8 (law D)) (start : Lattice)
    {T : ℝ} (hT : 0 < T) :
    (∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
      ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
        (qfbCurrentOccupation phaseRect (massivePhaseScalar D w T)
          q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
      ENNReal.ofReal (∫ x, phaseScalarRep D w x ^ 8 ∂law D) := by
  have h := lintegral_iSup_qfbCurrentOccupation_pow_eight_le_of_integrable
    D phaseRect (massivePhaseScalar D w T) (measurable_massivePhaseScalar D w T)
    (O2DiscreteEighthMoment.integrable_eighth_power (memLp_massivePhaseScalar D w T))
    start hT.le
  rw [integral_massivePhaseScalar_eight] at h
  have hcancel : T ^ 8 * (T⁻¹) ^ 8 = (1 : ℝ) := by
    rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hT), one_pow]
  rw [← mul_assoc, hcancel, one_mul] at h
  exact h

/-- The unit-constant form used when the scalar piece is combined with the
accepted `C * T⁴` divergence budget. -/
theorem exists_phaseScalar_occupation_eighth_moment_le (D : StationaryModel) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Lp ℂ 8 (law D))
      (start : Lattice) (T : ℝ), 1 ≤ T →
      (∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
        ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
          (qfbCurrentOccupation phaseRect (massivePhaseScalar D w T)
            q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
      ENNReal.ofReal (C * ∫ x, phaseScalarRep D w x ^ 8 ∂law D) := by
  refine ⟨1, zero_le_one, fun w start T hT => ?_⟩
  simpa only [one_mul] using massivePhaseScalar_occupation_eighth_moment_le
    D w start (lt_of_lt_of_le zero_lt_one hT)

end

end SquareIce.Analysis.O2ActualScalarOccupation
