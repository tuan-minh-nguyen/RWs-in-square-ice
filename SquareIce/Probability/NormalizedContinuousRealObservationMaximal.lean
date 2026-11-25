/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

The discrete L2 maximal argument below was independently re-elaborated from
TauCetiProject/TauCeti PR35836 at commit
66e2293210855c0689c971f78fe4637a9a34eca3 (Apache-2.0).
-/
import SquareIce.Probability.NormalizedContinuousTimeMaximal
import SquareIce.Probability.FiniteGridPredictableVariationConvergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Order.PartialSups

set_option maxHeartbeats 1000000

/-!
# Continuous-time L2 maximal control of a real corrected observation

A real continuous-linear observation of the normalized corrected square-ice
window is a martingale for the shifted joint natural filtration.  A
trajectorial finite-prefix argument gives Doob's L2 bound with constant four.
Nested dyadic grids and right-continuity then pass to the genuine supremum
over every shifted time in `[0,T]`.

This is an integrated second-moment estimate for one real observation.  It is
not a predictable bracket, modulus estimate, tightness theorem or FCLT input
whose other hypotheses have been discharged.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.ContinuousRealObservationMaximal

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.ContinuousTimeMaximal
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

/-- The norm of a martingale is a submartingale (private pinned-toolchain
version of the external source mechanism). -/
private lemma submartingale_norm_of_martingale
    {Ω ι E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝒢 : Filtration ι m0} {X : ι → Ω → E} (hX : Martingale X 𝒢 μ) :
    Submartingale (fun t z => ‖X t z‖) 𝒢 μ := by
  refine ⟨fun t => (hX.stronglyAdapted t).norm, fun s t hst => ?_,
    fun t => (hX.integrable t).norm⟩
  filter_upwards [hX.condExp_ae_eq hst, norm_condExp_le (m := 𝒢 s) (X t)] with z he hle
  simpa only [he] using hle

/-- An adapted nonnegative position preserves a submartingale expectation
comparison. -/
private lemma integral_mul_le_of_submartingale
    {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
    {𝒢 : Filtration ι m0} {Y : ι → Ω → ℝ} [SigmaFiniteFiltration μ 𝒢]
    (hY : Submartingale Y 𝒢 μ) {i j : ι} (hij : i ≤ j) {a : Ω → ℝ}
    (ha : StronglyMeasurable[𝒢 i] a) (hpos : 0 ≤ᵐ[μ] a)
    (hi : Integrable (a * Y i) μ) (hj : Integrable (a * Y j) μ) :
    ∫ z, a z * Y i z ∂μ ≤ ∫ z, a z * Y j z ∂μ := by
  have he := condExp_mul_of_stronglyMeasurable_left ha hj (hY.integrable j)
  calc
    _ ≤ ∫ z, (a * μ[Y j | 𝒢 i]) z ∂μ := by
      apply integral_mono_ae hi (integrable_condExp.congr he)
      filter_upwards [hpos, hY.ae_le_condExp hij] with z hp hle
      exact mul_le_mul_of_nonneg_left hle hp
    _ = ∫ z, μ[a * Y j | 𝒢 i] z ∂μ := integral_congr_ae he.symm
    _ = _ := integral_condExp (𝒢.le i)

/-- A nonnegative earlier value of a submartingale inherits Lp control from a
later value. -/
private lemma memLp_of_le_of_submartingale
    {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
    {𝒢 : Filtration ι m0} {Y : ι → Ω → ℝ}
    (hY : Submartingale Y 𝒢 μ) {i j : ι} (hij : i ≤ j)
    (hpos : 0 ≤ᵐ[μ] Y i) {p : ℝ≥0∞} (hp : 1 ≤ p) (hj : MemLp (Y j) p μ) :
    MemLp (Y i) p μ := by
  apply (MemLp.condExp (m := 𝒢 i) hp hj).mono'
    ((hY.stronglyAdapted i).mono (𝒢.le i)).aestronglyMeasurable
  filter_upwards [hpos, hY.ae_le_condExp hij] with z hposz hz
  simpa only [Real.norm_eq_abs, abs_of_nonneg hposz] using hz

/-- Pathwise summation by parts for the running maximum. -/
private lemma sq_partialSups_le_four_mul_sq_sub_sum (x : ℕ → ℝ) (n : ℕ) :
    partialSups x n ^ 2 ≤ 4 * x n ^ 2 -
      4 * ∑ k ∈ range n, partialSups x k * (x (k + 1) - x k) := by
  have h (n : ℕ) : partialSups x n ^ 2 ≤ 2 * x n * partialSups x n -
      2 * ∑ k ∈ range n, partialSups x k * (x (k + 1) - x k) := by
    induction n with
    | zero => simp only [partialSups_zero, range_zero, sum_empty]; nlinarith [sq_nonneg (x 0)]
    | succ n ih =>
      have hmax := partialSups_succ x n
      simp only [Order.succ_eq_add_one] at hmax
      rw [sum_range_succ, hmax]
      rcases le_total (x (n + 1)) (partialSups x n) with hle | hle
      · rw [sup_eq_left.mpr hle]
        nlinarith
      · rw [sup_eq_right.mpr hle]
        nlinarith [sq_nonneg (x (n + 1) - partialSups x n)]
  nlinarith [h n, sq_nonneg (partialSups x n - 2 * x n)]

/-- Discrete Doob L2 bound; only the terminal value needs an L2 hypothesis. -/
private lemma integral_sq_partialSups_le_of_submartingale
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : Filtration ℕ m0} {f : ℕ → Ω → ℝ}
    (hf : Submartingale f 𝒢 μ) (hpos : ∀ k, 0 ≤ᵐ[μ] f k)
    (n : ℕ) (hn : MemLp (f n) 2 μ) :
    ∫ z, (partialSups f n z) ^ 2 ∂μ ≤ 4 * ∫ z, (f n z) ^ 2 ∂μ := by
  have hL2 (k : ℕ) (hk : k ≤ n) : MemLp (f k) 2 μ :=
    memLp_of_le_of_submartingale hf hk (hpos k) (by norm_num) hn
  have hM (k : ℕ) (hk : k ≤ n) : MemLp (partialSups f k) 2 μ := by
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (p := fun g => MemLp g 2 μ)
      (fun _ ha _ hb => ha.sup hb) (fun j hj => hL2 j ((mem_Iic.mp hj).trans hk))
  have hMa (k : ℕ) : StronglyMeasurable[𝒢 k] (partialSups f k) := by
    let : MeasurableSpace Ω := 𝒢 k
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (fun _ ha _ hb => ha.sup hb)
      (fun j hj => (hf.stronglyAdapted j).mono (𝒢.mono (mem_Iic.mp hj)))
  have hG (k : ℕ) (hk : k < n) :
      Integrable (fun z => partialSups f k z * (f (k + 1) z - f k z)) μ :=
    (hM k (by omega)).integrable_mul ((hL2 _ (by omega)).sub (hL2 _ (by omega)))
  have hGpos (k : ℕ) (hk : k < n) :
      0 ≤ ∫ z, partialSups f k z * (f (k + 1) z - f k z) ∂μ := by
    have hle := integral_mul_le_of_submartingale hf (Nat.le_succ k) (hMa k)
      ((hpos k).mono fun z hp => hp.trans (le_partialSups f k z))
      ((hM k (by omega)).integrable_mul (hL2 k (by omega)))
      ((hM k (by omega)).integrable_mul (hL2 (k + 1) (by omega)))
    simp_rw [mul_sub]
    have hprod (j : ℕ) (hj : j ≤ n) :
        Integrable (fun z => partialSups f k z * f j z) μ := by
      simpa only [Pi.mul_def] using (hM k (by omega)).integrable_mul (hL2 j hj)
    rw [integral_sub (hprod (k + 1) (by omega)) (hprod k (by omega))]
    linarith
  have hsum : Integrable (fun z => ∑ k ∈ range n,
      partialSups f k z * (f (k + 1) z - f k z)) μ :=
    integrable_finsetSum _ fun k hk => hG k (mem_range.mp hk)
  have hsumpos : 0 ≤ ∫ z, ∑ k ∈ range n,
      partialSups f k z * (f (k + 1) z - f k z) ∂μ := by
    rw [integral_finsetSum _ fun k hk => hG k (mem_range.mp hk)]
    exact sum_nonneg fun k hk => hGpos k (mem_range.mp hk)
  have hbound := integral_mono (hM n le_rfl).integrable_sq
    (((hL2 n le_rfl).integrable_sq.const_mul 4).sub (hsum.const_mul 4))
    (fun z => by simpa only [Pi.partialSups_apply, Pi.sub_apply] using
      sq_partialSups_le_four_mul_sq_sub_sum (fun k => f k z) n)
  simp only [Pi.sub_apply] at hbound
  rw [integral_sub ((hL2 n le_rfl).integrable_sq.const_mul 4) (hsum.const_mul 4),
    integral_const_mul, integral_const_mul] at hbound
  linarith

/-- Shifted real observation of the actual normalized corrected increment. -/
private noncomputable def shiftedRealObservation
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s t : ℝ≥0) (z : QuenchedSpace) : ℝ :=
  a⁻¹ • L (realizedCorrectedVectorIncrement F ω start s (s + t) z i)

/-- The joint natural filtration, reindexed by the shifted time `s+t`. -/
private def shiftedObservationFiltration
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace QuenchedSpace) where
  seq t := jointCorrectedNaturalFiltration F ω start (s + t)
  mono' _ _ htu := (jointCorrectedNaturalFiltration F ω start).mono
    (add_le_add_right htu s)
  le' t := (jointCorrectedNaturalFiltration F ω start).le (s + t)

/-- The shifted real observation is a martingale on its literal shifted joint
natural filtration. -/
private lemma martingale_shiftedRealObservation
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Martingale (shiftedRealObservation a L i F ω start s)
      (shiftedObservationFiltration F ω start s) (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let N := shiftedObservationFiltration F ω start s
  let V := realizedCorrectedVectorProcess F ω start
  have hV : Martingale (fun t z => V (s + t) z) N P := by
    refine ⟨fun t => stronglyAdapted_realizedCorrectedVectorProcess_joint F ω start (s + t),
      fun t u htu => ?_⟩
    exact (martingale_realizedCorrectedVectorProcess_jointNatural F ω start).condExp_ae_eq
      (add_le_add_right htu s)
  have hstrong (t : ℝ≥0) : StronglyMeasurable[N t] (V s) := by
    have hle : jointCorrectedNaturalFiltration F ω start s ≤ N t := by
      change jointCorrectedNaturalFiltration F ω start s ≤
        jointCorrectedNaturalFiltration F ω start (s + t)
      exact (jointCorrectedNaturalFiltration F ω start).mono (by simp)
    exact (stronglyAdapted_realizedCorrectedVectorProcess_joint F ω start s).mono hle
  have hInt : Integrable (V s) P :=
    (memLp_realizedCorrectedVectorProcess_two F ω start s).integrable one_le_two
  have hbase : Martingale (fun _t z => V s z) N P := by
    refine ⟨hstrong, fun t u _htu => ?_⟩
    exact Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (N.le t) (hstrong t) hInt)
  have hW : Martingale (fun t z => V (s + t) z - V s z) N P := hV.sub hbase
  let E : EuclideanSpace ℂ Axis →L[ℝ] ℝ :=
    L.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℂ) i)
  have hcoord : Martingale (fun t z => E (V (s + t) z - V s z)) N P := by
    constructor
    · intro t
      exact E.continuous.comp_stronglyMeasurable (hW.stronglyAdapted t)
    · intro t u htu
      have hc := E.comp_condExp_comm (μ := P) (m := N t) (hW.integrable u)
      change P[fun z => E (V (s + u) z - V s z) | N t] =ᵐ[P]
        fun z => E (V (s + t) z - V s z)
      filter_upwards [hc, hW.condExp_ae_eq htu] with z hz hzt
      change E (P[fun z => V (s + u) z - V s z | N t] z) =
        P[fun z => E (V (s + u) z - V s z) | N t] z at hz
      rw [← hz, hzt]
  have heq : shiftedRealObservation a L i F ω start s =
      a⁻¹ • (fun t z => E (V (s + t) z - V s z)) := by
    funext t z
    simp [shiftedRealObservation, E, V, realizedCorrectedVectorIncrement]
  rw [heq]
  exact hcoord.smul a⁻¹

/-- Terminal (indeed every fixed-time) real observations have a second
moment, by the actual coordinate estimate. -/
private lemma memLp_shiftedRealObservation_two
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s t : ℝ≥0) :
    MemLp (shiftedRealObservation a L i F ω start s t) 2
      (independentQuenchedLaw ω start) := by
  have h := (memLp_realizedCorrectedIncrement_two i F ω start s (s + t)).const_smul a⁻¹
  change MemLp (fun z => a⁻¹ •
    realizedCorrectedVectorIncrement F ω start s (s + t) z i) 2
      (independentQuenchedLaw ω start) at h
  change MemLp (fun z => a⁻¹ • L
    (realizedCorrectedVectorIncrement F ω start s (s + t) z i)) 2
      (independentQuenchedLaw ω start)
  have heq : (fun z => a⁻¹ • L
      (realizedCorrectedVectorIncrement F ω start s (s + t) z i)) =
      (fun z => L (a⁻¹ •
        realizedCorrectedVectorIncrement F ω start s (s + t) z i)) := by
    funext z
    rw [map_smul]
  rw [heq]
  apply MemLp.of_le (h.const_smul ‖L‖)
    (L.continuous.comp_aestronglyMeasurable h.1)
  filter_upwards with z
  change ‖L (a⁻¹ • realizedCorrectedVectorIncrement F ω start s (s + t) z i)‖ ≤
    ‖(‖L‖ • (a⁻¹ • realizedCorrectedVectorIncrement F ω start s (s + t) z i))‖
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg L)]
  exact L.le_opNorm _

/-- Every sample path of the shifted observation is right-continuous. -/
private lemma continuousWithinAt_shiftedRealObservation_Ioi
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s : ℝ≥0)
    (z : QuenchedSpace) (t : ℝ≥0) :
    ContinuousWithinAt (fun u => shiftedRealObservation a L i F ω start s u z)
      (Set.Ioi t) t := by
  have hp := continuousWithinAt_realizedCorrectedVectorProcess_Ioi F ω start z (s + t)
  have hshift : ContinuousWithinAt
      (fun u : ℝ≥0 => realizedCorrectedVectorProcess F ω start (s + u) z)
      (Set.Ioi t) t := by
    exact hp.comp (continuousWithinAt_const.add continuousWithinAt_id)
      (fun u hu => add_lt_add_right hu s)
  have hD : ContinuousWithinAt (fun u : ℝ≥0 =>
      realizedCorrectedVectorIncrement F ω start s (s + u) z) (Set.Ioi t) t := by
    exact hshift.sub continuousWithinAt_const
  have hcoord := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℂ) i).continuous.continuousAt.comp_continuousWithinAt hD
  have hreal := L.continuous.continuousAt.comp_continuousWithinAt hcoord
  change ContinuousWithinAt (fun u => a⁻¹ • L
    (realizedCorrectedVectorIncrement F ω start s (s + u) z i)) (Set.Ioi t) t
  exact hreal.const_smul a⁻¹

/-- The squared finite running maximum is the finite supremum used in the
ENNReal monotone-convergence argument. -/
private lemma ofReal_sq_partialSups_eq_iSup_range
    {Ω : Type*} (f : ℕ → Ω → ℝ) (n : ℕ) (z : Ω) :
    ENNReal.ofReal (partialSups f n z) ^ 2 =
      ⨆ k ∈ range (n + 1), ENNReal.ofReal (f k z) ^ 2 := by
  apply le_antisymm
  · obtain ⟨k, hk, hkEq⟩ := exists_partialSups_eq (fun k => f k z) n
    have heq : partialSups f n z = f k z := by
      simpa only [Pi.partialSups_apply] using hkEq
    rw [heq]
    exact le_iSup₂_of_le k (mem_range.mpr (Nat.lt_succ_of_le hk)) le_rfl
  · refine iSup₂_le fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact pow_le_pow_left'
      (ENNReal.ofReal_le_ofReal (le_partialSups_of_le f hkn z)) 2

/-- Squared running maximum over the level-`n` dyadic partition of `[0,T]`. -/
private noncomputable def shiftedDyadicGridMaxSq
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s T : ℝ≥0) (n : ℕ) (z : QuenchedSpace) :
    ℝ≥0∞ :=
  ⨆ k ∈ range (2 ^ n + 1), ENNReal.ofReal
    ‖shiftedRealObservation a L i F ω start s (dyadicGridTime 0 T n k) z‖ ^ 2

/-- The finite dyadic grid already has the terminal-L2 estimate. -/
private lemma lintegral_shiftedDyadicGridMaxSq_le
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s T : ℝ≥0) (n : ℕ) :
    (∫⁻ z, shiftedDyadicGridMaxSq a L i F ω start s T n z
      ∂independentQuenchedLaw ω start) ≤
      4 * ENNReal.ofReal (∫ z, (shiftedRealObservation a L i F ω start s T z) ^ 2
        ∂independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let N := shiftedObservationFiltration F ω start s
  let X := shiftedRealObservation a L i F ω start s
  let τ : ℕ → ℝ≥0 := dyadicGridTime 0 T n
  have hτ : Monotone τ := monotone_dyadicGridTime 0 T n
  have hX : Martingale X N P := martingale_shiftedRealObservation a L i F ω start s
  have hsample : Martingale (fun k z => X (τ k) z) (timeGridFiltration τ hτ N) P :=
    martingale_timeGrid hτ hX
  let f : ℕ → QuenchedSpace → ℝ := fun k z => ‖X (τ k) z‖
  have hsub : Submartingale f (timeGridFiltration τ hτ N) P :=
    submartingale_norm_of_martingale hsample
  have hτT : τ (2 ^ n) = T := by
    exact dyadicGridTime_terminal (by simp) n
  have hn : MemLp (f (2 ^ n)) 2 P := by
    dsimp only [f]
    rw [hτT]
    exact (memLp_shiftedRealObservation_two a L i F ω start s T).norm
  have hL2 (k : ℕ) (hk : k ≤ 2 ^ n) : MemLp (f k) 2 P :=
    memLp_of_le_of_submartingale hsub hk (.of_forall fun z => norm_nonneg _)
      (by norm_num) hn
  have hmax : MemLp (partialSups f (2 ^ n)) 2 P := by
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (p := fun g => MemLp g 2 P)
      (fun _ ha _ hb => ha.sup hb) (fun k hk => hL2 k (mem_Iic.mp hk))
  have hbound := integral_sq_partialSups_le_of_submartingale hsub
    (fun k => .of_forall fun z => norm_nonneg _) (2 ^ n) hn
  have hbound' : (∫ z, (partialSups f (2 ^ n) z) ^ 2 ∂P) ≤
      4 * ∫ z, (X T z) ^ 2 ∂P := by
    calc
      _ ≤ 4 * ∫ z, ‖X (τ (2 ^ n)) z‖ ^ 2 ∂P := hbound
      _ = _ := by rw [hτT]; simp only [Real.norm_eq_abs, sq_abs]
  have hmax_nonneg (z : QuenchedSpace) : 0 ≤ partialSups f (2 ^ n) z :=
    (norm_nonneg (X (τ 0) z)).trans (le_partialSups_of_le f (by simp) z)
  calc
    (∫⁻ z, shiftedDyadicGridMaxSq a L i F ω start s T n z ∂P) =
        ∫⁻ z, ENNReal.ofReal (partialSups f (2 ^ n) z) ^ 2 ∂P := by
      apply lintegral_congr
      intro z
      exact (ofReal_sq_partialSups_eq_iSup_range f (2 ^ n) z).symm
    _ = ∫⁻ z, ENNReal.ofReal ((partialSups f (2 ^ n) z) ^ 2) ∂P := by
      apply lintegral_congr
      intro z
      exact (ENNReal.ofReal_pow (hmax_nonneg z) 2).symm
    _ = ENNReal.ofReal (∫ z, (partialSups f (2 ^ n) z) ^ 2 ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hmax.integrable_sq
        (.of_forall fun z => sq_nonneg _)).symm
    _ ≤ 4 * ENNReal.ofReal (∫ z, (X T z) ^ 2 ∂P) := by
      have hle := ENNReal.ofReal_le_ofReal hbound'
      simpa only [ENNReal.ofReal_mul
        (by positivity : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat] using hle

/-- Refinement of the dyadic grid increases the running maximum. -/
private lemma monotone_shiftedDyadicGridMaxSq
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s T : ℝ≥0) :
    Monotone (shiftedDyadicGridMaxSq a L i F ω start s T) := by
  apply monotone_nat_of_le_succ
  intro n z
  dsimp only [shiftedDyadicGridMaxSq]
  refine iSup₂_le fun k hk => ?_
  have hkn : k ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hknext : 2 * k ∈ range (2 ^ (n + 1) + 1) := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_iff.mpr
    rw [pow_succ]
    omega
  refine le_iSup₂_of_le (2 * k) hknext ?_
  rw [dyadicGridTime_refine]

/-- Right-continuity identifies the nested dyadic limit with the literal
supremum over every shifted time in the horizon. -/
private lemma iSup_shiftedDyadicGridMaxSq
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s T : ℝ≥0) (z : QuenchedSpace) :
    (⨆ n, shiftedDyadicGridMaxSq a L i F ω start s T n z) =
      ⨆ t ≤ T, ENNReal.ofReal ‖shiftedRealObservation a L i F ω start s t z‖ ^ 2 := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    dsimp only [shiftedDyadicGridMaxSq]
    refine iSup₂_le fun k hk => ?_
    have hkn : k ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkT : dyadicGridTime 0 T n k ≤ T := by
      calc
        _ ≤ dyadicGridTime 0 T n (2 ^ n) := monotone_dyadicGridTime 0 T n hkn
        _ = T := dyadicGridTime_terminal (by simp) n
    exact le_iSup₂_of_le (dyadicGridTime 0 T n k) hkT le_rfl
  · refine iSup₂_le fun t htT => ?_
    refine le_of_forall_lt fun b hb => ?_
    rcases eq_or_lt_of_le htT with heq | ht
    · rw [heq] at hb
      apply hb.trans_le
      have hterminal : dyadicGridTime 0 T 0 1 = T := by
        simpa using dyadicGridTime_terminal (s := 0) (t := T) (by simp) 0
      have hvalue : ENNReal.ofReal ‖shiftedRealObservation a L i F ω start s T z‖ ^ 2 =
          ENNReal.ofReal ‖shiftedRealObservation a L i F ω start s
            (dyadicGridTime 0 T 0 1) z‖ ^ 2 :=
        congrArg (fun u : ℝ≥0 => ENNReal.ofReal
          ‖shiftedRealObservation a L i F ω start s u z‖ ^ 2) hterminal.symm
      exact hvalue.le.trans (le_iSup_of_le 0 (le_iSup₂_of_le 1 (by simp) le_rfl))
    · have hc : Tendsto (fun u => ENNReal.ofReal
          ‖shiftedRealObservation a L i F ω start s u z‖ ^ 2) (𝓝[>] t)
          (𝓝 (ENNReal.ofReal ‖shiftedRealObservation a L i F ω start s t z‖ ^ 2)) :=
        ENNReal.Tendsto.pow (ENNReal.tendsto_ofReal
          (continuousWithinAt_shiftedRealObservation_Ioi a L i F ω start s z t).norm)
      have hevent : {u | b < ENNReal.ofReal
          ‖shiftedRealObservation a L i F ω start s u z‖ ^ 2} ∈ 𝓝[>] t :=
        hc (Ioi_mem_nhds hb)
      obtain ⟨c, htc, hc⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ht).1 hevent
      obtain ⟨n, k, hk, htk, hkT, hkc⟩ := exists_dyadicGridTime_between
        (s := 0) (u := t) (t := T) (b := c) (by simp) ht htc
      have hbk : b < ENNReal.ofReal ‖shiftedRealObservation a L i F ω start s
          (dyadicGridTime 0 T n k) z‖ ^ 2 := hc ⟨htk, hkc⟩
      exact hbk.trans_le (le_iSup_of_le n (le_iSup₂_of_le k
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) le_rfl))

/-- **Continuous-time Doob L2 bound for the actual corrected real observation.**
For every real amplitude `a`, real continuous linear observation `L`, axis,
environment and starting point, the expected squared supremum over the whole
shifted interval `[0,T]` is at most four times the terminal second moment. -/
theorem lintegral_iSup_ofReal_norm_sq_normalizedCorrectedRealObservation_le
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s T : ℝ≥0) :
    (∫⁻ z, ⨆ t ≤ T, ENNReal.ofReal ‖a⁻¹ • L
        (realizedCorrectedVectorIncrement F ω start s (s + t) z i)‖ ^ 2
      ∂independentQuenchedLaw ω start) ≤
      4 * ENNReal.ofReal (∫ z, (a⁻¹ • L
        (realizedCorrectedVectorIncrement F ω start s (s + T) z i)) ^ 2
        ∂independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let X := shiftedRealObservation a L i F ω start s
  let M := shiftedDyadicGridMaxSq a L i F ω start s T
  have hmeas (n : ℕ) : Measurable (M n) := by
    dsimp only [M, shiftedDyadicGridMaxSq]
    apply Measurable.biSup (↑(Finset.range (2 ^ n + 1)) : Set ℕ) (Finset.countable_toSet _)
    intro k _hk
    exact (((martingale_shiftedRealObservation a L i F ω start s).stronglyAdapted
      (dyadicGridTime 0 T n k)).mono
        ((shiftedObservationFiltration F ω start s).le _)).measurable.norm.ennreal_ofReal.pow_const 2
  calc
    (∫⁻ z, ⨆ t ≤ T, ENNReal.ofReal ‖a⁻¹ • L
        (realizedCorrectedVectorIncrement F ω start s (s + t) z i)‖ ^ 2 ∂P) =
        ∫⁻ z, ⨆ n, M n z ∂P := by
      apply lintegral_congr
      intro z
      exact (iSup_shiftedDyadicGridMaxSq a L i F ω start s T z).symm
    _ = ⨆ n, ∫⁻ z, M n z ∂P := by
      exact lintegral_iSup hmeas (monotone_shiftedDyadicGridMaxSq a L i F ω start s T)
    _ ≤ 4 * ENNReal.ofReal (∫ z, (a⁻¹ • L
        (realizedCorrectedVectorIncrement F ω start s (s + T) z i)) ^ 2 ∂P) := by
      exact iSup_le fun n => lintegral_shiftedDyadicGridMaxSq_le a L i F ω start s T n

end

end SquareIce.FullPlaneWalk.ContinuousRealObservationMaximal
