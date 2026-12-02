/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalBackwardEndpointChannel

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Two-sided stopped range of the original backward endpoint channels

The positive and negative running suprema are estimated separately by Doob's
L2 inequality.  On the exact reversed finite prefix this controls original
arrival-left oscillation with one stopped-bracket budget of coefficient eight.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalBackwardStoppedRange

noncomputable section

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

/-- The two-sided positive-part running envelope of a real process.  Every
absolute increment through time `N` is bounded by this envelope. -/
def twoSidedRunningEnvelope {Ω : Type*} (M : ℕ → Ω → ℝ) (N : ℕ) (z : Ω) : ℝ :=
  partialSups (fun k z => (M k z)⁺) N z +
    partialSups (fun k z => (-M k z)⁺) N z

/-- The envelope is nonnegative. -/
theorem twoSidedRunningEnvelope_nonneg {Ω : Type*} (M : ℕ → Ω → ℝ) (N : ℕ) (z : Ω) :
    0 ≤ twoSidedRunningEnvelope M N z := by
  apply add_nonneg
  · exact (posPart_nonneg (M 0 z)).trans (Pi.le_def.mp
      (le_partialSups_of_le (fun k z => (M k z)⁺) (Nat.zero_le N)) z)
  · exact (posPart_nonneg (-M 0 z)).trans (Pi.le_def.mp
      (le_partialSups_of_le (fun k z => (-M k z)⁺) (Nat.zero_le N)) z)

/-- Monotonicity of the two-sided envelope in its cutoff. -/
theorem twoSidedRunningEnvelope_mono {Ω : Type*} (M : ℕ → Ω → ℝ)
    {N K : ℕ} (hNK : N ≤ K) (z : Ω) :
    twoSidedRunningEnvelope M N z ≤ twoSidedRunningEnvelope M K z := by
  exact add_le_add
    (Pi.le_def.mp (partialSups_monotone (fun k z => (M k z)⁺) hNK) z)
    (Pi.le_def.mp (partialSups_monotone (fun k z => (-M k z)⁺) hNK) z)

/-- The envelope is square-integrable when every process value is. -/
theorem memLp_twoSidedRunningEnvelope {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {M : ℕ → Ω → ℝ}
    (hM2 : ∀ k, MemLp (M k) 2 μ) (N : ℕ) :
    MemLp (fun z => twoSidedRunningEnvelope M N z) 2 μ := by
  let Pf : ℕ → Ω → ℝ := (fun k z => (M k z)⁺)
  let Qf : ℕ → Ω → ℝ := (fun k z => (-M k z)⁺)
  have hPf2 (k : ℕ) : MemLp (Pf k) 2 μ := (hM2 k).sup (memLp_const 0)
  have hQf2 (k : ℕ) : MemLp (Qf k) 2 μ := (hM2 k).neg.sup (memLp_const 0)
  have hP2 : MemLp (partialSups Pf N) 2 μ := by
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (p := fun g => MemLp g 2 μ)
      (fun _ ha _ hb => ha.sup hb) (fun k _ => hPf2 k)
  have hQ2 : MemLp (partialSups Qf N) 2 μ := by
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (p := fun g => MemLp g 2 μ)
      (fun _ ha _ hb => ha.sup hb) (fun k _ => hQf2 k)
  exact hP2.add hQ2

/-- Only values through `N` enter the envelope. -/
theorem twoSidedRunningEnvelope_congr {Ω : Type*} {M X : ℕ → Ω → ℝ}
    (N : ℕ) (z : Ω) (h : ∀ k ≤ N, M k z = X k z) :
    twoSidedRunningEnvelope M N z = twoSidedRunningEnvelope X N z := by
  unfold twoSidedRunningEnvelope
  congr 1
  · rw [partialSups_eq_sup'_range, partialSups_eq_sup'_range,
      Finset.sup'_apply, Finset.sup'_apply]
    refine Finset.sup'_congr (α := ℝ) (s := Finset.range (N + 1))
      (f := fun k => (M k z)⁺) (g := fun k => (X k z)⁺)
      Finset.nonempty_range_add_one rfl ?_
    intro k hk
    rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  · rw [partialSups_eq_sup'_range, partialSups_eq_sup'_range,
      Finset.sup'_apply, Finset.sup'_apply]
    refine Finset.sup'_congr (α := ℝ) (s := Finset.range (N + 1))
      (f := fun k => (-M k z)⁺) (g := fun k => (-X k z)⁺)
      Finset.nonempty_range_add_one rfl ?_
    intro k hk
    rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Two envelopes agree across different sample spaces when all values through
`N` agree at the two specified sample points. -/
theorem twoSidedRunningEnvelope_congr₂ {Ω Ξ : Type*}
    {M : ℕ → Ω → ℝ} {X : ℕ → Ξ → ℝ}
    (N : ℕ) (z : Ω) (w : Ξ) (h : ∀ k ≤ N, M k z = X k w) :
    twoSidedRunningEnvelope M N z = twoSidedRunningEnvelope X N w := by
  unfold twoSidedRunningEnvelope
  congr 1
  · rw [partialSups_eq_sup'_range, partialSups_eq_sup'_range,
      Finset.sup'_apply, Finset.sup'_apply]
    refine Finset.sup'_congr (α := ℝ) (s := Finset.range (N + 1))
      (f := fun k => (M k z)⁺) (g := fun k => (X k w)⁺)
      Finset.nonempty_range_add_one rfl ?_
    intro k hk
    rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  · rw [partialSups_eq_sup'_range, partialSups_eq_sup'_range,
      Finset.sup'_apply, Finset.sup'_apply]
    refine Finset.sup'_congr (α := ℝ) (s := Finset.range (N + 1))
      (f := fun k => (-M k z)⁺) (g := fun k => (-X k w)⁺)
      Finset.nonempty_range_add_one rfl ?_
    intro k hk
    rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Every squared increment is controlled by the two-sided envelope. -/
theorem sq_sub_le_twoSidedRunningEnvelope {Ω : Type*} (M : ℕ → Ω → ℝ)
    {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N) (z : Ω) :
    (M m z - M n z) ^ 2 ≤ twoSidedRunningEnvelope M N z ^ 2 := by
  let P := partialSups (fun k z => (M k z)⁺) N z
  let Q := partialSups (fun k z => (-M k z)⁺) N z
  have hPm : (M m z)⁺ ≤ P := by
    simpa only [P] using Pi.le_def.mp
      (le_partialSups_of_le (fun k z => (M k z)⁺) hm) z
  have hPn : (M n z)⁺ ≤ P := by
    simpa only [P] using Pi.le_def.mp
      (le_partialSups_of_le (fun k z => (M k z)⁺) hn) z
  have hQm : (-M m z)⁺ ≤ Q := by
    simpa only [Q] using Pi.le_def.mp
      (le_partialSups_of_le (fun k z => (-M k z)⁺) hm) z
  have hQn : (-M n z)⁺ ≤ Q := by
    simpa only [Q] using Pi.le_def.mp
      (le_partialSups_of_le (fun k z => (-M k z)⁺) hn) z
  have hP0 : 0 ≤ P := le_trans (by positivity) hPm
  have hQ0 : 0 ≤ Q := le_trans (by positivity) hQm
  have hdiff : |M m z - M n z| ≤ P + Q := by
    rw [abs_le]
    constructor <;> dsimp only [P, Q] at *
    · linarith [le_posPart (M n z), le_posPart (-M m z)]
    · linarith [le_posPart (M m z), le_posPart (-M n z)]
  change (M m z - M n z) ^ 2 ≤ (P + Q) ^ 2
  rw [← sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (add_nonneg hP0 hQ0)).2 hdiff

/-- Discrete L2 Doob control of the two-sided envelope, with the sharp sum
`4 + 4` of the two one-sided constants. -/
theorem integral_twoSidedRunningEnvelope_sq_le_eight_of_martingale
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
    (hM : Martingale M 𝒢 μ) (hM2 : ∀ k, MemLp (M k) 2 μ) (N : ℕ) :
    (∫ z, twoSidedRunningEnvelope M N z ^ 2 ∂μ) ≤
      8 * ∫ z, (M N z) ^ 2 ∂μ := by
  let Pf : ℕ → Ω → ℝ := (fun k z => (M k z)⁺)
  let Qf : ℕ → Ω → ℝ := (fun k z => (-M k z)⁺)
  have hPf : Submartingale Pf 𝒢 μ := hM.submartingale.pos
  have hQf : Submartingale Qf 𝒢 μ := hM.neg.submartingale.pos
  have hPf0 (k : ℕ) : 0 ≤ᵐ[μ] Pf k := Eventually.of_forall (fun z => by positivity)
  have hQf0 (k : ℕ) : 0 ≤ᵐ[μ] Qf k := Eventually.of_forall (fun z => by positivity)
  have hPf2 (k : ℕ) : MemLp (Pf k) 2 μ := (hM2 k).sup (memLp_const 0)
  have hQf2 (k : ℕ) : MemLp (Qf k) 2 μ := (hM2 k).neg.sup (memLp_const 0)
  have hPbound := integral_sq_partialSups_le_of_submartingale hPf hPf0 N (hPf2 N)
  have hQbound := integral_sq_partialSups_le_of_submartingale hQf hQf0 N (hQf2 N)
  have hterminal : (∫ z, (Pf N z) ^ 2 ∂μ) + (∫ z, (Qf N z) ^ 2 ∂μ) =
      ∫ z, (M N z) ^ 2 ∂μ := by
    rw [← integral_add (hPf2 N).integrable_sq (hQf2 N).integrable_sq]
    apply integral_congr_ae
    filter_upwards [] with z
    dsimp only [Pf, Qf]
    rcases le_total 0 (M N z) with hz | hz
    · rw [posPart_eq_self.2 hz, posPart_eq_zero.2 (neg_nonpos.mpr hz)]
      ring
    · rw [posPart_eq_zero.2 hz, posPart_eq_self.2 (neg_nonneg.mpr hz)]
      ring
  have hP2 : MemLp (partialSups Pf N) 2 μ := by
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (p := fun g => MemLp g 2 μ)
      (fun _ ha _ hb => ha.sup hb) (fun k _ => hPf2 k)
  have hQ2 : MemLp (partialSups Qf N) 2 μ := by
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (p := fun g => MemLp g 2 μ)
      (fun _ ha _ hb => ha.sup hb) (fun k _ => hQf2 k)
  have hpoint (z : Ω) : twoSidedRunningEnvelope M N z ^ 2 ≤
      2 * (partialSups Pf N z) ^ 2 + 2 * (partialSups Qf N z) ^ 2 := by
    dsimp only [twoSidedRunningEnvelope, Pf, Qf]
    nlinarith [sq_nonneg (partialSups Pf N z - partialSups Qf N z)]
  calc
    (∫ z, twoSidedRunningEnvelope M N z ^ 2 ∂μ) ≤
        ∫ z, (2 * (partialSups Pf N z) ^ 2 + 2 * (partialSups Qf N z) ^ 2) ∂μ := by
      apply integral_mono (hP2.add hQ2).integrable_sq
        (((hP2.integrable_sq.const_mul 2).add (hQ2.integrable_sq.const_mul 2)))
      exact hpoint
    _ = 2 * (∫ z, (partialSups Pf N z) ^ 2 ∂μ) +
        2 * (∫ z, (partialSups Qf N z) ^ 2 ∂μ) := by
      rw [integral_add (hP2.integrable_sq.const_mul 2) (hQ2.integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ 2 * (4 * ∫ z, (Pf N z) ^ 2 ∂μ) +
        2 * (4 * ∫ z, (Qf N z) ^ 2 ∂μ) := by gcongr
    _ ≤ 8 * ∫ z, (M N z) ^ 2 ∂μ := by
      have heq : 2 * (4 * ∫ z, (Pf N z) ^ 2 ∂μ) +
          2 * (4 * ∫ z, (Qf N z) ^ 2 ∂μ) = 8 * ∫ z, (M N z) ^ 2 ∂μ := by
        calc
          _ = 8 * ((∫ z, (Pf N z) ^ 2 ∂μ) + ∫ z, (Qf N z) ^ 2 ∂μ) := by ring
          _ = 8 * ∫ z, (M N z) ^ 2 ∂μ := by rw [hterminal]
      exact heq.le

end
end SquareIce.Probability.OriginalBackwardStoppedRange


namespace SquareIce.Probability.OriginalBackwardStoppedRange

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2ActualBracketMaximal
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal
open SquareIce.Analysis.O2ForwardRealTimeGridMaximal
open SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal
open SquareIce.Probability.OriginalBackwardStoppedInterval
open SquareIce.Probability.OriginalBackwardStoppedLaw

/-- Uncapped two-sided envelope through the real horizon's first completed
arrival on the adjoint fibre. -/
def qfbAdjointStoppedTwoSidedSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (z : QuenchedSpace) : ℝ≥0∞ :=
  ⨆ N, ENNReal.ofReal ((twoSidedRunningEnvelope
    (qfbBackwardStoppedRawProcess V a start (firstArrivalAfter (T : ℝ))) N z) ^ 2)

/-- The capped stopped two-sided envelope has bracket coefficient eight. -/
theorem integral_qfbBackwardStoppedTwoSidedSq_le_eight_terminalBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) (N : ℕ) :
    (∫ z, (twoSidedRunningEnvelope
        (qfbBackwardStoppedRawProcess V a start (firstArrivalAfter (T : ℝ))) N z) ^ 2
      ∂qfbAdjointClockSkeletonLaw U a start) ≤
    8 * ∫ z, qfbBackwardTerminalBracket U V a start
      (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a start := by
  let P := qfbAdjointClockSkeletonLaw U a start
  let τ := firstArrivalAfter (T : ℝ)
  let W := qfbReverseCurrent V
  let b := qfbJointReverse (U := U) a
  let M := qfbBackwardStoppedRawProcess V a start τ
  have hBabs : ∀ i c, |V i c| ≤ B := by simpa only [Real.norm_eq_abs] using hB
  have hτ : IsStoppingTime completedJumpFiltration τ :=
    isStoppingTime_firstArrivalAfter T.coe_nonneg
  have hWB : ∀ i c, ‖W i c‖ ≤ B := by
    intro i c
    exact hB i (qfbJointReverse c)
  have hlaw : dynkinQuenchedClockSkeletonLaw b.1 start = P := by
    simpa only [P, b, qfbJointReverse] using
      (qfbAdjointClockSkeletonLaw_eq_dynkin_reverse U a start).symm
  have hM : Martingale M completedJumpFiltration P := by
    exact CompletedArrival.OptionalL2.martingale_stoppedProcess_real
      (martingale_qfbBackwardRawProcess U V hV hBabs a start) hτ
  have hM2 (r : ℕ) : MemLp (M r) 2 P := by
    exact memLp_stoppedProcess hτ (memLp_qfbBackwardRawProcess U V hV hBabs a start) r
  have hsecond : (∫ z, (M N z) ^ 2 ∂P) = ∫ z, qfbBackwardStoppedBracket V a start τ N z ∂P := by
    rw [← hlaw]
    simpa only [M, qfbBackwardStoppedRawProcess_eq_reverse,
      qfbBackwardStoppedBracket_eq_reverse] using
      (integral_qfbStoppedRawProcess_sq W hWB b start hτ N)
  have hdoob : (∫ z, twoSidedRunningEnvelope M N z ^ 2 ∂P) ≤
      8 * ∫ z, qfbBackwardStoppedBracket V a start τ N z ∂P := by
    rw [← hsecond]
    exact integral_twoSidedRunningEnvelope_sq_le_eight_of_martingale hM hM2 N
  have hbrint : Integrable (qfbBackwardStoppedBracket V a start τ N) P := by
    rw [← hlaw]
    have heq : qfbBackwardStoppedBracket V a start τ N =
        qfbStoppedBracket W b start τ N := by
      funext z
      exact qfbBackwardStoppedBracket_eq_reverse V a start τ N z
    rw [heq]
    exact integrable_qfbStoppedBracket W hWB b start hτ N
  have htermint : Integrable (qfbBackwardTerminalBracket U V a start τ) P := by
    rw [← hlaw]
    have heq : qfbBackwardTerminalBracket U V a start τ =
        qfbTerminalBracket W b start τ := by
      funext z
      exact qfbBackwardTerminalBracket_eq_reverse V a start τ z
    rw [heq]
    exact integrable_qfbBracket_firstArrivalAfter W hWB b start T
  have hbr : (∫ z, qfbBackwardStoppedBracket V a start τ N z ∂P) ≤
      ∫ z, qfbBackwardTerminalBracket U V a start τ z ∂P := by
    apply integral_mono_ae hbrint htermint
    have hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw b.1 start, τ z ≠ ⊤ := by
      exact firstArrivalAfter_ne_top_ae b.1 start T
    rw [← hlaw]
    filter_upwards [ae_qfbStoppedBracket_le_terminal W b start hfin] with z hz
    rw [qfbBackwardStoppedBracket_eq_reverse, qfbBackwardTerminalBracket_eq_reverse]
    exact hz N
  exact hdoob.trans (mul_le_mul_of_nonneg_left hbr (by norm_num))

/-- The uncapped envelope has one stopped-bracket budget of coefficient eight. -/
theorem lintegral_qfbAdjointStoppedTwoSidedSqENN_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ z, qfbAdjointStoppedTwoSidedSqENN V a start T z
      ∂qfbAdjointClockSkeletonLaw U a start) ≤
    ENNReal.ofReal (8 * ∫ z, qfbBackwardTerminalBracket U V a start
      (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a start) := by
  let P := qfbAdjointClockSkeletonLaw U a start
  let τ := firstArrivalAfter (T : ℝ)
  let F : ℕ → QuenchedSpace → ℝ≥0∞ := fun N z =>
    ENNReal.ofReal ((twoSidedRunningEnvelope
      (qfbBackwardStoppedRawProcess V a start τ) N z) ^ 2)
  have hτ : IsStoppingTime completedJumpFiltration τ :=
    isStoppingTime_firstArrivalAfter T.coe_nonneg
  have hBabs : ∀ i c, |V i c| ≤ B := by simpa only [Real.norm_eq_abs] using hB
  have hmeas (N : ℕ) : AEMeasurable (F N) P := by
    have hraw (r : ℕ) : MemLp (qfbBackwardStoppedRawProcess V a start τ r) 2 P := by
      exact memLp_stoppedProcess hτ (memLp_qfbBackwardRawProcess U V hV hBabs a start) r
    exact (memLp_twoSidedRunningEnvelope hraw N).integrable_sq.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hmono : ∀ᵐ z ∂P, Monotone (fun N => F N z) := by
    filter_upwards [] with z
    intro N K hNK
    apply ENNReal.ofReal_le_ofReal
    exact (sq_le_sq₀ (twoSidedRunningEnvelope_nonneg _ N z)
      ((twoSidedRunningEnvelope_nonneg _ N z).trans
        (twoSidedRunningEnvelope_mono _ hNK z))).2
      (twoSidedRunningEnvelope_mono _ hNK z)
  have hcap (N : ℕ) : (∫⁻ z, F N z ∂P) ≤
      ENNReal.ofReal (8 * ∫ z, qfbBackwardTerminalBracket U V a start τ z ∂P) := by
    have hraw (r : ℕ) : MemLp (qfbBackwardStoppedRawProcess V a start τ r) 2 P := by
      exact memLp_stoppedProcess hτ (memLp_qfbBackwardRawProcess U V hV hBabs a start) r
    have hi := (memLp_twoSidedRunningEnvelope hraw N).integrable_sq
    change (∫⁻ z, ENNReal.ofReal ((twoSidedRunningEnvelope
      (qfbBackwardStoppedRawProcess V a start τ) N z) ^ 2) ∂P) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun z => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (integral_qfbBackwardStoppedTwoSidedSq_le_eight_terminalBracket
        V hV hB a start T N)
  change (∫⁻ z, ⨆ N, F N z ∂P) ≤ _
  rw [lintegral_iSup' hmeas hmono]
  exact iSup_le hcap

/-- Joint measurability of a capped stopped two-sided envelope. -/
theorem measurable_uncurry_qfbBackwardStoppedTwoSidedSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ≥0) (N : ℕ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      ENNReal.ofReal ((twoSidedRunningEnvelope
        (qfbBackwardStoppedRawProcess V q.1 start (firstArrivalAfter (T : ℝ))) N q.2) ^ 2)) := by
  let τ := firstArrivalAfter (T : ℝ)
  have hstop (r : ℕ) := measurable_uncurry_qfbBackwardStoppedRawProcess V hV start T r
  have hsupP (q : (Environment × GridOffset U) × QuenchedSpace) :
      partialSups (fun r z => (qfbBackwardStoppedRawProcess V q.1 start τ r z)⁺) N q.2 =
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun r => (qfbBackwardStoppedRawProcess V q.1 start τ r q.2)⁺) := by
    rw [Pi.partialSups_apply, partialSups_eq_sup'_range]
  have hsupQ (q : (Environment × GridOffset U) × QuenchedSpace) :
      partialSups (fun r z => (-qfbBackwardStoppedRawProcess V q.1 start τ r z)⁺) N q.2 =
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun r => (-qfbBackwardStoppedRawProcess V q.1 start τ r q.2)⁺) := by
    rw [Pi.partialSups_apply, partialSups_eq_sup'_range]
  apply Measurable.ennreal_ofReal
  apply Measurable.pow_const
  unfold twoSidedRunningEnvelope
  have heq : (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      partialSups (fun r z => (qfbBackwardStoppedRawProcess V q.1 start τ r z)⁺) N q.2 +
        partialSups (fun r z => (-qfbBackwardStoppedRawProcess V q.1 start τ r z)⁺) N q.2) =
      fun q =>
        ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun r => (qfbBackwardStoppedRawProcess V q.1 start τ r q.2)⁺)) +
        ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun r => (-qfbBackwardStoppedRawProcess V q.1 start τ r q.2)⁺)) := by
    funext q
    rw [hsupP q, hsupQ q]
  rw [heq]
  exact (Finset.measurable_range_sup'' (fun r _hr => (hstop r).sup measurable_const)).add
    (Finset.measurable_range_sup'' (fun r _hr => (hstop r).neg.sup measurable_const))

/-- The uncapped stopped two-sided envelope is jointly measurable. -/
theorem measurable_uncurry_qfbAdjointStoppedTwoSidedSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ≥0) :
    Measurable (Function.uncurry fun a z => qfbAdjointStoppedTwoSidedSqENN V a start T z) := by
  unfold qfbAdjointStoppedTwoSidedSqENN
  apply Measurable.iSup
  intro N
  exact measurable_uncurry_qfbBackwardStoppedTwoSidedSqENN V hV start T N

end
end SquareIce.Probability.OriginalBackwardStoppedRange


namespace SquareIce.Probability.OriginalBackwardStoppedRange

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2ActualBracketMaximal
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal
open SquareIce.Analysis.O2ForwardRealTimeGridMaximal
open SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal
open SquareIce.Probability.OriginalBackwardStoppedInterval

/-- Squared two-sided envelope on the common finite reversed data. -/
def qfbFiniteCompletedTwoSidedSqENN {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (w : ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice))) : ℝ≥0∞ :=
  ENNReal.ofReal ((twoSidedRunningEnvelope
    (fun r w => qfbFiniteCompletedResidualOnPrefix V w r) (k + 1) w) ^ 2)

/-- Measurability on the common finite clock/state/choice data. -/
theorem measurable_qfbFiniteCompletedTwoSidedSqENN {U : Rect} {k : ℕ}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) :
    Measurable (qfbFiniteCompletedTwoSidedSqENN (k := k) V) := by
  unfold qfbFiniteCompletedTwoSidedSqENN twoSidedRunningEnvelope
  apply Measurable.ennreal_ofReal
  apply Measurable.pow_const
  apply Measurable.add
  · rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (fun _ ha _ hb => ha.sup hb)
      (fun r _hr => (measurable_qfbFiniteCompletedResidualOnPrefix V hV r).sup measurable_const)
  · rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (fun _ ha _ hb => ha.sup hb)
      (fun r _hr => (measurable_qfbFiniteCompletedResidualOnPrefix V hV r).neg.sup measurable_const)

/-- On an unchanged adjoint trajectory the finite two-sided envelope is the
backward raw-process envelope through the same completed-arrival cutoff. -/
theorem qfbFiniteCompletedTwoSidedSqENN_adjoint {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ)
    (z : QuenchedSpace) :
    qfbFiniteCompletedTwoSidedSqENN V (qfbFiniteClockPathChoiceData U a start k z) =
      ENNReal.ofReal ((twoSidedRunningEnvelope
        (qfbBackwardRawProcess U V a start) (k + 1) z) ^ 2) := by
  apply congrArg (fun x : ℝ => ENNReal.ofReal (x ^ 2))
  exact twoSidedRunningEnvelope_congr₂
    (M := fun r w => qfbFiniteCompletedResidualOnPrefix (k := k) V w r)
    (X := qfbBackwardRawProcess U V a start) (k + 1)
    (qfbFiniteClockPathChoiceData U a start k z) z (fun r hr =>
      qfbFiniteCompletedResidualOnPrefix_adjoint V a start k r hr z)

/-- The literal original terminal-anchored reversed two-sided envelope. -/
def qfbOriginalReversedCompletedTwoSidedSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (start : Lattice) (k : ℕ) (T : ℝ)
    (q : (Environment × GridOffset U) × QuenchedSpace) : ℝ≥0∞ :=
  qfbFiniteCompletedTwoSidedSqENN V
    (reverseClockPrefix T (rateTwoClockPrefix k q.2.1),
      ((qfbFiniteStatePath U q.1 start q.2.2 (k + 1)) ∘ Fin.rev,
        fun j => qfbReverseChoices (k + 1) q.2.2 j.1))

/-- The finite two-sided envelope is a capped value of the uncapped stopped
one on every good successor-count stratum. -/
theorem qfbFiniteCompletedTwoSidedSqENN_le_adjointStopped {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) (T : ℝ≥0)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (hcount : (realizedJumpClock z.1).count (T : ℝ) = k + 1) :
    qfbFiniteCompletedTwoSidedSqENN V (qfbFiniteClockPathChoiceData U a start k z) ≤
      qfbAdjointStoppedTwoSidedSqENN V a start T z := by
  let τ := firstArrivalAfter (T : ℝ)
  rw [qfbFiniteCompletedTwoSidedSqENN_adjoint]
  have heq : twoSidedRunningEnvelope (qfbBackwardRawProcess U V a start) (k + 1) z =
      twoSidedRunningEnvelope (qfbBackwardStoppedRawProcess V a start τ) (k + 1) z := by
    apply twoSidedRunningEnvelope_congr
    intro r hr
    have hcount' : ClockBridge.realizedCount z.1 T = k + 1 := hcount
    have hrτ : (r : WithTop ℕ) ≤ τ z := by
      rw [show τ z = firstArrivalAfter (T : ℝ) z from rfl,
        firstArrivalAfter_eq_realizedCount_add_one z hg T, hcount']
      exact_mod_cast (show r ≤ k + 1 + 1 by omega)
    rw [qfbBackwardStoppedRawProcess, stoppedProcess_eq_of_le (i := r) hrτ]
  rw [heq]
  exact le_iSup (fun N => ENNReal.ofReal ((twoSidedRunningEnvelope
    (qfbBackwardStoppedRawProcess V a start τ) N z) ^ 2)) (k + 1)

private theorem measurable_originalHorizonDuration_osc {U : Rect}
    (_start : Lattice) (T : ℝ≥0) (k n : ℕ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbOriginalHorizonDuration (T : ℝ) q.2.1 k n) := by
  classical
  by_cases hn : n < k + 2
  · simp only [qfbOriginalHorizonDuration, hn, ↓reduceDIte]
    exact (measurable_clippedHoldingTimes_apply (T : ℝ) ⟨n, hn⟩).comp
      ((measurable_rateTwoClockPrefix k).comp (measurable_fst.comp measurable_snd))
  · simp [qfbOriginalHorizonDuration, hn]

private theorem measurable_originalCellResidual_osc {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ≥0) (k n : ℕ)
    (age : ((Environment × GridOffset U) × QuenchedSpace) → ℝ)
    (hage : Measurable age) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbFiniteBackwardCellResidual V q.1 start q.2.2
        (qfbOriginalHorizonDuration (T : ℝ) q.2.1 k) n (age q)) := by
  have hpair : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (q.1, q.2.2)) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hstate (j : ℕ) : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      tiledSkeletonState U q.1 start q.2.2 j) :=
    (measurable_tiledSkeletonState_uncurry U start j).comp hpair
  have hchoice (j : ℕ) : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      q.2.2 j) := (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  have hjump (j : ℕ) : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbSignedJump V (tiledSkeletonState U q.1 start q.2.2 j) (q.2.2 j)) :=
    (measurable_qfbSignedJump_uncurried V hV).comp ((hstate j).prodMk (hchoice j))
  have hcomp (j : ℕ) : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbBackwardCompensator U V (tiledSkeletonState U q.1 start q.2.2 j)) :=
    (measurable_qfbBackwardCompensator V hV).comp (hstate j)
  have hJ : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbSignedJumpSum U V q.1 start n q.2.2) := by
    unfold qfbSignedJumpSum
    exact Finset.measurable_sum _ (fun j _hj => hjump j)
  have hD : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      ∑ j ∈ Finset.range n, qfbOriginalHorizonDuration (T : ℝ) q.2.1 k j *
        qfbBackwardCompensator U V (tiledSkeletonState U q.1 start q.2.2 j)) := by
    apply Finset.measurable_sum
    intro j _hj
    exact (measurable_originalHorizonDuration_osc start T k j).mul (hcomp j)
  exact (hJ.neg.sub hD).sub (hage.mul (hcomp n))

/-- Oscillation between any two original arrival-left endpoints, including the
terminal left endpoint.  This deliberately does not include an absolute-value
anchor from the separate age-zero channel. -/
def qfbOriginalArrivalLeftOscillationSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) (k : ℕ)
    (z : QuenchedSpace) : ℝ≥0∞ :=
  ⨆ n : Fin (k + 2), ⨆ m : Fin (k + 2), ENNReal.ofReal
    ((qfbFiniteBackwardCellResidual V a start z.2
        (qfbOriginalHorizonDuration (T : ℝ) z.1 k) n
          (qfbOriginalHorizonDuration (T : ℝ) z.1 k n) -
      qfbFiniteBackwardCellResidual V a start z.2
        (qfbOriginalHorizonDuration (T : ℝ) z.1 k) m
          (qfbOriginalHorizonDuration (T : ℝ) z.1 k m)) ^ 2)

/-- Joint measurability of the original arrival-left oscillation. -/
theorem measurable_qfbOriginalArrivalLeftOscillationSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ≥0) (k : ℕ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbOriginalArrivalLeftOscillationSqENN V q.1 start T k q.2) := by
  unfold qfbOriginalArrivalLeftOscillationSqENN
  apply Measurable.iSup
  intro n
  apply Measurable.iSup
  intro m
  exact ((measurable_originalCellResidual_osc V hV start T k n
      (fun q => qfbOriginalHorizonDuration (T : ℝ) q.2.1 k n)
      (measurable_originalHorizonDuration_osc start T k n)).sub
    (measurable_originalCellResidual_osc V hV start T k m
      (fun q => qfbOriginalHorizonDuration (T : ℝ) q.2.1 k m)
      (measurable_originalHorizonDuration_osc start T k m))).pow_const 2 |>.ennreal_ofReal

/-- Terminal cancellation identifies every original arrival-left oscillation
with an increment on the exact reversed completed prefix. -/
theorem qfbOriginalArrivalLeftOscillationSqENN_le_originalReversed {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (T : ℝ≥0) (k : ℕ) (z : QuenchedSpace) :
    qfbOriginalArrivalLeftOscillationSqENN V a start T k z ≤
      qfbOriginalReversedCompletedTwoSidedSqENN V start k (T : ℝ) (a, z) := by
  unfold qfbOriginalArrivalLeftOscillationSqENN
  refine iSup_le fun n => iSup_le fun m => ?_
  let d := qfbOriginalHorizonDuration (T : ℝ) z.1 k
  let N := k + 1
  have hn : N = n.1 + (N - n.1) := by dsimp only [N]; omega
  have hm : N = m.1 + (N - m.1) := by dsimp only [N]; omega
  have hln := qfbFiniteBackwardCellResidual_eq_terminal_sub_adjoint
    V a start z.2 d hn (d n.1)
  have hlm := qfbFiniteBackwardCellResidual_eq_terminal_sub_adjoint
    V a start z.2 d hm (d m.1)
  simp only [sub_self] at hln hlm
  have hdiff : qfbFiniteBackwardCellResidual V a start z.2 d n (d n) -
      qfbFiniteBackwardCellResidual V a start z.2 d m (d m) =
    qfbFiniteAdjointCellResidualOnReverse V a start z.2 d N (N - m.1) 0 -
      qfbFiniteAdjointCellResidualOnReverse V a start z.2 d N (N - n.1) 0 := by
    dsimp only [d, N] at *
    rw [hln, hlm]
    ring
  rw [hdiff, ← qfbFiniteCompletedResidualOnPrefix_eq_reverseCell
      V a start z.2 (T : ℝ) z.1 k (N - m.1) (by dsimp only [N]; omega),
    ← qfbFiniteCompletedResidualOnPrefix_eq_reverseCell
      V a start z.2 (T : ℝ) z.1 k (N - n.1) (by dsimp only [N]; omega)]
  exact ENNReal.ofReal_le_ofReal (sq_sub_le_twoSidedRunningEnvelope
    (fun r w => qfbFiniteCompletedResidualOnPrefix V w r)
    (m := N - m.1) (n := N - n.1) (N := N)
    (by dsimp only [N]; omega) (by dsimp only [N]; omega) _)

end
end SquareIce.Probability.OriginalBackwardStoppedRange


namespace SquareIce.Probability.OriginalBackwardStoppedRange

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2ActualBracketMaximal
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal
open SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal

/-- All positive-count original arrival-left oscillations have one annealed
stopped-bracket budget of coefficient eight.  The estimate concerns pair
increments only: the age-zero/right-channel absolute anchor is not inferred. -/
theorem lintegral_originalArrivalLeftOscillationSqENN_positive_le_eight_stoppedBracket
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (T : ℝ≥0) :
    (∑' k : ℕ, ∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
      qfbOriginalArrivalLeftOscillationSqENN V q.1 start T k q.2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    ∫⁻ a, ENNReal.ofReal (8 * ∫ z, qfbBackwardTerminalBracket U V a 0
      (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
      ∂jointLaw D U := by
  let F : (Environment × GridOffset U) → QuenchedSpace → ℝ≥0∞ := fun a z =>
    qfbAdjointStoppedTwoSidedSqENN V a 0 T z
  have hF : Measurable (uncurry F) :=
    measurable_uncurry_qfbAdjointStoppedTwoSidedSqENN V hV 0 T
  have hk (k : ℕ) :
      (∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
        qfbOriginalArrivalLeftOscillationSqENN V q.1 start T k q.2
        ∂tiledAugmentedQuenchedLaw D U start) ≤
      ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = k + 1},
        F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
    let H := qfbFiniteCompletedTwoSidedSqENN (k := k) V
    calc
      _ ≤ ∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
          qfbOriginalReversedCompletedTwoSidedSqENN V start k (T : ℝ) q
          ∂tiledAugmentedQuenchedLaw D U start := by
        apply lintegral_mono
        intro q
        exact qfbOriginalArrivalLeftOscillationSqENN_le_originalReversed
          V q.1 start T k q.2
      _ = ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = k + 1},
          H (qfbFiniteClockPathChoiceData U a 0 k z)
          ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
        apply lintegral_restrict_original_eq_adjoint_of_pointwise
          D U start k (T : ℝ) _ H (measurable_qfbFiniteCompletedTwoSidedSqENN V hV)
        intro q _hg _hcount
        rfl
      _ ≤ _ := by
        apply lintegral_mono
        intro a
        have hgfull : ∀ᵐ z ∂qfbAdjointClockSkeletonLaw U a 0, GoodRateTwoGaps z.1 := by
          rw [qfbAdjointClockSkeletonLaw_eq_independent_reverse]
          exact PhysicalOccupationBracket.ae_goodRateTwoGaps_independentQuenchedLaw
            (SquareIce.reverse a.1) 0
        have hS : MeasurableSet {z : QuenchedSpace |
            (realizedJumpClock z.1).count (T : ℝ) = k + 1} :=
          measurableSet_quenched_realizedCount_eq (T : ℝ) (k + 1)
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae hgfull, ae_restrict_mem hS] with z hg hz
        exact qfbFiniteCompletedTwoSidedSqENN_le_adjointStopped V a 0 k T z hg hz
  calc
    _ ≤ ∑' k : ℕ, ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = k + 1},
        F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U :=
      ENNReal.tsum_le_tsum hk
    _ = ∫⁻ a, ∑' k : ℕ, ∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = k + 1},
        F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
      symm
      apply lintegral_tsum
      intro k
      exact (measurable_adjoint_restricted_lintegral U 0 (T : ℝ) (k + 1) F hF).aemeasurable
    _ = ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = 0}ᶜ,
        F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
      apply lintegral_congr
      intro a
      symm
      exact OriginalBackwardPositiveCountMoment.lintegral_restrict_count_ne_zero_eq_tsum_succCount
        (qfbAdjointClockSkeletonLaw U a 0)
        (fun z => (realizedJumpClock z.1).count (T : ℝ))
        ((ContinuousNaturalFiltration.measurable_realizedCount T).comp measurable_fst) (F a)
    _ ≤ ∫⁻ a, ∫⁻ z, F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
      apply lintegral_mono
      intro a
      exact setLIntegral_le_lintegral _ _
    _ ≤ _ := by
      apply lintegral_mono
      intro a
      exact lintegral_qfbAdjointStoppedTwoSidedSqENN_le V hV hB a 0 T

end
end SquareIce.Probability.OriginalBackwardStoppedRange
