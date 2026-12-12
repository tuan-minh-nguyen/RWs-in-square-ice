import SquareIce.Analysis.PlanarDriftCurrent
import SquareIce.Analysis.PlanarDriftIncrement

/-! # Directional averages of the omitted stream in Lemma 6.14

For each direction we subtract the mean of the stream over the next
$N$ points on the same line. We keep the difference at the endpoints
as the scalar remainder.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000

open MeasureTheory Set Filter
open scoped ENNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance


private def otherAxis (i : Axis) : Axis := if i = 0 then 1 else 0

private def streamCoefficient (p : Axis → ℝ) (i : Axis) : ℝ :=
  if i = 0 then -p 1 else p 0

private def streamIncrement (R : ℝ) (p : Axis → ℝ) (i : Axis) (x : Lattice)
    (k : ℕ) (b : Ω) : ℝ :=
  datumStream (omittedHeight R b) p i (k • step i + x) -
    datumStream (omittedHeight R b) p i x

private theorem streamIncrement_eq (R : ℝ) (p : Axis → ℝ) (i : Axis) (x : Lattice)
    (k : ℕ) :
    streamIncrement R p i x k =
    streamCoefficient p i • (omittedIncrement R x (k • step i) +
      omittedIncrement R (x - step (otherAxis i)) (k • step i)) := by
  funext b
  fin_cases i <;> simp [streamIncrement, datumStream, fullStreamData, fullFaceA, fullFaceB,
    streamCoefficient, otherAxis, omittedIncrement, ← add_sub_assoc] <;> ring

private theorem measurable_streamIncrement (R : ℝ) (p : Axis → ℝ) (i : Axis) (x : Lattice)
    (k : ℕ) : Measurable (streamIncrement R p i x k) := by
  have hm (y : Lattice) : Measurable (omittedIncrement R y (k • step i)) :=
    (omittedHeightMap R _).measurable_toFun.sub (omittedHeightMap R y).measurable_toFun
  rw [streamIncrement_eq]
  exact measurable_const.smul ((hm x).add (hm _))

private theorem streamIncrement_memLp (D : StationaryModel) (R : ℝ) (p : Axis → ℝ)
    (i : Axis) (x : Lattice) (k : ℕ) : MemLp (streamIncrement R p i x k) 8 (law D) := by
  rw [streamIncrement_eq]
  exact ((omittedIncrement_memLp _ _ _ _).add (omittedIncrement_memLp _ _ _ _)).const_smul _

private theorem streamIncrement_bound {D : StationaryModel} {R B : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (i : Axis) (x : Lattice) (k : ℕ)
    (h : ∀ y, lpNorm (omittedIncrement R y (k • step i)) 8 (law D) ≤ B) :
    lpNorm (streamIncrement R p.ofLp i x k) 8 (law D) ≤ 2 * B := by
  have hp' : ‖p‖ ≤ 1 := by nlinarith only [hp]
  have hc : ‖streamCoefficient p.ofLp i‖ ≤ 1 := by
    unfold streamCoefficient
    split
    · rw [norm_neg]; exact (PiLp.norm_apply_le p 1).trans hp'
    · exact (PiLp.norm_apply_le p 0).trans hp'
  rw [streamIncrement_eq, lpNorm_const_smul, coe_nnnorm, two_mul]
  exact (mul_le_of_le_one_left lpNorm_nonneg hc).trans
    ((lpNorm_add_le (omittedIncrement_memLp _ _ _ _) (by norm_num)).trans
      (add_le_add (h x) (h _)))

private theorem streamIncrement_translate (R : ℝ) (p : Axis → ℝ)
    (i : Axis) (z : Lattice) (k : ℕ) (b : Ω) :
    streamIncrement R p i 0 k (augTranslate z b) = streamIncrement R p i z k b := by
  simp only [streamIncrement_eq, Pi.smul_apply, Pi.add_apply, omittedIncrement,
    add_zero, omittedHeight_translate, zero_add, sub_sub_sub_cancel_right,
    show 0 - step (otherAxis i) + z = z - step (otherAxis i) by abel, add_assoc]

/-- The centered stream component averaged over a segment of length $N$. -/
def omittedAverage (R : ℝ) (p : Axis → ℝ) (N : ℕ) (i : Axis) (b : Ω) : ℝ :=
  -(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, streamIncrement R p i 0 k b

private def endpoint (R : ℝ) (p : Axis → ℝ) (N : ℕ) (i : Axis) (b : Ω) : ℝ :=
  -(N : ℝ)⁻¹ * streamIncrement R p i (-step i) N b

/-- The scalar remainder in the divergence representation. -/
def omittedRemainder (R : ℝ) (p : Axis → ℝ) (N : ℕ) (b : Ω) : ℝ :=
  endpoint R p N 0 b + endpoint R p N 1 b

private theorem telescope (F : Lattice → ℝ) (e : Lattice) {N : ℕ} (hN : 0 < N) :
    -(N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, (F (k • e + -e) - F (-e))) -
    -(N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, (F (k • e + 0) - F 0)) +
    -(N : ℝ)⁻¹ * (F (N • e + -e) - F (-e)) = F (-e) - F 0 := by
  have h := Finset.sum_range_sub (fun k : ℕ => F (k • e + -e)) N
  simp only [succ_nsmul, add_neg_cancel_right, zero_smul, zero_add,
    Finset.sum_sub_distrib, nsmul_eq_mul] at h
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_zero]
  rw [← h]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem planarOmittedForcing_eq_average (R : ℝ) (p : Axis → ℝ) {N : ℕ}
    (hN : 0 < N) (b : Ω) :
    planarOmittedForcing R p b =
      (∑ i : Axis, (omittedAverage R p N i (augTranslate (-step i) b) -
        omittedAverage R p N i b)) + omittedRemainder R p N b := by
  let F := datumStream (omittedHeight R b) p
  have he (i : Axis) :
      omittedAverage R p N i (augTranslate (-step i) b) - omittedAverage R p N i b +
        endpoint R p N i b = F i (-step i) - F i 0 := by
    unfold omittedAverage endpoint
    simp_rw [streamIncrement_translate]
    exact telescope (F i) (step i) hN
  rw [planarOmittedForcing, ← backwardDivergence_datumStream, backwardDivergence,
    Fin.sum_univ_two, zero_sub, zero_sub, omittedRemainder]
  unfold F at he
  linarith only [he 0, he 1]


private theorem measurable_average (R : ℝ) (p : Axis → ℝ) (N : ℕ) (i : Axis) :
    Measurable (omittedAverage R p N i) :=
  measurable_const.mul (Finset.measurable_sum _ fun k _ => measurable_streamIncrement R p i 0 k)

private theorem measurable_remainder (R : ℝ) (p : Axis → ℝ) (N : ℕ) :
    Measurable (omittedRemainder R p N) := by
  have h (j : Axis) : Measurable (endpoint R p N j) :=
    measurable_const.mul (measurable_streamIncrement R p j _ _)
  exact (h 0).add (h 1)

private theorem average_bound {R B : ℝ} {N : ℕ} (hN : 0 < N)
    {D : StationaryModel} (p : Axis → ℝ) (i : Axis)
    (h : ∀ k ≤ N, lpNorm (streamIncrement R p i 0 k) 8 (law D) ≤ B) :
    MemLp (omittedAverage R p N i) 8 (law D) ∧
    lpNorm (omittedAverage R p N i) 8 (law D) ≤ B := by
  let F := streamIncrement R p i 0
  have hF (k : ℕ) (_ : k ∈ Finset.range N) : MemLp (F k) 8 (law D) :=
    streamIncrement_memLp _ _ _ _ _ _
  have hN' : 0 < (N : ℝ) := by positivity
  have he : omittedAverage R p N i = -(N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, F k := by
    funext b
    simp only [omittedAverage, F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he, lpNorm_const_smul, coe_nnnorm, norm_neg, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hN')]
  refine ⟨(memLp_finsetSum' _ hF).const_smul _, ?_⟩
  have hl : lpNorm (∑ k ∈ Finset.range N, F k) 8 (law D) ≤ (N : ℝ) * B := by
    refine (lpNorm_sum_le hF (by norm_num)).trans ?_
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range N)
        (f := fun k => lpNorm (F k) 8 (law D)) (g := fun _ => B)
        (fun k hk => h k (Finset.mem_range.mp hk).le)
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq
    (inv_mul_cancel_left₀ hN'.ne' B)

private theorem remainder_bound {R B : ℝ} {N : ℕ} (hN : 0 < N)
    {D : StationaryModel} (p : Axis → ℝ)
    (h : ∀ i, lpNorm (streamIncrement R p i (-step i) N) 8 (law D) ≤ B) :
    MemLp (omittedRemainder R p N) 8 (law D) ∧
    lpNorm (omittedRemainder R p N) 8 (law D) ≤ (N : ℝ)⁻¹ * (2 * B) := by
  have hm (i : Axis) : MemLp (endpoint R p N i) 8 (law D) :=
    (streamIncrement_memLp D R p i (-step i) N).const_smul (-(N : ℝ)⁻¹)
  have hl (i : Axis) : lpNorm (endpoint R p N i) 8 (law D) ≤ (N : ℝ)⁻¹ * B := by
    change lpNorm (-(N : ℝ)⁻¹ • streamIncrement R p i (-step i) N) 8 (law D) ≤ _
    rw [lpNorm_const_smul, coe_nnnorm, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (h i) (by positivity)
  change MemLp (endpoint R p N 0 + endpoint R p N 1) 8 (law D) ∧
    lpNorm (endpoint R p N 0 + endpoint R p N 1) 8 (law D) ≤ _
  rw [two_mul, mul_add]
  exact ⟨(hm 0).add (hm 1), (lpNorm_add_le (hm 0) (by norm_num)).trans
    (add_le_add (hl 0) (hl 1))⟩

private theorem integrable_eighth {D : StationaryModel} {f : Ω → ℝ}
    (hf : MemLp f 8 (law D)) : Integrable (fun b => f b ^ 8) (law D) := by
  have hm : MemLp f ((8 : ℕ) : ℝ≥0∞) (law D) := by norm_num; exact hf
  have he (x : ℝ) : ‖x‖ ^ 8 = x ^ 8 := by
    rw [Real.norm_eq_abs]
    exact BandMoments.abs_pow_two_mul _ 4
  simpa only [he] using hm.integrable_norm_pow'


variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height) (hS : CoherentE3Input D)

include S hS

/-- We write the exact scalar forcing from the omitted height as a
backward divergence plus a scalar remainder, preserving the uniform
checkerboard phase. The averaging length is $\lceil\sqrt{T}\rceil$. -/
theorem exists_planarOmittedForcing_decomposition {K : ℝ} (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∀ {R T s : ℝ}, 1 ≤ R → 1 ≤ T → 1 ≤ s →
      1 + Real.log (2 + R) ≤ K * s ^ 2 →
      |Real.log (Real.sqrt T / R)| ≤ K * Real.log (2 + s) →
      ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ^ 2 = 1 →
      ∃ (V : Axis → Ω → ℝ) (h : Ω → ℝ),
        (∀ i, Measurable (V i)) ∧ Measurable h ∧
        (∀ b, planarOmittedForcing R p.ofLp b =
          (∑ i, (V i (augTranslate (-step i) b) - V i b)) + h b) ∧
        (∀ i, Integrable (fun b => V i b ^ 8) (law D)) ∧
        Integrable (fun b => h b ^ 8) (law D) ∧
        (∀ i, (∫ b, V i b ^ 8 ∂law D) ≤ C * Real.log (2 + s) ^ 8) ∧
        (∫ b, h b ^ 8 ∂law D) ≤ C * T⁻¹ ^ 4 * Real.log (2 + s) ^ 8 := by
  obtain ⟨C, hC, hinc⟩ := exists_omittedIncrement_bound S hS hK
  refine ⟨(4 * C) ^ 8, by positivity, ?_⟩
  intro R T s hR hT hs hl h p hp
  let N := ⌈Real.sqrt T⌉₊
  have ht := Real.one_le_sqrt.mpr hT
  have ht₀ := zero_lt_one.trans_le ht
  have hNt : Real.sqrt T ≤ (N : ℝ) := Nat.le_ceil _
  have hN : 0 < N := by exact_mod_cast ht₀.trans_le hNt
  have hstream (k : ℕ) (hk : k ≤ N) (i : Axis) (x : Lattice) :=
    streamIncrement_bound p hp i x k (hinc hR ht hs hl h k hk i)
  have hV (i : Axis) := average_bound hN p.ofLp i (fun k hk => hstream k hk i 0)
  have hrem := remainder_bound hN p.ofLp (fun i => hstream N le_rfl i (-step i))
  refine ⟨omittedAverage R p.ofLp N, omittedRemainder R p.ofLp N,
    measurable_average _ _ _, measurable_remainder _ _ _, planarOmittedForcing_eq_average _ _ hN,
    fun i => ?_, ?_, ?_, ?_⟩
  · exact integrable_eighth (hV i).1
  · exact integrable_eighth hrem.1
  · intro i
    rw [← drift_lpNorm_eighth (hV i).1, ← mul_pow]
    apply pow_le_pow_left₀ lpNorm_nonneg
    refine (hV i).2.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC])
      (zero_le_one.trans (one_le_log_two_add_scale hs))
  · rw [← drift_lpNorm_eighth hrem.1]
    calc
      _ ≤ ((Real.sqrt T)⁻¹ * (2 * (2 * (C * Real.log (2 + s))))) ^ 8 := by
        apply pow_le_pow_left₀ lpNorm_nonneg
        refine hrem.2.trans (mul_le_mul_of_nonneg_right (inv_anti₀ ht₀ hNt) ?_)
        have := one_le_log_two_add_scale hs
        positivity
      _ = _ := by
        rw [show 2 * (2 * (C * Real.log (2 + s))) = (4 * C) * Real.log (2 + s) by ring,
          mul_pow, inv_pow, show (Real.sqrt T) ^ 8 = T ^ 4 by
            rw [show 8 = 2 * 4 by decide, pow_mul, Real.sq_sqrt (by linarith : 0 ≤ T)],
          mul_pow, inv_pow]
        ring


end
end SquareIce.FiniteCell.ShortInterval
