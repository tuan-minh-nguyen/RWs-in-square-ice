import SquareIce.Components.O3QuantitativeBandMoments
import SquareIce.InfiniteVolume.NativeO3LocalMoments
import SquareIce.Probability.TiledCorrectorQjumpFixedFieldStatistics

/-!
# Maximum of the actual cumulative field on a finite cell

A high even moment controls the maximum without any independence between
faces. The moment order grows with the logarithmic cutoff. For a rectangle
with at most 4^N faces, the fixed 2k-th maximum moment has order (N+1)^(3k).
This is the cumulative maximum estimate used for qmax and qmom.
-/

open scoped BigOperators ENNReal NNReal InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.NativeO3MaximumMoments

open SquareIce SquareIce.Environment SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.O3QuantitativeBandMoments
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.NativeO3LocalMoments
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance maxNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance maxNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance maxFaceNonempty (U : Rect) : Nonempty (Face U) :=
  ⟨(⟨0,U.hm⟩,⟨0,U.hn⟩)⟩
local instance maxOffsetProbability (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Square of the actual face maximum. -/
def cellFaceMaxSq (U : Rect) (g : Face U → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun z : Face U => g z ^ 2)

theorem cellFaceMaxSq_nonneg (U : Rect) (g : Face U → ℝ) :
    0 ≤ cellFaceMaxSq U g := by
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty (fun z : Face U => g z ^ 2)
  change 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun z : Face U => g z ^ 2)
  rw [hz]
  exact sq_nonneg _

theorem cellFaceMaxSq_pow_le_sum (U : Rect) (g : Face U → ℝ) (p : ℕ) :
    cellFaceMaxSq U g ^ p ≤ ∑ z : Face U, g z ^ (2*p) := by
  classical
  obtain ⟨z,hz,hmax⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    Finset.univ_nonempty (fun z : Face U => g z ^ 2)
  unfold cellFaceMaxSq
  rw [hmax, ← pow_mul]
  exact Finset.single_le_sum
    (fun w _ => Even.pow_nonneg ⟨p, by omega⟩ (g w)) hz

/-- Reduce a lower moment of the maximum to a sufficiently high moment.
The factor 4 pays for the cardinality; no independence of faces is used. -/
theorem integral_cellFaceMaxSq_pow_le_of_high_moment
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (U : Rect) (G : FiniteRangeMap α (Face U → ℝ))
    {k p : ℕ} (hkp : k ≤ p) {A K : ℝ} (hA : 0 ≤ A) (hK : 0 < K)
    (hcard : (Fintype.card (Face U) : ℝ) ≤ 4 ^ p)
    (hmom : ∀ z : Face U, (∫ a, G.toFun a z ^ (2*p) ∂μ) ≤ A * K ^ p) :
    (∫ a, cellFaceMaxSq U (G.toFun a) ^ k ∂μ) ≤
      (1+A) * (4*K) ^ k := by
  classical
  let H : α → ℝ := fun a => cellFaceMaxSq U (G.toFun a)
  let T : ℝ := 4*K
  have hT : 0 < T := by dsimp [T]; positivity
  have hH (a : α) : 0 ≤ H a := cellFaceMaxSq_nonneg U _
  have hHpow (n : ℕ) : Integrable (fun a => H a ^ n) μ :=
    G.integrable_comp (fun g => cellFaceMaxSq U g ^ n)
  have hsum : Integrable (fun a => ∑ z : Face U, G.toFun a z ^ (2*p)) μ :=
    G.integrable_comp (fun g => ∑ z : Face U, g z ^ (2*p))
  have hh : (∫ a, H a ^ p ∂μ) ≤ A*T^p := by
    calc
      _ ≤ ∫ a, ∑ z : Face U, G.toFun a z ^ (2*p) ∂μ :=
        integral_mono (hHpow p) hsum (fun a => cellFaceMaxSq_pow_le_sum U _ p)
      _ = ∑ z : Face U, ∫ a, G.toFun a z ^ (2*p) ∂μ := by
        rw [integral_finset_sum Finset.univ]
        intro z _
        exact G.integrable_comp (fun g => g z ^ (2*p))
      _ ≤ ∑ _z : Face U, A*K^p :=
        Finset.sum_le_sum (fun z _ => hmom z)
      _ = (Fintype.card (Face U) : ℝ)*(A*K^p) := by
        simp
      _ ≤ (4:ℝ)^p*(A*K^p) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = A*T^p := by dsimp only [T]; rw [mul_pow]; ring
  have hi (a : α) : H a ^ k ≤ T^k * (1 + (H a / T)^p) := by
    have hnon : 0 ≤ H a / T := div_nonneg (hH a) hT.le
    have h : (H a / T)^k ≤ 1+(H a / T)^p := by
      by_cases hc : H a / T ≤ 1
      · have hk := pow_le_pow_left₀ hnon hc k
        rw [one_pow] at hk
        linarith [pow_nonneg hnon p]
      · have hk := pow_le_pow_right₀ (le_of_lt (lt_of_not_ge hc)) hkp
        linarith
    calc
      _ = T^k * (H a / T)^k := by
        rw [div_pow]
        field_simp [hT.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hnormalized : Integrable (fun a => (H a/T)^p) μ :=
    G.integrable_comp (fun g => (cellFaceMaxSq U g / T)^p)
  have hn : (∫ a, (H a/T)^p ∂μ) ≤ A := by
    simp_rw [div_pow, div_eq_mul_inv]
    rw [integral_mul_const]
    calc
      _ ≤ (A*T^p)*(T^p)⁻¹ :=
        mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr (pow_nonneg hT.le _))
      _ = _ := by field_simp [hT.ne']
  calc
    _ ≤ ∫ a, T^k * (1+(H a/T)^p) ∂μ :=
      integral_mono (hHpow k) (((integrable_const (1 : ℝ)).add hnormalized).const_mul _) hi
    _ = T^k*(1+∫ a, (H a/T)^p ∂μ) := by
      rw [integral_const_mul, integral_add (integrable_const 1) hnormalized]
      simp
    _ ≤ T^k*(1+A) := mul_le_mul_of_nonneg_left (add_le_add_left hn _) (by positivity)
    _ = _ := by dsimp only [T]; ring

/-- Elementary factorial bound, with the natural exponent retained. -/
theorem factorial_cast_le_self_pow (n : ℕ) :
    (n.factorial : ℝ) ≤ (n : ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_succ]
    have hh : (n:ℝ)^n ≤ ((n:ℝ)+1)^n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    calc
      _ ≤ ((n:ℝ)+1)*((n:ℝ)^n) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ ((n:ℝ)+1)*((n:ℝ)+1)^n :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring

/-- The factorial moment bound on the exact joint cell law, uniformly
in all moment orders and all rectangles. -/
theorem exists_nativeCellFace_factorial_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (p : ℕ), 1 ≤ p →
      ∀ (N : ℕ) (U : Rect) (z : Face U),
      (∫ a, augmentedCellFaceData
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N)
          U a 0 z ^ (2*p) ∂(law D).prod (offsetLaw U)) ≤
        A * (B*(N+1 : ℝ))^p * ((2*p).factorial : ℝ) := by
  obtain ⟨A,B,hA,hB,hbound⟩ :=
    exists_cumulativeOriginalNormalizedValue_factorial_bound D E hradius hcross S
  refine ⟨A,B,hA,hB,?_⟩
  intro p hp N U z
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite N
  apply integral_joint_le_of_env_sections D U
  · exact (augmentedJointCellDataMapOfFiniteRange G hrange U 0).integrable_comp
      (fun g => g z ^ (2*p))
  · intro θ
    exact (augmentedCellDataFixedMapOfFiniteRange G hrange U θ 0).integrable_comp
      (fun g => g z ^ (2*p))
  · intro σ θ
    change (∫ ω, ((cumulativeNormalizedPhaseField D hfinite N).toFun σ ω
      (cellAnchor U θ 0 + ((z.1.val : ℤ),(z.2.val : ℤ)))) ^ (2*p) ∂D.π) ≤ _
    rw [integral_cumulativePhase_even_eq_original]
    exact hbound p hp N _

/-- Fixed even moments of the actual cumulative height maximum over a
growing rectangle. The cell-size condition holds when both sides are
at most the dyadic cutoff 2^N. -/
theorem exists_nativeCellFaceMaxSq_pow_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect),
      (Fintype.card (Face U) : ℝ) ≤ 4^N →
      (∫ a, cellFaceMaxSq U (augmentedCellFaceData
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N)
        U a 0)^k ∂(law D).prod (offsetLaw U)) ≤ C*(N+1 : ℝ)^(3*k) := by
  obtain ⟨A,B,hA,hB,hbound⟩ :=
    exists_nativeCellFace_factorial_bound D E hradius hcross S
  have hBpos : 0 < B := by linarith
  refine ⟨(1+A)*(16*B*(k+1 : ℝ)^2)^k,by positivity,?_⟩
  intro N U hcard
  let p : ℕ := N+k+1
  let K : ℝ := B*(N+1 : ℝ)*(2*(p:ℝ))^2
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hkp : k ≤ p := by dsimp [p]; omega
  have hNp : N ≤ p := by dsimp [p]; omega
  have hK : 0 < K := by dsimp [K]; positivity
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite N
  have hface (z : Face U) :
      (∫ a, augmentedCellFaceData G U a 0 z ^ (2*p)
        ∂(law D).prod (offsetLaw U)) ≤ A*K^p := by
    calc
      _ ≤ A*(B*(N+1 : ℝ))^p*((2*p).factorial : ℝ) := hbound p hp N U z
      _ ≤ A*(B*(N+1 : ℝ))^p*((2*(p:ℝ))^(2*p)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using factorial_cast_le_self_pow (2*p)
      _ = _ := by
        dsimp only [K]
        rw [show (2*(p:ℝ))^(2*p) = ((2*(p:ℝ))^2)^p from pow_mul _ _ _]
        rw [mul_pow (B*(N+1 : ℝ))]
        ring
  have hmax := integral_cellFaceMaxSq_pow_le_of_high_moment
    ((law D).prod (offsetLaw U)) U (augmentedJointCellDataMapOfFiniteRange G hrange U 0)
    hkp hA.le hK (hcard.trans (pow_le_pow_right₀ (by norm_num) hNp)) hface
  have hp_le : (p : ℝ) ≤ (k+1 : ℝ)*(N+1 : ℝ) := by
    dsimp only [p]
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (show 0 ≤ (N:ℝ) by positivity)]
  have hp_sq : (2*(p:ℝ))^2 ≤ (2*((k+1 : ℝ)*(N+1 : ℝ)))^2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hp_le (by norm_num)) 2
  have hscale : 4*K ≤ (16*B*(k+1 : ℝ)^2)*(N+1 : ℝ)^3 := by
    dsimp only [K]
    calc
      _ ≤ 4*(B*(N+1 : ℝ)*(2*((k+1 : ℝ)*(N+1 : ℝ)))^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_sq (by positivity)) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ (1+A)*(4*K)^k := hmax
    _ ≤ (1+A)*((16*B*(k+1 : ℝ)^2)*(N+1 : ℝ)^3)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale k) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring


/-- The weighted fourth moments of the actual primal field and residual
are controlled by the square of their total energy, without any use of
the maximum estimate. -/
theorem localPrimalResidual_fourthEnergy_le (U : Rect)
    (g : Face U → ℝ) (P : Datum2) :
    fourthEnergy U (WithLp.fst (localPrimalMinimizer U 1 one_pos g P)) +
      fourthEnergy U (FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P)) ≤
      2 * area U * localCellEnergy U g P ^ 2 := by
  let F := WithLp.fst (localPrimalMinimizer U 1 one_pos g P)
  let R := FiniteCell.residual 1 (streamOperator U g)
    (localPrimalMinimizer U 1 one_pos g P)
  have hF := fourthEnergy_le_two_area_mul_norm_pow_four U F
  have hR := fourthEnergy_le_two_area_mul_norm_pow_four U R
  have he : ‖F‖ ^ 4 + ‖R‖ ^ 4 ≤ (‖F‖ ^ 2 + ‖R‖ ^ 2) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg ‖F‖) (sq_nonneg ‖R‖)]
  change fourthEnergy U F + fourthEnergy U R ≤
    2 * area U * (‖F‖ ^ 2 + ‖R‖ ^ 2) ^ 2
  calc
    _ ≤ 2 * area U * ‖F‖ ^ 4 + 2 * area U * ‖R‖ ^ 4 := add_le_add hF hR
    _ = 2 * area U * (‖F‖ ^ 4 + ‖R‖ ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) (area_pos U).le)

/-- The fourth edge moment in qmom, with the stronger s^4 bound instead
of s^8. It is valid on the same joint law and requires no comparison
between different cutoffs. -/
theorem exists_nativeLocalPrimalResidual_fourth_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ),
      1 ≤ s → (N+1 : ℝ) ≤ L*s^2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2*s →
      (∫ a,
        let g := augmentedCellFaceData
          (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N) U a 0
        fourthEnergy U (WithLp.fst (localPrimalMinimizer U 1 one_pos g P)) +
          fourthEnergy U (FiniteCell.residual 1 (streamOperator U g)
            (localPrimalMinimizer U 1 one_pos g P))
        ∂(law D).prod (offsetLaw U)) ≤ C * area U * s^4 := by
  obtain ⟨C,hC,hbound⟩ :=
    exists_nativeLocalEnergy_even_bound_of_scale D E hradius hcross S 1 L hL
  refine ⟨2*C,by positivity,?_⟩
  intro N U P s hs hN hp hq
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite N
  let A := augmentedJointCellDataMapOfFiniteRange G hrange U 0
  let Φ : (Face U → ℝ) → ℝ := fun g =>
    fourthEnergy U (WithLp.fst (localPrimalMinimizer U 1 one_pos g P)) +
      fourthEnergy U (FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P))
  change (∫ a, Φ (A.toFun a) ∂(law D).prod (offsetLaw U)) ≤ _
  have h := hbound N U P s hs hN hp hq
  change (∫ a, localCellEnergy U (A.toFun a) P ^ 2
    ∂(law D).prod (offsetLaw U)) ≤ C*s^4 at h
  calc
    _ ≤ ∫ a, 2 * area U * localCellEnergy U (A.toFun a) P ^ 2
        ∂(law D).prod (offsetLaw U) :=
      integral_mono (A.integrable_comp Φ)
        (A.integrable_comp (fun g => 2 * area U * localCellEnergy U g P ^ 2))
        (fun a => localPrimalResidual_fourthEnergy_le U (A.toFun a) P)
    _ = 2 * area U * (∫ a, localCellEnergy U (A.toFun a) P ^ 2
        ∂(law D).prod (offsetLaw U)) := by rw [integral_const_mul]
    _ ≤ 2 * area U * (C*s^4) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) (area_pos U).le)
    _ = _ := by ring

end
end SquareIce.InfiniteVolume.NativeO3MaximumMoments
