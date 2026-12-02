/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeO3QmomFourth

/-!
# Coherent native cell maximum and current moments

The corrected coherent sign law supports the existing high-moment maximum
argument.  No independence between cell faces is used.  The finite-cell
potential and current estimates retain the original residual, source and
normalization terms; only their probabilistic moment inputs are replaced by
the already proved coherent versions.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.CoherentNativeCellMoments

open SquareIce SquareIce.Environment SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.O1O3CoherentBatch
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.O3QuantitativeBandMoments
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.NativeO3LocalMoments
open SquareIce.InfiniteVolume.NativeO3MaximumMoments
open SquareIce.InfiniteVolume.NativeO3PotentialMoments
open SquareIce.InfiniteVolume.NativeO3QmomFourth
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance coherentNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance coherentNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance coherentFaceNonempty (U : Rect) : Nonempty (Face U) :=
  ⟨(⟨0,U.hm⟩,⟨0,U.hn⟩)⟩
local instance coherentOffsetProbability (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance coherentVertexNonempty (U : Rect) : Nonempty (Vertex U) :=
  ⟨(0,0)⟩

/-- Factorial moments of the exact cumulative field on the joint cell law,
under the corrected coherent sign law. -/
theorem exists_coherentNativeCellFace_factorial_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (p : ℕ), 1 ≤ p →
      ∀ (N : ℕ) (U : Rect) (z : Face U),
      (∫ a, augmentedCellFaceData
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N)
          U a 0 z ^ (2*p) ∂(law D).prod (offsetLaw U)) ≤
        A * (B*(N+1 : ℝ))^p * ((2*p).factorial : ℝ) := by
  obtain ⟨A,B,hA,hB,hbound⟩ :=
    exists_cumulativeOriginalNormalizedValue_factorial_bound_coherent D E hradius hcross S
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

theorem exists_coherentNativeCellFaceMaxSq_pow_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect),
      (Fintype.card (Face U) : ℝ) ≤ 4^N →
      (∫ a, cellFaceMaxSq U (augmentedCellFaceData
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N)
        U a 0)^k ∂(law D).prod (offsetLaw U)) ≤ C*(N+1 : ℝ)^(3*k) := by
  obtain ⟨A,B,hA,hB,hbound⟩ :=
    exists_coherentNativeCellFace_factorial_bound D E hradius hcross S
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

private lemma coherent_add_three_pow_four_le {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a+b+c)^4 ≤ 64*(a^4+b^4+c^4) := by
  have h1 := add_pow_le (add_nonneg ha hb) hc 4
  have h2 := add_pow_le ha hb 4
  norm_num at h1 h2
  linarith only [h1,h2,pow_nonneg hc 4]

theorem exists_coherentNativeCellPotentialMaxSq_four_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ),
      U.m = U.n → (Fintype.card (Face U) : ℝ) ≤ 4^N →
      1 ≤ s → (N+1 : ℝ) ≤ L*s^2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2*s →
      (∫ a, cellPotentialMaxSq U (augmentedCellFaceData
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N)
        U a 0) P ^ 4 ∂(law D).prod (offsetLaw U)) ≤ C*(U.m:ℝ)^8*s^24 := by
  obtain ⟨CE,hCE,henergy⟩ :=
    exists_coherentNativeLocalEnergy_even_bound_of_scale D E hradius hcross S 3 L hL
  obtain ⟨CH,hCH,hheight⟩ := exists_coherentNativeCellFaceMaxSq_pow_bound D E hradius hcross S 4
  let K : ℝ := (2:ℝ)^88*64
  have hK : 0 < K := by dsimp [K]; norm_num
  refine ⟨K*(CE+1+CH*L^12),by positivity,?_⟩
  intro N U P s hU hcard hs hN hp hq
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite N
  let A := augmentedJointCellDataMapOfFiniteRange G hrange U 0
  let μ := (law D).prod (offsetLaw U)
  let f : (Face U → ℝ) → ℝ := fun g => cellPotentialMaxSq U g P ^ 4
  let e : (Face U → ℝ) → ℝ := fun g => localCellEnergy U g P ^ 4
  let h : (Face U → ℝ) → ℝ := fun g => cellFaceMaxSq U g ^ 4
  let B : ℝ := K*(U.m:ℝ)^8
  have hB : 0 ≤ B := by
    change 0 ≤ K * (U.m : ℝ)^8
    exact mul_nonneg hK.le (by positivity)
  have hs0 : 0 ≤ s := by linarith
  have hgood := ae_nativeCellFace_adjacent_abs_le_one D hfinite N U
  have hjoint : ∀ᵐ a ∂μ, ∀ θ : GridOffset U, ∀ z w : Face U,
      (z.1 = w.1 ∧ z.2.val+1 = w.2.val) ∨
      (z.2 = w.2 ∧ z.1.val+1 = w.1.val) →
      |augmentedCellFaceData G U (a.1,θ) 0 w -
        augmentedCellFaceData G U (a.1,θ) 0 z| ≤ 1 :=
    Measure.quasiMeasurePreserving_fst.ae hgood
  have hpoint : ∀ᵐ a ∂μ, f (A.toFun a) ≤
      B*(e (A.toFun a)+s^8+h (A.toFun a)) := by
    filter_upwards [hjoint] with a ha
    let g := A.toFun a
    have hg := cellPotentialMaxSq_le U hU g P hs hp hq (ha a.2)
    have hp4 := pow_le_pow_left₀ (cellPotentialMaxSq_nonneg U g P) hg 4
    have hsum := coherent_add_three_pow_four_le (localCellEnergy_nonneg U g P)
      (sq_nonneg s) (cellFaceMaxSq_nonneg U g)
    change f g ≤ B*(e g+s^8+h g)
    calc
      _ ≤ ((2:ℝ)^22*(U.m:ℝ)^2*
          (localCellEnergy U g P+s^2+cellFaceMaxSq U g))^4 := by
        exact hp4
      _ = (2:ℝ)^88*(U.m:ℝ)^8*
          (localCellEnergy U g P+s^2+cellFaceMaxSq U g)^4 := by ring
      _ ≤ _ := by
        have hb := mul_le_mul_of_nonneg_left hsum
          (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) 88)
            (pow_nonneg (Nat.cast_nonneg U.m) 8))
        dsimp [B,K,e,h]
        calc
          _ ≤ (2:ℝ)^88*(U.m:ℝ)^8 *
              (64*(localCellEnergy U g P^4+(s^2)^4+cellFaceMaxSq U g^4)) := hb
          _ = _ := by ring
  have hE : (∫ a, e (A.toFun a) ∂μ) ≤ CE*s^8 :=
    henergy N U P s hs hN hp hq
  have hH : (∫ a, h (A.toFun a) ∂μ) ≤ CH*(N+1:ℝ)^12 :=
    hheight N U hcard
  have hn := pow_le_pow_left₀ (by positivity : 0 ≤ (N+1:ℝ)) hN 12
  rw [mul_pow, ← pow_mul] at hn
  have hs8 : s^8 ≤ s^24 := pow_le_pow_right₀ hs (by decide)
  change (∫ a, f (A.toFun a) ∂μ) ≤ _
  calc
    _ ≤ ∫ a, B*(e (A.toFun a)+s^8+h (A.toFun a)) ∂μ :=
      integral_mono_ae (A.integrable_comp f)
        (A.integrable_comp (fun g => B*(e g+s^8+h g))) hpoint
    _ = B*((∫ a, e (A.toFun a) ∂μ)+s^8+(∫ a, h (A.toFun a) ∂μ)) := by
      rw [integral_const_mul,
        integral_add (μ := μ) (f := fun a => e (A.toFun a) + s^8)
          (g := fun a => h (A.toFun a))
          ((A.integrable_comp e).add (integrable_const _)) (A.integrable_comp h),
        integral_add (μ := μ) (f := fun a => e (A.toFun a)) (g := fun _ => s^8)
          (A.integrable_comp e) (integrable_const _)]
      simp [μ]
    _ ≤ B*(CE*s^8+s^8+CH*(N+1:ℝ)^12) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hE (le_refl _)) hH) hB
    _ ≤ B*(CE*s^24+s^24+CH*(L^12*s^24)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs8 hCE.le) hs8)
          (mul_le_mul_of_nonneg_left hn hCH.le)) hB
    _ = _ := by dsimp [B]; ring

theorem exists_coherentNativeCellCurrentSq_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (U : Rect) (P : Datum2) (s : ℝ),
      U.m = U.n → (Fintype.card (Face U) : ℝ) ≤ 4^N →
      1 ≤ s → (N+1 : ℝ) ≤ L*s^2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2*s →
      (∫ a, nativeCellCurrentSq U (augmentedCellFaceData
        (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) N)
        U a 0) P s ∂(law D).prod (offsetLaw U)) ≤ C*(U.m:ℝ)^2*s^14 := by
  obtain ⟨CE,hCE,henergy⟩ :=
    exists_coherentNativeLocalEnergy_even_bound_of_scale D E hradius hcross S 1 L hL
  obtain ⟨CH,hCH,hheight⟩ := exists_coherentNativeCellFaceMaxSq_pow_bound D E hradius hcross S 4
  obtain ⟨CV,hCV,hpotential⟩ :=
    exists_coherentNativeCellPotentialMaxSq_four_bound D E hradius hcross S L hL
  refine ⟨524288*(1+8*(1+CH*L^12)+8*(1+CV)+CE),by positivity,?_⟩
  intro N U P s hU hcard hs hN hp hq
  let r : ℝ := U.m
  let hfinite := actualOddFiniteField D E hradius
  let G := cumulativeAugmentedFaceField D hfinite N
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω,σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite N
  let A := augmentedJointCellDataMapOfFiniteRange G hrange U 0
  let μ := (law D).prod (offsetLaw U)
  let f : (Face U → ℝ) → ℝ := fun g => nativeCellCurrentSq U g P s
  let H : (Face U → ℝ) → ℝ := fun g => cellFaceMaxSq U g ^ 4
  let V : (Face U → ℝ) → ℝ := fun g => cellPotentialMaxSq U g P ^ 4
  let X : (Face U → ℝ) → ℝ := fun g => localCellEnergy U g P ^ 2
  let a : (Face U → ℝ) → ℝ := fun g => ((1+cellFaceMaxSq U g)/s^6)^4
  let b : (Face U → ℝ) → ℝ := fun g => ((1+cellPotentialMaxSq U g P)/(r^2*s^6))^4
  let c : (Face U → ℝ) → ℝ := fun g => (localCellEnergy U g P/s^2)^2
  have hr : 1 ≤ r := by dsimp [r]; exact_mod_cast U.hm
  have hrpos : 0 < r := by linarith
  have hspos : 0 < s := by linarith
  have hE : (∫ ω, X (A.toFun ω) ∂μ) ≤ CE*s^4 :=
    henergy N U P s hs hN hp hq
  have hH : (∫ ω, H (A.toFun ω) ∂μ) ≤ CH*(N+1:ℝ)^12 :=
    hheight N U hcard
  have hV : (∫ ω, V (A.toFun ω) ∂μ) ≤ CV*r^8*s^24 :=
    hpotential N U P s hU hcard hs hN hp hq
  have hn := pow_le_pow_left₀ (by positivity : 0 ≤ (N+1:ℝ)) hN 12
  rw [mul_pow, ← pow_mul] at hn
  have hH' := hH.trans (mul_le_mul_of_nonneg_left hn hCH.le)
  have hs24 : 1 ≤ s^24 := one_le_pow₀ hs
  have hr8 : 1 ≤ r^8 := one_le_pow₀ hr
  have hr8s24 : 1 ≤ r^8*s^24 := by
    calc
      1 ≤ r^8 := hr8
      _ ≤ r^8*s^24 := le_mul_of_one_le_right (by positivity) hs24
  have ha (g : Face U → ℝ) : a g ≤ 8*(1+H g)/s^24 := by
    dsimp only [a,H]
    rw [div_pow, ← pow_mul]
    have hh := add_pow_le (by norm_num : (0:ℝ) ≤ 1) (cellFaceMaxSq_nonneg U g) 4
    norm_num at hh
    exact div_le_div_of_nonneg_right hh (by positivity)
  have hb (g : Face U → ℝ) : b g ≤ 8*(1+V g)/(r^8*s^24) := by
    dsimp only [b,V]
    rw [div_pow,mul_pow,← pow_mul,← pow_mul]
    have hh := add_pow_le (by norm_num : (0:ℝ) ≤ 1) (cellPotentialMaxSq_nonneg U g P) 4
    norm_num at hh
    exact div_le_div_of_nonneg_right hh (by positivity)
  have hc (g : Face U → ℝ) : c g = X g/s^4 := by
    dsimp only [c,X]
    rw [div_pow,← pow_mul]
  have hia : (∫ ω, a (A.toFun ω) ∂μ) ≤ 8*(1+CH*L^12) := by
    calc
      _ ≤ ∫ ω, 8*(1+H (A.toFun ω))/s^24 ∂μ :=
        integral_mono (A.integrable_comp a)
          (A.integrable_comp (fun g => 8*(1+H g)/s^24)) (fun ω => ha (A.toFun ω))
      _ = 8*(1+∫ ω, H (A.toFun ω) ∂μ)/s^24 := by
        rw [integral_div,integral_const_mul,integral_add (integrable_const _) (A.integrable_comp H)]
        simp [μ]
      _ ≤ 8*(s^24+CH*(L^12*s^24))/s^24 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hs24 hH') (by norm_num)) (by positivity)
      _ = _ := by field_simp [hspos.ne']
  have hib : (∫ ω, b (A.toFun ω) ∂μ) ≤ 8*(1+CV) := by
    calc
      _ ≤ ∫ ω, 8*(1+V (A.toFun ω))/(r^8*s^24) ∂μ :=
        integral_mono (A.integrable_comp b)
          (A.integrable_comp (fun g => 8*(1+V g)/(r^8*s^24))) (fun ω => hb (A.toFun ω))
      _ = 8*(1+∫ ω, V (A.toFun ω) ∂μ)/(r^8*s^24) := by
        rw [integral_div,integral_const_mul,integral_add (integrable_const _) (A.integrable_comp V)]
        simp [μ]
      _ ≤ 8*(r^8*s^24+CV*r^8*s^24)/(r^8*s^24) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hr8s24 hV) (by norm_num)) (by positivity)
      _ = _ := by field_simp [hrpos.ne',hspos.ne']
  have hic : (∫ ω, c (A.toFun ω) ∂μ) ≤ CE := by
    simp_rw [hc]
    rw [integral_div]
    exact (div_le_iff₀ (pow_pos hspos 4)).mpr hE
  let K : ℝ := 524288*r^2*s^14
  change (∫ ω, f (A.toFun ω) ∂μ) ≤ _
  calc
    _ ≤ ∫ ω, K*(1+a (A.toFun ω)+b (A.toFun ω)+c (A.toFun ω)) ∂μ :=
      integral_mono (A.integrable_comp f)
        (A.integrable_comp (fun g => K*(1+a g+b g+c g)))
        (fun ω => nativeCellCurrentSq_le_normalized U (A.toFun ω) P hs hp hq)
    _ = K*(1+(∫ ω, a (A.toFun ω) ∂μ)+(∫ ω, b (A.toFun ω) ∂μ)+
        (∫ ω, c (A.toFun ω) ∂μ)) := by
      rw [integral_const_mul,
        integral_add (μ := μ) (f := fun ω => 1 + a (A.toFun ω) + b (A.toFun ω))
          (g := fun ω => c (A.toFun ω))
          (((integrable_const (1:ℝ)).add (A.integrable_comp a)).add (A.integrable_comp b))
          (A.integrable_comp c),
        integral_add (μ := μ) (f := fun ω => 1 + a (A.toFun ω))
          (g := fun ω => b (A.toFun ω))
          ((integrable_const (1:ℝ)).add (A.integrable_comp a)) (A.integrable_comp b),
        integral_add (μ := μ) (f := fun _ => (1:ℝ)) (g := fun ω => a (A.toFun ω))
          (integrable_const _) (A.integrable_comp a)]
      simp [μ]
    _ ≤ K*(1+8*(1+CH*L^12)+8*(1+CV)+CE) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add_right hia 1) hib) hic)
        (by dsimp [K]; positivity)
    _ = _ := by dsimp [K,r]; ring

end

end SquareIce.InfiniteVolume.CoherentNativeCellMoments
