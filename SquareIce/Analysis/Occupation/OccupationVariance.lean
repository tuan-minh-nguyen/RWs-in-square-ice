import SquareIce.Analysis.Occupation.OccupationAverage

/-! # Variance of the spatial averages for Proposition 6.13 -/

set_option autoImplicit false
set_option maxHeartbeats 850000

open scoped ENNReal
open MeasureTheory Set
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.ComponentBandBridge.O3LocalDependence
open SquareIce.RaySpinka NativeCellCovariance NativeColoringCoupling

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

namespace Occupation

variable {U : Rect}

def samplePoint (N t : ℕ) (i : Fin N) : Lattice := (2 * (t : ℤ) * i.val, 0)

lemma samplePoint_separated {L t N : ℕ} (hL : 1 ≤ L) (ht : 2 * L ≤ t)
    {i j : Fin N} (hij : i ≠ j) :
    (↑(colorCube (samplePoint N t j) L) : Set Lattice) ⊆
      outsideColorCube (samplePoint N t i) t := by
  intro x hx hy
  have h₁ := abs_le.mp (mem_colorCube.mp hx).1
  have h₂ := abs_le.mp (mem_colorCube.mp hy).1
  simp only [samplePoint] at h₁ h₂
  have h : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hpos : (0 : ℤ) ≤ 2 * (t : ℤ) := by positivity
  rcases lt_or_gt_of_ne h with h | h
  · have h' := mul_le_mul_of_nonneg_left (show (i.val : ℤ) + 1 ≤ j.val by omega) hpos
    linarith
  · have h' := mul_le_mul_of_nonneg_left (show (j.val : ℤ) + 1 ≤ i.val by omega) hpos
    linarith

private lemma integral_local_centered (D : StationaryModel)
    {b : Environment × GridOffset U → ℝ} {K : ℝ} (hb : Measurable b)
    (hbK : ∀ a, |b a| ≤ K) (z : Lattice) (θ : GridOffset U) :
    (∫ ω, (shiftAverage (offsetPoint U) b (jointTranslate U z (ω, θ)) -
      ∫ a, b a ∂jointLaw D U) ∂D.π) = 0 := by
  let F := shiftAverage (offsetPoint U) b
  have hf : Measurable F := measurable_shiftAverage D _ hb
  have hi : Integrable (fun ω => F (jointTranslate U z (ω, θ))) D.π :=
    Integrable.of_bound ((hf.comp (measurePreserving_jointTranslate D U z).measurable).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable K
        (ae_of_all _ fun _ => abs_shiftAverage_le _ hbK _)
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
  apply sub_eq_zero.mpr
  exact ((D.stationary z).integral_comp' (f := translateEquiv z)
    (fun ω => F (ω, θ - offsetCast U z))).trans (integral_shiftAverage_offset D hb hbK _)

private lemma integral_centered_square (D : StationaryModel)
    {b : Environment × GridOffset U → ℝ} {K : ℝ} (hb : Measurable b)
    (hbK : ∀ a, |b a| ≤ K) :
    (∫ a, (b a - ∫ x, b x ∂jointLaw D U)^2 ∂jointLaw D U) ≤
      ∫ a, b a ^ 2 ∂jointLaw D U := by
  let μ := jointLaw D U
  let m := ∫ x, b x ∂μ
  have hi : Integrable b μ := Integrable.of_bound hb.aestronglyMeasurable K (ae_of_all _ hbK)
  simp_rw [sub_sq]
  have hsub : Integrable (fun a => b a ^ 2 - 2 * b a * m) μ :=
    (sq_int hb hbK).sub ((hi.const_mul 2).mul_const m)
  rw [integral_add hsub (integrable_const _),
    integral_sub (sq_int hb hbK) ((hi.const_mul 2).mul_const m), integral_mul_const,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  change _ - 2 * m * m + m ^ 2 ≤ _
  nlinarith [sq_nonneg m]

/-- We first average over a full period of the offsets, then over separated
translates. We estimate the diagonal by the second moment before truncation. -/
theorem exists_spatial_variance_bound (D : StationaryModel) (hmix : ConditionalLocalMixing D)
    {γ : ℝ} (hγ : 0 < γ) (hαγ : γ < hmix.choose) :
    ∃ C > (0 : ℝ), ∀ (U : Rect) (L t N : ℕ), 1 ≤ L → U.m ≤ L → U.n ≤ L →
      2 * (2 * L) ≤ t → 0 < N →
      ∀ (b : Environment × GridOffset U → ℝ) (K : ℝ), 0 ≤ K → Measurable b →
      (∀ a, |b a| ≤ K) →
      (∀ (θ : GridOffset U) {ω η}, BoxArrowAgreement L ω η → b (ω, θ) = b (η, θ)) →
      let F := shiftAverage (offsetPoint U) b
      let m := ∫ a, b a ∂jointLaw D U
      (∫ a, (shiftAverage (samplePoint N t) F a - m)^2 ∂jointLaw D U) ≤
        (∫ a, b a ^ 2 ∂jointLaw D U) / N + C * K^2 * ((2 * L : ℝ) / t)^γ := by
  obtain ⟨C, hC, hc⟩ := exists_occupation_covariance_bound D hmix hγ hαγ
  refine ⟨4 * C, by positivity, ?_⟩
  intro U L t N hL hm hn ht hN b K hK hb hbk hloc F m
  let _ : NeZero N := ⟨hN.ne'⟩
  let X (i : Fin N) (a : Environment × GridOffset U) :=
    F (jointTranslate U (samplePoint N t i) a) - m
  have hFm : Measurable F := measurable_shiftAverage D _ hb
  have hFk : ∀ a, |F a| ≤ K := abs_shiftAverage_le _ hbk
  have hmk : |m| ≤ K := by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := jointLaw D U) (f := b) (ae_of_all _ hbk)
  have hXm (i : Fin N) : Measurable (X i) :=
    (hFm.comp (measurePreserving_jointTranslate D U _).measurable).sub_const _
  have hXk (i : Fin N) (a) : |X i a| ≤ 2 * K :=
    (abs_sub _ _).trans (by linarith only [hFk (jointTranslate U (samplePoint N t i) a), hmk])
  have hd (i : Fin N) :
      (∫ a, X i a ^ 2 ∂jointLaw D U) ≤ ∫ a, b a ^ 2 ∂jointLaw D U := by
    refine le_trans (le_of_eq ((measurePreserving_jointTranslate D U (samplePoint N t i)).integral_comp'
      (f := jointTranslateEquiv D U _) (fun a => (F a - m)^2))) ?_
    have he : (∫ a, F a ∂jointLaw D U) = m := by
      rw [integral_prod_symm _ (Integrable.of_bound hFm.aestronglyMeasurable K (ae_of_all _ hFk))]
      simp_rw [show ∀ θ, (∫ ω, F (ω, θ) ∂D.π) = m from integral_shiftAverage_offset D hb hbk]
      simp
    rw [← he]
    exact (integral_centered_square D hFm hFk).trans (integral_shiftAverage_sq_le D _ hb hbk)
  have hoff (i j : Fin N) (hij : i ≠ j) :
      (∫ a, X i a * X j a ∂jointLaw D U) ≤ 4 * C * K^2 * ((2 * L : ℝ) / t)^γ := by
    have hi : Integrable (fun a => X i a * X j a) (jointLaw D U) :=
      Integrable.of_bound ((hXm i).mul (hXm j)).aestronglyMeasurable (2*K*(2*K))
        (ae_of_all _ fun a => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hXk _ _) (hXk _ _) (abs_nonneg _) (by positivity))
    rw [integral_prod_symm _ hi]
    refine le_trans (integral_mono hi.integral_prod_right (integrable_const (4 * C * K^2 * ((2 * L : ℝ) / t)^γ)) ?_)
      (by rw [integral_const, probReal_univ, one_smul])
    intro θ
    have hloc' (k : Fin N) (ω η : Environment)
        (h : BoxArrowAgreement (2*L) (translate (samplePoint N t k) ω)
          (translate (samplePoint N t k) η)) : X k (ω, θ) = X k (η, θ) :=
      congrArg (· - m) (offset_local hm hn hloc _ h)
    have h := hc (2 * L) t (by omega) ht _ _ (samplePoint_separated (by omega) ht hij)
      (fun ω => X i (ω, θ)) (fun ω => X j (ω, θ)) (2*K) (by positivity)
      ((hXm i).comp (measurable_id.prodMk measurable_const))
      ((hXm j).comp (measurable_id.prodMk measurable_const))
      (fun _ => hXk _ _) (fun _ => hXk _ _) (hloc' i) (hloc' j)
    have hz : (∫ ω, X i (ω, θ) ∂D.π) = 0 := integral_local_centered D hb hbk _ _
    rw [hz, zero_mul, sub_zero, Nat.cast_mul, Nat.cast_ofNat] at h
    exact (le_abs_self _).trans (h.trans_eq (by ring))
  simp_rw [shiftAverage, ← avg_sub_const]
  simpa only [Fintype.card_fin] using integral_avg_sq_le_of_offdiag
    (μ := jointLaw D U) hXm (by positivity) hXk hd hoff

end Occupation
end
end SquareIce.FiniteCell.ShortInterval
