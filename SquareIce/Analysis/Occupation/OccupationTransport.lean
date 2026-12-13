import SquareIce.Analysis.Occupation.OccupationVariance
import SquareIce.Probability.TiledCorrectorForwardBackwardCurrent

/-! # Writing a difference of spatial averages as a divergence -/

set_option autoImplicit false
set_option maxHeartbeats 850000

open scoped ENNReal
open MeasureTheory Set
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.ComponentBandBridge.O3LocalDependence
open SquareIce.RaySpinka NativeCellCovariance NativeColoringCoupling

open SquareIce.FullPlaneWalk TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

namespace Occupation

variable {U : Rect}

def segmentSum (b : Environment × GridOffset U → ℝ) (z : Lattice) (i : Axis) (n : ℕ)
    (a : Environment × GridOffset U) : ℝ :=
  ∑ j ∈ Finset.range n, b (jointTranslate U (z + (j+1) • step i) a)

lemma segmentSum_sub (b : Environment × GridOffset U → ℝ) (z : Lattice) (i : Axis) (n : ℕ)
    (a : Environment × GridOffset U) :
    segmentSum b z i n (jointTranslate U (-step i) a) - segmentSum b z i n a =
      b (jointTranslate U z a) - b (jointTranslate U (z + n • step i) a) := by
  have h (j : ℕ) : z + (j + 1) • step i + -step i = z + j • step i := by
    rw [succ_nsmul]
    abel
  simp only [segmentSum, ← jointTranslate_add, h, ← Finset.sum_sub_distrib]
  simpa using Finset.sum_range_sub' (fun j => b (jointTranslate U (z + j • step i) a)) n

lemma segmentSum_measurable (D : StationaryModel) {b : Environment × GridOffset U → ℝ}
    (hm : Measurable b) (z : Lattice) (i : Axis) (n : ℕ) :
    Measurable (segmentSum b z i n) :=
  Finset.measurable_fun_sum _ fun _ _ => hm.comp (measurePreserving_jointTranslate D U _).measurable

lemma segmentSum_abs {b : Environment × GridOffset U → ℝ} {K d : ℝ}
    (hK : 0 ≤ K) (hb : ∀ a, |b a| ≤ K) (z : Lattice) (i : Axis) {n : ℕ}
    (hn : (n : ℝ) ≤ d) (a : Environment × GridOffset U) : |segmentSum b z i n a| ≤ d * K := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => K) fun _ _ => hb _).trans ?_
  simpa using mul_le_mul_of_nonneg_right hn hK

lemma segmentSum_sq (D : StationaryModel) {b : Environment × GridOffset U → ℝ} {K d : ℝ}
    (hm : Measurable b) (hb : ∀ a, |b a| ≤ K) (z : Lattice) (i : Axis) {n : ℕ}
    (hn : (n : ℝ) ≤ d) :
    (∫ a, segmentSum b z i n a ^ 2 ∂jointLaw D U) ≤
      d ^ 2 * (∫ a, b a ^ 2 ∂jointLaw D U) := by
  let f (j : ℕ) (a : Environment × GridOffset U) := b (jointTranslate U (z + (j+1) • step i) a)
  have hi (j : ℕ) : Integrable (fun a => f j a ^ 2) (jointLaw D U) :=
    sq_int (hm.comp (measurePreserving_jointTranslate D U _).measurable) fun _ => hb _
  have he (j : ℕ) : (∫ a, f j a ^ 2 ∂jointLaw D U) = ∫ a, b a ^ 2 ∂jointLaw D U :=
    (measurePreserving_jointTranslate D U _).integral_comp'
      (f := jointTranslateEquiv D U _) (fun a => b a ^ 2)
  have h (a : Environment × GridOffset U) :
      segmentSum b z i n a ^ 2 ≤ (n : ℝ) * ∑ j ∈ Finset.range n, f j a ^ 2 := by
    simpa [segmentSum, f] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
      (fun _ => (1 : ℝ)) (fun j => f j a)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((integrable_finsetSum _ fun j _ => hi j).const_mul (n : ℝ)) (ae_of_all _ h)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hi j)]
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn 2)
    (integral_nonneg fun _ => sq_nonneg _)

/-- We transport from the origin first along the horizontal axis and then vertically. -/
theorem exists_transport_current (D : StationaryModel) {b : Environment × GridOffset U → ℝ}
    {K : ℝ} (hm : Measurable b) (hK : 0 ≤ K) (hb : ∀ a, |b a| ≤ K)
    {t N : ℕ} (ht : U.m ≤ t) (ht' : U.n ≤ t) (hN : 0 < N) :
    ∃ W : Axis → Environment × GridOffset U → ℝ,
      (∀ i, Measurable (W i)) ∧ (∀ i a, |W i a| ≤ (4 * (N : ℝ) * t) * K) ∧
      (∀ a, qfbCurrentDivergence U W a =
        b a - shiftAverage (samplePoint N t) (shiftAverage (offsetPoint U) b) a) ∧
      (∫ a, qfbCurrentSquaredNorm W a ∂jointLaw D U) ≤
        2 * (4 * (N : ℝ) * t) ^ 2 * (∫ a, b a ^ 2 ∂jointLaw D U) := by
  let : NeZero N := ⟨hN.ne'⟩
  let ι := Fin N × GridOffset U
  let k (y : ι) := 2 * t * y.1.val + y.2.1.val
  let l (y : ι) := y.2.2.val
  let d := 4 * (N : ℝ) * t
  let n (i : Axis) (y : ι) := if i = 0 then k y else l y
  let z (i : Axis) (y : ι) : Lattice := if i = 0 then 0 else k y • step 0
  let G (i : Axis) (y : ι) := segmentSum b (z i y) i (n i y)
  let W (i : Axis) (a : Environment × GridOffset U) := avg fun y => G i y a
  have hn (i : Axis) (y : ι) : (n i y : ℝ) ≤ d := by
    have h₁ := Nat.mul_le_mul_left (2*t) y.1.isLt.le
    have h₂ := y.2.1.val_lt
    have h₃ := y.2.2.val_lt
    have h₄ : t ≤ N * t := Nat.le_mul_of_pos_left t hN
    have h : n i y ≤ 4 * N * t := by
      unfold n k l
      split <;> nlinarith
    unfold d
    exact_mod_cast h
  have hG (i : Axis) (y : ι) : Measurable (G i y) := segmentSum_measurable D hm _ _ _
  have hB (i : Axis) (y : ι) (a) : |G i y a| ≤ d * K :=
    segmentSum_abs hK hb _ _ (hn i y) a
  have hW (i : Axis) : Measurable (W i) := measurable_avg (hG i)
  have hBW (i : Axis) (a) : |W i a| ≤ d * K := abs_avg_le fun y => hB i y a
  refine ⟨W, hW, hBW, ?_, ?_⟩
  · intro a
    have h (y : ι) :
        G 0 y (jointTranslate U (-step 0) a) - G 0 y a +
        (G 1 y (jointTranslate U (-step 1) a) - G 1 y a) =
          b a - b (jointTranslate U (offsetPoint U y.2) (jointTranslate U (samplePoint N t y.1) a)) := by
      have hz : k y • step 0 + l y • step 1 = offsetPoint U y.2 + samplePoint N t y.1 := by
        ext <;> simp [k, l, offsetPoint, samplePoint]
        ring
      simp only [G, segmentSum_sub, n, z, if_true, one_ne_zero, if_false, zero_add,
        jointTranslate_zero, hz, jointTranslate_add U (offsetPoint U y.2)]
      ring
    have he : qfbCurrentDivergence U W a = avg (fun y : ι =>
        b a - b (jointTranslate U (offsetPoint U y.2) (jointTranslate U (samplePoint N t y.1) a))) := by
      simp_rw [← h]
      simp only [qfbCurrentDivergence, Fin.sum_univ_two, qfbCurrentTranslate, W, avg,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
      ring
    rw [he]
    simp only [ι, shiftAverage, avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hc : (0 : ℝ) < Fintype.card (Fin N) := by positivity
    have hd : (0 : ℝ) < Fintype.card (GridOffset U) := by positivity
    field_simp
  · have hs (i : Axis) : (∫ a, W i a ^ 2 ∂jointLaw D U) ≤
        d ^ 2 * (∫ a, b a ^ 2 ∂jointLaw D U) :=
      avg_sq_integral_le (f := G i) (fun y => sq_int (hG i y) (hB i y))
        (fun y => segmentSum_sq D hm hb _ _ (hn i y))
    simp only [qfbCurrentSquaredNorm, Fin.sum_univ_two]
    rw [integral_add (sq_int (hW 0) (hBW 0)) (sq_int (hW 1) (hBW 1)), mul_assoc 2, two_mul]
    exact add_le_add (hs 0) (hs 1)

end Occupation
end
end SquareIce.FiniteCell.ShortInterval
