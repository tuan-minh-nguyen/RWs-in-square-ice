import SquareIce.Analysis.Occupation.OccupationMixing
import SquareIce.InfiniteVolume.TiledResidualEnergy

/-! # Spatial averages under the uniform grid offset -/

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

variable {ι α : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace α]

/-- Normalized sum on a nonempty finite set of indices. -/
def avg (f : ι → ℝ) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i

lemma avg_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

lemma avg_le {f : ι → ℝ} {B : ℝ} (h : ∀ i, f i ≤ B) : avg f ≤ B := by
  refine (avg_mono h).trans_eq ?_
  simp [avg, Fintype.card_ne_zero]

lemma abs_avg_le {f : ι → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) : |avg f| ≤ B := by
  refine le_trans ?_ (avg_le h)
  rw [avg, avg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

lemma avg_sub_const (f : ι → ℝ) (a : ℝ) : avg (fun i => f i - a) = avg f - a := by
  simp [avg, Finset.sum_sub_distrib, mul_sub, Fintype.card_ne_zero]

lemma avg_sq_le (f : ι → ℝ) : avg f ^ 2 ≤ avg (fun i => f i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [avg, avg, mul_pow]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  have : 0 < (Fintype.card ι : ℝ) := by positivity
  field_simp

omit [Nonempty ι] in
lemma measurable_avg {f : ι → α → ℝ} (h : ∀ i, Measurable (f i)) :
    Measurable (fun a => avg (fun i => f i a)) :=
  (Finset.measurable_fun_sum _ (fun i _ => h i)).const_mul _

omit [Nonempty ι] in
lemma integral_avg {μ : Measure α} {f : ι → α → ℝ} (h : ∀ i, Integrable (f i) μ) :
    (∫ a, avg (fun i => f i a) ∂μ) = avg (fun i => ∫ a, f i a ∂μ) := by
  unfold avg
  rw [integral_const_mul, integral_finsetSum _ fun i _ => h i]

lemma sq_int {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} {K : ℝ}
    (hf : Measurable f) (hb : ∀ a, |f a| ≤ K) : Integrable (fun a => f a ^ 2) μ :=
  Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (K ^ 2) (ae_of_all _ fun a => by
    simpa only [Real.norm_eq_abs, ← abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb a) 2)

lemma avg_sq_integral_le {μ : Measure α} {f : ι → α → ℝ} {B : ℝ}
    (hi : ∀ i, Integrable (fun a => f i a ^ 2) μ)
    (h : ∀ i, (∫ a, f i a ^ 2 ∂μ) ≤ B) :
    (∫ a, avg (fun i => f i a) ^ 2 ∂μ) ≤ B := by
  have hI : Integrable (fun a => avg (fun i => f i a ^ 2)) μ :=
    (integrable_finsetSum _ fun i _ => hi i).const_mul _
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hI
    (ae_of_all _ fun _ => avg_sq_le _)).trans ((integral_avg hi).trans_le (avg_le h))

lemma integral_avg_sq_le_of_offdiag {μ : Measure α} [IsFiniteMeasure μ]
    {f : ι → α → ℝ} (hf : ∀ i, Measurable (f i)) {K B A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ i x, |f i x| ≤ K) (hd : ∀ i, (∫ x, f i x ^ 2 ∂μ) ≤ B)
    (hc : ∀ i j, i ≠ j → (∫ x, f i x * f j x ∂μ) ≤ A) :
    (∫ x, avg (fun i => f i x) ^ 2 ∂μ) ≤ B / Fintype.card ι + A := by
  classical
  have hi (i j : ι) : Integrable (fun x => f i x * f j x) μ :=
    Integrable.of_bound ((hf i).mul (hf j)).aestronglyMeasurable (K * K)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hb i x) (hb j x) (abs_nonneg _) ((abs_nonneg _).trans (hb i x)))
  have he (x : α) : avg (fun i => f i x) ^ 2 = avg (fun i => avg (fun j => f i x * f j x)) := by
    simp only [avg, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  simp_rw [he]
  rw [integral_avg (f := fun i x => avg (fun j => f i x * f j x))
    (fun i => (integrable_finsetSum _ fun j _ => hi i j).const_mul _)]
  apply avg_le
  intro i
  rw [integral_avg (hi i)]
  have hh (j : ι) : (∫ x, f i x * f j x ∂μ) ≤ (if i = j then B else 0) + A := by
    split_ifs with hij
    · subst j
      simpa only [sq] using (hd i).trans (le_add_of_nonneg_right hA)
    · simpa using hc i j hij
  refine (avg_mono hh).trans_eq ?_
  simp [avg, Finset.sum_add_distrib, mul_add, Fintype.card_ne_zero, div_eq_mul_inv,
    mul_comm B]

variable {U : Rect}

def shiftAverage (Y : ι → Lattice) (b : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) : ℝ := avg fun i => b (jointTranslate U (Y i) a)

omit [Nonempty ι] in
lemma measurable_shiftAverage (D : StationaryModel) (Y : ι → Lattice)
    {b : Environment × GridOffset U → ℝ} (hb : Measurable b) :
    Measurable (shiftAverage Y b) :=
  measurable_avg (f := fun i => b ∘ jointTranslate U (Y i))
    (fun i => hb.comp (measurePreserving_jointTranslate D U (Y i)).measurable)

lemma abs_shiftAverage_le (Y : ι → Lattice)
    {b : Environment × GridOffset U → ℝ} {K : ℝ} (hb : ∀ a, |b a| ≤ K)
    (a : Environment × GridOffset U) : |shiftAverage Y b a| ≤ K :=
  abs_avg_le (fun i => hb (jointTranslate U (Y i) a))

lemma integral_shiftAverage_sq_le (D : StationaryModel) (Y : ι → Lattice)
    {b : Environment × GridOffset U → ℝ} {K : ℝ} (hm : Measurable b) (hb : ∀ a, |b a| ≤ K) :
    (∫ a, shiftAverage Y b a ^ 2 ∂jointLaw D U) ≤ ∫ a, b a ^ 2 ∂jointLaw D U := by
  apply avg_sq_integral_le (f := fun i a => b (jointTranslate U (Y i) a))
  · exact fun i => sq_int (hm.comp (measurePreserving_jointTranslate D U (Y i)).measurable) (fun _ => hb _)
  · intro i
    exact ((measurePreserving_jointTranslate D U (Y i)).integral_comp
      (show MeasurableEmbedding (jointTranslate U (Y i)) from
        (jointTranslateEquiv D U (Y i)).measurableEmbedding) (fun a => b a ^ 2)).le

def offsetPoint (U : Rect) (θ : GridOffset U) : Lattice := (θ.1.val, θ.2.val)

lemma offsetCast_offsetPoint (U : Rect) (θ : GridOffset U) :
    offsetCast U (offsetPoint U θ) = θ := by
  ext <;> simp [offsetCast, offsetPoint]

/-- Averaging translates over a full period removes the dependence of
the conditional mean on the initial offset. -/
theorem integral_shiftAverage_offset (D : StationaryModel)
    {b : Environment × GridOffset U → ℝ} {K : ℝ} (hm : Measurable b)
    (hb : ∀ a, |b a| ≤ K) (θ : GridOffset U) :
    (∫ ω, shiftAverage (offsetPoint U) b (ω, θ) ∂D.π) = ∫ a, b a ∂jointLaw D U := by
  let F (η : GridOffset U) := ∫ ω, b (ω, η) ∂D.π
  have hI : Integrable b (jointLaw D U) :=
    Integrable.of_bound hm.aestronglyMeasurable K (ae_of_all _ hb)
  let f (η : GridOffset U) (ω : Environment) := b (jointTranslate U (offsetPoint U η) (ω, θ))
  have he (η : GridOffset U) (ω : Environment) :
      f η ω = b (translate (offsetPoint U η) ω, θ - η) := by
    simp only [f, jointTranslate, offsetCast_offsetPoint]
  have hi (η : GridOffset U) : Integrable (f η) D.π := by
    simp_rw [funext (he η)]
    exact Integrable.of_bound (hm.comp ((D.stationary _).measurable.prodMk
      measurable_const)).aestronglyMeasurable K (ae_of_all _ fun _ => hb _)
  have he' (η : GridOffset U) : (∫ ω, f η ω ∂D.π) = F (θ - η) := by
    simp_rw [he]
    exact (D.stationary _).integral_comp' (f := translateEquiv (offsetPoint U η))
      (fun ω => b (ω, θ - η))
  change (∫ ω, avg (fun η => f η ω) ∂D.π) = _
  rw [integral_avg hi, integral_prod_symm _ hI, integral_offset_eq_area_inv_sum]
  simp_rw [he']
  rw [avg, show (∑ i, F (θ - i)) = ∑ i, F i from Equiv.sum_comp (Equiv.subLeft θ) F, Fintype.sum_prod_type]
  simp only [F, Fintype.card_prod, ZMod.card, Nat.cast_mul, area]

lemma offset_local {b : Environment × GridOffset U → ℝ} {L : ℕ}
    (hm : U.m ≤ L) (hn : U.n ≤ L)
    (hl : ∀ (θ : GridOffset U) {ω η}, BoxArrowAgreement L ω η → b (ω, θ) = b (η, θ))
    (θ : GridOffset U) {ω η : Environment} (he : BoxArrowAgreement (2 * L) ω η) :
    shiftAverage (offsetPoint U) b (ω, θ) = shiftAverage (offsetPoint U) b (η, θ) := by
  unfold shiftAverage
  congr 1
  funext k
  apply hl
  intro x hx hy
  have hk := k.1.val_lt
  have hk' := k.2.val_lt
  apply he (x + offsetPoint U k) <;>
    simp only [offsetPoint, Prod.fst_add, Prod.snd_add, abs_le] at * <;> omega

end Occupation
end
end SquareIce.FiniteCell.ShortInterval
