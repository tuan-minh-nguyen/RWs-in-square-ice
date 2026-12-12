import SquareIce.Analysis.PlanarCommonDrift
import SquareIce.Analysis.PlanarLocalEstimates
import SquareIce.InfiniteVolume.OffsetEnergy

/-! # The spatial maximum of the corrector on the common extension

We sum over southwest corners of cells in an enlarged square. At each
corner the probability of the required offset is the reciprocal of the
area of one cell. We estimate the maximum over the whole cell by the
eighth moment in Proposition 6.12.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set
open scoped ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.FiniteCell.Grid

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

private def anchorData (U : Rect) (R : ℝ) :=
  cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U 0

private def anchorMaximum (U : Rect) (R : ℝ) (P : Datum2) (b : Ω) : ℝ :=
  ‖(localPotential U 1 one_pos ((anchorData U R).toFun b) P).1‖

private theorem anchorMaximum_tail (D : StationaryModel) {r : ℕ} (hr : 0 < r)
    {U : Rect} (hU : U = smallSquare r hr) {R s C δ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (h : PlanarLocalEstimates D hr R s C δ p) {t : ℝ} (ht : 0 < t) :
    (law D).real {b | t ^ 8 ≤ anchorMaximum U R (pair p (s • p)) b ^ 8} ≤
      (C * r * s ^ 3) ^ 8 / t ^ 8 := by
  subst U
  let W := smallSquare r hr
  let F := anchorMaximum W R (pair p (s • p))
  have hi : Integrable (fun b => F b ^ 8) (law D) :=
    (anchorData W R).integrable_comp (fun g =>
      ‖(localPotential W 1 one_pos g (pair p (s • p))).1‖ ^ 8)
  have hn (b) : 0 ≤ F b ^ 8 := by positivity
  have h₀ : 0 ≤ ∫ b, F b ^ 8 ∂law D := integral_nonneg hn
  have hb : (∫ b, F b ^ 8 ∂law D) ^ (1 / 8 : ℝ) ≤ C * r * s ^ 3 := h.2.2.1
  have he := pow_le_pow_left₀ (Real.rpow_nonneg h₀ _) hb 8
  rw [show (1 / 8 : ℝ) = ((8 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow h₀ (by decide : (8 : ℕ) ≠ 0)] at he
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi (t ^ 8)).trans he

private theorem offset_zero_probability (U : Rect) :
    (offsetLaw U).real {0} = ((U.m : ℝ) * U.n)⁻¹ := by
  rw [Measure.real, offsetLaw, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), PMF.uniformOfFintype_apply]
  simp [GridOffset, Fintype.card_prod, ZMod.card]

private theorem anchor_near (U : Rect) (θ : GridOffset U) (y : Lattice)
    {L b : ℝ} (hm : (U.m : ℝ) ≤ b) (hn : (U.n : ℝ) ≤ b)
    (hy : ‖euclideanEmbed y‖ ≤ L*b) :
    let N := ⌈(L+1)*b⌉₊
    let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
    cellAnchor U θ y ∈ I ×ˢ I := by
  intro N I
  have hc (x : ℤ) (k : ℕ) (hk : (k : ℝ) ≤ b) (hx : |(x : ℝ)| ≤ L*b) :
      x - (k : ℤ) ∈ I := by
    have hN : (L+1)*b ≤ N := Nat.le_ceil _
    have hp : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    apply Finset.mem_Icc.mpr
    have hh := abs_le.mp hx
    constructor
    · exact_mod_cast (show -(N : ℝ) ≤ x - (k : ℝ) by linarith only [hN, hh.1, hk])
    · exact_mod_cast (show (x : ℝ) - k ≤ N by linarith only [hN, hh.2, hp, hk])
  have hsq := euclideanEmbed_norm_sq y
  unfold sqNorm at hsq
  have h₁ : |(y.1 : ℝ)| ≤ ‖euclideanEmbed y‖ := by
    nlinarith only [hsq, sq_abs (y.1 : ℝ), sq_nonneg (y.2 : ℝ), norm_nonneg (euclideanEmbed y)]
  have h₂ : |(y.2 : ℝ)| ≤ ‖euclideanEmbed y‖ := by
    nlinarith only [hsq, sq_abs (y.2 : ℝ), sq_nonneg (y.1 : ℝ), norm_nonneg (euclideanEmbed y)]
  exact Finset.mem_product.mpr
    ⟨hc _ _ ((Nat.cast_le.mpr (localCoordinate_lt θ.1 y.1).le).trans hm) (h₁.trans hy),
      hc _ _ ((Nat.cast_le.mpr (localCoordinate_lt θ.2 y.2).le).trans hn) (h₂.trans hy)⟩

variable (U : ℕ → Rect) (n : ℕ) (R : ℝ) (P : Datum2)

private theorem anchor_event (a : CommonEnvironment U) (y : Lattice) {t : ℝ}
    (ht : 0 ≤ t) (h : t < |commonPotential U n R P (commonTranslate U y a)|) :
    let z := cellAnchor (U n) (a.2 n) y
    commonProjection U n (commonTranslate U z a) ∈
      {b | t ^ 8 ≤ anchorMaximum (U n) R P b ^ 8} ×ˢ ({0} : Set (GridOffset (U n))) := by
  intro z
  let G := planarAugmentedFaceField R
  let c := commonProjection U n a
  let d := augmentedJointTranslate (U n) z c
  have hd : d.2 = 0 := by
    change a.2 n - offsetCast (U n) z = 0
    rw [show offsetCast (U n) z = a.2 n from offsetCast_cellAnchor .., sub_self]
  have hz : cellAnchor (U n) d.2 (y-z) = 0 := by
    apply add_right_cancel (b := z)
    exact (cellAnchor_translate (U n) (a.2 n) y z).trans (zero_add z).symm
  have he : augmentedCellFaceData G (U n) c y = (anchorData (U n) R).toFun d.1 := by
    rw [← augmentedCellFaceData_translate G (U n) z y c]
    change augmentedCellFaceData (planarAugmentedFaceField R) (U n) d (y-z) = _
    rw [planarAugmentedFaceField_cellData, hz]
    rfl
  rw [commonProjection_translate]
  refine ⟨pow_le_pow_left₀ ht (h.le.trans ?_) _, hd⟩
  rw [commonPotential_translate]
  change |(localPotential (U n) 1 one_pos (augmentedCellFaceData G (U n) c y) P).1
    (gridVertex (U n) c.2 y)| ≤ anchorMaximum (U n) R P d.1
  rw [he, ← Real.norm_eq_abs]
  exact norm_le_pi_norm _ _

/-- Event in (qspmax) for a scalar projection of the corrector. -/
def commonCorrectorEvent (L b ε : ℝ) : Set (CommonEnvironment U) :=
  {a | ∃ y : Lattice, ‖euclideanEmbed y‖ ≤ L*b ∧
    ε*b < |commonPotential U n R P (commonTranslate U y a)|}

/-- At a fixed scale we estimate the maximum on a Euclidean ball.
At each possible corner we also require the corresponding grid offset. -/
theorem commonCorrectorEvent_le (D : StationaryModel) {r : ℕ} (hr : 0 < r)
    (hU : U n = smallSquare r hr) {s C δ b L ε : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (h : PlanarLocalEstimates D hr R s C δ p)
    (hL : 0 ≤ L) (hε : 0 < ε) (hb : (r : ℝ) ≤ b) :
    (commonLaw D U).real (commonCorrectorEvent U n R (pair p (s • p)) L b ε) ≤
      (2*L+5) ^ 2 * (C/ε) ^ 8 * (r/b) ^ 6 * s ^ 24 := by
  let N := ⌈(L+1)*b⌉₊
  let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let A := {a | (ε*b)^8 ≤ anchorMaximum (U n) R (pair p (s • p)) a ^ 8}
  let E (z : Lattice) := (commonProjection U n ∘ commonTranslate U z) ⁻¹'
    (A ×ˢ ({0} : Set (GridOffset (U n))))
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hb' := hr'.trans hb
  have hb₀ : 0 < b := zero_lt_one.trans_le hb'
  have h₁ : (U n).m = r := by rw [hU]; rfl
  have h₂ : (U n).n = r := by rw [hU]; rfl
  have hsub : commonCorrectorEvent U n R (pair p (s • p)) L b ε ⊆
      ⋃ z ∈ I ×ˢ I, E z := by
    rintro a ⟨y, hy, ha⟩
    exact mem_iUnion₂.mpr ⟨_, anchor_near (U n) (a.2 n) y (by rwa [h₁]) (by rwa [h₂]) hy,
      anchor_event U n R _ a y (by positivity : 0 ≤ ε*b) ha⟩
  have he (z : Lattice) : (commonLaw D U).real (E z) ≤
      (C * r * s ^ 3) ^ 8 / (ε*b)^8 * ((r : ℝ) * r)⁻¹ := by
    have hP := (measurePreserving_commonProjection D U n).comp (measurePreserving_commonTranslate D U z)
    refine (ENNReal.toReal_mono (measure_ne_top _ _)
      (hP.measure_preimage_le (A ×ˢ ({0} : Set (GridOffset (U n)))))).trans ?_
    rw [← Measure.real, measureReal_prod_prod, offset_zero_probability, h₁, h₂]
    exact mul_le_mul_of_nonneg_right (anchorMaximum_tail D hr hU h (by positivity)) (by positivity)
  have hI : I.card = 2*N+1 := by
    rw [show I = Finset.Icc (-(N : ℤ)) (N : ℤ) from rfl, Int.card_Icc]
    omega
  have hc : ((I ×ˢ I).card : ℝ) ≤ ((2*L+5)*b)^2 := by
    rw [Finset.card_product, hI, Nat.cast_mul, ← sq]
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    have hN : (N : ℝ) < (L+1)*b + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ E).trans
    ((Finset.sum_le_sum fun z _ => he z).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  have hr₀ : 0 < (r : ℝ) := by positivity
  field_simp

end
end SquareIce.FiniteCell.ShortInterval
