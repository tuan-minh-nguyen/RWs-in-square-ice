import SquareIce.Analysis.PlanarCorrectorMaximum
import SquareIce.Analysis.PlanarOccupationEvent
import SquareIce.Analysis.PlanarNormalization

/-! # Summability and almost sure spatial control of the corrector

We apply the cell maximum bound on the dyadic sequence. To keep one
exceptional set for every radius and tolerance, we first consider the
two coordinate directions and a countable set of thresholds.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000

open Filter MeasureTheory
open scoped ENNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem corrector_scale_bound {r b T s B : ℝ}
    (hb : 0 ≤ b) (hT : 0 < T) (hs : 1 ≤ s) (hB : 0 < B)
    (h₁ : r ^ 2 / T ≤ B * s ^ (-29 : ℝ))
    (h₂ : 0 < T * s / b ^ 2) (h₃ : T * s / b ^ 2 ≤ 2)
    (h₄ : 2 * B * s ^ (-29 : ℝ) ≤ 1) :
    r ≤ b ∧ (r/b) ^ 6 * s ^ 24 ≤ (2 * B) ^ 3 * s ^ (-12 : ℝ) := by
  have hb₀ : 0 < b := hb.lt_of_ne fun he => by simp [← he] at h₂
  have hs₀ := zero_lt_one.trans_le hs
  have hd : (r/b)^2 ≤ (2*B) * s ^ (-29 : ℝ) := by
    calc
      _ = r^2 / T * (T*s/b^2) / s := by field_simp
      _ ≤ B * s ^ (-29 : ℝ) * 2 / 1 := by gcongr
      _ = _ := by ring
  constructor
  · have hrb : r / b ≤ 1 := by nlinarith only [hd.trans h₄]
    exact (div_le_one hb₀).mp hrb
  · rw [show 6 = 2 * 3 from rfl, pow_mul]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hd 3)
      (by positivity : 0 ≤ s ^ 24)).trans ?_
    rw [mul_pow, mul_assoc, ← Real.rpow_mul_natCast hs₀.le, ← Real.rpow_natCast s 24,
      ← Real.rpow_add hs₀]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs (by norm_num)) (by positivity)

private theorem spatial_nonneg (D : StationaryModel) (T₀ : ℝ) (n : ℕ) :
    0 ≤ planarSpatialScale D T₀ (2 ^ n) := by
  rw [planarSpatialScale, paperSpatialScale_eq]
  exact Real.sqrt_nonneg _

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)
    {β C C₀ a K γ A δ : ℝ} {x : ℕ}
    (hparam : PlanarOccupationParameters plane.model β x C C₀ a K)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hA : 100 < γ * (A - x))
    (hδ : 0 < δ) (hδa : δ < a) (hδ' : δ < 1 / 8)

include S hS P hmix hparam hγ hγ₁ hA hδ hδa hδ'

/-- The spatial maximum estimate (qspmax) is summable in $n$. -/
theorem summable_planar_corrector_event (T₀ : ℝ) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ 2) :
    let D := plane.model
    let U := occupationCells D A
    Summable (fun n : ℕ =>
      let s := occupationScale D A n
      let R := occupationCutoff D x C₀ A n
      (commonLaw D U).real (commonCorrectorEvent U n R (pair p (s • p))
        L (planarSpatialScale D T₀ (2 ^ n)) ε)) := by
  intro D U
  obtain ⟨B, hB, hsc⟩ := hparam hγ hγ₁ hA hδ hδa hδ' zero_lt_one
  have hA₀ : 0 < A := by
    have ht := pos_of_mul_pos_right
      (show 0 < γ * (A - (x : ℝ)) by linarith only [hA]) hγ.le
    linarith only [ht, Nat.cast_nonneg (α := ℝ) x]
  have hb := tendsto_planarSpatialScale_dyadic plane S hS P hmix T₀ hA₀
  have hs : Tendsto (fun n => occupationScale D A n ^ (-29 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 29)).comp
      (tendsto_occupationScale plane S hS P hmix hA₀)
  have hsmall := hs.const_mul (2*B)
  rw [mul_zero] at hsmall
  let M := (2*L+5)^2 * (C/ε)^8
  apply Summable.of_norm_bounded_eventually_nat
    ((summable_occupationScale_neg_twelve plane S hS P hmix hA₀).mul_left (M * (2*B)^3))
  filter_upwards [hsc, hb.eventually (lt_mem_nhds zero_lt_one),
    hb.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)), hsmall.eventually (ge_mem_nhds zero_lt_one)]
    with n hn hb₁ hb₂ hs'
  obtain ⟨hT, _, hsn, _, _, hr, _, _, _, _, _, R, hleast, _, _, _, _, _, _, hloc, _⟩ := hn
  have he : occupationCutoff D x C₀ A n = R := hleast.csInf_eq
  obtain ⟨hrb, hbound⟩ := corrector_scale_bound (spatial_nonneg D T₀ n)
    (zero_lt_one.trans_le hT) hsn hB hr hb₁ hb₂ hs'
  dsimp only
  rw [Real.norm_of_nonneg measureReal_nonneg, he]
  refine (commonCorrectorEvent_le U n R D (occupationSide_pos D A n) rfl (hloc p hp) hL hε hrb).trans ?_
  rw [mul_assoc _ (_ ^ 6), mul_assoc M]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

/-- We choose one set of full measure for all real radii and tolerances,
and for all projections of norm at most two. -/
theorem ae_planar_corrector_maximum (T₀ : ℝ) :
    let D := plane.model
    let U := occupationCells D A
    ∀ᵐ b ∂commonLaw D U, ∀ L ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      let s := occupationScale D A n
      let R := occupationCutoff D x C₀ A n
      let d := planarSpatialScale D T₀ (2 ^ n)
      ∀ y : Lattice, ‖euclideanEmbed y‖ ≤ L*d →
        ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ≤ 2 →
          |commonPotential U n R (pair p (s • p)) (commonTranslate U y b)| ≤ ε*d := by
  intro D U
  let E (i : Axis) (j k n : ℕ) :=
    let p := EuclideanSpace.single i (1:ℝ)
    commonCorrectorEvent U n (occupationCutoff D x C₀ A n) (pair p (occupationScale D A n • p))
      j (planarSpatialScale D T₀ (2 ^ n)) (1 / (k+1))
  have ha (i : Axis) (j k : ℕ) : ∀ᵐ b ∂commonLaw D U, ∀ᶠ n in atTop, b ∉ E i j k n := by
    have h : Summable (fun n => (commonLaw D U).real (E i j k n)) :=
      summable_planar_corrector_event plane S hS P hmix hparam hγ hγ₁ hA hδ hδa hδ' T₀
        (Nat.cast_nonneg j) (by positivity) (by norm_num)
    apply ae_eventually_notMem
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h.tsum_ofReal_ne_top
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (ha i j)] with b hb
  intro L ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt L
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
  filter_upwards [eventually_all.mpr fun i => hb i j k] with n hn
  intro s R d y hy p hp
  have hd : 0 ≤ d := spatial_nonneg D T₀ n
  have h (i : Axis) :
      |commonPotential U n R (pair (EuclideanSpace.single i 1) (s • EuclideanSpace.single i 1))
        (commonTranslate U y b)| ≤ ε/4*d := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk.le hd)
    exact le_of_not_gt fun hbad => hn i
      ⟨y, hy.trans (mul_le_mul_of_nonneg_right hj.le hd), hbad⟩
  rw [commonPotential_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have H (i : Axis) : |p i| ≤ 2 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le p i).trans hp
  refine (Finset.sum_le_sum (g := fun _ => 2 * (ε/4*d)) (fun i _ => ?_)).trans ?_
  · rw [abs_mul]
    exact mul_le_mul (H i) (h i) (abs_nonneg _) (by norm_num)
  · simp only [Fin.sum_univ_two]
    exact le_of_eq (by ring)

end
end SquareIce.FiniteCell.ShortInterval
