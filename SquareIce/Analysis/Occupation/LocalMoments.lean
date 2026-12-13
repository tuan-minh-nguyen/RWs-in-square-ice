import SquareIce.Analysis.Occupation.FaceMoments
import SquareIce.Analysis.Occupation.CellAdjacent
import SquareIce.InfiniteVolume.NativeO3PotentialMoments

/-!
# Proposition 6.12. Cell moments for the planar radius cutoff

We control both base densities, both currents, the fourth powers of the edge
fields and the eighth powers of the potentials by the same integrable
function of the minimizing energy and the face maximum.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.NativeO3MaximumMoments
open SquareIce.InfiniteVolume.NativeO3PotentialMoments
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.FiniteCell.Grid

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private def localMomentBound (U : Rect) (P : Datum2) (s : ℝ) (g : Face U → ℝ) : ℝ :=
  1 + (localCellEnergy U g P / s ^ 2) ^ 4 + (cellFaceMaxSq U g / s ^ 6) ^ 4

private lemma sq_le_one_add_fourth (x : ℝ) : x ^ 2 ≤ 1 + x ^ 4 := by
  nlinarith only [sq_nonneg (x ^ 2 - 1), sq_nonneg x]

private lemma energy_sq_le_weight (U : Rect) (P : Datum2) (s : ℝ) (g : Face U → ℝ) :
    (localCellEnergy U g P / s ^ 2) ^ 2 ≤ localMomentBound U P s g :=
  (sq_le_one_add_fourth _).trans (le_add_of_nonneg_right (by positivity))

private lemma density_factor_le {s X H : ℝ} (hs : 1 ≤ s) (hx : 0 ≤ X) :
    (s ^ 2 + H) * X ≤ 4 * s ^ 8 * (1 + (X / s ^ 2) ^ 4 + (H / s ^ 6) ^ 4) := by
  have hs₀ := zero_lt_one.trans_le hs
  have h (x y : ℝ) : (1 + y) * x ≤ 4 * (1 + x ^ 4 + y ^ 4) := by
    linarith only [sq_nonneg (1 - x), sq_nonneg (y - x), sq_le_one_add_fourth x,
      sq_le_one_add_fourth y, pow_nonneg (sq_nonneg x) 2, pow_nonneg (sq_nonneg y) 2]
  calc
    _ ≤ (s ^ 6 + H) * X :=
      mul_le_mul_of_nonneg_right (add_le_add_left (pow_le_pow_right₀ hs (by decide)) _) hx
    _ = s ^ 8 * ((1 + H / s ^ 6) * (X / s ^ 2)) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left (h _ _) (pow_nonneg hs₀.le 8)).trans_eq (by ring)

private theorem density_sq_le (U : Rect) (g : Face U → ℝ) (P : Datum2) {s : ℝ}
    (hs : 1 ≤ s) (hp : ‖WithLp.fst P‖ ≤ 2) (hq : ‖WithLp.snd P‖ ≤ 2 * s) :
    vertexInner U (cellBaseEnergyDensity U g P) (cellBaseEnergyDensity U g P) +
      vertexInner U (cellBaseResidualDensity U g P s) (cellBaseResidualDensity U g P s) ≤
    4096 * s ^ 8 * localMomentBound U P s g := by
  let H := Real.sqrt (cellFaceMaxSq U g)
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hH₂ : H ^ 2 = cellFaceMaxSq U g := Real.sq_sqrt (cellFaceMaxSq_nonneg U g)
  have hg (z : Face U) : |g z| ≤ H := by
    apply (sq_le_sq₀ (abs_nonneg _) hH).mp
    rw [sq_abs, hH₂]
    exact Finset.le_sup' (fun z : Face U => g z ^ 2) (Finset.mem_univ z)
  have hd := cellBaseDensities_vertexSq_le U g P hs hH hg
    (fun j => by simpa only [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (WithLp.fst P) j).trans hp)
    (fun j => by simpa only [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (WithLp.snd P) j).trans hq)
  rw [hH₂] at hd
  unfold localMomentBound
  linarith only [hd, density_factor_le (H := cellFaceMaxSq U g) hs (localCellEnergy_nonneg U g P)]

private def boundedDifferences (U : Rect) (g : Face U → ℝ) : Prop :=
  ∀ v w : Face U, (v.1 = w.1 ∧ v.2.val + 1 = w.2.val) ∨
    (v.2 = w.2 ∧ v.1.val + 1 = w.1.val) → |g w - g v| ≤ 1

private def potentialConstant : ℝ := 2 ^ 88 * 64

private theorem potential_fourth_le (U : Rect) (hU : U.m = U.n) (g : Face U → ℝ)
    (P : Datum2) {s : ℝ} (hs : 1 ≤ s) (hp : ‖WithLp.fst P‖ ≤ 2)
    (hq : ‖WithLp.snd P‖ ≤ 2 * s) (hg : boundedDifferences U g) :
    (cellPotentialMaxSq U g P / ((U.m : ℝ) ^ 2 * s ^ 6)) ^ 4 ≤
      potentialConstant * localMomentBound U P s g := by
  let X := localCellEnergy U g P
  let H := cellFaceMaxSq U g
  let V := cellPotentialMaxSq U g P
  let r : ℝ := U.m
  have hr : 0 < r := by dsimp only [r]; exact_mod_cast U.hm
  have hs₀ := zero_lt_one.trans_le hs
  have hv : V / (r ^ 2 * s ^ 6) ≤ 2 ^ 22 * (X / s ^ 2 + 1 + H / s ^ 6) := by
    apply le_trans (div_le_div_of_nonneg_right (cellPotentialMaxSq_le U hU g P hs hp hq hg)
      (by positivity : 0 ≤ r ^ 2 * s ^ 6))
    calc
      _ = 2 ^ 22 * (X / s ^ 6 + s ^ 2 / s ^ 6 + H / s ^ 6) := by
        change 2 ^ 22 * r ^ 2 * (X + s ^ 2 + H) / (r ^ 2 * s ^ 6) = _
        field_simp
      _ ≤ _ := by
        have hs' := pow_le_pow_right₀ hs (by decide : 2 ≤ 6)
        have hX : 0 ≤ X := localCellEnergy_nonneg U g P
        exact mul_le_mul_of_nonneg_left
          (add_le_add_left (add_le_add (div_le_div_of_nonneg_left hX (by positivity) hs')
            ((div_le_one (by positivity)).mpr hs')) _) (by positivity)
  have h (x y : ℝ) : (x + 1 + y) ^ 4 ≤ 64 * (1 + x ^ 4 + y ^ 4) := by
    linarith only [add_pow_four_le_eight_real (x + 1) y,
      add_pow_four_le_eight_real x 1, pow_nonneg (sq_nonneg y) 2]
  apply le_trans (pow_le_pow_left₀
    (div_nonneg (cellPotentialMaxSq_nonneg U g P) (by positivity)) hv 4)
  rw [mul_pow, ← pow_mul]
  exact (mul_le_mul_of_nonneg_left (h _ _) (by positivity : 0 ≤ (2 : ℝ) ^ (22 * 4))).trans_eq
    (by unfold potentialConstant localMomentBound; dsimp only [X, H]; ring)

private def currentConstant : ℝ := 524288 * (1 + 8 + 8 * (1 + potentialConstant) + 1)

private theorem current_sq_le (U : Rect) (hU : U.m = U.n) (g : Face U → ℝ)
    (P : Datum2) {s : ℝ} (hs : 1 ≤ s) (hp : ‖WithLp.fst P‖ ≤ 2)
    (hq : ‖WithLp.snd P‖ ≤ 2 * s) (hg : boundedDifferences U g) :
    nativeCellCurrentSq U g P s ≤ currentConstant * (U.m : ℝ) ^ 2 * s ^ 14 *
      localMomentBound U P s g := by
  have hs₀ := zero_lt_one.trans_le hs
  have hr : (1 : ℝ) ≤ U.m := by exact_mod_cast U.hm
  have h (y : ℝ) {d : ℝ} (hd : 1 ≤ d) :
      ((1 + y) / d) ^ 4 ≤ 8 * (1 + (y / d) ^ 4) := by
    rw [add_div]
    apply (add_pow_four_le_eight_real _ _).trans
    have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / d)
      (one_div_le_one_div_of_le zero_lt_one hd) 4
    rw [div_one, one_pow] at h₁
    linarith only [h₁]
  have h₁ : 1 ≤ localMomentBound U P s g := by
    unfold localMomentBound
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have h₂ : 1 + (cellFaceMaxSq U g / s ^ 6) ^ 4 ≤ localMomentBound U P s g :=
    add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  have h₃ := potential_fourth_le U hU g P hs hp hq hg
  refine (nativeCellCurrentSq_le_normalized U g P hs hp hq).trans ?_
  rw [show currentConstant * (U.m : ℝ) ^ 2 * s ^ 14 * localMomentBound U P s g =
    524288 * (U.m : ℝ) ^ 2 * s ^ 14 *
      ((1 + 8 + 8 * (1 + potentialConstant) + 1) * localMomentBound U P s g) by
        unfold currentConstant; ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [h₁, h₂, h₃, energy_sq_le_weight U P s g,
    h (cellFaceMaxSq U g) (one_le_pow₀ hs (n := 6)),
    h (cellPotentialMaxSq U g P) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hr (n := 2)) (one_le_pow₀ hs (n := 6)))]

private theorem integral_localMomentBound_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (U : Rect)
    (A : FiniteRangeMap α (Face U → ℝ)) (P : Datum2) {s C B : ℝ}
    (hs : 1 ≤ s) (hp : ‖WithLp.fst P‖ ≤ 2) (hq : ‖WithLp.snd P‖ ≤ 2 * s)
    (hface : ∀ z : Face U, (∫ a, A.toFun a z ^ 8 ∂μ) ≤ C * s ^ 8)
    (hmax : (∫ a, cellFaceMaxSq U (A.toFun a) ^ 4 ∂μ) ≤ B * s ^ 24) :
    (∫ a, localMomentBound U P s (A.toFun a) ∂μ) ≤ 1 + 32 ^ 4 * 2 ^ 3 * (1 + C) + B := by
  have hs₀ := zero_lt_one.trans_le hs
  let e (g : Face U → ℝ) := (localCellEnergy U g P / s ^ 2) ^ 4
  let h (g : Face U → ℝ) := (cellFaceMaxSq U g / s ^ 6) ^ 4
  have he : (∫ a, e (A.toFun a) ∂μ) ≤ 32 ^ 4 * 2 ^ 3 * (1 + C) := by
    dsimp only [e]
    simp_rw [div_pow, ← pow_mul]
    rw [integral_div, div_le_iff₀ (by positivity)]
    have he' : (∫ a, localCellEnergy U (A.toFun a) P ^ 4 ∂μ) ≤
        32 ^ 4 * 2 ^ 3 * (s ^ 8 + C * s ^ 8) :=
      integral_localCellEnergy_pow_le_of_faceMoments μ U A P hs hp hq 3 hface
    exact he'.trans_eq (by ring)
  have hh : (∫ a, h (A.toFun a) ∂μ) ≤ B := by
    dsimp only [h]
    simp_rw [div_pow, ← pow_mul]
    rw [integral_div, div_le_iff₀ (by positivity)]
    exact hmax
  change (∫ a, 1 + e (A.toFun a) + h (A.toFun a) ∂μ) ≤ _
  rw [integral_add (μ := μ) (f := fun a => 1 + e (A.toFun a)) (g := fun a => h (A.toFun a))
    ((integrable_const _).add (A.integrable_comp e)) (A.integrable_comp h),
    integral_add (μ := μ) (f := fun _ => (1 : ℝ)) (g := fun a => e (A.toFun a))
      (integrable_const _) (A.integrable_comp e), integral_const]
  simpa using add_le_add (add_le_add_right he 1) hh

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

private theorem exists_planar_local_bound
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height) (hS : CoherentE3Input D)
    (L : ℝ) (_hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (U : Rect) (P : Datum2) (s : ℝ),
      U.m = U.n → (U.m : ℝ) ≤ R → 1 ≤ s → Real.log (2 + R) ≤ L * s ^ 2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2 * s →
      ∀ (f : (Face U → ℝ) → ℝ) {K : ℝ}, 0 ≤ K →
        (∀ g, boundedDifferences U g → f g ≤ K * localMomentBound U P s g) →
        (∫ a, f (augmentedCellFaceData (planarAugmentedFaceField R) U a 0)
          ∂(law D).prod (offsetLaw U)) ≤ K * C := by
  obtain ⟨A, hA, hface⟩ := exists_planarCellFace_pow_bound S hS 4 (by decide)
  obtain ⟨B, hB, hmax⟩ := exists_planarCellFaceMaxSq_pow_bound S hS 4
  refine ⟨1 + 32 ^ 4 * 2 ^ 3 * (1 + A * L ^ 4) + B * L ^ 12, by positivity, ?_⟩
  intro R U P s hU hr hs hlog hp hq f K hK hf
  have hR : 1 ≤ R := le_trans (by exact_mod_cast U.hm : (1 : ℝ) ≤ U.m) hr
  have hpos := Real.log_nonneg (by linarith only [hR] : 1 ≤ 2 + R)
  let G := planarAugmentedFaceField R
  let M := augmentedJointCellDataMapOfFiniteRange G (planarAugmentedFaceField_finite_range R) U 0
  let μ := (law D).prod (offsetLaw U)
  have h₀ : ∀ᵐ b ∂law D, ∀ θ : GridOffset U,
      boundedDifferences U (augmentedCellFaceData G U (b, θ) 0) := by
    apply ae_all_iff.mpr
    intro θ
    exact ae_planar_cell_adjacent S U (cellAnchor U θ 0) (R := R) (M := ⌈R⌉₊)
      (by linarith only [Nat.le_ceil R])
  have h₁ : ∀ᵐ a ∂μ, ∀ θ : GridOffset U,
      boundedDifferences U (augmentedCellFaceData G U (a.1, θ) 0) :=
    Measure.quasiMeasurePreserving_fst.ae h₀
  have h₂ (z : Face U) : (∫ a, M.toFun a z ^ 8 ∂μ) ≤ A * L ^ 4 * s ^ 8 :=
    (hface R U z hR).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hpos hlog 4) hA.le).trans_eq (by ring))
  have h₃ : (∫ a, cellFaceMaxSq U (M.toFun a) ^ 4 ∂μ) ≤ B * L ^ 12 * s ^ 24 :=
    (hmax R U hR hr hU).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hpos hlog 12) hB.le).trans_eq (by ring))
  calc
    _ ≤ ∫ a, K * localMomentBound U P s (M.toFun a) ∂μ := by
      apply integral_mono_ae (M.integrable_comp f)
        (M.integrable_comp (fun g => K * localMomentBound U P s g))
      filter_upwards [h₁] with a ha
      exact hf _ (ha a.2)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_localMomentBound_le μ U M P hs hp hq h₂ h₃) hK

/-- The second moments of the two base densities on a single cell. -/
theorem exists_planarCellBaseDensities_sq_bound
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height) (hS : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (U : Rect) (P : Datum2) (s : ℝ),
      U.m = U.n → (U.m : ℝ) ≤ R → 1 ≤ s → Real.log (2 + R) ≤ L * s ^ 2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2 * s →
      (∫ a,
        let g := augmentedCellFaceData (planarAugmentedFaceField R) U a 0
        vertexInner U (cellBaseEnergyDensity U g P) (cellBaseEnergyDensity U g P) +
          vertexInner U (cellBaseResidualDensity U g P s) (cellBaseResidualDensity U g P s)
        ∂(law D).prod (offsetLaw U)) ≤ C * s ^ 8 := by
  obtain ⟨C, hC, hc⟩ := exists_planar_local_bound S hS L hL
  refine ⟨4096 * C, by positivity, ?_⟩
  intro R U P s hU hr hs hlog hp hq
  let f (g : Face U → ℝ) :=
    vertexInner U (cellBaseEnergyDensity U g P) (cellBaseEnergyDensity U g P) +
      vertexInner U (cellBaseResidualDensity U g P s) (cellBaseResidualDensity U g P s)
  exact (hc R U P s hU hr hs hlog hp hq f (by positivity : 0 ≤ 4096 * s ^ 8)
    (fun g _ => density_sq_le U g P hs hp hq)).trans_eq (by ring)

/-- The second moments of the energy and residual currents on a single cell. -/
theorem exists_planarCellCurrentSq_bound
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height) (hS : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (U : Rect) (P : Datum2) (s : ℝ),
      U.m = U.n → (U.m : ℝ) ≤ R → 1 ≤ s → Real.log (2 + R) ≤ L * s ^ 2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2 * s →
      (∫ a, nativeCellCurrentSq U (augmentedCellFaceData (planarAugmentedFaceField R) U a 0) P s
        ∂(law D).prod (offsetLaw U)) ≤ C * (U.m : ℝ) ^ 2 * s ^ 14 := by
  obtain ⟨C, hC, hc⟩ := exists_planar_local_bound S hS L hL
  have hK : 0 < currentConstant := by unfold currentConstant potentialConstant; positivity
  refine ⟨currentConstant * C, by positivity, ?_⟩
  intro R U P s hU hr hs hlog hp hq
  exact (hc R U P s hU hr hs hlog hp hq (fun g => nativeCellCurrentSq U g P s)
    (by positivity : 0 ≤ currentConstant * (U.m : ℝ) ^ 2 * s ^ 14)
    (fun g hg => current_sq_le U hU g P hs hp hq hg)).trans_eq (by ring)

/-- The eighth moments of the maxima of both potentials. -/
theorem exists_planarCellPotentialMaxSq_four_bound
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height) (hS : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (U : Rect) (P : Datum2) (s : ℝ),
      U.m = U.n → (U.m : ℝ) ≤ R → 1 ≤ s → Real.log (2 + R) ≤ L * s ^ 2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2 * s →
      (∫ a, cellPotentialMaxSq U (augmentedCellFaceData (planarAugmentedFaceField R) U a 0) P ^ 4
        ∂(law D).prod (offsetLaw U)) ≤ C * (U.m : ℝ) ^ 8 * s ^ 24 := by
  obtain ⟨C, hC, hc⟩ := exists_planar_local_bound S hS L hL
  have hK : 0 < potentialConstant := by unfold potentialConstant; positivity
  refine ⟨potentialConstant * C, by positivity, ?_⟩
  intro R U P s hU hr hs hlog hp hq
  have hm : (0 : ℝ) < U.m := by exact_mod_cast U.hm
  have hs₀ := zero_lt_one.trans_le hs
  have h (g : Face U → ℝ) (hg : boundedDifferences U g) :
      cellPotentialMaxSq U g P ^ 4 ≤
        potentialConstant * (U.m : ℝ) ^ 8 * s ^ 24 * localMomentBound U P s g := by
    have he := potential_fourth_le U hU g P hs hp hq hg
    rw [div_pow, div_le_iff₀ (by positivity)] at he
    exact he.trans_eq (by ring)
  exact (hc R U P s hU hr hs hlog hp hq (fun g => cellPotentialMaxSq U g P ^ 4)
    (by positivity) h).trans_eq (by ring)

/-- The weighted fourth moments of the minimizing field and residual.
Here the energy estimate alone suffices for the power $s^4$. -/
theorem exists_planarLocalPrimalResidual_fourth_bound
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height) (hS : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (U : Rect) (P : Datum2) (s : ℝ),
      U.m = U.n → (U.m : ℝ) ≤ R → 1 ≤ s → Real.log (2 + R) ≤ L * s ^ 2 →
      ‖WithLp.fst P‖ ≤ 2 → ‖WithLp.snd P‖ ≤ 2 * s →
      (∫ a,
        let g := augmentedCellFaceData (planarAugmentedFaceField R) U a 0
        fourthEnergy U (WithLp.fst (localPrimalMinimizer U 1 one_pos g P)) +
          fourthEnergy U (FiniteCell.residual 1 (streamOperator U g)
            (localPrimalMinimizer U 1 one_pos g P))
        ∂(law D).prod (offsetLaw U)) ≤ C * area U * s ^ 4 := by
  obtain ⟨C, hC, hc⟩ := exists_planar_local_bound S hS L hL
  refine ⟨2 * C, by positivity, ?_⟩
  intro R U P s hU hr hs hlog hp hq
  have harea := area_pos U
  have hs₀ := zero_lt_one.trans_le hs
  let f (g : Face U → ℝ) :=
    fourthEnergy U (WithLp.fst (localPrimalMinimizer U 1 one_pos g P)) +
      fourthEnergy U (FiniteCell.residual 1 (streamOperator U g)
        (localPrimalMinimizer U 1 one_pos g P))
  have h (g : Face U → ℝ) (_ : boundedDifferences U g) :
      f g ≤ 2 * area U * s ^ 4 * localMomentBound U P s g := by
    have he := energy_sq_le_weight U P s g
    rw [div_pow, div_le_iff₀ (by positivity)] at he
    exact (localPrimalResidual_fourthEnergy_le U g P).trans
      ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))
  exact (hc R U P s hU hr hs hlog hp hq f (by positivity) h).trans_eq (by ring)

end
end SquareIce.FiniteCell.ShortInterval
