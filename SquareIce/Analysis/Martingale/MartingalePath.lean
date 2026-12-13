import SquareIce.Analysis.InvariancePrinciple.CorrectorExit
import SquareIce.Analysis.Martingale.JumpSummability

/-! # The dyadic compensated path and its maximal squared jump

We take the left limits in real time, including after the deterministic
change of time. On a compact time interval the supremum of the squared
jumps equals the finite maximum over the completed arrivals.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000

open Filter MeasureTheory Function Set
open scoped NNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning QuenchedJ1
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

theorem continuous_commonOccupation (U : ℕ → Rect) (F : CommonEnvironment U → ℝ)
    (w : CommonEnvironment U) (start : Lattice) (z : QuenchedSpace) :
    Continuous (fun t => commonOccupation U F w start t z) := by
  let c := realizedJumpClock z.1
  let Y (k : ℕ) := F (commonTranslate U (walkState start z.2 k) w)
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t => Y (c.count t)) volume a b :=
    fun _ _ => ⟨c.integrableOn_Ioc_subordinate Y, c.integrableOn_Ioc_subordinate Y⟩
  refine ((intervalIntegral.continuous_primitive hi 0).comp
    ((continuous_const (y := (0:ℝ))).max continuous_id)).congr ?_
  intro t
  change (∫ u in (0:ℝ)..max 0 t, Y (c.count u)) =
    ∫ u in Ioc 0 t, Y (c.count u)
  rw [intervalIntegral.integral_of_le (le_max_left _ _)]
  rcases le_total 0 t with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, Ioc_eq_empty_of_le h, Ioc_eq_empty_of_le (le_refl (0:ℝ))]

theorem commonCompensatedPath_cadlag (U : ℕ → Rect) (F : Axis → CommonEnvironment U → ℝ)
    (w : CommonEnvironment U) (start : Lattice) (z : QuenchedSpace) :
    JumpClock.IsCadlagPath (commonCompensatedPath U F w start z) := by
  let A (k : ℕ) := ∑ j ∈ Finset.range k, commonSignedJump U F
    (commonTranslate U (walkState start z.2 j) w) (z.2 j)
  exact ((realizedJumpClock z.1).isCadlagPath_subordinate A).sub
    (JumpClock.isCadlagPath_of_continuous
      (continuous_commonOccupation U (commonJumpDrift U F) w start z))

section Dyadic

variable (D : StationaryModel) (x : ℕ) (C₀ A T₀ : ℝ)
    (w : CommonEnvironment (occupationCells D A)) (n : ℕ)

/-- The corrected compensated walk at time $2^n t$, divided by the
spatial scale at $2^n$. -/
def dyadicMartingale (t : ℝ) (z : QuenchedSpace) : WithLp 2 (ℝ × ℝ) :=
  (planarSpatialScale D T₀ (2 ^ n))⁻¹ • commonVectorCompensatedSum (occupationCells D A) n
    (occupationCutoff D x C₀ A n) (occupationScale D A n) w (2 ^ n * t) z

/-- The supremum of the squared norms of the jumps on $(0,m]$. -/
def dyadicMaxJumpSquare (m : ℝ) (z : QuenchedSpace) : ℝ :=
  sSup ((fun t : ℝ => ‖dyadicMartingale D x C₀ A T₀ w n t z -
    leftLim (fun u => dyadicMartingale D x C₀ A T₀ w n u z) t‖ ^ 2) '' Ioc 0 m)

@[simp] theorem dyadicMartingale_zero (z : QuenchedSpace) :
    dyadicMartingale D x C₀ A T₀ w n 0 z = 0 := by
  have h := ((realizedJumpClock z.1).count_eq_zero_iff 0).mpr
    (realizedJumpClock z.1).first_pos
  simp [dyadicMartingale, commonVectorCompensatedSum, commonCompensatedSum, commonJumpSum,
    commonOccupation, h]

private def coordinatePath (z : QuenchedSpace) (i : Axis) : ℝ → ℝ :=
  let U := occupationCells D A
  commonCompensatedPath U (commonGradient U n (occupationCutoff D x C₀ A n)
    (jumpDatum (occupationScale D A n) i)) w 0 z

private theorem coordinatePath_cadlag (z : QuenchedSpace) (i : Axis) :
    JumpClock.IsCadlagPath (coordinatePath D x C₀ A w n z i) :=
  commonCompensatedPath_cadlag _ _ _ _ _

private theorem dyadicMartingale_tendsto (z : QuenchedSpace) {l : Filter ℝ} {y : Axis → ℝ}
    (h : ∀ i, Tendsto (fun u => coordinatePath D x C₀ A w n z i (2 ^ n * u)) l (𝓝 (y i))) :
    Tendsto (fun u => dyadicMartingale D x C₀ A T₀ w n u z) l
      (𝓝 ((planarSpatialScale D T₀ (2 ^ n))⁻¹ • WithLp.toLp 2 (y 0, y 1))) :=
  tendsto_const_nhds.smul (((WithLp.prod_continuous_toLp 2 ℝ ℝ).tendsto _).comp
    ((h 0).prodMk_nhds (h 1)))

private theorem dyadicMartingale_left (z : QuenchedSpace) (t : ℝ) :
    let L (i) := leftLim (coordinatePath D x C₀ A w n z i) (2 ^ n * t)
    Tendsto (fun u => dyadicMartingale D x C₀ A T₀ w n u z) (𝓝[<] t)
      (𝓝 ((planarSpatialScale D T₀ (2 ^ n))⁻¹ • WithLp.toLp 2 (L 0, L 1))) := by
  intro L
  have ht : Tendsto (fun u : ℝ => 2 ^ n * u) (𝓝[<] t) (𝓝[<] (2 ^ n * t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.mul nhdsWithin_le_nhds,
      by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact mul_lt_mul_of_pos_left (show u < t from hu) (show 0 < (2:ℝ)^n by positivity)⟩
  exact dyadicMartingale_tendsto D x C₀ A T₀ w n z (y := L) fun i =>
    (tendsto_leftLim_of_tendsto ((coordinatePath_cadlag D x C₀ A w n z i).2 _)).comp ht

theorem dyadicMartingale_cadlag (z : QuenchedSpace) :
    JumpClock.IsCadlagPath (fun t => dyadicMartingale D x C₀ A T₀ w n t z) := by
  refine ⟨fun t => ?_, fun t => ⟨_, dyadicMartingale_left D x C₀ A T₀ w n z t⟩⟩
  have ht : Tendsto (fun u : ℝ => 2 ^ n * u) (𝓝[>] t) (𝓝[>] (2 ^ n * t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.mul nhdsWithin_le_nhds,
      by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact mul_lt_mul_of_pos_left (show t < u from hu) (show 0 < (2:ℝ)^n by positivity)⟩
  exact dyadicMartingale_tendsto D x C₀ A T₀ w n z
    (y := fun i => coordinatePath D x C₀ A w n z i (2 ^ n * t)) fun i =>
      ((coordinatePath_cadlag D x C₀ A w n z i).1 _).tendsto.comp ht

private theorem dyadicMartingale_jump_sq (z : QuenchedSpace) (t : ℝ) :
    let M := coordinatePath D x C₀ A w n z
    let Y := fun u => dyadicMartingale D x C₀ A T₀ w n u z
    ‖Y t - leftLim Y t‖ ^ 2 = (∑ i : Axis, (M i (2 ^ n * t) -
      leftLim (M i) (2 ^ n * t)) ^ 2) / planarSpatialScale D T₀ (2 ^ n) ^ 2 := by
  intro M Y
  rw [leftLim_eq_of_tendsto (dyadicMartingale_left D x C₀ A T₀ w n z t)]
  unfold Y dyadicMartingale
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, mul_comm,
    ← div_eq_mul_inv, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Fin.sum_univ_two]
  rfl


private theorem clock_sup_eq (c : JumpClock) {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (b : ℝ) (f : ℝ → ℝ) (J : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) (hJ : ∀ k, 0 ≤ J k)
    (he : ∀ t k, T*t = c.jumpTime k → f t = J k / b ^ 2)
    (hz : ∀ t, 0 < t → (∀ k, T*t ≠ c.jumpTime k) → f t = 0) :
    sSup (f '' Ioc 0 m) = (↑((Finset.range (c.count (m*T))).sup
      (fun k => (J k).toNNReal)) : ℝ) / b ^ 2 := by
  let V := (Finset.range (c.count (m*T))).sup (fun k => (J k).toNNReal)
  have hall : ∀ u ∈ f '' Ioc 0 m, u ≤ (V : ℝ) / b ^ 2 := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases hk : ∃ k, T*t = c.jumpTime k
    · obtain ⟨k, hk⟩ := hk
      rw [he t k hk]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hj := c.lt_count_of_jumpTime_le (t := m*T) (n := k)
        (by rw [← hk, mul_comm m]; exact mul_le_mul_of_nonneg_left ht.2 hT.le)
      rw [← Real.coe_toNNReal _ (hJ k)]
      exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k => (J k).toNNReal)
        (Finset.mem_range.mpr hj))
    · rw [hz t ht.1 (not_exists.mp hk)]
      exact div_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
  have hbd : BddAbove (f '' Ioc 0 m) := ⟨_, hall⟩
  refine le_antisymm (csSup_le ((nonempty_Ioc.mpr hm).image f) hall) ?_
  by_cases hc : c.count (m*T) = 0
  · have hV : V = 0 := by
      unfold V
      rw [hc, Finset.range_zero, Finset.sup_empty, NNReal.bot_eq_zero]
    change (V : ℝ) / b ^ 2 ≤ _
    rw [hV, NNReal.coe_zero, zero_div]
    exact (hf m).trans (le_csSup hbd (mem_image_of_mem f (right_mem_Ioc.mpr hm)))
  obtain ⟨k, hk, hk'⟩ := (Finset.range (c.count (m*T))).exists_mem_eq_sup
    (Finset.nonempty_range_iff.mpr hc) (fun k => (J k).toNNReal)
  have ht : c.jumpTime k / T ∈ Ioc 0 m :=
    ⟨div_pos (c.first_pos.trans_le (c.strictMono.monotone (Nat.zero_le k))) hT,
      (div_le_iff₀ hT).mpr (c.jumpTime_le_of_lt_count (Finset.mem_range.mp hk))⟩
  rw [hk', Real.coe_toNNReal _ (hJ k), ← he (c.jumpTime k / T) k (mul_div_cancel₀ _ hT.ne')]
  exact le_csSup hbd (mem_image_of_mem f ht)

/-- We identify the real-time supremum with the finite maximum,
including any arrival at the terminal time. -/
theorem dyadicMaxJumpSquare_eq {m : ℝ} (hm : 0 < m) (z : QuenchedSpace) :
    dyadicMaxJumpSquare D x C₀ A T₀ w n m z = planarJumpMaximum D x C₀ A T₀ m n (w,z) := by
  let U := occupationCells D A
  let R := occupationCutoff D x C₀ A n
  let s := occupationScale D A n
  let b := planarSpatialScale D T₀ (2 ^ n)
  let T := (2 : ℝ) ^ n
  let c := realizedJumpClock z.1
  let M := coordinatePath D x C₀ A w n z
  let Y := fun u => dyadicMartingale D x C₀ A T₀ w n u z
  let f (t : ℝ) := ‖Y t - leftLim Y t‖ ^ 2
  let J (k : ℕ) := commonJumpSquare U n R s k (w,z)

  have hT : 0 < T := by unfold T; positivity
  have hsq (t) : f t = (∑ i : Axis, (M i (T*t) - leftLim (M i) (T*t)) ^ 2) / b ^ 2 :=
    dyadicMartingale_jump_sq D x C₀ A T₀ w n z t
  refine clock_sup_eq c hm hT b f J (fun _ => sq_nonneg _)
    (fun k => commonJumpSquare_nonneg U n R s k (w,z)) ?_ ?_
  · intro t k hk
    rw [hsq, hk]
    exact congrArg (fun x => x / b ^ 2) (commonJumpSquare_eq U n R s k (w,z)).symm
  · intro t ht hne
    have hzero (i : Axis) : M i (T*t) - leftLim (M i) (T*t) = 0 :=
      commonCompensatedPath_no_jump U (commonGradient U n R (jumpDatum s i))
        w 0 z (mul_pos hT ht) hne
    rw [hsq]
    simp [hzero]

end Dyadic

/-- For almost every common environment and every positive integer
horizon, the largest squared jump is integrable under the quenched law
at every scale, and its expectation tends to zero. -/
theorem ae_dyadic_jump_limit_all {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)
    {β C C₀ a K γ A δ : ℝ} {x : ℕ}
    (hC : 1 ≤ C) (hparam : PlanarOccupationParameters plane.model β x C C₀ a K)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hA : 100 < γ * (A - x))
    (hδ : 0 < δ) (hδa : δ < a) (hδ' : δ < 1 / 8) (T₀ : ℝ) :
    let D := plane.model
    ∀ᵐ w ∂commonLaw D (occupationCells D A), ∀ m : ℕ, 0 < m →
      (∀ n, Integrable (dyadicMaxJumpSquare D x C₀ A T₀ w n m)
        (independentQuenchedLaw w.1.1 0)) ∧
      Tendsto (fun n => ∫ z, dyadicMaxJumpSquare D x C₀ A T₀ w n m z
        ∂independentQuenchedLaw w.1.1 0) atTop (𝓝 0) := by
  intro D
  filter_upwards [ae_planar_jump_limit_all plane S hS P hmix hC hparam
    hγ hγ₁ hA hδ hδa hδ' T₀] with w hw
  intro m hm
  have he (n) : dyadicMaxJumpSquare D x C₀ A T₀ w n m =
      fun z => planarJumpMaximum D x C₀ A T₀ m n (w,z) :=
    funext (dyadicMaxJumpSquare_eq D x C₀ A T₀ w n (show 0 < (m:ℝ) by exact_mod_cast hm))
  simp_rw [he]
  exact hw m hm

end
end SquareIce.FiniteCell.ShortInterval
