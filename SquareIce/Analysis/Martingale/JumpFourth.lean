import SquareIce.Analysis.Martingale.JumpSum
import SquareIce.Analysis.Occupation.OccupationMeasurable
import SquareIce.Analysis.Martingale.JumpStationary

/-! # Fourth moments of the two corrected coordinates

We bound the fourth power of the jump at each step by the sum over the
four incident edges. At a backward step we translate the environment to
the other endpoint before evaluating the forward gradient.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable (U : ℕ → Rect) (n : ℕ) (R : ℝ) (P : Datum2)

theorem measurable_commonSignedJump (D : StationaryModel) :
    Measurable (fun q : CommonEnvironment U × Choice =>
      commonSignedJump U (commonGradient U n R P) q.1 q.2) := by
  apply measurable_from_prod_countable_left
  rintro ⟨i, b⟩
  cases b
  · exact ((measurable_commonGradient U n R P i).comp
      (measurePreserving_commonTranslate D U (-step i)).measurable).neg
  · exact measurable_commonGradient U n R P i

theorem measurable_commonJumpDrift (D : StationaryModel) :
    Measurable (commonJumpDrift U (commonGradient U n R P)) :=
  Finset.measurable_fun_sum _ fun c _ =>
    ((measurable_currentRate 0 c).comp measurable_fst.fst).mul
      ((measurable_commonSignedJump U n R P D).comp (measurable_id.prodMk measurable_const))

theorem measurable_commonStepJump (D : StationaryModel) (start : Lattice) (k : ℕ) :
    Measurable (fun q : CommonEnvironment U × QuenchedSpace =>
      commonSignedJump U (commonGradient U n R P) (commonStepState U start k q) (q.2.2 k)) :=
  (measurable_commonSignedJump U n R P D).comp
    ((measurePreserving_commonStepState D U start k).measurable.prodMk
      ((measurable_pi_apply k).comp measurable_snd.snd))

theorem measurable_commonCompensatedSum (D : StationaryModel) (start : Lattice) (t : ℝ) :
    Measurable (fun q : CommonEnvironment U × QuenchedSpace =>
      commonCompensatedSum U (commonGradient U n R P) q.1 start t q.2) :=
  (measurable_sum_jumpCount ((measurable_jumpCount t).comp measurable_snd.fst)
    (measurable_commonStepJump U n R P D start)).sub
    (measurable_commonOccupation U (measurable_commonJumpDrift U n R P D) start t)

/-- Fourth powers of all signed increments at the same vertex. -/
private def incidentFourth (a : CommonEnvironment U) : ℝ :=
  ∑ c : Choice, commonSignedJump U (commonGradient U n R P) a c ^ 4

private def forwardFourth (D : StationaryModel) : ℝ :=
  let V := commonBracketCurrent U n R P
  (∫ a, V 0 a ^ 2 ∂commonLaw D U) + ∫ a, V 1 a ^ 2 ∂commonLaw D U

private theorem incidentFourth_nonneg (a : CommonEnvironment U) :
    0 ≤ incidentFourth U n R P a :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem incidentFourth_integral (D : StationaryModel) :
    Integrable (incidentFourth U n R P) (commonLaw D U) ∧
    (∫ a, incidentFourth U n R P a ∂commonLaw D U) = 2 * forwardFourth U n R P D := by
  let V := commonBracketCurrent U n R P
  have hi (i : Axis) : Integrable (fun a => V i a ^ 2) (commonLaw D U) :=
    (commonBracketCurrent_memLp U n R P D i).integrable_sq
  have he (i : Axis) (a : CommonEnvironment U) :
      ∑ b : Bool, commonSignedJump U (commonGradient U n R P) a (i,b) ^ 4 =
        V i a ^ 2 + V i (commonTranslate U (-step i) a) ^ 2 := by
    simp [commonSignedJump, V, commonBracketCurrent_sq]
    ring
  have ht (i : Axis) := measurePreserving_commonTranslate D U (-step i)
  have hv (i : Axis) : Integrable (fun a => V i (commonTranslate U (-step i) a) ^ 2)
      (commonLaw D U) := (ht i).integrable_comp_of_integrable (hi i)
  have hm (i : Axis) : (∫ a, V i (commonTranslate U (-step i) a) ^ 2 ∂commonLaw D U) =
      ∫ a, V i a ^ 2 ∂commonLaw D U := by
    rw [← integral_map (ht i).measurable.aemeasurable
      ((measurable_commonBracketCurrent U n R P i).pow_const 2).aestronglyMeasurable, (ht i).map_eq]
  unfold incidentFourth
  simp_rw [Fintype.sum_prod_type, he, Fin.sum_univ_two]
  have h (i : Axis) : Integrable (fun a => V i a ^ 2 + V i (commonTranslate U (-step i) a) ^ 2)
      (commonLaw D U) := (hi i).add (hv i)
  refine ⟨(h 0).add (h 1), ?_⟩
  rw [integral_add (h 0) (h 1), integral_add (hi 0) (hv 0), integral_add (hi 1) (hv 1)]
  simp only [hm, forwardFourth]
  unfold V
  ring

variable (F : Axis → CommonEnvironment U → ℝ)

/-- A path of the compensated sum, with the time argument last. -/
def commonCompensatedPath (a : CommonEnvironment U) (start : Lattice)
    (z : QuenchedSpace) (t : ℝ) : ℝ :=
  commonCompensatedSum U F a start t z

open Filter Set Function
open scoped Topology

private theorem commonCompensatedPath_leftLim (a : CommonEnvironment U) (start : Lattice)
    (z : QuenchedSpace) {t : ℝ} (ht : 0 < t) {k : ℕ}
    (hk : ∀ᶠ u in 𝓝[<] t, (realizedJumpClock z.1).count u = k) :
    leftLim (commonCompensatedPath U F a start z) t =
      (∑ j ∈ Finset.range k,
        commonSignedJump U F (commonTranslate U (walkState start z.2 j) a) (z.2 j)) -
      commonOccupation U (commonJumpDrift U F) a start t z := by
  have h : Tendsto (fun u => commonOccupation U (commonJumpDrift U F) a start u z)
      (𝓝[<] t) (𝓝 (commonOccupation U (commonJumpDrift U F) a start t z)) := by
    refine (continuousOn_commonOccupation U (commonJumpDrift U F) a start z t t
      ⟨ht.le, le_rfl⟩).tendsto.mono_left ?_
    apply le_inf nhdsWithin_le_nhds
    exact le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT ht) Ioo_subset_Icc_self)
  apply leftLim_eq_of_tendsto
  apply (tendsto_congr' ?_).2 (tendsto_const_nhds.sub h)
  filter_upwards [hk] with u hu
  rw [commonCompensatedPath, commonCompensatedSum, commonJumpSum, hu]

/-- At each clock arrival we identify the actual jump, defined via the
left limit of the compensated path, with the signed edge value. -/
theorem commonCompensatedPath_jump (a : CommonEnvironment U) (start : Lattice)
    (z : QuenchedSpace) (k : ℕ) :
    let t := (realizedJumpClock z.1).jumpTime k
    let M := commonCompensatedPath U F a start z
    M t - leftLim M t =
      commonSignedJump U F (commonTranslate U (walkState start z.2 k) a) (z.2 k) := by
  let c := realizedJumpClock z.1
  have hk : ∀ᶠ u in 𝓝[<] c.jumpTime k, c.count u = k := by
    cases k with
    | zero =>
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (c.count_eq_zero_iff u).2 hu
    | succ k =>
      filter_upwards [Ioo_mem_nhdsLT (c.strictMono (Nat.lt_succ_self k))] with u hu
      exact (c.count_eq_succ_iff u k).2 ⟨hu.1.le, hu.2⟩
  have ht := c.first_pos.trans_le (c.strictMono.monotone (Nat.zero_le k))
  dsimp only
  rw [commonCompensatedPath_leftLim U F a start z ht hk, commonCompensatedPath,
    commonCompensatedSum, commonJumpSum, JumpClock.count_jumpTime, Finset.sum_range_succ]
  ring

/-- The compensated path has no jumps away from the clock arrivals. -/
theorem commonCompensatedPath_no_jump (a : CommonEnvironment U) (start : Lattice)
    (z : QuenchedSpace) {t : ℝ} (ht : 0 < t)
    (hne : ∀ k : ℕ, t ≠ (realizedJumpClock z.1).jumpTime k) :
    let M := commonCompensatedPath U F a start z
    M t - leftLim M t = 0 := by
  let c := realizedJumpClock z.1
  have hk : ∀ᶠ u in 𝓝[<] t, c.count u = c.count t := by
    cases hc : c.count t with
    | zero =>
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (c.count_eq_zero_iff u).2 ((show u < t from hu).trans ((c.count_eq_zero_iff t).1 hc))
    | succ k =>
      have h := (c.count_eq_succ_iff t k).1 hc
      filter_upwards [Ioo_mem_nhdsLT (h.1.lt_of_ne (hne k).symm)] with u hu
      exact (c.count_eq_succ_iff u k).2 ⟨hu.1.le, hu.2.trans h.2⟩
  dsimp only
  rw [commonCompensatedPath_leftLim U F a start z ht hk]
  exact sub_self _

variable (s : ℝ)

/-- We take the two coordinate data at the same scale. -/
def jumpDatum (s : ℝ) (i : Axis) : Datum2 :=
  pair (EuclideanSpace.single i 1) (s • EuclideanSpace.single i 1)

/-- The squared Euclidean length of the corrected jump at step $k$. -/
def commonJumpSquare (k : ℕ) (q : CommonEnvironment U × QuenchedSpace) : ℝ :=
  ∑ i : Axis, commonSignedJump U (commonGradient U n R (jumpDatum s i))
    (commonStepState U 0 k q) (q.2.2 k) ^ 2

/-- We recover the squared length of the actual jump of the compensated
two-dimensional path at the $(k+1)$st arrival. -/
theorem commonJumpSquare_eq (k : ℕ) (q : CommonEnvironment U × QuenchedSpace) :
    let t := (realizedJumpClock q.2.1).jumpTime k
    let M := fun i => commonCompensatedPath U (commonGradient U n R (jumpDatum s i)) q.1 0 q.2
    commonJumpSquare U n R s k q = ∑ i : Axis, (M i t - leftLim (M i) t) ^ 2 := by
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun v : ℝ => v ^ 2)
    (commonCompensatedPath_jump U (commonGradient U n R (jumpDatum s i)) q.1 0 q.2 k).symm

/-- The sum of the fourth powers for all jumps up to time $t$. -/
def commonFourthJumpSum (t : ℝ) (q : CommonEnvironment U × QuenchedSpace) : ℝ :=
  ∑ k ∈ Finset.range ((realizedJumpClock q.2.1).count t), commonJumpSquare U n R s k q ^ 2

theorem commonJumpSquare_nonneg (k : ℕ) (q : CommonEnvironment U × QuenchedSpace) :
    0 ≤ commonJumpSquare U n R s k q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem commonFourthJumpSum_nonneg (t : ℝ) (q : CommonEnvironment U × QuenchedSpace) :
    0 ≤ commonFourthJumpSum U n R s t q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem measurable_commonJumpSquare (D : StationaryModel) (k : ℕ) :
    Measurable (commonJumpSquare U n R s k) :=
  Finset.measurable_fun_sum _ fun i _ => (measurable_commonStepJump U n R (jumpDatum s i) D 0 k).pow_const 2

theorem measurable_commonFourthJumpSum (D : StationaryModel) (t : ℝ) :
    Measurable (commonFourthJumpSum U n R s t) :=
  measurable_sum_jumpCount ((measurable_jumpCount t).comp measurable_snd.fst)
    (fun k => (measurable_commonJumpSquare U n R s D k).pow_const 2)

private theorem fourthJump_le (k : ℕ) (q : CommonEnvironment U × QuenchedSpace) :
    commonJumpSquare U n R s k q ^ 2 ≤
      2 * (incidentFourth U n R (jumpDatum s 0) (commonStepState U 0 k q) +
        incidentFourth U n R (jumpDatum s 1) (commonStepState U 0 k q)) := by
  let J (i : Axis) := commonSignedJump U (commonGradient U n R (jumpDatum s i))
    (commonStepState U 0 k q) (q.2.2 k)
  have h (i : Axis) : J i ^ 4 ≤ incidentFourth U n R (jumpDatum s i) (commonStepState U 0 k q) :=
    Finset.single_le_sum (f := fun c => commonSignedJump U (commonGradient U n R (jumpDatum s i))
      (commonStepState U 0 k q) c ^ 4) (fun _ _ => by positivity) (Finset.mem_univ (q.2.2 k))
  rw [commonJumpSquare, Fin.sum_univ_two]
  change (J 0 ^ 2 + J 1 ^ 2) ^ 2 ≤ _
  nlinarith only [sq_nonneg (J 0 ^ 2 - J 1 ^ 2), h 0, h 1]

private theorem integral_fourthJump (D : StationaryModel) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (commonFourthJumpSum U n R s t) (commonQuenchedLaw D U 0) ∧
    (∫ q, commonFourthJumpSum U n R s t q ∂commonQuenchedLaw D U 0) ≤
      8 * t * (forwardFourth U n R (jumpDatum s 0) D + forwardFourth U n R (jumpDatum s 1) D) := by
  let F (i : Axis) := incidentFourth U n R (jumpDatum s i)
  let Φ (a : CommonEnvironment U) := 2 * (F 0 a + F 1 a)
  have h₀ (a) : 0 ≤ Φ a := mul_nonneg (by norm_num)
    (add_nonneg (incidentFourth_nonneg ..) (incidentFourth_nonneg ..))
  have h (i : Axis) := incidentFourth_integral U n R (jumpDatum s i) D
  have hi : Integrable Φ (commonLaw D U) := ((h 0).1.add (h 1).1).const_mul _
  have hm (i : Axis) : Measurable (F i) :=
    Finset.measurable_fun_sum _ fun c _ =>
      ((measurable_commonSignedJump U n R (jumpDatum s i) D).comp
        (measurable_id.prodMk measurable_const)).pow_const 4
  have hm' : Measurable Φ := ((hm 0).add (hm 1)).const_mul _
  let E := commonFourthJumpSum U n R s t
  have hE : 0 ≤ᵐ[commonQuenchedLaw D U 0] E :=
    ae_of_all _ (commonFourthJumpSum_nonneg U n R s t)
  have hb : (∫⁻ q, ENNReal.ofReal (E q) ∂commonQuenchedLaw D U 0) ≤
      ENNReal.ofReal (2*t * ∫ a, Φ a ∂commonLaw D U) := by
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h₀),
      ← lintegral_commonStepState_sum D U 0 ht hm'.ennreal_ofReal]
    apply lintegral_mono
    intro q
    dsimp only
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => h₀ (commonStepState U 0 k q))]
    exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun k _ => fourthJump_le U n R s k q)
  have hiE : Integrable E (commonQuenchedLaw D U 0) :=
    ⟨(measurable_commonFourthJumpSum U n R s D t).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hE).2 (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hiE, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hiE hE] at hb
  refine ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg h₀))).mp hb).trans_eq ?_
  unfold Φ F
  rw [integral_const_mul, integral_add (h 0).1 (h 1).1, (h 0).2, (h 1).2]
  ring

theorem integrable_commonFourthJumpSum (D : StationaryModel) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (commonFourthJumpSum U n R s t) (commonQuenchedLaw D U 0) :=
  (integral_fourthJump U n R s D ht).1

theorem integral_commonFourthJumpSum_le (D : StationaryModel)
    {r : ℕ} (hr : 0 < r) (hU : U n = smallSquare r hr) {C ε t : ℝ} (ht : 0 ≤ t)
    (h : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ≤ 2 → PlanarLocalEstimates D hr R s C ε p) :
    (∫ q, commonFourthJumpSum U n R s t q ∂commonQuenchedLaw D U 0) ≤
      16 * t * (C * (r : ℝ) ^ 2 * s ^ 8) := by
  have hb (i : Axis) : forwardFourth U n R (jumpDatum s i) D ≤ C * (r : ℝ) ^ 2 * s ^ 8 :=
    integral_commonBracketCurrent_sq_sum_le U n R D hr hU
      (h (EuclideanSpace.single i 1) (by norm_num))
  refine (integral_fourthJump U n R s D ht).2.trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (hb 0) (hb 1)) (by positivity : 0 ≤ 8*t)).trans_eq
    (by ring)

end
end SquareIce.FiniteCell.ShortInterval
