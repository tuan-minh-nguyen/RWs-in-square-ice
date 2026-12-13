import SquareIce.Analysis.Martingale.CommonStationary
import SquareIce.Analysis.Occupation.OccupationMeasurable
import SquareIce.Analysis.Occupation.OccupationTruncation
import SquareIce.Analysis.Martingale.BracketBound

/-! # Truncating the stationary current in the drift decomposition -/

set_option autoImplicit false
set_option maxHeartbeats 900000

open MeasureTheory Filter Set
open scoped ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable (D : StationaryModel) (U : ℕ → Rect)

private theorem occupation_integrable_on_path (F : CommonEnvironment U → ℝ)
    (q : CommonEnvironment U × QuenchedSpace) (t : ℝ) :
    Integrable (fun u => F (commonTimeState U 0 u q)) (volume.restrict (Ioc 0 t)) :=
  (realizedJumpClock q.2.1).integrableOn_Ioc_subordinate
    (fun k => F (commonTranslate U (walkState 0 q.2.2 k) q.1))

/-- For every nonnegative measurable integrable observable we integrate
first over the common extension and then over time. -/
theorem lintegral_commonOccupation (F : CommonEnvironment U → ℝ)
    (hm : Measurable F) (hi : Integrable F (commonLaw D U)) (hn : ∀ a, 0 ≤ F a)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ q, ENNReal.ofReal (commonOccupation U F q.1 0 T q.2) ∂commonQuenchedLaw D U 0) =
      ENNReal.ofReal (T * ∫ a, F a ∂commonLaw D U) := by
  let μ := commonQuenchedLaw D U 0
  let ν := volume.restrict (Ioc 0 T)
  let Y (p : (CommonEnvironment U × QuenchedSpace) × ℝ) :=
    ENNReal.ofReal (F (commonTimeState U 0 p.2 p.1))
  have ha : Measurable (fun q : CommonEnvironment U × Lattice => commonTranslate U q.2 q.1) := by
    apply measurable_from_prod_countable_left
    exact fun z => (measurePreserving_commonTranslate D U z).measurable
  have hp : Measurable (fun p : (CommonEnvironment U × QuenchedSpace) × ℝ =>
      walkState 0 p.1.2.2 ((realizedJumpClock p.1.2.1).count p.2)) :=
    (measurable_subordinatedState 0).comp
      ((measurable_clock_count.comp (measurable_fst.snd.fst.prodMk measurable_snd)).prodMk
        measurable_fst.snd.snd)
  have hY : Measurable Y := (hm.comp (ha.comp (measurable_fst.fst.prodMk hp))).ennreal_ofReal
  calc
    _ = ∫⁻ q, ∫⁻ u, Y (q,u) ∂ν ∂μ := by
      apply lintegral_congr
      intro q
      exact ofReal_integral_eq_lintegral_ofReal (occupation_integrable_on_path U F q T)
        (ae_of_all _ fun _ => hn _)
    _ = ∫⁻ u, ∫⁻ q, Y (q,u) ∂μ ∂ν := lintegral_lintegral_swap hY.aemeasurable
    _ = ∫⁻ _u, ENNReal.ofReal (∫ a, F a ∂commonLaw D U) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
      exact (measurePreserving_commonTimeState D U 0 hu.1.le).lintegral_comp hm.ennreal_ofReal
    _ = _ := by
      unfold ν
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hT, mul_comm]

/-- We bound the absolute maximum on the entire time interval by the
terminal occupation of a nonnegative majorant. -/
theorem common_occupation_max_le (F G : CommonEnvironment U → ℝ)
    (hm : Measurable G) (hi : Integrable G (commonLaw D U)) (hFG : ∀ a, |F a| ≤ G a)
    {T x : ℝ} (hT : 0 ≤ T) (hx : 0 < x) :
    (commonQuenchedLaw D U 0).real {q | ∃ t ∈ Icc 0 T,
      x < |commonOccupation U F q.1 0 t q.2|} ≤ (T * ∫ a, G a ∂commonLaw D U) / x := by
  let μ := commonQuenchedLaw D U 0
  let H (q : CommonEnvironment U × QuenchedSpace) := ENNReal.ofReal (commonOccupation U G q.1 0 T q.2)
  have hn (a) : 0 ≤ G a := (abs_nonneg _).trans (hFG a)
  have hH : Measurable H := (measurable_commonOccupation U hm 0 T).ennreal_ofReal
  have h := (mul_meas_ge_le_lintegral (μ := μ) hH (ENNReal.ofReal x)).trans_eq
    (lintegral_commonOccupation D U G hm hi hn hT)
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hx.le,
    ENNReal.toReal_ofReal (mul_nonneg hT (integral_nonneg hn))] at h'
  rw [le_div_iff₀ hx, mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hx.le).trans h'
  rintro q ⟨t, ht, hbad⟩
  apply ENNReal.ofReal_le_ofReal
  refine hbad.le.trans (le_trans ?_ (monotone_commonOccupation U hn q.1 q.2 ht.2))
  exact abs_integral_le_integral_abs.trans (integral_mono
    (occupation_integrable_on_path U F q t).abs (occupation_integrable_on_path U G q t)
    (fun _ => hFG _))

/-- The contribution of the two ends of each edge at the origin. -/
private def incident (F : Axis → CommonEnvironment U → ℝ) (a : CommonEnvironment U) : ℝ :=
  ∑ i, (F i a + F i (commonTranslate U (-step i) a))

private lemma incident_integral (F : Axis → CommonEnvironment U → ℝ)
    (hm : ∀ i, Measurable (F i)) (hi : ∀ i, Integrable (F i) (commonLaw D U)) :
    Measurable (incident U F) ∧ Integrable (incident U F) (commonLaw D U) ∧
    (∫ a, incident U F a ∂commonLaw D U) = 2 * ∑ i, ∫ a, F i a ∂commonLaw D U := by
  have ht i := measurePreserving_commonTranslate D U (-step i)
  have hj (i : Axis) : Integrable (fun a => F i (commonTranslate U (-step i) a))
      (commonLaw D U) := (ht i).integrable_comp_of_integrable (hi i)
  have he (i : Axis) : (∫ a, F i (commonTranslate U (-step i) a) ∂commonLaw D U) =
      ∫ a, F i a ∂commonLaw D U := by
    rw [← integral_map (ht i).measurable.aemeasurable (hm i).aestronglyMeasurable, (ht i).map_eq]
  unfold incident
  refine ⟨Finset.measurable_sum _ (fun i _ => (hm i).add ((hm i).comp (ht i).measurable)),
    integrable_finsetSum _ (fun i _ => (hi i).add (hj i)), ?_⟩
  have hk (i) : Integrable (fun a => F i a + F i (commonTranslate U (-step i) a))
      (commonLaw D U) := (hi i).add (hj i)
  rw [integral_finsetSum _ (fun i _ => hk i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_add (hi i) (hj i), he, two_mul]

/-- We truncate the sum of the two currents at each edge. -/
def clippedCommonCurrent (b : ℝ) (V : Axis → CommonEnvironment U → ℝ)
    (i : Axis) (a : CommonEnvironment U) : ℝ := Occupation.clip b (V i a)

/-- The unweighted sum of the four incident squared currents. -/
def commonCurrentEnergy (V : Axis → CommonEnvironment U → ℝ) (a : CommonEnvironment U) : ℝ :=
  ∑ i, (V i a ^ 2 + V i (commonTranslate U (-step i) a) ^ 2)

/-- We estimate the two summands separately at level $b/2$. -/
private lemma clip_sum_error {b : ℝ} (hb : 0 < b) (z c : ℝ) :
    |z + c - Occupation.clip b (z+c)| ≤ 8 * z ^ 4 / b ^ 3 + 2 * c ^ 2 / b := by
  have hz : |z| ≤ b / 2 + 8 * z ^ 4 / b ^ 3 := by
    rcases le_total |z| (b / 2) with h | h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ (by positivity)).mpr ?_)
    have h' := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hb.le (by linarith : b ≤ 2 * |z|) 3) (abs_nonneg z)
    refine h'.trans_eq ?_
    rw [show |z| * (2 * |z|) ^ 3 = 8 * |z| ^ 4 by ring, ← abs_pow, abs_of_nonneg (by positivity)]
  have hc : |c| ≤ b / 2 + 2 * c ^ 2 / b := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hb]
    nlinarith only [sq_abs c, sq_nonneg (b - |c|), sq_nonneg c]
  have h := (abs_add_le z c).trans (add_le_add hz hc)
  unfold Occupation.clip
  rcases le_total (z+c) b with h₁ | h₁
  · rw [min_eq_left h₁]
    rcases le_total (-b) (z+c) with h₂ | h₂
    · rw [max_eq_right h₂, sub_self, abs_zero]
      positivity
    rw [max_eq_left h₂, abs_of_nonpos (by linarith)]
    linarith only [h, neg_le_abs (z+c)]
  rw [min_eq_right h₁, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
  linarith only [h, le_abs_self (z+c)]

variable (n : ℕ) (R : ℝ) (P : Datum2)

/-- We estimate the occupation of the divergence of the removed current
on the entire interval by the fourth moment of the residual and the
second moment of the correction in Lemma 6.14. -/
theorem common_truncation_probability {T b x : ℝ} (hT : 0 ≤ T) (hb : 0 < b) (hx : 0 < x) :
    let Z := commonResidual U n R P
    let c := commonDriftCurrent U n R P
    let V := Z + c
    let W := clippedCommonCurrent U b V
    (commonQuenchedLaw D U 0).real {q | ∃ t ∈ Icc 0 T,
      x < |commonOccupation U (commonDivergence U (V - W)) q.1 0 t q.2|} ≤
      (2*T) * (8 * ((∫ a, Z 0 a ^ 4 ∂commonLaw D U) + (∫ a, Z 1 a ^ 4 ∂commonLaw D U)) / b ^ 3 +
        2 * (∫ a, ∑ i, c i a ^ 2 ∂commonLaw D U) / b) / x := by
  intro Z c V W
  let F (i : Axis) (a : CommonEnvironment U) := 8 * Z i a ^ 4 / b ^ 3 + 2 * c i a ^ 2 / b
  have hz (i : Axis) : Integrable (fun a => Z i a ^ 4) (commonLaw D U) := by
    have he (z : ℝ) : ‖z‖ ^ 4 = z ^ 4 := by
      rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]
    simpa only [he] using (commonResidual_memLp U n R P D i 4).integrable_norm_pow' (p := 4)
  have hc (i : Axis) : Integrable (fun a => c i a ^ 2) (commonLaw D U) :=
    (commonDriftCurrent_memLp U n R P D i 2).integrable_sq
  have hm (i : Axis) : Measurable (F i) :=
    ((((measurable_commonResidual U n R P i).pow_const 4).const_mul 8).div_const (b ^ 3)).add
      ((((measurable_commonDriftCurrent U n R P D i).pow_const 2).const_mul 2).div_const b)
  have hi (i) : Integrable (F i) (commonLaw D U) :=
    (((hz i).const_mul 8).div_const (b ^ 3)).add (((hc i).const_mul 2).div_const b)
  have he (i) : (∫ a, F i a ∂commonLaw D U) =
      8 * (∫ a, Z i a ^ 4 ∂commonLaw D U) / b ^ 3 + 2 * (∫ a, c i a ^ 2 ∂commonLaw D U) / b := by
    unfold F
    rw [integral_add (((hz i).const_mul 8).div_const (b ^ 3)) (((hc i).const_mul 2).div_const b),
      integral_div, integral_div, integral_const_mul, integral_const_mul]
  have hF (i a) : |(V - W) i a| ≤ F i a := clip_sum_error hb (Z i a) (c i a)
  have hbound (a) : |commonDivergence U (V - W) a| ≤ incident U F a := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [add_comm (F i a)]
    exact (abs_sub _ _).trans (add_le_add (hF i _) (hF i a))
  obtain ⟨hm', hi', he'⟩ := incident_integral D U F hm hi
  refine (common_occupation_max_le D U _ _ hm' hi' hbound hT hx).trans_eq ?_
  rw [he', integral_finsetSum _ (fun i _ => hc i), Fin.sum_univ_two, Fin.sum_univ_two, he, he]
  ring

/-- At both ends of each edge we estimate the square after truncation by
twice the squared residual plus twice the squared correction. -/
lemma common_clipped_energy_le {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b)
    (a : CommonEnvironment U) :
    let Z := commonResidual U n R P
    let c := commonDriftCurrent U n R P
    let W := clippedCommonCurrent U b (Z + c)
    commonCurrentEnergy U W a ≤
      4 * s * commonDensity U n R P s true a + 2 * commonCurrentEnergy U c a := by
  intro Z c W
  have he (i q) : W i q ^ 2 ≤ 2 * Z i q ^ 2 + 2 * c i q ^ 2 := by
    refine (Occupation.clip_sq_le hb (Z i q + c i q)).trans ?_
    nlinarith only [sq_nonneg (Z i q - c i q)]
  have h₁ : commonCurrentEnergy U W a ≤
      2 * commonCurrentEnergy U Z a + 2 * commonCurrentEnergy U c a := by
    unfold commonCurrentEnergy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    linarith only [he i a, he i (commonTranslate U (-step i) a)]
  refine h₁.trans (add_le_add_left ?_ _)
  have h₂ : commonCurrentEnergy U Z a ≤ 2 * s * commonDensity U n R P s true a :=
    common_qz U n R P hs a
  linarith only [h₂]

/-- We separate the occupation event for the difference density from
the event concerning the correction in Lemma 6.14. -/
theorem common_clipped_energy_probability {s T b y : ℝ}
    (hs : 0 < s) (hT : 0 ≤ T) (hb : 0 ≤ b) (hy : 0 < y) (L : ℝ) :
    let c := commonDriftCurrent U n R P
    let W := clippedCommonCurrent U b (commonResidual U n R P + c)
    let g := commonDensity U n R P s true
    let μ := commonQuenchedLaw D U 0
    μ.real {q | 4 * s * L + y < commonOccupation U (commonCurrentEnergy U W) q.1 0 T q.2} ≤
      μ.real {q | L < commonOccupation U g q.1 0 T q.2} +
        4 * T * (∫ a, ∑ i, c i a ^ 2 ∂commonLaw D U) / y := by
  intro c W g μ
  let F (i : Axis) (a : CommonEnvironment U) := c i a ^ 2
  let G := commonCurrentEnergy U c
  have hm (i : Axis) : Measurable (F i) :=
    (measurable_commonDriftCurrent U n R P D i).pow_const 2
  have hi (i : Axis) : Integrable (F i) (commonLaw D U) :=
    (commonDriftCurrent_memLp U n R P D i 2).integrable_sq
  obtain ⟨hm', hi', he'⟩ := incident_integral D U F hm hi
  have hn (a) : 0 ≤ G a :=
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hG := common_occupation_max_le D U G G hm' hi'
    (fun a => (abs_of_nonneg (hn a)).le) hT (half_pos hy)
  have h' : μ.real {q | ∃ t ∈ Icc 0 T, y / 2 < |commonOccupation U G q.1 0 t q.2|} ≤
      4 * T * (∫ a, ∑ i, c i a ^ 2 ∂commonLaw D U) / y := by
    refine hG.trans_eq ?_
    change T * (∫ a, incident U F a ∂commonLaw D U) / (y / 2) =
      4 * T * (∫ a, ∑ i, F i a ∂commonLaw D U) / y
    rw [he', integral_finsetSum _ (fun i _ => hi i)]
    ring
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl h'))
  intro q hq
  by_cases hq' : L < commonOccupation U g q.1 0 T q.2
  · exact Or.inl hq'
  right
  refine ⟨T, ⟨hT, le_rfl⟩, ?_⟩
  let Y (t : ℝ) := commonTimeState U 0 t q
  let ν := volume.restrict (Ioc 0 T)
  have h₁ : commonOccupation U (commonCurrentEnergy U W) q.1 0 T q.2 ≤
      4 * s * commonOccupation U g q.1 0 T q.2 + 2 * commonOccupation U G q.1 0 T q.2 := by
    have hI (f : CommonEnvironment U → ℝ) : Integrable (fun t => f (Y t)) ν :=
      occupation_integrable_on_path U f q T
    calc
      _ ≤ ∫ t, 4 * s * g (Y t) + 2 * G (Y t) ∂ν :=
        integral_mono (hI _) (((hI g).const_mul _).add ((hI G).const_mul _))
          (fun _ => common_clipped_energy_le U n R P hs hb _)
      _ = _ := by
        rw [integral_add ((hI g).const_mul _) ((hI G).const_mul _),
          integral_const_mul, integral_const_mul]
        rfl
  change 4 * s * L + y < commonOccupation U (commonCurrentEnergy U W) q.1 0 T q.2 at hq
  exact lt_of_lt_of_le (by
    linarith only [hq, h₁, mul_le_mul_of_nonneg_left (le_of_not_gt hq') (by positivity : 0 ≤ 4 * s)])
    (le_abs_self _)

end
end SquareIce.FiniteCell.ShortInterval
