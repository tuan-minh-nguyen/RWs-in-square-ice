import SquareIce.Analysis.PlanarBracketBound
import SquareIce.Analysis.PlanarDivergenceMoment
import SquareIce.Analysis.PlanarOccupationGrid
import SquareIce.Analysis.PlanarOccupationEvent
import SquareIce.Analysis.PlanarNormalization

/-! # Summability of bracket deviations on the common extension -/

set_option autoImplicit false
set_option maxHeartbeats 700000

open Filter MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open SquareIce.InfiniteVolume.NativeO3EdgeExtension

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

private lemma bracket_divergence_probability (D : StationaryModel) (U : ℕ → Rect)
    (n : ℕ) {r : ℕ} (hr : 0 < r) (ho : Odd r) (hU : U n = smallSquare r hr)
    {R s C ε u T : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hloc : PlanarLocalEstimates D hr R s C ε p) (hu : 0 ≤ u) (hT : 0 < T) :
    let V := commonBracketCurrent U n R (pair p (s • p))
    (commonQuenchedLaw D U 0).real {q | |commonOccupation U (commonDivergence U V)
      q.1 0 u q.2| > T} ≤ 8 * u * (C * (r : ℝ) ^ 2 * s ^ 8) / T ^ 2 := by
  intro V
  let P := pair p (s • p)
  let Φ := fun g => localGradient (U n) 1 one_pos g P
  let G (i : Axis) (a : Ω × GridOffset (U n)) :=
    augmentedLocalEdgeValue (planarAugmentedFaceField R) (U n) Φ i a 0
  let F (i : Axis) (a : Ω × GridOffset (U n)) := (arrow i a.1.1 0 : ℝ) * G i a ^ 2
  have hm (i : Axis) : Measurable (F i) :=
    (Int.cast_continuous.measurable.comp ((measurable_arrow i 0).comp
      measurable_fst.fst)).mul ((planar_edge_measurable_bounded R (U n) Φ i 0).1.pow_const 2)
  have hb (i : Axis) : ∃ K, ∀ a, |F i a| ≤ K := by
    obtain ⟨M, hM⟩ := (planar_edge_measurable_bounded R (U n) Φ i 0).2
    refine ⟨M ^ 2, fun a => ?_⟩
    have ha : |(arrow i a.1.1 0 : ℝ)| = 1 := by
      rcases arrow_pm i a.1.1 0 with h | h <;> simp [h]
    unfold F
    rw [abs_mul, ha, one_mul, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM a) 2
  have h₁ : Odd (U n).m := by rw [hU]; exact ho
  have h₂ : Odd (U n).n := by rw [hU]; exact ho
  refine (common_divergence_probability D U n h₁ h₂ F hm hb hu hT).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (integral_commonBracketCurrent_sq_sum_le U n R D hr hU hloc) (by positivity)) (sq_nonneg _)

private lemma bracket_divergence_cost {u T m s B C r : ℝ}
    (hT : 0 < T) (hm : 0 < m) (hs : 1 ≤ s) (hB : 0 < B) (hC : 0 < C)
    (hu : u ≤ m * T) (hrT : r ^ 2 / T ≤ B * s ^ (-29 : ℝ)) :
    8 * u * (C * r ^ 2 * s ^ 8) / T ^ 2 ≤ (8 * m * C * B) * s ^ (-12 : ℝ) := by
  have hs₀ := zero_lt_one.trans_le hs
  calc
    _ ≤ 8 * (m * T) * (C * r ^ 2 * s ^ 8) / T ^ 2 := by gcongr
    _ = (8 * m * C * s ^ 8) * (r ^ 2 / T) := by field_simp
    _ ≤ (8 * m * C * s ^ 8) * (B * s ^ (-29 : ℝ)) := by gcongr
    _ = (8 * m * C * B) * (s ^ (8 : ℝ) * s ^ (-29 : ℝ)) := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    _ ≤ _ := by
      rw [← Real.rpow_add hs₀]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs (by norm_num))
        (by positivity)

private lemma bracket_deviation_le {s T u m d g q v E w C B G ε ρ : ℝ}
    (hs : 1 ≤ s) (hT : 0 < T) (hu : u ∈ Icc 0 (m * T)) (hρ : 0 < ρ)
    (hmean : |E - 2 * s * w| ≤ C * s * (B * ρ)) (hd : |d - u * E| ≤ T * ρ)
    (hd' : d ≤ G * T * s) (hg : g ≤ G * T * ρ) (hv : |v| ≤ T)
    (hq : |q - (d / 2 - v / 2)| ≤ Real.sqrt ρ * d + s / Real.sqrt ρ * g)
    (hε : (1 + m * C * B) * ρ + s⁻¹ + 4 * G * Real.sqrt ρ ≤ ε) :
    |q - u * (s * w)| ≤ ε * (T * s) / 2 := by
  have hs₀ : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have h₁ : |u * (E - 2 * s * w)| ≤ m * T * (C * s * (B * ρ)) := by
    rw [abs_mul, abs_of_nonneg hu.1]
    exact mul_le_mul hu.2 hmean (abs_nonneg _) (hu.1.trans hu.2)
  have h₂ : |q - (d / 2 - v / 2)| ≤ 2 * G * Real.sqrt ρ * (T * s) := by
    refine hq.trans ((add_le_add (mul_le_mul_of_nonneg_left hd' (Real.sqrt_nonneg ρ))
      (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ s / Real.sqrt ρ))).trans_eq ?_)
    have he : s / Real.sqrt ρ * (G * T * ρ) = Real.sqrt ρ * (G * T * s) := by
      have h : 0 < Real.sqrt ρ := by positivity
      field_simp
      rw [Real.sq_sqrt hρ.le, mul_comm]
    rw [he]
    ring
  have h₃ := mul_le_mul_of_nonneg_right hε (by positivity : 0 ≤ T * s)
  have h₄ : s⁻¹ * (T * s) = T := by field_simp
  have h₅ := mul_le_mul_of_nonneg_left hs (mul_nonneg hT.le hρ.le)
  rw [mul_one] at h₅
  rw [add_mul, add_mul, h₄] at h₃
  apply abs_le.mpr
  obtain ⟨hl, hr⟩ := abs_le.mp h₁
  obtain ⟨hql, hqr⟩ := abs_le.mp h₂
  obtain ⟨hdl, hdr⟩ := abs_le.mp hd
  obtain ⟨hvl, hvr⟩ := abs_le.mp hv
  constructor <;> linarith only [hl, hr, hql, hqr, hdl, hdr, hvl, hvr, h₃, h₅]

/-- At a fixed time the exceptional event is contained in the union of the
two occupation events in Proposition 6.13 and one divergence event. -/
theorem common_bracket_fixed (D : StationaryModel) (U : ℕ → Rect) (n : ℕ)
    {r : ℕ} (hr : 0 < r) (ho : Odd r) (hU : U n = smallSquare r hr)
    {p : EuclideanSpace ℝ (Fin 2)} {R s C B M G m T u ρ ε κ : ℝ}
    (hs : 1 ≤ s) (hC : 0 < C) (hB : 0 < B) (hρ : 0 < ρ) (hm : 0 < m) (hT : 0 < T)
    (hrT : (r : ℝ) ^ 2 / T ≤ B * s ^ (-29 : ℝ)) (hκ : κ ≤ B * ρ)
    (hlocal : PlanarLocalEstimates D hr R s C κ p)
    (hε : (1 + m * C * B) * ρ + s⁻¹ + 4 * G * Real.sqrt ρ ≤ ε)
    (hocc : ∀ e : Bool,
      let F := commonDensity U n R (pair p (s • p)) s e
      let E := {q : CommonEnvironment U × QuenchedSpace | ∃ v ∈ Icc 0 m,
        |commonOccupation U F q.1 0 (T*v) q.2 - T*v*(∫ a, F a ∂commonLaw D U)| > T * ρ}
      (commonQuenchedLaw D U 0).real E ≤ M * s ^ (-12 : ℝ) ∧
        ∀ q ∉ E, commonOccupation U F q.1 0 (T*m) q.2 ≤ G*T*(if e then ρ else s))
    (hu : u ∈ Icc 0 (m * T)) :
    let Q := commonBracketDensity U n R (pair p (s • p))
    (commonQuenchedLaw D U 0).real {q | |commonOccupation U Q q.1 0 u q.2 - u * (s * ‖p‖ ^ 2)| >
      ε * (T * s) / 2} ≤ (2 * M + 8 * m * C * B) * s ^ (-12 : ℝ) := by
  intro Q
  let P := pair p (s • p)
  let F := commonDensity U n R P s
  let E (e : Bool) := {q : CommonEnvironment U × QuenchedSpace | ∃ v ∈ Icc 0 m,
    |commonOccupation U (F e) q.1 0 (T*v) q.2 - T*v*(∫ a, F e a ∂commonLaw D U)| > T * ρ}
  let V := commonDivergence U (commonBracketCurrent U n R P)
  let H := {q : CommonEnvironment U × QuenchedSpace | |commonOccupation U V q.1 0 u q.2| > T}
  have hV : (commonQuenchedLaw D U 0).real H ≤ (8 * m * C * B) * s ^ (-12 : ℝ) :=
    (bracket_divergence_probability D U n hr ho hU hlocal hu.1 hT).trans
      (bracket_divergence_cost hT hm hs hB hC hu.2 hrT)
  have hsum := add_le_add ((measureReal_union_le (μ := commonQuenchedLaw D U 0)
    (E false) (E true)).trans (add_le_add (hocc false).1 (hocc true).1)) hV
  refine (measureReal_mono (μ := commonQuenchedLaw D U 0) (s₂ := E false ∪ E true ∪ H) ?_).trans
    ((measureReal_union_le _ _).trans (hsum.trans_eq (by ring)))
  intro q hq
  by_contra hbad
  have h₁ : q ∉ E false := fun h => hbad (Or.inl (Or.inl h))
  have h₂ : q ∉ E true := fun h => hbad (Or.inl (Or.inr h))
  have h₃ : |commonOccupation U V q.1 0 u q.2| ≤ T :=
    le_of_not_gt fun h => hbad (Or.inr h)
  have hs₀ := zero_lt_one.trans_le hs
  have hmean : |(∫ a, F false a ∂commonLaw D U) - 2 * s * ‖p‖ ^ 2| ≤ C * s * (B * ρ) := by
    have h₁' : Odd (U n).m := by rw [hU]; exact ho
    have h₂' : Odd (U n).n := by rw [hU]; exact ho
    unfold F
    rw [commonDensity_mean D U n h₁' h₂', hU]
    exact (occupationDensity_means D hr ho hlocal).2.trans
      (mul_le_mul_of_nonneg_left hκ (by positivity))
  have hd : |commonOccupation U (F false) q.1 0 u q.2 -
      u * (∫ a, F false a ∂commonLaw D U)| ≤ T * ρ := by
    apply le_of_not_gt
    intro h
    apply h₁
    refine ⟨u / T, ⟨div_nonneg hu.1 hT.le, (div_le_iff₀ hT).mpr hu.2⟩, ?_⟩
    rwa [mul_div_cancel₀ _ hT.ne']
  have hgood (e : Bool) (he : q ∉ E e) :
      commonOccupation U (F e) q.1 0 u q.2 ≤ G * T * (if e then ρ else s) :=
    (monotone_commonOccupation U (commonDensity_nonneg U n R P hs₀ e) q.1 q.2
      (hu.2.trans_eq (mul_comm m T))).trans ((hocc e).2 q he)
  exact (not_le.mpr hq) (bracket_deviation_le hs hT hu hρ hmean hd (hgood false h₁)
    (hgood true h₂) h₃ (commonOccupation_bracket_le U n R P hs₀
      (Real.sqrt_pos.mpr hρ) q.1 u q.2) hε)

open scoped Topology
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarTransverseScale
open SquareIce.FullPlaneWalk.QuenchedJ1

private lemma eventually_bracket_error_le {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (m C B G : ℝ) :
    ∀ᶠ n : ℕ in atTop, (1 + m * C * B) * s n ^ (-δ) + (s n)⁻¹ +
      4 * G * Real.sqrt (s n ^ (-δ)) ≤ ε := by
  have hρ : Tendsto (fun n => s n ^ (-δ)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop hδ).comp hs
  have h := ((hρ.const_mul (1 + m * C * B)).add hs.inv_tendsto_atTop).add
    (hρ.sqrt.const_mul (4 * G))
  simp only [Real.sqrt_zero, mul_zero, zero_add] at h
  exact h.eventually (ge_mem_nhds hε)

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)
    {β C C₀ a K γ A δ m ε : ℝ} {x : ℕ}
    (hC : 1 ≤ C) (hparam : PlanarOccupationParameters plane.model β x C C₀ a K)
    (hocc : PlanarOccupationEstimate plane.model x C₀ a γ)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hA : 100 < γ * (A - x))
    (hδ : 0 < δ) (hδa : δ < a) (hδ' : δ < 1 / 8) (hm : 0 < m) (hε : 0 < ε)

include S hS P hmix hC hparam hocc hγ hγ₁ hA hδ hδa hδ' hm hε

/-- We first normalize the quadratic variation by the energy scale of the
cell. For fixed tolerance we need a fixed number of times in the grid,
since the quadratic variation is nondecreasing. -/
theorem summable_planar_bracket_cell_error {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ 2) :
    let D := plane.model
    let U := occupationCells D A
    Summable (fun n : ℕ =>
      let T := (2 : ℝ) ^ n
      let s := occupationScale D A n
      let R := occupationCutoff D x C₀ A n
      let Q := commonBracketDensity U n R (pair p (s • p))
      (commonQuenchedLaw D U 0).real {q | ∃ t ∈ Icc 0 m,
        |commonOccupation U Q q.1 0 (T*t) q.2 - T*t*(s*‖p‖ ^ 2)| > ε * (T*s)}) := by
  intro D U
  obtain ⟨M, G, _, _, hgood⟩ := hocc hA hδ hδa hδ' hm
  obtain ⟨B, hB, hsc⟩ := hparam hγ hγ₁ hA hδ hδa hδ' hm
  have hA₀ : 0 < A := by
    have hdiff := pos_of_mul_pos_right
      (show 0 < γ * (A - (x : ℝ)) by linarith only [hA]) hγ.le
    linarith only [hdiff, Nat.cast_nonneg (α := ℝ) x]
  have ht := tendsto_occupationScale plane S hS P hmix hA₀
  have hsum := summable_occupationScale_neg_twelve plane S hS P hmix hA₀
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * m * ‖p‖ ^ 2 / ε)
  have hJ₀ : 0 < J := by
    have hpJ : 0 < (J : ℝ) := lt_of_le_of_lt (by positivity) hJ
    exact_mod_cast hpJ
  apply Summable.of_norm_bounded_eventually_nat
    ((hsum.mul_left (2 * M + 8 * m * C * B)).mul_left ((J : ℝ) + 1))
  filter_upwards [hgood, hsc, eventually_bracket_error_le ht hδ hε m C B G] with n hn h hsmall
  let T := (2 : ℝ) ^ n
  let s := occupationScale D A n
  let R := occupationCutoff D x C₀ A n
  let Q := commonBracketDensity U n R (pair p (s • p))
  obtain ⟨hT, _, hs, _, hκ, hrT, _, _, _, _, _, R', hleast, _, _, _, _, _, _, hloc, _⟩ := h
  have hcut : R = R' := hleast.csInf_eq
  have hlocal := hloc p hp
  rw [← hcut] at hlocal
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hmesh : 2 * m * T * (s * ‖p‖ ^ 2) ≤ (J : ℝ) * (ε * (T * s)) := by
    linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hJ).le
      (by positivity : 0 ≤ T * s)]
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  refine occupation_grid_le (commonQuenchedLaw D U 0)
    (fun u q => commonOccupation U Q q.1 0 u q.2)
    (by positivity : 0 ≤ s * ‖p‖ ^ 2) (by positivity : 0 < ε * (T * s))
    hT₀ hm hJ₀ hmesh (fun q => (monotone_commonOccupation U
      (commonBracketDensity_nonneg U n R _) q.1 q.2).monotoneOn _) ?_
  intro u hu
  exact common_bracket_fixed D U n (occupationSide_pos D A n) (occupationSide_odd D A n)
    rfl hs (zero_lt_one.trans_le hC) hB (by positivity : 0 < s ^ (-δ)) hm hT₀ hrT hκ
    hlocal hsmall (hn p hp) hu

omit S hS P hmix hC hparam hocc hγ hγ₁ hA hδ hδa hδ' hm hε in
private lemma bracket_rescaling {I b s T t m ε w : ℝ} (hε : 0 < ε)
    (ht : t ∈ Icc 0 m) (hw : 0 ≤ w) (h₁ : T * s / b ^ 2 ≤ 2)
    (h₂ : |T * s / b ^ 2 - 1| * m * w ≤ ε / 2)
    (h : |I - T * t * (s * w)| ≤ ε / 4 * (T * s)) :
    |I / b ^ 2 - t * w| ≤ ε := by
  calc
    _ = |(I - T * t * (s * w)) / b ^ 2 + (T * s / b ^ 2 - 1) * t * w| := by
      congr 1
      ring
    _ ≤ |(I - T * t * (s * w)) / b ^ 2| + |(T * s / b ^ 2 - 1) * t * w| :=
      abs_add_le _ _
    _ ≤ ε / 4 * 2 + ε / 2 := by
      refine add_le_add ?_ ?_
      · rw [abs_div, abs_of_nonneg (sq_nonneg b)]
        refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h₁ (by positivity)
      · rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg hw]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)) hw).trans h₂
    _ = ε := by ring

/-- Summability of the uniform bracket deviations in the normalization of
Theorem 1.1. The exceptional probabilities refer to the common extension
and the original quenched trajectory. -/
theorem summable_planar_bracket_error (T₀ : ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ 2) :
    let D := plane.model
    let U := occupationCells D A
    Summable (fun n : ℕ =>
      let T := (2 : ℝ) ^ n
      let s := occupationScale D A n
      let R := occupationCutoff D x C₀ A n
      let Q := commonBracketDensity U n R (pair p (s • p))
      (commonQuenchedLaw D U 0).real {q | ∃ t ∈ Icc 0 m,
        |commonOccupation U Q q.1 0 (T*t) q.2 / (planarSpatialScale D T₀ T) ^ 2 -
          t * ‖p‖ ^ 2| > ε}) := by
  intro D U
  have hA₀ : 0 < A := by
    have hdiff := pos_of_mul_pos_right
      (show 0 < γ * (A - (x : ℝ)) by linarith only [hA]) hγ.le
    linarith only [hdiff, Nat.cast_nonneg (α := ℝ) x]
  have ht := tendsto_planarSpatialScale_dyadic plane S hS P hmix T₀ hA₀
  have he := (((ht.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs).mul_const m).mul_const (‖p‖ ^ 2)
  simp only [sub_self, abs_zero, zero_mul] at he
  apply Summable.of_norm_bounded_eventually_nat
    (summable_planar_bracket_cell_error plane S hS P hmix hC hparam hocc hγ hγ₁ hA hδ hδa
      hδ' hm (by positivity : 0 < ε / 4) hp)
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    he.eventually (ge_mem_nhds (by positivity : 0 < ε / 2))] with n h₁ h₂
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  refine measureReal_mono ?_
  rintro q ⟨t, ht', hbad⟩
  exact ⟨t, ht', lt_of_not_ge (fun h => (not_le.mpr hbad)
    (bracket_rescaling hε ht' (sq_nonneg _) h₁ h₂ h))⟩

end
end SquareIce.FiniteCell.ShortInterval
