import SquareIce.Probability.Whitt.Scalar.GridJumps
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! # Changes of time and jumps on compact intervals

We restrict a real-time càdlàg path to the nonnegative half-line and
rescale time by a strictly positive factor. We bound the jumps of both
projections by the same supremum of the squared Euclidean jumps.
-/

open Filter Set Topology Function
open scoped NNReal

namespace SquareIce.Whitt.Planar

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

/-- A càdlàg function is bounded on a compact interval. -/
private lemma bounded_cadlag {f : ℝ → E}
    (hr : ∀ t, ContinuousWithinAt f (Ioi t) t)
    (hl : ∀ t, ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (T : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖f t‖ ≤ C := by
  refine isCompact_Icc.induction_on (p := fun s => ∃ C : ℝ, ∀ t ∈ s, ‖f t‖ ≤ C)
    ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t h ⟨C,hC⟩
    exact ⟨C, fun x hx => hC x (h hx)⟩
  · rintro s t ⟨C,hC⟩ ⟨D,hD⟩
    exact ⟨max C D, fun x hx => hx.elim
      (fun h => (hC x h).trans (le_max_left _ _)) (fun h => (hD x h).trans (le_max_right _ _))⟩
  · intro x _
    obtain ⟨y, hy⟩ := hl x
    let C := max ‖y‖ ‖f x‖ + 1
    refine ⟨{t | ‖f t‖ ≤ C}, mem_nhdsWithin_of_mem_nhds ?_, C, fun _ ht => ht⟩
    rw [← nhdsLT_sup_nhdsGE, mem_sup]
    exact ⟨hy.norm.eventually (ge_mem_nhds (show ‖y‖ < C by unfold C; linarith [le_max_left ‖y‖ ‖f x‖])),
      (continuousWithinAt_Ioi_iff_Ici.mp (hr x)).tendsto.norm.eventually
        (ge_mem_nhds (show ‖f x‖ < C by unfold C; linarith [le_max_right ‖y‖ ‖f x‖]))⟩

lemma jump_le_sup {f : ℝ → E}
    (hr : ∀ t, ContinuousWithinAt f (Ioi t) t)
    (hl : ∀ t, ∃ l, Tendsto f (𝓝[<] t) (𝓝 l))
    {T t : ℝ} (ht : t ∈ Ioc 0 T) :
    ‖f t - leftLim f t‖ ^ 2 ≤ sSup ((fun s => ‖f s - leftLim f s‖ ^ 2) '' Ioc 0 T) := by
  apply le_csSup _ (mem_image_of_mem _ ht)
  obtain ⟨C,hC⟩ := bounded_cadlag hr hl T
  refine ⟨(C + C)^2, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hb : ‖leftLim f s‖ ≤ C := by
    apply le_of_tendsto (tendsto_leftLim_of_tendsto (hl s)).norm
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs.1)]
      with u hu hu0
    exact hC u ⟨le_of_lt hu0, (le_of_lt hu).trans hs.2⟩
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add (hC s ⟨hs.1.le,hs.2⟩) hb)) 2

/-- A normalized projection after deterministic time change. -/
def rescale (T : ℝ≥0) (f : ℝ → ℝ) (t : ℝ≥0) : ℝ :=
  (√(T : ℝ))⁻¹ * f (T * t : ℝ≥0)

theorem rescale_cadlag {T : ℝ≥0} (hT : 0 < T) {f : ℝ → E}
    (hr : ∀ t, ContinuousWithinAt f (Ioi t) t)
    (hl : ∀ t, ∃ l, Tendsto f (𝓝[<] t) (𝓝 l))
    {g : E → ℝ} (hg : Continuous g) (hg' : ∀ x y, |g x - g y| ≤ ‖x - y‖) :
    (∀ t, ContinuousWithinAt (rescale T (g ∘ f)) (Ioi t) t) ∧
    (∀ t, ∃ l, Tendsto (rescale T (g ∘ f)) (𝓝[<] t) (𝓝 l)) ∧
    ∀ t ∈ Ioc (0 : ℝ≥0) 1, (rescale T (g ∘ f) t - leftLim (rescale T (g ∘ f)) t)^2 ≤
      (√(T : ℝ))⁻¹ ^ 2 * sSup ((fun s => ‖f s - leftLim f s‖ ^ 2) '' Ioc 0 (T : ℝ)) := by
  let τ (t : ℝ≥0) := ((T * t : ℝ≥0) : ℝ)
  have hc : Continuous τ := by unfold τ; simp only [NNReal.coe_mul]; exact continuous_const.mul continuous_subtype_val
  have hm : StrictMono τ := fun _ _ h => NNReal.coe_lt_coe.mpr (mul_lt_mul_of_pos_left h hT)
  have hleft (t) : Tendsto (rescale T (g ∘ f)) (𝓝[<] t)
      (𝓝 ((√(T : ℝ))⁻¹ * g (leftLim f (τ t)))) := by
    have hτ : Tendsto τ (𝓝[<] t) (𝓝[<] τ t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with u hu; exact hm hu⟩
    exact tendsto_const_nhds.mul (hg.continuousAt.tendsto.comp
      ((tendsto_leftLim_of_tendsto (hl (τ t))).comp hτ))
  refine ⟨fun t => ?_, fun t => ⟨_, hleft t⟩, ?_⟩
  · exact continuousWithinAt_const.mul (hg.continuousAt.comp_continuousWithinAt
      ((hr (τ t)).comp hc.continuousAt.continuousWithinAt (fun _ h => hm h)))
  · intro t ht
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht.1⟩
    rw [leftLim_eq_of_tendsto (hleft t)]
    change ((√(T : ℝ))⁻¹ * g (f (τ t)) - _) ^ 2 ≤ _
    rw [← mul_sub, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hg' _ _) 2).trans (jump_le_sup hr hl
      ⟨by simpa [τ] using hm ht.1, by simpa [τ] using hm.monotone ht.2⟩)

end
end SquareIce.Whitt.Planar
