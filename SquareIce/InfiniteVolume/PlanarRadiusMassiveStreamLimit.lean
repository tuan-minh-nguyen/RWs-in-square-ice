import SquareIce.InfiniteVolume.PlanarRadiusMassiveResponse
import SquareIce.InfiniteVolume.PhaseMassiveStreamLimit
import SquareIce.Components.Radius.RealPlanarRadiusMasking

/-!
# Strong convergence of the planar-radius stream operators

We apply the masked height-increment identity on the stationary augmented law.
-/

open Classical Filter MeasureTheory Set RCLike InnerProductSpace
open scoped ENNReal Topology InnerProduct InnerProductSpace ComplexConjugate

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.SaturatedActualPhase

noncomputable section

variable (D : StationaryModel)

/-- The radius governing an edge increment is independent of the selected
radius set, almost surely under the augmented law. -/
theorem ae_exists_phaseField_increment_radius
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {u v : Lattice} (huv : Adjacent u v) :
    ∀ᵐ a ∂law D, ∃ r : ℝ, ∀ (I : Set ℝ) (M : ℕ)
      (hI : (fun t : ℝ => t + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1)),
      (phaseField I M hI).toFun a.2 a.1 v - (phaseField I M hI).toFun a.2 a.1 u =
        if r ∈ I then ((normalizedHeight a.1 v - normalizedHeight a.1 u : ℤ) : ℝ) else 0 := by
  have h : ∀ᵐ ω ∂D.π, ∀ (σ : Phase) (i : OddFaceIndex),
      FiniteComponentAt i.1 (translate (phaseAnchor σ) ω) := by
    rw [ae_all_iff]
    intro σ
    rw [ae_all_iff]
    intro i
    exact (D.stationary (phaseAnchor σ)).quasiMeasurePreserving.tendsto_ae.eventually (hfinite i)
  filter_upwards [ae_comp (Auxiliary.measurePreserving_fst D phaseLaw) h] with a ha
  exact exists_phaseField_increment_radius a.2 a.1 huv (ha a.2)

private theorem cutoff_subset (L : ℝ) :
    (fun r : ℝ => r + 2) ⁻¹' Iic L ⊆ Iic ((⌈L⌉₊ : ℝ) + 1) := by
  intro r hr
  change r + 2 ≤ L at hr
  change r ≤ (⌈L⌉₊ : ℝ) + 1
  linarith [Nat.le_ceil L]

/-- The cutoff at radius `L`, evaluated at the origin. -/
def planarRadiusCutoffStream (L : ℝ) (p : ℝ≥0∞) : Lp ℂ p (law D) :=
  planarRadiusStream D (Iic L) ⌈L⌉₊ (cutoff_subset L) p

private theorem coeFn_translate_planarRadiusStream (I : Set ℝ) (M : ℕ)
    (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Lattice) :
    translateLp D p x (planarRadiusStream D I M hI p) =ᵐ[law D] fun a =>
      ((phaseField I M hI).toFun a.2 a.1 x : ℂ) := by
  filter_upwards [coeFn_translateLp D p x (planarRadiusStream D I M hI p),
    ae_comp (measurePreserving_augTranslate D x) (coeFn_planarRadiusStream D I M hI p)]
    with a ht ha
  rw [ht, ha]
  change (((phaseField I M hI).toFun (phaseIncrement x + a.2) (translate x a.1) 0 : ℝ) : ℂ) = _
  rw [add_comm (phaseIncrement x), (phaseField I M hI).covariant, zero_add]

private theorem coeFn_planarRadiusStreamIncrement (I : Set ℝ) (M : ℕ)
    (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1)) (x y : Lattice) :
    phaseStreamIncrement D (planarRadiusStream D I M hI ∞) x y =ᵐ[law D] fun a =>
      (((phaseField I M hI).toFun a.2 a.1 x - (phaseField I M hI).toFun a.2 a.1 y : ℝ) : ℂ) := by
  let ψ := planarRadiusStream D I M hI ∞
  change ⇑(translateLp D ∞ x ψ - translateLp D ∞ y ψ) =ᵐ[law D] _
  filter_upwards [Lp.coeFn_sub (translateLp D ∞ x ψ) (translateLp D ∞ y ψ),
    coeFn_translate_planarRadiusStream D I M hI ∞ x,
    coeFn_translate_planarRadiusStream D I M hI ∞ y]
    with a hs hx hy
  simp only [hs, Pi.sub_apply, Complex.ofReal_sub]
  exact congrArg₂ (· - ·) (show translateLp D ∞ x ψ a = _ from hx)
    (show translateLp D ∞ y ψ a = _ from hy)

private theorem tendsto_cutoff_increment_multiply
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {x y : Lattice} (hxy : Adjacent y x) (u : phaseH D) (c : Lp ℂ ∞ (law D))
    (hc : c =ᵐ[law D] fun a => (((normalizedHeight a.1 x - normalizedHeight a.1 y : ℤ) : ℝ) : ℂ)) :
    Tendsto (fun L : ℝ =>
      phaseMul D (phaseStreamIncrement D (planarRadiusCutoffStream D L ∞) x y) u)
      atTop (𝓝 (phaseMul D c u)) := by
  let f := fun (L : ℝ) (a : Ω) => (((phaseField (Iic L) ⌈L⌉₊ (cutoff_subset L)).toFun a.2 a.1 x -
    (phaseField (Iic L) ⌈L⌉₊ (cutoff_subset L)).toFun a.2 a.1 y : ℝ) : ℂ)
  let f₀ := fun a : Ω => (((normalizedHeight a.1 x - normalizedHeight a.1 y : ℤ) : ℝ) : ℂ)
  have hmask := ae_exists_phaseField_increment_radius D hfinite hxy
  have hcut (a : Ω) (r : ℝ) (hr : ∀ (I : Set ℝ) (M : ℕ)
      (hI : (fun t : ℝ => t + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1)),
        (phaseField I M hI).toFun a.2 a.1 x - (phaseField I M hI).toFun a.2 a.1 y =
          if r ∈ I then ((normalizedHeight a.1 x - normalizedHeight a.1 y : ℤ) : ℝ) else 0)
      (L : ℝ) : f L a = if r ≤ L then f₀ a else 0 := by
    dsimp only [f, f₀]
    rw [hr (Iic L) ⌈L⌉₊ (cutoff_subset L)]
    by_cases hL : r ≤ L
    · have hmem : r ∈ Iic L := hL
      simp only [if_pos hmem, if_pos hL]
    · have hmem : r ∉ Iic L := hL
      simp only [if_neg hmem, if_neg hL, Complex.ofReal_zero]
  apply tendsto_phaseMul_of_bounded D _ c f f₀ _ hc (C := 1) zero_le_one _ _ u
  · intro L
    exact coeFn_planarRadiusStreamIncrement D _ _ _ x y
  · intro L
    filter_upwards [hmask] with a ha
    obtain ⟨r, hr⟩ := ha
    rw [hcut a r hr L]
    split_ifs
    · simp
    · rw [zero_sub, norm_neg]
      simp only [f₀, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast (normalizedHeight_oneLipschitz a.1 x y (adjacent_symm hxy)).le
  · filter_upwards [hmask] with a ha
    obtain ⟨r, hr⟩ := ha
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop r] with L hL
    rw [hcut a r hr L, if_pos hL]

private theorem coeFn_evenLift_heightStepX (z : Lattice) :
    evenLift D ∞ (D.heightStepMultiplierX z) =ᵐ[law D] fun a =>
      StationaryModel.heightStepX z a.1 := by
  filter_upwards [coeFn_evenLift D ∞ (D.heightStepMultiplierX z),
    ae_comp (Auxiliary.measurePreserving_fst D phaseLaw) (D.coeFn_heightStepMultiplierX z)]
    with a ha hz
  exact ha.trans hz

private theorem coeFn_evenLift_heightStepY (z : Lattice) :
    evenLift D ∞ (D.heightStepMultiplierY z) =ᵐ[law D] fun a =>
      StationaryModel.heightStepY z a.1 := by
  filter_upwards [coeFn_evenLift D ∞ (D.heightStepMultiplierY z),
    ae_comp (Auxiliary.measurePreserving_fst D phaseLaw) (D.coeFn_heightStepMultiplierY z)]
    with a ha hz
  exact ha.trans hz

private theorem coeFn_fullHeightIncrement_one :
    -(evenLift D ∞ (D.heightStepMultiplierY (-step 1))) =ᵐ[law D] fun a =>
      (((normalizedHeight a.1 (-step 1) - normalizedHeight a.1 0 : ℤ) : ℝ) : ℂ) := by
  filter_upwards [Lp.coeFn_neg (evenLift D ∞ (D.heightStepMultiplierY (-step 1))),
    coeFn_evenLift_heightStepY D (-step 1)] with a ha hz
  simp only [ha, Pi.neg_apply, hz, StationaryModel.heightStepY, neg_add_cancel]
  push_cast
  ring

private theorem coeFn_fullHeightIncrement_two :
    evenLift D ∞ (D.heightStepMultiplierX (-step 0)) =ᵐ[law D] fun a =>
      (((normalizedHeight a.1 0 - normalizedHeight a.1 (-step 0) : ℤ) : ℝ) : ℂ) := by
  filter_upwards [coeFn_evenLift_heightStepX D (-step 0)] with a ha
  simp only [ha, StationaryModel.heightStepX, neg_add_cancel]
  push_cast
  rfl

private theorem coeFn_fullHeightIncrement_four :
    evenLift D ∞ (D.heightStepMultiplierY (-(step 0 + step 1))) =ᵐ[law D] fun a =>
      (((normalizedHeight a.1 (-step 0) - normalizedHeight a.1 (-(step 0 + step 1)) : ℤ) : ℝ) : ℂ) := by
  filter_upwards [coeFn_evenLift_heightStepY D (-(step 0 + step 1))] with a ha
  simp only [ha, StationaryModel.heightStepY, show -(step 0 + step 1) + step 1 = -step 0 by abel]
  push_cast
  rfl

private theorem adjacent_zero_neg_step_one : Adjacent (0 : Lattice) (-step 1) :=
  Or.inr (Or.inr (Or.inr (by rw [show (0, 1) = step 1 from rfl, neg_add_cancel])))

private theorem adjacent_neg_step_zero_zero : Adjacent (-step 0) (0 : Lattice) :=
  Or.inl (by rw [show (1, 0) = step 0 from rfl, neg_add_cancel])

private theorem adjacent_neg_step_sum_neg_step_zero : Adjacent (-(step 0 + step 1)) (-step 0) :=
  Or.inr (Or.inr (Or.inl (by rw [show (0, 1) = step 1 from rfl]; abel)))

/-- The planar-radius stream operators converge strongly to the full stream. -/
theorem tendsto_planarRadiusStreamOperator
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) (u : phaseH D) :
    Tendsto (fun L : ℝ => phaseStreamOperator D (planarRadiusCutoffStream D L ∞) u)
      atTop (𝓝 (phaseFullStream D u)) := by
  let a := evenLift D ∞ (D.heightStepMultiplierY (-step 1))
  let b := evenLift D ∞ (D.heightStepMultiplierX (-step 0))
  let c := evenLift D ∞ (D.heightStepMultiplierX (-(step 0 + step 1)))
  let d := evenLift D ∞ (D.heightStepMultiplierY (-(step 0 + step 1)))
  have hc : -c =ᵐ[law D] fun t =>
      (((normalizedHeight t.1 (-(step 0 + step 1)) - normalizedHeight t.1 (-step 1) : ℤ) : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_neg c, coeFn_evenLift_heightStepX D (-(step 0 + step 1))] with t ht hz
    simp only [ht, Pi.neg_apply, c, hz, StationaryModel.heightStepX,
      show -(step 0 + step 1) + step 0 = -step 1 by abel]
    push_cast
    ring
  have hn (ψ : Lp ℂ ∞ (law D)) (v : phaseH D) : phaseMul D (-ψ) v = -phaseMul D ψ v := by
    apply Lp.ext
    filter_upwards [coeFn_phaseMul D (-ψ) v, coeFn_phaseMul D ψ v, Lp.coeFn_neg ψ,
      Lp.coeFn_neg (phaseMul D ψ v)] with t h₁ h₂ h₃ h₄
    simp only [h₁, h₂, h₃, h₄, Pi.neg_apply, neg_mul]
  have h₁ := tendsto_cutoff_increment_multiply D hfinite adjacent_zero_neg_step_one
    (phaseTranslate D (step 0) u) (-a) (coeFn_fullHeightIncrement_one D)
  have h₂ := tendsto_cutoff_increment_multiply D hfinite adjacent_neg_step_zero_zero
    (phaseTranslate D (step 1) u) b (coeFn_fullHeightIncrement_two D)
  have h₃ := tendsto_cutoff_increment_multiply D hfinite (x := -(step 0 + step 1)) (y := -step 1)
    (Or.inr (Or.inl (by rw [show (1, 0) = step 0 from rfl]; abel)))
    (phaseTranslate D (-step 1) u) (-c) hc
  have h₄ := tendsto_cutoff_increment_multiply D hfinite adjacent_neg_step_sum_neg_step_zero
    (phaseTranslate D (-step 0) u) d (coeFn_fullHeightIncrement_four D)
  simp only [phaseStreamOperator_eq_increments, add_apply, ContinuousLinearMap.comp_apply]
  simpa only [phaseFullStream, add_apply, sub_apply, neg_apply, ContinuousLinearMap.comp_apply,
    hn, a, b, c, d, sub_eq_add_neg] using ((h₁.add h₂).add h₃).add h₄

private def phaseOne : phaseH D := (memLp_const (μ := law D) (p := 2) (1 : ℂ)).toLp _

private theorem coeFn_phaseOne : phaseOne D =ᵐ[law D] fun _ => (1 : ℂ) :=
  MemLp.coeFn_toLp _

private theorem phaseTranslate_sub_cutoff (L : ℝ) (x y : Lattice) :
    phaseTranslate D x (planarRadiusCutoffStream D L 2) -
        phaseTranslate D y (planarRadiusCutoffStream D L 2) =
      phaseMul D (phaseStreamIncrement D (planarRadiusCutoffStream D L ∞) x y) (phaseOne D) := by
  let ψ := planarRadiusCutoffStream D L 2
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (phaseTranslate D x ψ) (phaseTranslate D y ψ),
    coeFn_translate_planarRadiusStream D (Iic L) ⌈L⌉₊ (cutoff_subset L) 2 x,
    coeFn_translate_planarRadiusStream D (Iic L) ⌈L⌉₊ (cutoff_subset L) 2 y,
    coeFn_phaseMul D (phaseStreamIncrement D (planarRadiusCutoffStream D L ∞) x y) (phaseOne D),
    coeFn_planarRadiusStreamIncrement D (Iic L) ⌈L⌉₊ (cutoff_subset L) x y,
    coeFn_phaseOne D] with a hd hx hy hm hi h1
  change phaseStreamIncrement D (planarRadiusCutoffStream D L ∞) x y a = _ at hi
  rw [hd, Pi.sub_apply, hm, hi, h1, mul_one, Complex.ofReal_sub]
  exact congrArg₂ (· - ·) (show phaseTranslate D x ψ a = _ from hx)
    (show phaseTranslate D y ψ a = _ from hy)

/-- The planar-radius forcing converges in the stationary phase Hilbert space. -/
theorem tendsto_planarRadiusStreamForcing
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) (ξ : Axis → ℝ) :
    Tendsto (fun L : ℝ => phaseStreamForcing D (planarRadiusCutoffStream D L 2) ξ)
      atTop (𝓝 (evenLift D 2 (D.fullForcing ξ))) := by
  let a := -(evenLift D ∞ (D.heightStepMultiplierY (-step 1)))
  let b := evenLift D ∞ (D.heightStepMultiplierX (-step 0))
  let d := evenLift D ∞ (D.heightStepMultiplierY (-(step 0 + step 1)))
  let ξp : ℂ := ((ξ 0 + ξ 1 : ℝ) : ℂ)
  let ξm : ℂ := ((ξ 0 - ξ 1 : ℝ) : ℂ)
  have h₁ := tendsto_cutoff_increment_multiply D hfinite adjacent_zero_neg_step_one
    (phaseOne D) a (coeFn_fullHeightIncrement_one D)
  have h₂ := tendsto_cutoff_increment_multiply D hfinite adjacent_neg_step_zero_zero
    (phaseOne D) b (coeFn_fullHeightIncrement_two D)
  have h₄ := tendsto_cutoff_increment_multiply D hfinite adjacent_neg_step_sum_neg_step_zero
    (phaseOne D) d (coeFn_fullHeightIncrement_four D)
  have hforcing (L : ℝ) :
      phaseStreamForcing D (planarRadiusCutoffStream D L 2) ξ =
        ξp • (phaseMul D (phaseStreamIncrement D (planarRadiusCutoffStream D L ∞) (-step 1) 0)
            (phaseOne D) +
          phaseMul D (phaseStreamIncrement D (planarRadiusCutoffStream D L ∞) 0 (-step 0))
            (phaseOne D)) +
        ξm • (-phaseMul D (phaseStreamIncrement D (planarRadiusCutoffStream D L ∞)
              (-step 0) (-(step 0 + step 1))) (phaseOne D) -
          phaseMul D (phaseStreamIncrement D (planarRadiusCutoffStream D L ∞) 0 (-step 0))
            (phaseOne D)) := by
    simp only [← phaseTranslate_sub_cutoff, phaseStreamForcing, diagonalPlus, diagonalMinus,
      map_sub, adjoint_phaseTranslate, ← phaseTranslate_zero_operator D, neg_zero, sub_apply]
    congr 1 <;> congr 1 <;> abel
  have hfull :
      evenLift D 2 (D.fullForcing ξ) =
        ξp • (phaseMul D a (phaseOne D) + phaseMul D b (phaseOne D)) +
        ξm • (-phaseMul D d (phaseOne D) - phaseMul D b (phaseOne D)) := by
    apply Lp.ext
    have hmul (u : Lp ℂ ∞ (law D)) : phaseMul D u (phaseOne D) =ᵐ[law D] u := by
      filter_upwards [coeFn_phaseMul D u (phaseOne D), coeFn_phaseOne D] with t ht ht'
      rw [ht, ht', mul_one]
    have ha : a =ᵐ[law D] fun t => -StationaryModel.heightStepY (-step 1) t.1 := by
      filter_upwards [Lp.coeFn_neg (evenLift D ∞ (D.heightStepMultiplierY (-step 1))),
        coeFn_evenLift_heightStepY D (-step 1)] with t ht ht'
      simp only [a, ht, ht', Pi.neg_apply]
    have hbase : evenLift D 2 (D.fullForcing ξ) =ᵐ[law D] fun t =>
        StationaryModel.forcingFunction ξ t.1 :=
      (coeFn_evenLift D 2 (D.fullForcing ξ)).trans
        (ae_comp (Auxiliary.measurePreserving_fst D phaseLaw) (D.coeFn_fullForcing ξ))
    have hL (v w : phaseH D) : ξp • v + ξm • w =ᵐ[law D] fun t =>
        ξp * v t + ξm * w t := by
      filter_upwards [Lp.coeFn_add (ξp • v) (ξm • w), Lp.coeFn_smul ξp v,
        Lp.coeFn_smul ξm w] with t ht hv hw
      simp only [ht, hv, hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    let A := phaseMul D a (phaseOne D)
    let B := phaseMul D b (phaseOne D)
    let E := phaseMul D d (phaseOne D)
    filter_upwards [hbase, hL (A + B) (-E - B), Lp.coeFn_add A B,
      Lp.coeFn_sub (-E) B, Lp.coeFn_neg E, hmul a, hmul b, hmul d, ha,
      coeFn_evenLift_heightStepX D (-step 0),
      coeFn_evenLift_heightStepY D (-(step 0 + step 1))]
      with t ht h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
    change _ = (ξp • (A + B) + ξm • (-E - B) : phaseH D) t
    rw [ht, h₁, h₂, h₃, Pi.add_apply, Pi.sub_apply, h₄, Pi.neg_apply]
    dsimp only [A, B, E]
    rw [h₅, h₆, h₇, h₈]
    dsimp only [b, d, ξp, ξm, StationaryModel.forcingFunction]
    rw [h₉, h₁₀]
  rw [hfull]
  simpa only [hforcing] using ((h₁.add h₂).const_smul ξp).add ((h₄.neg.sub h₂).const_smul ξm)

theorem phaseFullStream_skewAdjoint_of_finite_components
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) :
    (phaseFullStream D)† = -phaseFullStream D := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [(phaseFullStream D).adjoint_inner_right, neg_apply, inner_neg_right]
  apply tendsto_nhds_unique
    (f := fun L : ℝ => ⟪phaseStreamOperator D (planarRadiusCutoffStream D L ∞) v, u⟫_ℂ)
    (l := atTop)
  · exact Filter.Tendsto.inner (tendsto_planarRadiusStreamOperator D hfinite v) tendsto_const_nhds
  · apply ((tendsto_const_nhds (x := v)).inner
      (tendsto_planarRadiusStreamOperator D hfinite u)).neg.congr'
    filter_upwards with L
    have h := (phaseStreamOperator D (planarRadiusCutoffStream D L ∞)).adjoint_inner_right v u
    rw [show (phaseStreamOperator D (planarRadiusCutoffStream D L ∞))† =
      -phaseStreamOperator D (planarRadiusCutoffStream D L ∞) from
        planarRadiusStream_skewAdjoint D (Iic L) ⌈L⌉₊ (cutoff_subset L),
      neg_apply, inner_neg_right] at h
    exact h

/-- Fixed-mass limits of the responses for the actual planar-radius cutoffs. -/
theorem tendsto_planarRadiusMassiveResponse
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {m : ℝ} (hm : 0 < m) (ξ : Axis → ℝ) :
    Tendsto (fun L : ℝ => phaseMassiveStreamResponse D
      (phaseStreamOperator D (planarRadiusCutoffStream D L ∞))
      (planarRadiusStream_skewAdjoint D (Iic L) ⌈L⌉₊ (cutoff_subset L)) hm
      (phaseStreamForcing D (planarRadiusCutoffStream D L 2) ξ)) atTop
      (𝓝 (phaseMassiveStreamResponse D (phaseFullStream D)
        (phaseFullStream_skewAdjoint_of_finite_components D hfinite) hm
        (evenLift D 2 (D.fullForcing ξ)))) :=
  tendsto_phaseMassiveStreamResponse D _ _ _ _ hm _ _
    (tendsto_planarRadiusStreamOperator D hfinite) (tendsto_planarRadiusStreamForcing D hfinite ξ)

end
end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
