import SquareIce.Analysis.PlanarMassiveStencil
import SquareIce.InfiniteVolume.ScaledStreamResidual
import SquareIce.InfiniteVolume.ScaledResponseGate
import SquareIce.InfiniteVolume.PlanarRadiusMassiveStreamLimit

/-! # The stationary resolvent at a fixed symmetric rate -/

set_option autoImplicit false
set_option maxHeartbeats 850000

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal Topology InnerProduct InnerProductSpace
open SquareIce.InfiniteVolume PhaseAugmented StreamResolvent
open SquareIce.Components SquareIce.ComponentBandBridge

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

namespace MassiveResolvent

section Representatives

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
  {u v : Lp ℂ p μ} {f g : α → ℂ}

private theorem add_rep (h : u =ᵐ[μ] f) (h' : v =ᵐ[μ] g) :
    u + v =ᵐ[μ] fun x => f x + g x := by
  filter_upwards [Lp.coeFn_add u v, h, h'] with x h₀ h₁ h₂
  simp only [h₀, Pi.add_apply, h₁, h₂]

private theorem sub_rep (h : u =ᵐ[μ] f) (h' : v =ᵐ[μ] g) :
    u - v =ᵐ[μ] fun x => f x - g x := by
  filter_upwards [Lp.coeFn_sub u v, h, h'] with x h₀ h₁ h₂
  simp only [h₀, Pi.sub_apply, h₁, h₂]

private theorem smul_rep (c : ℂ) (h : u =ᵐ[μ] f) :
    c • u =ᵐ[μ] fun x => c * f x := by
  filter_upwards [Lp.coeFn_smul c u, h] with x h₀ h₁
  simp only [h₀, Pi.smul_apply, h₁, smul_eq_mul]

end Representatives

variable (D : StationaryModel)

private def symmetric (m ν : ℝ) (u : D.H) : D.H :=
  (m : ℂ) • u + (ν : ℂ) • (((D.faceMap)†.comp D.faceMap) u)

private theorem symmetric_rep (m ν : ℝ) (u : D.H) :
    symmetric D m ν u =ᵐ[D.π] fun ω =>
      (m : ℂ) * u ω + (ν : ℂ) * (4 * u ω - u (translate (step 0) ω) -
        u (translate (step 1) ω) - u (translate (-step 0) ω) - u (translate (-step 1) ω)) := by
  have h : (((D.faceMap)†.comp D.faceMap) u) =
      (4 : ℂ) • u - D.translateL (step 0) u - D.translateL (step 1) u -
        D.translateL (-step 0) u - D.translateL (-step 1) u := by
    rw [D.faceMap_adjoint_comp_eq_neg_two_explicitSymmetric]
    simp only [StationaryModel.explicitSymmetric, Fin.sum_univ_two, add_apply, sub_apply,
      smul_apply, ContinuousLinearMap.id_apply]
    module
  unfold symmetric
  rw [h]
  have hu : (u : Environment → ℂ) =ᵐ[D.π] u := Filter.EventuallyEq.rfl
  have ht := fun x => D.coeFn_translateL x u
  exact add_rep (smul_rep _ hu) (smul_rep _
    (sub_rep (sub_rep (sub_rep (sub_rep (smul_rep _ hu) (ht _)) (ht _)) (ht _)) (ht _)))

private theorem real_equation {m ν : ℝ} {p : Fin 2 → ℝ} {u : D.H}
    (hu : D.scaledStreamResidual m ν p u = 0) :
    ∃ w : D.H, D.scaledStreamResidual m ν p w = 0 ∧
      w =ᵐ[D.π] fun ω => ((u ω).re : ℂ) := by
  let f := fun ω => ((u ω).re : ℂ)
  have hf : MemLp f 2 D.π := (Lp.memLp u).re.ofReal
  let w := hf.toLp f
  have hw : w =ᵐ[D.π] f := hf.coeFn_toLp
  refine ⟨w, ?_, hw⟩
  have ht (x : Lattice) : ∀ᵐ ω ∂D.π, w (translate x ω) = ((u (translate x ω)).re : ℂ) :=
    (D.stationary x).quasiMeasurePreserving.tendsto_ae.eventually hw
  have rep := fun z => add_rep (add_rep (symmetric_rep D m ν z) (D.coeFn_fullStream z))
    (D.coeFn_fullForcing p)
  change symmetric D m ν u + D.fullStream u + D.fullForcing p = 0 at hu
  change symmetric D m ν w + D.fullStream w + D.fullForcing p = 0
  apply Lp.ext
  refine (rep w).trans ?_
  have hz := rep u
  rw [hu] at hz
  filter_upwards [hw, ht (step 0), ht (step 1), ht (-step 0), ht (-step 1), hz,
    Lp.coeFn_zero ℂ 2 D.π] with ω h h₀ h₁ h₂ h₃ he he'
  rw [he'] at he ⊢
  have hr := congrArg (fun z : ℂ => (z.re : ℂ)) he.symm
  rw [h₀, h₁, h₂, h₃]
  simp [StationaryModel.forcingFunction, StationaryModel.heightStepX,
    StationaryModel.heightStepY, h, f] at hr ⊢
  exact hr

private theorem exists_real_solution {m ν : ℝ} (hm : 0 < m) (hν : 0 < ν) (p : Fin 2 → ℝ) :
    ∃ u : D.H, D.scaledStreamResidual m ν p u = 0 ∧
      u =ᵐ[D.π] (fun ω => ((u ω).re : ℂ)) ∧
      m * ‖u‖ ^ 2 + ν * ‖D.faceMap u‖ ^ 2 =
        D.scaledMassiveResponse hν.le (half_pos hm) (D.driftXi p) := by
  let P := D.dissipativeSkewPair.scaleSymmetric ν hν.le
  let u := (P.minusEquiv (half_pos hm)).symm (D.driftXi p)
  have he (w : D.H) : D.scaledStreamResidual m ν p w =
      (2 : ℂ) • (P.minus (m / 2) w - D.driftXi p) := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      D.scaledStreamResidual_eq_two_actualResidual (lambda := m / 2) hν.le p w
  have hu : P.minus (m / 2) u = D.driftXi p := P.minus_apply_inverse (half_pos hm) _
  have hz : D.scaledStreamResidual m ν p u = 0 := by rw [he, hu, sub_self, smul_zero]
  obtain ⟨w, hw, hr⟩ := real_equation D hz
  rw [he, smul_eq_zero, or_iff_right (by norm_num : (2 : ℂ) ≠ 0), sub_eq_zero] at hw
  have hw' : w = u := (P.minusEquiv (half_pos hm)).injective (hw.trans hu.symm)
  rw [hw'] at hr
  refine ⟨u, hz, hr, ?_⟩
  rw [← D.two_scaleSymmetric_hEnergy_half_mass hν.le,
    StationaryModel.scaledMassiveResponse, Analysis.DissipativeSkewPair.resolventQuadratic_eq_hEnergy]

private theorem integral_eq_norm_sq {u : phaseH D} {v : Ω → ℝ}
    (h : u =ᵐ[law D] fun a => (v a : ℂ)) :
    (∫ a, v a ^ 2 ∂law D) = ‖u‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [h] with a ha
  rw [inner_self_eq_norm_sq, ha, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem gradient_energy (u : D.H) {v : Ω → ℝ}
    (h : evenLift D 2 u =ᵐ[law D] fun a => (v a : ℂ)) :
    (∫ a, (v (augTranslate (step 0) a) - v a) ^ 2 ∂law D) +
      (∫ a, (v (augTranslate (step 1) a) - v a) ^ 2 ∂law D) = ‖D.faceMap u‖ ^ 2 := by
  have hp (x : Lattice) :
      (∫ a, (v (augTranslate x a) - v a) ^ 2 ∂law D) = ‖D.translateL x u - u‖ ^ 2 := by
    rw [← norm_evenLift D 2, map_sub, ← phaseTranslate_evenLift]
    apply integral_eq_norm_sq
    have ht := (coeFn_phaseTranslate D x (evenLift D 2 u)).trans
      (ae_comp (measurePreserving_augTranslate D x) h)
    simpa only [Complex.ofReal_sub] using sub_rep ht h
  have hn (x : Lattice) : ‖D.translateL (-x) u - u‖ = ‖D.translateL x u - u‖ := by
    rw [← D.norm_translateL x, map_sub, D.translateL_apply_translateL, add_neg_cancel,
      D.translateL_zero, norm_sub_rev]
  simp only [D.faceMap_norm_sq, StationaryModel.dirichletEnergy, Fin.sum_univ_two, hn, hp]
  ring

private theorem height_rep (L : ℝ) (p : ℝ≥0∞) :
    planarRadiusCutoffStream D L p =ᵐ[law D] fun a => (massiveHeight L a : ℂ) := by
  unfold planarRadiusCutoffStream
  refine (coeFn_planarRadiusStream D _ _ _ p).trans (ae_of_all _ ?_)
  intro a
  unfold massiveHeight RealPlanarRadiusCutoff.phaseField
  simp only [RealPlanarRadiusCutoff.preimage_add_two_Iic]

private theorem shift_height (L : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Lattice) :
    translateLp D p x (planarRadiusCutoffStream D L p) =ᵐ[law D] fun a =>
      (massiveHeight L (augTranslate x a) : ℂ) :=
  (coeFn_translateLp D p x _).trans (ae_comp (measurePreserving_augTranslate D x) (height_rep D L p))

private theorem force_rep (L : ℝ) (p : Fin 2 → ℝ) :
    phaseStreamForcing D (planarRadiusCutoffStream D L 2) p =ᵐ[law D] fun a =>
      let h := fun x => massiveHeight L (augTranslate x a)
      (((p 0 + p 1) * (h (-step 1) - h (-step 0)) +
        (p 0 - p 1) * (h (-(step 0 + step 1)) - h 0) : ℝ) : ℂ) := by
  simp only [phaseStreamForcing, diagonalPlus, diagonalMinus, ← phaseTranslate_zero_operator D,
    map_sub, adjoint_phaseTranslate, neg_zero, sub_apply, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_sub]
  exact add_rep (smul_rep _ (sub_rep (shift_height D L 2 _) (shift_height D L 2 _)))
    (smul_rep _ (sub_rep (shift_height D L 2 _) (shift_height D L 2 _)))

private theorem increment_rep (L : ℝ) {u : phaseH D} {v : Ω → ℝ}
    (h : u =ᵐ[law D] fun a => (v a : ℂ)) (x y z : Lattice) :
    phaseMul D (phaseStreamIncrement D (planarRadiusCutoffStream D L ∞) x y)
      (phaseTranslate D z u) =ᵐ[law D] fun a =>
        (((massiveHeight L (augTranslate x a) - massiveHeight L (augTranslate y a)) *
          v (augTranslate z a) : ℝ) : ℂ) := by
  have hc := sub_rep (shift_height D L ∞ x) (shift_height D L ∞ y)
  have ht := (coeFn_phaseTranslate D z u).trans (ae_comp (measurePreserving_augTranslate D z) h)
  filter_upwards [coeFn_phaseMul D (phaseStreamIncrement D
    (planarRadiusCutoffStream D L ∞) x y) (phaseTranslate D z u), hc, ht] with a he hi hv
  unfold phaseStreamIncrement at he ⊢
  rw [he, hi, hv, Complex.ofReal_mul, Complex.ofReal_sub]

private def error (m ν : ℝ) (p : Fin 2 → ℝ) (u : D.H) (L : ℝ) : phaseH D :=
  evenLift D 2 (symmetric D m ν u) +
    phaseStreamOperator D (planarRadiusCutoffStream D L ∞) (evenLift D 2 u) +
    phaseStreamForcing D (planarRadiusCutoffStream D L 2) p

private theorem tendsto_error
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {m ν : ℝ} {p : Fin 2 → ℝ} {u : D.H} (hu : D.scaledStreamResidual m ν p u = 0) :
    Tendsto (error D m ν p u) atTop (𝓝 0) := by
  have ht := ((tendsto_const_nhds (x := evenLift D 2 (symmetric D m ν u))).add
    (tendsto_planarRadiusStreamOperator D hfinite (evenLift D 2 u))).add
      (tendsto_planarRadiusStreamForcing D hfinite p)
  change symmetric D m ν u + D.fullStream u + D.fullForcing p = 0 at hu
  rw [phaseFullStream_evenLift, ← map_add, ← map_add, hu, map_zero] at ht
  exact ht

private theorem error_rep (m ν : ℝ) (p : Fin 2 → ℝ) (u : D.H) {v : Ω → ℝ}
    (hv : ∀ᵐ a ∂law D, u a.1 = (v a : ℂ)) (L : ℝ) :
    error D m ν p u L =ᵐ[law D] fun a => (massiveStencil m ν p L v a : ℂ) := by
  have hs := (coeFn_evenLift D 2 (symmetric D m ν u)).trans
    (ae_comp (Auxiliary.measurePreserving_fst D phaseLaw) (symmetric_rep D m ν u))
  have ht (x : Lattice) : ∀ᵐ a ∂law D, u (translate x a.1) = (v (augTranslate x a) : ℂ) :=
    (measurePreserving_augTranslate D x).quasiMeasurePreserving.tendsto_ae.eventually hv
  have hl : evenLift D 2 u =ᵐ[law D] fun a => (v a : ℂ) := (coeFn_evenLift D 2 u).trans hv
  let A := increment_rep D L hl (-step 1) 0 (step 0)
  let B := increment_rep D L hl 0 (-step 0) (step 1)
  let C := increment_rep D L hl (-(step 0 + step 1)) (-step 1) (-step 1)
  let E := increment_rep D L hl (-step 0) (-(step 0 + step 1)) (-step 0)
  simp only [error, phaseStreamOperator_eq_increments, add_apply, ContinuousLinearMap.comp_apply]
  refine (add_rep (add_rep hs (add_rep (add_rep (add_rep A B) C) E)) (force_rep D L p)).trans ?_
  filter_upwards [hv, ht (step 0), ht (step 1), ht (-step 0), ht (-step 1)] with a h h₀ h₁ h₂ h₃
  simp only [massiveStencil, h, h₀, h₁, h₂, h₃, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

private theorem mem_norm {u : phaseH D} {v : Ω → ℝ}
    (h : u =ᵐ[law D] fun a => (v a : ℂ)) :
    MemLp v 2 (law D) ∧ lpNorm v 2 (law D) = ‖u‖ := by
  have hm : MemLp v 2 (law D) := by
    apply (Lp.memLp u).re.ae_eq
    filter_upwards [h] with a ha
    simp [ha]
  refine ⟨hm, ?_⟩
  rw [← toReal_eLpNorm hm.aestronglyMeasurable, Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae
  filter_upwards [h] with a ha
  rw [ha, Complex.norm_real]

end MassiveResolvent

open MassiveResolvent

/-- The stationary real solution on the phase space has energy equal to
the massive response on the arrow space. For the same solution the error
in the equation with the truncated stream converges to zero in L². -/
theorem exists_planar_massive_resolvent (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {m ν : ℝ} (hm : 0 < m) (hν : 0 < ν) (p : Fin 2 → ℝ) :
    ∃ v : Ω → ℝ, MemLp v 2 (law D) ∧
      (∀ L, MemLp (massiveStencil m ν p L v) 2 (law D)) ∧
      m * (∫ b, v b ^ 2 ∂law D) +
          ν * ((∫ b, (v (augTranslate (step 0) b) - v b) ^ 2 ∂law D) +
            (∫ b, (v (augTranslate (step 1) b) - v b) ^ 2 ∂law D)) =
        D.scaledMassiveResponse hν.le (half_pos hm) (D.driftXi p) ∧
      Tendsto (fun L : ℝ => lpNorm (massiveStencil m ν p L v) 2 (law D)) atTop (𝓝 0) := by
  obtain ⟨u, hu, hr, he⟩ := exists_real_solution D hm hν p
  let v := fun a : Ω => (u a.1).re
  have hv : ∀ᵐ a ∂law D, u a.1 = (v a : ℂ) :=
    (Auxiliary.measurePreserving_fst D phaseLaw).quasiMeasurePreserving.tendsto_ae.eventually hr
  have hl : evenLift D 2 u =ᵐ[law D] fun a => (v a : ℂ) := (coeFn_evenLift D 2 u).trans hv
  have hc := fun L => mem_norm D (error_rep D m ν p u hv L)
  refine ⟨v, (mem_norm D hl).1, fun L => (hc L).1, ?_, ?_⟩
  · rw [integral_eq_norm_sq D hl, norm_evenLift, gradient_energy D u hl, he]
  · have ht := (tendsto_error D hfinite hu).norm
    rw [norm_zero] at ht
    exact ht.congr' (Eventually.of_forall fun L => (hc L).2.symm)

end
end SquareIce.FiniteCell.ShortInterval
