import SquareIce.Components.Radius.RealPlanarRadiusIndependence
import SquareIce.Components.Radius.RealRadiusCutoffCovariance

/-! # Conditional centering against functions of disjoint planar bands -/

set_option autoImplicit false
set_option maxHeartbeats 900000

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff

open SquareIce.InfiniteVolume SquareIce.Components PhaseAugmented
open CompatibleO1 CompatibleO1.CoherentConsumer

noncomputable section

private theorem condExp_mul_of_condIndepFun
    {D : StationaryModel} {f g : Environment → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f D.π) (hgi : Integrable g D.π)
    (hi : Integrable (fun ω => f ω * g ω) D.π)
    (hind : CondIndepFun selectedGeometrySigma selectedGeometrySigma_le f g D.π) :
    D.π[(fun ω => f ω * g ω) | selectedGeometrySigma] =ᵐ[D.π]
      fun ω => D.π[f | selectedGeometrySigma] ω * D.π[g | selectedGeometrySigma] ω := by
  have he := (condIndepFun_iff_map_prod_eq_prod_map_map hf hg).mp hind
  filter_upwards [ae_of_ae_trim selectedGeometrySigma_le he,
    condExp_ae_eq_integral_condExpKernel selectedGeometrySigma_le hi,
    condExp_ae_eq_integral_condExpKernel selectedGeometrySigma_le hfi,
    condExp_ae_eq_integral_condExpKernel selectedGeometrySigma_le hgi] with ω hω h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  let κ := condExpKernel D.π selectedGeometrySigma
  calc
    (∫ x, f x * g x ∂κ ω) =
        ∫ z : ℝ × ℝ, z.1 * z.2 ∂(κ.map (fun x => (f x, g x))) ω := by
      rw [Kernel.map_apply _ (hf.prodMk hg)]
      symm
      exact integral_map (hf.prodMk hg).aemeasurable (by fun_prop)
    _ = ∫ z : ℝ × ℝ, z.1 * z.2 ∂((κ ω).map f).prod ((κ ω).map g) := by
      rw [show κ.map (fun x => (f x, g x)) ω = (κ.map f ×ₖ κ.map g) ω from hω,
        Kernel.prod_apply, Kernel.map_apply _ hf, Kernel.map_apply _ hg]
    _ = _ := by
      rw [integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y)]
      have hf' : (∫ x : ℝ, x ∂(κ ω).map f) = ∫ x, f x ∂κ ω := by
        simpa only [id_eq] using (integral_map (μ := κ ω) hf.aemeasurable aestronglyMeasurable_id)
      have hg' : (∫ x : ℝ, x ∂(κ ω).map g) = ∫ x, g x ∂κ ω := by
        simpa only [id_eq] using (integral_map (μ := κ ω) hg.aemeasurable aestronglyMeasurable_id)
      rw [hf', hg']

/-- One planar band is conditionally centred against a measurable function of
the complete fields in any other bands of a finite disjoint family. -/
theorem ae_condExp_mul_planarBand_eq_zero
    {D : StationaryModel} (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {ι : Type*} [Fintype ι] (I : ι → Set ℝ) (M : ι → ℕ)
    (hI : ∀ j, (fun r : ℝ => r + 2) ⁻¹' I j ⊆ Iic ((M j : ℝ) + 1))
    (hIJ : Pairwise fun j k => Disjoint (I j) (I k))
    (i : ι) (x : Lattice) (F : ({j : ι // j ≠ i} → Lattice → ℝ) → ℝ)
    (hF : Measurable F) :
    let u (ω : Environment) := cylinder (I i) (RealRadiusCutoff.candidates (M i) x) x ω
    let v (ω : Environment) := F (fun j y =>
      cylinder (I j.1) (RealRadiusCutoff.candidates (M j.1) y) y ω)
    Integrable v D.π → Integrable (fun ω => u ω * v ω) D.π →
    D.π[(fun ω => u ω * v ω) | selectedGeometrySigma] =ᵐ[D.π] 0 := by
  intro u v hvi huv
  classical
  let Y (j : ι) (ω : Environment) (y : Lattice) :=
    cylinder (I j) (RealRadiusCutoff.candidates (M j) y) y ω
  have hY (j : ι) : Measurable (Y j) := by
    apply measurable_pi_lambda
    intro y
    simp only [Y, cylinder_eq_dual_cylinder]
    exact RealRadiusCutoff.measurable_cylinder _ _ _
  let J : Finset ι := {i}
  let K : Finset ι := Finset.univ.erase i
  have hJK : Disjoint J K := by simp [J, K]
  have hind := (iCondIndepFun_cylinder S I M hI hIJ).condIndepFun_finset J K hJK hY
  let a (f : J → Lattice → ℝ) := f ⟨i, by simp [J]⟩ x
  let b (f : K → Lattice → ℝ) :=
    F (fun j y => f ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩ y)
  have ha : Measurable a := (measurable_pi_apply x).comp (measurable_pi_apply _)
  have hb : Measurable b := hF.comp (measurable_pi_lambda _ fun _ =>
    measurable_pi_lambda _ fun y => (measurable_pi_apply y).comp (measurable_pi_apply _))
  have hi : CondIndepFun selectedGeometrySigma selectedGeometrySigma_le u v D.π :=
    hind.comp ha hb
  have hu : Measurable u := (measurable_pi_apply x).comp (hY i)
  have hv : Measurable v := hF.comp (measurable_pi_lambda _ fun j => hY j.1)
  have hui : Integrable u D.π := by
    let G := phaseField (I i) (M i) (hI i)
    refine Integrable.of_bound hu.aestronglyMeasurable G.bound (ae_of_all _ fun ω => ?_)
    have h := G.norm_le 0 ω x
    change ‖(phaseField (I i) (M i) (hI i)).toFun 0 ω x‖ ≤ G.bound at h
    rwa [phaseField_apply_eq_cylinder, show phaseAnchor (0 : Phase) = 0 by rfl,
      sub_zero, translate_zero] at h
  have hz := RealRadiusCutoff.ae_condExp_planarCylinder_eq_zero S hf (I i) (M i) (hI i) x
  refine (condExp_mul_of_condIndepFun hu hv hui hvi huv hi).trans ?_
  filter_upwards [hz] with ω hw
  rw [show (D.π[u | selectedGeometrySigma]) ω = 0 from hw, zero_mul, Pi.zero_apply]

/-- The same cancellation holds on any event measurable with respect to
the selected spins. -/
theorem setIntegral_mul_planarBand_eq_zero
    {D : StationaryModel} (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {ι : Type*} [Fintype ι] (I : ι → Set ℝ) (M : ι → ℕ)
    (hI : ∀ j, (fun r : ℝ => r + 2) ⁻¹' I j ⊆ Iic ((M j : ℝ) + 1))
    (hIJ : Pairwise fun j k => Disjoint (I j) (I k))
    (i : ι) (x : Lattice) (F : ({j : ι // j ≠ i} → Lattice → ℝ) → ℝ)
    (hF : Measurable F) {G : Set Environment} (hG : MeasurableSet[selectedGeometrySigma] G) :
    let u (ω : Environment) := cylinder (I i) (RealRadiusCutoff.candidates (M i) x) x ω
    let v (ω : Environment) := F (fun j y =>
      cylinder (I j.1) (RealRadiusCutoff.candidates (M j.1) y) y ω)
    Integrable v D.π → Integrable (fun ω => u ω * v ω) D.π →
    (∫ ω in G, u ω * v ω ∂D.π) = 0 := by
  intro u v hv huv
  rw [← setIntegral_condExp selectedGeometrySigma_le huv hG]
  have h := ae_condExp_mul_planarBand_eq_zero S hf I M hI hIJ i x F hF hv huv
  rw [integral_congr_ae (ae_restrict_of_ae h), Pi.zero_def, integral_zero]

/-- Conditional centering also holds at a fixed checkerboard phase. The
event and all evaluation sites are transported by the same phase translation. -/
theorem setIntegral_mul_phaseField_eq_zero
    {D : StationaryModel} (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {ι : Type*} [Fintype ι] (I : ι → Set ℝ) (M : ι → ℕ)
    (hI : ∀ j, (fun r : ℝ => r + 2) ⁻¹' I j ⊆ Iic ((M j : ℝ) + 1))
    (hIJ : Pairwise fun j k => Disjoint (I j) (I k))
    (i : ι) (x : Lattice) (σ : Phase)
    (F : ({j : ι // j ≠ i} → Lattice → ℝ) → ℝ) (hF : Measurable F)
    {G : Set Environment} (hG : MeasurableSet[selectedGeometrySigma] G) :
    let θ := phaseAnchor σ
    let Z (ω : Environment) := (phaseField (I i) (M i) (hI i)).toFun σ ω x
    let V (ω : Environment) := F (fun j y =>
      (phaseField (I j.1) (M j.1) (hI j.1)).toFun σ ω y)
    Integrable V D.π → Integrable (fun ω => Z ω * V ω) D.π →
    (∫ ω in translate θ ⁻¹' G, Z ω * V ω ∂D.π) = 0 := by
  intro θ Z V hV hZV
  let F' (f : {j : ι // j ≠ i} → Lattice → ℝ) := F (fun j y => f j (y - θ))
  have hF' : Measurable F' := hF.comp (measurable_pi_lambda _ fun _ =>
    measurable_pi_lambda _ fun y => (measurable_pi_apply (y - θ)).comp (measurable_pi_apply _))
  let u (ω : Environment) := cylinder (I i) (RealRadiusCutoff.candidates (M i) (x - θ))
    (x - θ) ω
  let v (ω : Environment) := F' (fun j y =>
    cylinder (I j.1) (RealRadiusCutoff.candidates (M j.1) y) y ω)
  have hZ : Z = fun ω => u (translate θ ω) :=
    funext fun ω => phaseField_apply_eq_cylinder _ _ _ σ ω x
  have hVeq : V = fun ω => v (translate θ ω) := by
    funext ω
    dsimp only [V, v, F']
    simp_rw [phaseField_apply_eq_cylinder]
    rfl
  let T := translateEquiv θ
  have hT : MeasurePreserving T D.π D.π := D.stationary θ
  have hVi : Integrable v D.π := by
    rw [hVeq] at hV
    exact (hT.integrable_comp_emb T.measurableEmbedding).mp hV
  have hZi : Integrable (fun ω => u ω * v ω) D.π := by
    rw [hZ, hVeq] at hZV
    exact (hT.integrable_comp_emb T.measurableEmbedding).mp hZV
  have hG' : MeasurableSet G := selectedGeometrySigma_le _ hG
  have hpre : MeasurableSet (translate θ ⁻¹' G) :=
    hG'.preimage hT.measurable
  rw [hZ, hVeq, ← integral_indicator hpre]
  calc
    _ = ∫ ω, (G.indicator (fun η => u η * v η)) (T ω) ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ fun _ => rfl
    _ = ∫ ω, G.indicator (fun η => u η * v η) ω ∂D.π := hT.integral_comp' _
    _ = 0 := by
      rw [integral_indicator hG']
      exact setIntegral_mul_planarBand_eq_zero S hf I M hI hIJ i (x - θ) F' hF' hG hVi hZi

end
end SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
