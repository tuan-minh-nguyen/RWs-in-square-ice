import SquareIce.Analysis.PlanarLongMeanReplacement
import SquareIce.Components.PlanarRadiusConditionalCentering

/-! # Comparing old cell energies across a lower interval of radii -/

set_option autoImplicit false
set_option maxHeartbeats 2200000

open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace ENNReal
open MeasureTheory Set InnerProductSpace
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge SaturatedActualPhase
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
open SquareIce.FiniteCell.CellIsotropy SquareIce.FiniteCell.Perturbation
open SquareIce.FiniteCell.ConstantStreamResponse
open SquareIce.CelisoDuality.AEChangingCellResidual.ConstantShear

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem shearGenerator_quadratic_le (U : Rect) (g : Face U → ℝ) {ν s t : ℝ}
    (hν : 0 < ν) (hs : 0 < s) (hts : t ^ 2 = s⁻¹) (x : Euc4) :
    let A := normalizedCellMatrix4 U g ν hν t
    star x ⬝ᵥ ((shearGeneratorᴴ * A * shearGenerator) *ᵥ x) ≤
      4 * ν⁻¹ * s * ‖x‖ ^ 2 := by
  intro A
  let q : EuclideanSpace ℝ (Fin 2) := vectorOf (2 * x 1, -2 * x 0)
  have hq : datum2Coordinates (pair 0 q) = shearGenerator *ᵥ x := by
    rw [datum2Coordinates_eq_datumCoord]
    funext i
    fin_cases i <;> simp [datumCoord, datumOf, q, vectorOf, planeOf,
      shearGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hq' : ‖q‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
    rw [vectorOf_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    dsimp only
    nlinarith only [sq_nonneg (x 2), sq_nonneg (x 3)]
  rw [dotProduct_conjTranspose_mul_mul, ← hq, normalizedCellMatrix4_quadratic,
    normalizedCellCoarse_inner_self]
  have hY : datumDiagonalScale t (pair 0 q) = pair 0 (t⁻¹ • q) := by
    apply pair_ext <;> simp [datumDiagonalScale_fst, datumDiagonalScale_snd]
  rw [hY]
  have h := SquareIce.CelisoDuality.cellCoarse_zeroTrial_qq_le U g ν hν (t⁻¹ • q)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, hts, inv_inv] at h
  refine h.trans ?_
  calc
    _ ≤ ν⁻¹ * (s * (4 * ‖x‖ ^ 2)) := by gcongr
    _ = _ := by ring

private def gaugeLinear (A : Mat) : Mat := shearGeneratorᴴ * A + A * shearGenerator

private theorem gauge_quadratic_le (U : Rect) {ν s t : ℝ}
    (hν : 0 < ν) (hs : 0 < s) (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹)
    (g ψ : Face U → ℝ) {c δ H : ℝ} (hδ : ∀ f, |ψ f - c| ≤ δ) (hc : |c| ≤ H)
    (x : Euc4) :
    let A := normalizedCellMatrix4 U g ν hν t
    let B := normalizedCellMatrix4 U (fun f => g f + ψ f) ν hν t
    let e := 24 * (δ / ν + δ ^ 2 / ν ^ 2) * (1 + H ^ 2 / s ^ 2) * ‖A‖
    inner ℝ x (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (B - A) x) ≤
      c * (s⁻¹ * inner ℝ x (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (gaugeLinear A) x)) +
        (4 / (ν * s) * c ^ 2 + e) * ‖x‖ ^ 2 := by
  intro A B e
  have hosc : star x ⬝ᵥ (B *ᵥ x) ≤ (1 + (2 * δ) / ν) ^ 2 *
      (star x ⬝ᵥ (shearedCellMatrix A (c / s) *ᵥ x)) := by
    obtain ⟨X, hX⟩ := datum2Coordinates_surjective x
    rw [← hX, normalizedCellMatrix4_quadratic, sheared_normalizedCellMatrix4_quadratic]
    exact normalizedCellCoarse_add_oscillation_quadratic_le U hν hs ht hts g ψ c δ hδ X
  have hδ₀ := delta_nonneg_of_bound U hδ
  have hfac : (1 + 2 * δ / ν) ^ 2 - 1 = 4 * (δ / ν + δ ^ 2 / ν ^ 2) := by ring
  have herr := mul_le_mul_of_nonneg_left (shearedCellMatrix_quadratic_le_six hs A c hc x)
    (by positivity : 0 ≤ 4 * (δ / ν + δ ^ 2 / ν ^ 2))
  have herr' : star x ⬝ᵥ (B *ᵥ x) ≤
      star x ⬝ᵥ (shearedCellMatrix A (c / s) *ᵥ x) + e * ‖x‖ ^ 2 := by
    let V := star x ⬝ᵥ (shearedCellMatrix A (c / s) *ᵥ x)
    calc
      _ ≤ (1 + (2 * δ) / ν) ^ 2 * V := hosc
      _ = V + 4 * (δ / ν + δ ^ 2 / ν ^ 2) * V := by rw [← hfac]; ring
      _ ≤ V + 4 * (δ / ν + δ ^ 2 / ν ^ 2) * (6 * (1 + H ^ 2 / s ^ 2) * ‖A‖ * ‖x‖ ^ 2) :=
        add_le_add_right herr _
      _ = _ := by dsimp only [e, V]; ring
  have hq := mul_le_mul_of_nonneg_left (shearGenerator_quadratic_le U g hν hs hts x)
    (sq_nonneg (c / s))
  rw [show (c / s) ^ 2 * (4 * ν⁻¹ * s * ‖x‖ ^ 2) = 4 / (ν * s) * c ^ 2 * ‖x‖ ^ 2 by
    field_simp] at hq
  have hd (X : Mat) : inner ℝ x (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) X x) =
      star x ⬝ᵥ (X *ᵥ x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]
  rw [hd, hd, Matrix.sub_mulVec, dotProduct_sub]
  rw [shearedCellMatrix, gauged_dotProduct_expand] at herr'
  dsimp only [gaugeLinear, A] at hq herr' ⊢
  rw [div_eq_mul_inv c s] at hq herr'
  nlinarith only [herr', hq]

/-- The mean of one radius increment against a function of the old heights
and of any upper disjoint bands vanishes. The upper data may depend on all
sites, and the representation can be chosen separately at each phase. -/
theorem integral_planarBand_mul_oldCell_upper_eq_zero
    {D : StationaryModel} (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (U : Rect) (z y : Lattice) {R L : ℝ} (hRL : R ≤ L)
    {M K : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1) (hK : R - 2 ≤ (K : ℝ) + 1)
    {ι : Type*} [Fintype ι] (I : ι → Set ℝ) (N : ι → ℕ)
    (hI : ∀ j, (fun r : ℝ => r + 2) ⁻¹' I j ⊆ Iic ((N j : ℝ) + 1))
    (hIJ : Pairwise fun j k => Disjoint (I j) (I k))
    (hupper : ∀ j, I j ⊆ Ioi L) (Z : Ω → Euc4)
    (hZ : ∀ σ : Phase, ∃ f : (ι → Lattice → ℝ) → Euc4, Measurable f ∧
      (fun ω => Z (ω, σ)) =ᵐ[D.π] fun ω => f (fun j => (phaseField (I j) (N j) (hI j)).toFun σ ω))
    (F : (Face U → ℝ) → Euc4 → ℝ) (hF : ∀ g, Measurable (F g)) :
    let g := RealRadiusCutoff.cellData (Iic (R - 2)) K (Iic_subset_Iic.mpr hK) U z
    let G := phaseField (Ioc R L) M
      (by rw [preimage_add_two_Ioc]; exact fun _ h => (mem_Ioc.mp h).2.trans hM)
    let Y (ω : Ω) := F (g.toFun ω) (Z ω)
    Integrable Y (law D) →
    (∫ ω, G.toFun ω.2 ω.1 y * Y ω ∂law D) = 0 := by
  classical
  intro g G Y hi
  let J : Option (Option ι) → Set ℝ
    | none => Ioc R L
    | some none => Iic R
    | some (some i) => I i
  let B : Option (Option ι) → ℕ
    | none => M
    | some none => K
    | some (some i) => N i
  have hJ : ∀ j, (fun r : ℝ => r + 2) ⁻¹' J j ⊆ Iic ((B j : ℝ) + 1) := by
    rintro (_ | (_ | i))
    · rw [show J none = Ioc R L from rfl, preimage_add_two_Ioc]
      exact fun _ h => (mem_Ioc.mp h).2.trans hM
    · rw [show J (some none) = Iic R from rfl, preimage_add_two_Iic]
      exact Iic_subset_Iic.mpr hK
    · exact hI i
  have hlow : Disjoint (Ioc R L) (Iic R) := Set.disjoint_left.mpr fun _ h h' =>
    (not_lt.mpr (mem_Iic.mp h')) (mem_Ioc.mp h).1
  have hmid (i : ι) : Disjoint (Ioc R L) (I i) := Set.disjoint_left.mpr fun _ h h' =>
    (not_lt.mpr (mem_Ioc.mp h).2) (hupper i h')
  have htop (i : ι) : Disjoint (Iic R) (I i) := Set.disjoint_left.mpr fun _ h h' =>
    (not_lt.mpr ((mem_Iic.mp h).trans hRL)) (hupper i h')
  have hpair : Pairwise fun j k => Disjoint (J j) (J k) := by
    rintro (_ | (_ | i)) (_ | (_ | j)) h
    · exact (h rfl).elim
    · exact hlow
    · exact hmid j
    · exact hlow.symm
    · exact (h rfl).elim
    · exact htop j
    · exact (hmid i).symm
    · exact (htop i).symm
    · exact hIJ (fun e => h (by rw [e]))
  have hm : Measurable (fun ω : Ω => G.toFun ω.2 ω.1 y) :=
    measurable_from_prod_countable_left (fun σ => G.measurable_toFun σ y)
  have hi' : Integrable (fun ω : Ω => G.toFun ω.2 ω.1 y * Y ω) (law D) :=
    hi.bdd_mul hm.aestronglyMeasurable (ae_of_all _ fun ω => G.norm_le ω.2 ω.1 y)
  rw [integral_prod_symm _ hi']
  suffices hσ : ∀ σ : Phase, (∫ ω, G.toFun σ ω y * Y (ω, σ) ∂D.π) = 0 by simp only [hσ, integral_zero]
  intro σ
  obtain ⟨f, hfm, hfe⟩ := hZ σ
  let A := {j : Option (Option ι) // j ≠ none}
  let v (a : A → Lattice → ℝ) := f (fun i => a ⟨some (some i), by simp⟩)
  let u (a : A → Lattice → ℝ) (e : Face U) :=
    a ⟨some none, by simp⟩ (z + ((e.1.val : ℤ), (e.2.val : ℤ)))
  let H := g.finite_range.toFinset
  let T (a : A → Lattice → ℝ) := ∑ b ∈ H, (u ⁻¹' {b}).indicator (fun a => F b (v a)) a
  have hv : Measurable v := hfm.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  have hu : Measurable u := measurable_pi_lambda _ fun _ =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hT : Measurable T := Finset.measurable_fun_sum _ fun b _ =>
    ((hF b).comp hv).indicator (hu (measurableSet_singleton b))
  let a (ω : Environment) (j : A) := (phaseField (J j.1) (B j.1) (hJ j.1)).toFun σ ω
  have hgu (ω : Environment) : u (a ω) = g.toFun (ω, σ) := by
    funext e
    simp only [u, a, J, B, phaseField, preimage_add_two_Iic, g, RealRadiusCutoff.cellData]
  have he : (fun ω => T (a ω)) =ᵐ[D.π] fun ω => Y (ω, σ) := by
    filter_upwards [hfe] with ω hω
    unfold T
    rw [Finset.sum_eq_single (g.toFun (ω, σ))]
    · rw [Set.indicator_of_mem (by simpa only [mem_preimage, mem_singleton_iff] using hgu ω)]
      dsimp only [Y]
      rw [hω]
    · intro b _ hb
      exact Set.indicator_of_notMem (by simp only [mem_preimage, mem_singleton_iff, hgu, Ne.symm hb, not_false_eq_true]) _
    · intro hn
      exact (hn (g.finite_range.mem_toFinset.mpr ⟨(ω, σ), rfl⟩)).elim
  have he' : (fun ω => G.toFun σ ω y * T (a ω)) =ᵐ[D.π] fun ω => G.toFun σ ω y * Y (ω, σ) :=
    Filter.EventuallyEq.mul Filter.EventuallyEq.rfl he
  have ht : Integrable (fun ω => T (a ω)) D.π :=
    ((memLp_phase_section D (memLp_one_iff_integrable.2 hi) σ).integrable le_rfl).congr he.symm
  have ht' : Integrable (fun ω => G.toFun σ ω y * T (a ω)) D.π :=
    ((memLp_phase_section D (memLp_one_iff_integrable.2 hi') σ).integrable le_rfl).congr he'.symm
  rw [← integral_congr_ae he']
  have h := setIntegral_mul_phaseField_eq_zero S hf J B hJ hpair none y σ T hT
    (G := Set.univ) MeasurableSet.univ ht ht'
  rw [preimage_univ, Measure.restrict_univ] at h
  exact h

private theorem integral_weighted_norm_sq_le
    {D : StationaryModel} {W : Ω → ℝ} {Z : Ω → Euc4}
    (hW : MemLp W 2 (law D)) (hZ : MemLp Z 4 (law D)) :
    Integrable (fun ω => W ω * ‖Z ω‖ ^ 2) (law D) ∧
    (∫ ω, W ω * ‖Z ω‖ ^ 2 ∂law D) ≤
      Real.sqrt (∫ ω, W ω ^ 2 ∂law D) * lpNorm Z 4 (law D) ^ 2 := by
  let T := ContinuousLinearMap.id ℝ Euc4
  let A (ω : Ω) := W ω • T
  let L : ℝ →L[ℝ] Euc4 →L[ℝ] Euc4 := (ContinuousLinearMap.id ℝ ℝ).smulRight T
  have hA : MemLp A 2 (law D) := hW.continuousLinearMap_comp L
  have hn : lpNorm A 2 (law D) = Real.sqrt (∫ ω, W ω ^ 2 ∂law D) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hA.aestronglyMeasurable,
      Real.sqrt_eq_rpow]
    norm_num [A, T, norm_smul, ContinuousLinearMap.norm_id]
  have h := integral_inner_operator_bound hA hZ hZ
  have he (ω : Ω) : inner ℝ (Z ω) (A ω (Z ω)) = W ω * ‖Z ω‖ ^ 2 := by
    simp only [A, T, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp_rw [he, hn, mul_assoc, ← sq] at h
  exact ⟨h.1, (le_abs_self _).trans h.2⟩

/-- Expected change in the normalized quadratic form at a random datum
from the upper bands. The errors are the fourth moment of the height
increment at one face and the second moment of the oscillation error. -/
theorem integral_planarGauge_quadratic_le
    {D : StationaryModel} (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {r : ℕ} (hr : 0 < r) (z : Lattice) {R L : ℝ} (hRL : R ≤ L)
    {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1)
    {ν s t : ℝ} (hν : 0 < ν) (hs : 0 < s) (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹)
    {ι : Type*} [Fintype ι] (I : ι → Set ℝ) (N : ι → ℕ)
    (hI : ∀ j, (fun r : ℝ => r + 2) ⁻¹' I j ⊆ Iic ((N j : ℝ) + 1))
    (hIJ : Pairwise fun j k => Disjoint (I j) (I k))
    (hupper : ∀ j, I j ⊆ Ioi L) (Z : Ω → Euc4) (hZ₄ : MemLp Z 4 (law D))
    (hZ : ∀ σ : Phase, ∃ f : (ι → Lattice → ℝ) → Euc4, Measurable f ∧
      (fun ω => Z (ω, σ)) =ᵐ[D.π] fun ω => f (fun j => (phaseField (I j) (N j) (hI j)).toFun σ ω)) :
    let Q := smallSquare r hr
    let hK := (sub_le_sub_right hRL 2).trans hM
    let g := RealRadiusCutoff.cellData (Iic (R - 2)) M (Iic_subset_Iic.mpr hK) Q z
    let g' := RealRadiusCutoff.cellData (Iic (L - 2)) M (Iic_subset_Iic.mpr hM) Q z
    let A (ω : Ω) := normalizedCellMatrix4 Q (g.toFun ω) ν hν t
    let B (ω : Ω) := normalizedCellMatrix4 Q (g'.toFun ω) ν hν t
    let G := phaseField (Ioc R L) M
      (by rw [preimage_add_two_Ioc]; exact fun _ h => (mem_Ioc.mp h).2.trans hM)
    let T := planarChangedCellTileData Nat.one_pos hr z hRL hM
    (∫ ω, inner ℝ (Z ω) (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (B ω - A ω)
        (Z ω)) ∂law D) ≤
      (4 / (ν * s) * Real.sqrt (∫ ω : Ω, G.toFun ω.2 ω.1 z ^ 4 ∂law D) +
        Real.sqrt (∫ ω, (T ω).residualError (s := s) hν t ^ 2 ∂law D)) *
          lpNorm Z 4 (law D) ^ 2 := by
  intro Q hK g g' A B G T
  let q : Fin 1 × Fin 1 := (0, 0)
  let u : Face Q := (⟨0, hr⟩, ⟨0, hr⟩)
  let c (ω : Ω) := G.toFun ω.2 ω.1 z
  let e (ω : Ω) := (T ω).residualError (s := s) hν t
  let F (b : Face Q → ℝ) (x : Euc4) := s⁻¹ * inner ℝ x (Matrix.toEuclideanCLM
    (n := Fin 4) (𝕜 := ℝ) (gaugeLinear (normalizedCellMatrix4 Q b ν hν t)) x)
  let Y (ω : Ω) := F (g.toFun ω) (Z ω)
  have hF (b : Face Q → ℝ) : Measurable (F b) := by
    let C := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (gaugeLinear (normalizedCellMatrix4 Q b ν hν t))
    exact (continuous_const.mul (continuous_id.inner (𝕜 := ℝ) C.continuous)).measurable
  have hY : Integrable Y (law D) := by
    have hA := g.memLp_comp (μ := law D) 2 (fun b => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
      (gaugeLinear (normalizedCellMatrix4 Q b ν hν t)))
    exact (integral_inner_operator_bound hA hZ₄ hZ₄).1.const_mul _
  have hzero : (∫ ω, c ω * Y ω ∂law D) = 0 :=
    integral_planarBand_mul_oldCell_upper_eq_zero S hf Q z z hRL hM hK I N hI hIJ hupper Z hZ F hF hY
  have hci : Measurable c := measurable_from_prod_countable_left (fun σ => G.measurable_toFun σ z)
  have hcY : Integrable (fun ω => c ω * Y ω) (law D) :=
    hY.bdd_mul hci.aestronglyMeasurable (ae_of_all _ fun ω => G.norm_le ω.2 ω.1 z)
  have hc₂ : MemLp (fun ω => c ω ^ 2) 2 (law D) := by
    refine MemLp.of_bound (hci.pow_const _).aestronglyMeasurable (G.bound ^ 2) (ae_of_all _ fun ω => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (G.norm_le ω.2 ω.1 z) _
  have he₂ : MemLp e 2 (law D) :=
    (planarChangedCellObservable Nat.one_pos hr z hRL hM
      (fun D => D.residualError (s := s) hν t)).memLp_comp 2 id
  obtain ⟨hci₂, hci₄⟩ := integral_weighted_norm_sq_le hc₂ hZ₄
  obtain ⟨hei, hei₂⟩ := integral_weighted_norm_sq_le he₂ hZ₄
  simp only [← pow_mul, show 2 * 2 = 4 by decide] at hci₄
  have hA := g.memLp_comp (μ := law D) 2 (fun b => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
    (normalizedCellMatrix4 Q b ν hν t))
  have hB := g'.memLp_comp (μ := law D) 2 (fun b => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
    (normalizedCellMatrix4 Q b ν hν t))
  have hBA : MemLp (fun ω => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (B ω - A ω)) 2 (law D) := by
    simp_rw [map_sub]
    exact hB.sub hA
  have hI₀ := (integral_inner_operator_bound hBA hZ₄ hZ₄).1
  have hpoint (ω : Ω) :
      inner ℝ (Z ω) (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (B ω - A ω) (Z ω)) ≤
      c ω * Y ω + 4 / (ν * s) * (c ω ^ 2 * ‖Z ω‖ ^ 2) + e ω * ‖Z ω‖ ^ 2 := by
    have hold : (T ω).oldTile q = g.toFun ω := by
      funext f
      change RealRadiusCutoff.phaseValue (Iic (R - 2)) M ω.2 (z + (((0 * r + f.1.val : ℕ) : ℤ),
        ((0 * r + f.2.val : ℕ) : ℤ))) ω.1 = RealRadiusCutoff.phaseValue (Iic (R - 2)) M ω.2
        (z + ((f.1.val : ℤ), (f.2.val : ℤ))) ω.1
      simp
    have hnew : (T ω).newTile q = g'.toFun ω := by
      funext f
      change RealRadiusCutoff.phaseValue (Iic (L - 2)) M ω.2 (z + (((0 * r + f.1.val : ℕ) : ℤ),
        ((0 * r + f.2.val : ℕ) : ℤ))) ω.1 = RealRadiusCutoff.phaseValue (Iic (L - 2)) M ω.2
        (z + ((f.1.val : ℤ), (f.2.val : ℤ))) ω.1
      simp
    have hcentre : (T ω).shearCentre q = c ω := by
      change (T ω).increment q u = c ω
      have hy : tileFacePosition Nat.one_pos hr z q u = z := by
        simp [tileFacePosition, tileFace, tileIndex, q, u, ← Prod.zero_eq_mk]
      exact (planarChangedCellTileData_increment Nat.one_pos hr z hRL hM ω q u).trans (by rw [hy])
    have he : e ω = 24 * ((T ω).oscillation q / ν + (T ω).oscillation q ^ 2 / ν ^ 2) *
        (1 + (T ω).cutoffHeight ^ 2 / s ^ 2) * ‖A ω‖ := by
      unfold e ChangedCellTileData.residualError
      rw [Finset.sum_eq_single q]
      · have hw : tileMass 1 r Nat.one_pos hr = 1 := by
          simp [tileMass, area, smallSquare, largeSquare, partitionSquare, Nat.ne_of_gt hr]
        rw [hw, one_mul, ChangedCellTileData.oldMatrix, hold]
      · intro j _ hj
        exact (hj (Subsingleton.elim j q)).elim
      · simp
    have h := gauge_quadratic_le Q hν hs ht hts ((T ω).oldTile q) ((T ω).increment q)
      ((T ω).abs_increment_sub_centre_le_oscillation q) ((T ω).abs_shearCentre_le_cutoffHeight q) (Z ω)
    dsimp only at h
    rw [(T ω).oldTile_add_increment q, hnew, hold, hcentre] at h
    rw [he]
    refine h.trans_eq ?_
    dsimp only [A, Y, F]
    ring
  refine (integral_mono hI₀ ((hcY.add (hci₂.const_mul _)).add hei) hpoint).trans ?_
  erw [integral_add (hcY.add (hci₂.const_mul _)) hei, integral_add hcY (hci₂.const_mul _),
    hzero, zero_add, integral_const_mul, add_mul]
  rw [mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hci₄ (by positivity)) hei₂

/-- The gauge increase on one translated square costs at most the logarithmic
error in Proposition 6.2. The estimate is uniform over the choice of the
upper intervals and of the datum measurable with respect to their fields. -/
theorem exists_integral_planarGauge_quadratic_le_of_scales
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {C₀ C₁ C₃ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hC₃ : 0 < C₃) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {r : ℕ} (hr : 0 < r) (z : Lattice) {R L : ℝ}, 1 ≤ R → ∀ (hRL : R ≤ L)
      {M : ℕ} (hM : L - 2 ≤ (M : ℝ) + 1)
      {ν s t a : ℝ} (hν : 1 ≤ ν), ν ≤ s → Real.exp 1 ≤ s → t ^ 2 = s⁻¹ →
      1 + Real.log (2 + R) ≤ C₀ * s ^ 2 →
      4 ≤ (r : ℝ) → (r : ℝ) ≤ R / 16 →
      (BandMoments.bandJ R L : ℝ) ≤ C₁ * Real.log s →
      17 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ C₃ * s ^ 2 →
      (r : ℝ) / R ≤ 10 * s ^ (-a) → 3296 ≤ a * S.beta →
      ∀ {ι : Type} [Fintype ι] (I : ι → Set ℝ) (N : ι → ℕ)
      (hI : ∀ j, (fun r : ℝ => r + 2) ⁻¹' I j ⊆ Iic ((N j : ℝ) + 1)),
      (Pairwise fun j k => Disjoint (I j) (I k)) → (∀ j, I j ⊆ Ioi L) →
      ∀ Z : Ω → Euc4, MemLp Z 4 (law D) →
      (∀ σ : Phase, ∃ f : (ι → Lattice → ℝ) → Euc4, Measurable f ∧
        (fun ω => Z (ω, σ)) =ᵐ[D.π] fun ω => f (fun j => (phaseField (I j) (N j) (hI j)).toFun σ ω)) →
      let hν₀ : 0 < ν := zero_lt_one.trans_le hν
      let Q := smallSquare r hr
      let hK := (sub_le_sub_right hRL 2).trans hM
      let g := RealRadiusCutoff.cellData (Iic (R - 2)) M (Iic_subset_Iic.mpr hK) Q z
      let g' := RealRadiusCutoff.cellData (Iic (L - 2)) M (Iic_subset_Iic.mpr hM) Q z
      let A (ω : Ω) := normalizedCellMatrix4 Q (g.toFun ω) ν hν₀ t
      let B (ω : Ω) := normalizedCellMatrix4 Q (g'.toFun ω) ν hν₀ t
      (∫ ω, inner ℝ (Z ω) (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (B ω - A ω)
          (Z ω)) ∂law D) ≤ C * (Real.log s / (ν * s)) * lpNorm Z 4 (law D) ^ 2 := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hm⟩ := exists_planarBand_and_cutoff_factorial_bounds D E hcross hS hf
  obtain ⟨D₀, hD₀, he⟩ := exists_integral_planarChangedCell_residualError_sq_le_of_scales
    S E hcross hS hf hC₀ hC₁ (C₂ := 11) (by norm_num) hC₃
  let W := 24 * A₀ * (B₀ * C₁) ^ 2
  have hW : 0 < W := by dsimp only [W]; positivity
  refine ⟨4 * Real.sqrt W + Real.sqrt D₀, by positivity, ?_⟩
  intro r hr z R L hR hRL M hM ν s t a hν hνs hs hts hlog hr₄ hrR hJ hrlog hratio hβ
    ι _ I N hI hIJ hupper Z hZ₄ hZ hν₀ Q hK g g' A B
  have hs₀ : 0 < s := hν₀.trans_le hνs
  have hs₁ : 1 ≤ s := hν.trans hνs
  have hlogs : 1 ≤ Real.log s := (Real.le_log_iff_exp_le hs₀).2 hs
  have ht : t ≠ 0 := by
    intro ht
    exact (inv_ne_zero hs₀.ne') (by simpa only [ht, zero_pow (by decide : 2 ≠ 0)] using hts.symm)
  have hlogOne : 9 + Real.logb 2 (2 + ((1 : ℕ) : ℝ) ^ 2) ≤ 11 * Real.log s := by
    have hl : Real.logb 2 3 ≤ 2 := by
      calc
        _ ≤ Real.logb 2 4 := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          norm_num
    norm_num only [Nat.cast_one, one_pow, show (2 + 1 : ℝ) = 3 by norm_num]
    linarith only [hl, hlogs]
  let H : (fun r : ℝ => r + 2) ⁻¹' Ioc R L ⊆ Iic ((M : ℝ) + 1) := by
    rw [preimage_add_two_Ioc]
    exact fun _ h => (mem_Ioc.mp h).2.trans hM
  have hcentre := integral_phaseField_pow_le D (Ioc R L) M 4 H
    (C := W * Real.log s ^ 2) (fun x => by
      have h := (hm 2 (by decide)).1 R L hR hRL M hM x
      rw [show (2 * 2 : ℕ).factorial = 24 by decide] at h
      simp only [BandMoments.abs_pow_two_mul, Nat.cast_ofNat] at h
      refine h.trans ?_
      calc
        _ ≤ A₀ * (B₀ * (C₁ * Real.log s)) ^ 2 * 24 := by gcongr
        _ = _ := by dsimp only [W]; ring) z
  have hres := he 1 r Nat.one_pos hr z hR hRL hM hK hν hνs hs hts hlog hr₄ hrR hJ hlogOne hrlog hratio hβ
  have hsmall : s⁻¹ ^ 99 ≤ Real.log s / (ν * s) := by
    calc
      _ ≤ s⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hs₁)
        (by decide : 2 ≤ 99)
      _ = 1 / (s * s) := by rw [inv_pow, sq, one_div]
      _ ≤ Real.log s / (s * s) := div_le_div_of_nonneg_right hlogs (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (zero_le_one.trans hlogs) (by positivity)
        (mul_le_mul_of_nonneg_right hνs hs₀.le)
  refine (integral_planarGauge_quadratic_le hS hf hr z hRL hM hν₀ hs₀ ht hts I N hI hIJ hupper
    Z hZ₄ hZ).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  refine (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcentre)
    (by positivity : 0 ≤ 4 / (ν * s))) (Real.sqrt_le_sqrt hres)).trans ?_
  rw [Real.sqrt_mul hW.le, Real.sqrt_sq (zero_le_one.trans hlogs), Real.sqrt_mul hD₀.le,
    show (198 : ℕ) = 99 * 2 by decide, pow_mul, Real.sqrt_sq (by positivity : 0 ≤ s⁻¹ ^ 99)]
  calc
    _ ≤ 4 / (ν * s) * (Real.sqrt W * Real.log s) + Real.sqrt D₀ * (Real.log s / (ν * s)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _)) _
    _ = _ := by ring

private theorem integral_tile_quadratic_add_le
    {D : StationaryModel} {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (A B : (Fin N × Fin N) → Ω → Mat) (Y : Mat) (Z : (Fin N × Fin N) → Ω → Euc4)
    (hZ : ∀ q, MemLp (Z q) 4 (law D))
    (hA : ∀ q, MemLp (fun ω => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (A q ω - Y)) 2 (law D))
    (hB : ∀ q, MemLp (fun ω => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (B q ω - Y)) 2 (law D))
    {E₀ E₁ : ℝ}
    (h₀ : (∫ ω, ∑ q, tileMass N r hN hr * inner ℝ (Z q ω)
      (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (A q ω - Y) (Z q ω)) ∂law D) ≤ E₀)
    (h₁ : ∀ q, (∫ ω, inner ℝ (Z q ω)
      (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (B q ω - A q ω) (Z q ω)) ∂law D) ≤ E₁) :
    (∫ ω, ∑ q, tileMass N r hN hr * inner ℝ (Z q ω)
      (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (B q ω - Y) (Z q ω)) ∂law D) ≤ E₀ + E₁ := by
  let w := tileMass N r hN hr
  have hw := tileMass_nonneg N r hN hr
  let f (q : Fin N × Fin N) (ω : Ω) := inner ℝ (Z q ω)
    (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (A q ω - Y) (Z q ω))
  let g (q : Fin N × Fin N) (ω : Ω) := inner ℝ (Z q ω)
    (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (B q ω - Y) (Z q ω))
  have hi (q) : Integrable (f q) (law D) := (integral_inner_operator_bound (hA q) (hZ q) (hZ q)).1
  have hj (q) : Integrable (g q) (law D) := (integral_inner_operator_bound (hB q) (hZ q) (hZ q)).1
  have hinc (q) : (∫ ω, g q ω ∂law D) ≤ (∫ ω, f q ω ∂law D) + E₁ := by
    rw [← sub_le_iff_le_add', ← integral_sub (hj q) (hi q)]
    refine le_trans (le_of_eq ?_) (h₁ q)
    apply integral_congr_ae
    filter_upwards [] with ω
    simp only [f, g, map_sub, sub_apply, inner_sub_right, sub_sub_sub_cancel_right]
  change (∫ ω, ∑ q, w * f q ω ∂law D) ≤ E₀ at h₀
  change (∫ ω, ∑ q, w * g q ω ∂law D) ≤ E₀ + E₁
  rw [integral_finsetSum _ (fun q _ => (hi q).const_mul w)] at h₀
  rw [integral_finsetSum _ (fun q _ => (hj q).const_mul w)]
  simp only [integral_const_mul] at h₀ ⊢
  calc
    _ ≤ ∑ q, w * ((∫ ω, f q ω ∂law D) + E₁) :=
      Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hinc q) hw
    _ ≤ E₀ + E₁ := by
      have hsum : (∑ _ : Fin N × Fin N, w) = 1 := sum_tileMass N r hN hr
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
      exact add_le_add_left h₀ _


/-- Spatial averaging at the old cutoff followed by the estimate for the
lower interval. The sum uses the matrices at the new lower cutoff and the
unconditional mean at the original one. -/
theorem exists_integral_planarUpperQuadratic_sub_mean_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (hmix : SquareIce.RaySpinka.ConditionalLocalMixing D) (x : ℕ) (hx : 1 ≤ x)
    (hβ : 3296 ≤ (x : ℝ) * S.beta) {c₁ C₁ M₀ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hM₀ : 0 < M₀) :
    ∃ (B : ℕ) (C M s₀ : ℝ), 0 < C ∧ 0 < M ∧ 160 ≤ s₀ ∧
      ∀ (k k' n l : ℕ) {ν s d : ℝ} (hν : 1 ≤ ν), ν ≤ s → s₀ ≤ s → 0 ≤ d → d ≤ 1 / 4 →
        let r : ℕ := 3 ^ k
        let L : ℕ := 3 ^ k'
        let R : ℝ := 2 ^ n
        let R' : ℝ := 2 ^ l
        let h := Real.log (R' / R)
        c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log R → 1 + Real.log R ≤ C₁ * s ^ 2 →
        s ^ x / 10 ≤ R / r → R / r ≤ 10 * s ^ x →
        R' / L < 2 * s ^ x → M * Real.log s ≤ h →
        let hr : 0 < r := by positivity
        let Q := smallSquare r hr
        let hν₀ : 0 < ν := zero_lt_one.trans_le hν
        let g := RealRadiusCutoff.cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) Q 0
        (fun i j => ∫ ω, rawCellMatrix4 Q (g.toFun ω) ν hν₀ i j ∂law D) =
          Matrix.diagonal ![s * (1 + d / 2), s * (1 + d / 2), s⁻¹, s⁻¹] →
        ∃ i j n₁ : ℕ, k' = k + i + j ∧ n ≤ n₁ ∧ ∃ hn₁ : n₁ ≤ l,
          let N : ℕ := 3 ^ i
          let P : ℕ := 3 ^ j
          let R₁ : ℝ := 2 ^ n₁
          L = P * N * r ∧
          s ^ B ≤ (N : ℝ) ∧ (N : ℝ) ≤ 3 * s ^ B ∧
          s ^ x ≤ R₁ / (N * r : ℕ) ∧ R₁ / (N * r : ℕ) < 2 * s ^ x ∧
          Real.log (R₁ / R) ≤ C * Real.log s ∧
          h / 2 ≤ Real.log (R' / R₁) ∧ M₀ * Real.log s ≤ Real.log (R' / R₁) ∧

          let hPN : 0 < P * N := by positivity
          let hRT : R₁ ≤ R' := pow_le_pow_right₀ (by norm_num) hn₁
          let hK : R' - 2 ≤ (⌈R'⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil R']
          let G := planarChangedCellTileData hPN hr 0 hRT hK
          let A (q : Fin (P * N) × Fin (P * N)) (ω : Ω) :=
            Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
              ((G ω).oldMatrix ν hν₀ (Real.sqrt s)⁻¹ q - CelnewGoodEvent.celnewMeanMatrix d)
          ∀ {ι : Type} [Fintype ι] (I : ι → Set ℝ) (K : ι → ℕ)
          (hI : ∀ j, (fun r : ℝ => r + 2) ⁻¹' I j ⊆ Iic ((K j : ℝ) + 1)),
          (Pairwise fun j k => Disjoint (I j) (I k)) → (∀ j, I j ⊆ Ioi R₁) →
          ∀ (z : (Fin P × Fin P) → Ω → Euc4) {M₄ : ℝ}, 0 ≤ M₄ →
          (∀ j, MemLp (z j) 4 (law D)) → (∀ j, lpNorm (z j) 4 (law D) ≤ M₄) →
          (∀ j (σ : Phase), ∃ f : (ι → Lattice → ℝ) → Euc4, Measurable f ∧
            (fun ω => z j (ω, σ)) =ᵐ[D.π] fun ω => f (fun i => (phaseField (I i) (K i) (hI i)).toFun σ ω)) →
          let Z := fun q : Fin (P * N) × Fin (P * N) => z (enclosingTile q)
          (∫ ω, ∑ q, tileMass (P * N) r hPN hr * inner ℝ (Z q ω) (A q ω (Z q ω)) ∂law D) ≤
            C * (Real.log s / (ν * s)) * M₄ ^ 2 := by
  obtain ⟨B, C, M, hC, hM, hmean⟩ := exists_long_planar_mean_replacement D E hcross hS hf hmix x hx hC₁ hM₀
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have h₃ := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  let C₀ := C₁ + Real.log 3
  let Cj := 3 + C / Real.log 2
  let Cr := 19 + 2 * C₁ / Real.log 2
  obtain ⟨A₀, hA₀, hgain⟩ := exists_integral_planarGauge_quadratic_le_of_scales S E hcross hS hf
    (C₀ := C₀) (C₁ := Cj) (C₃ := Cr) (by positivity) (by positivity) (by positivity)
  let F := 1 + Real.log 10 + Real.log 4 + (x : ℝ)
  let s₀ := max 160 (max (Real.exp 1) ((F / c₁) ^ 2))
  refine ⟨B, C + A₀, M, s₀, by positivity, hM, le_max_left _ _, ?_⟩
  intro k k' n l ν s d hν hνs hs₀ hd hd' r L R R' h hlo hhi hRlo hRhi htop hlen hr Q hν₀ g hold
  have hs160 : 160 ≤ s := (le_max_left _ _).trans hs₀
  have hsexp : Real.exp 1 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs₀
  have hs := hν₀.trans_le hνs
  have hs₁ := hν.trans hνs
  have hlog : 1 ≤ Real.log s := (Real.le_log_iff_exp_le hs).2 hsexp
  have hlogs : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs]
  obtain ⟨i, j, n₁, hk, hn, hn', hL, hN, hN', hR₁, hR₁', hlow, hwide, hwide', hOld⟩ :=
    hmean k k' n l hν hνs hs160 hd hd' hhi hRlo hRhi htop hlen hold
  refine ⟨i, j, n₁, hk, hn, hn', hL, hN, hN', hR₁, hR₁',
    hlow.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₀.le)
      (zero_le_one.trans hlog)), hwide, hwide', ?_⟩
  let N : ℕ := 3 ^ i
  let P : ℕ := 3 ^ j
  let R₁ : ℝ := 2 ^ n₁
  have hRR₁ : R ≤ R₁ := pow_le_pow_right₀ (by norm_num) hn
  have hr₁ : 1 ≤ (r : ℝ) := by dsimp only [r]; exact_mod_cast one_le_pow₀ (n := k) (by decide : 1 ≤ (3 : ℕ))
  have hrp := zero_lt_one.trans_le hr₁
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRp := zero_lt_one.trans_le hR
  have hsx : s ≤ s ^ x := le_self_pow₀ hs₁ (by omega)
  have hJ : (BandMoments.bandJ R R₁ : ℝ) ≤ Cj * Real.log s := by
    have hlogb := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (show 1 ≤ R₁ / R from (le_div_iff₀ hRp).2 (by simpa using hRR₁))
    have hceil := (Nat.ceil_lt_add_one hlogb).le
    change Real.log (R₁ / R) ≤ C * Real.log s at hlow
    have hdiv := div_le_div_of_nonneg_right hlow h₂.le
    unfold BandMoments.bandJ
    push_cast
    simp only [Cj, Real.logb]
    rw [Real.logb] at hceil
    calc
      _ ≤ 3 * Real.log s + C * Real.log s / Real.log 2 := by linarith only [hdiv, hceil, hlog]
      _ = _ := by ring
  have hsmall : (r : ℝ) ≤ R / 16 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2
    have h := (le_div_iff₀ hrp).1 hRlo
    calc
      _ = 16 * (r : ℝ) := by ring
      _ ≤ (s ^ x / 10) * r := by
        apply mul_le_mul_of_nonneg_right _ hrp.le
        exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).2 (by norm_num; linarith [hs160, hsx])
      _ ≤ _ := h
  have hsmall' : (r : ℝ) / R ≤ 10 * s ^ (-(x : ℝ)) := by
    have h := (le_div_iff₀ hrp).1 hRlo
    have h' : (r : ℝ) * s ^ x ≤ 10 * R := by linarith only [h]
    rw [Real.rpow_neg hs.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hs _)]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hRp).2 h'
  have hfour : 4 ≤ (r : ℝ) := by
    apply (Real.log_le_log_iff (by norm_num) hrp).1
    have hlogR := Real.log_le_log hRp ((div_le_iff₀ hrp).1 hRhi)
    rw [Real.log_mul (by positivity) hrp.ne', Real.log_mul (by norm_num) (pow_ne_zero _ hs.ne'), Real.log_pow s] at hlogR
    have hsF : (F / c₁) ^ 2 ≤ s :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hs₀
    have hF2 : F ≤ c₁ * Real.sqrt s := by
      rw [mul_comm]
      exact (div_le_iff₀ hc₁).1 (Real.le_sqrt_of_sq_le hsF)
    have hs32 : s ^ (3 / 2 : ℝ) = Real.sqrt s * s := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hs, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hh : F * s ≤ c₁ * s ^ (3 / 2 : ℝ) := by
      rw [hs32, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hF2 hs.le
    have hv : 1 + Real.log 10 + Real.log 4 + (x : ℝ) * Real.log s ≤ F * s := by
      dsimp only [F]
      nlinarith only [mul_le_mul_of_nonneg_left hlogs (Nat.cast_nonneg (α := ℝ) x),
        mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ 1 + Real.log 10 + Real.log 4 by positivity)]
    linarith only [hh, hv, hlo, hlogR]
  have hlogR : 1 + Real.log (2 + R) ≤ C₀ * s ^ 2 := by
    have h := Real.log_le_log (by positivity : 0 < 2 + R) (show 2 + R ≤ 3 * R by linarith)
    rw [Real.log_mul (by norm_num) hRp.ne'] at h
    dsimp only [C₀]
    nlinarith only [h, hhi, mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hs₁) h₃.le]
  have hrlog : 17 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ Cr * s ^ 2 := by
    have hh : Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ 2 + 2 * Real.log r / Real.log 2 := by
      rw [Real.logb]
      apply (div_le_iff₀ h₂).2
      calc
        _ ≤ Real.log ((2 : ℝ) ^ 2 * (r : ℝ) ^ 2) := Real.log_le_log (by positivity)
          (by nlinarith only [one_le_pow₀ (n := 2) hr₁])
        _ = _ := by
          rw [Real.log_mul (by norm_num) (pow_ne_zero _ hrp.ne'), Real.log_pow, Real.log_pow]
          field_simp
          ring
    have hle := Real.log_le_log hrp (show (r : ℝ) ≤ R by linarith only [hsmall, hRp])
    have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show Real.log r ≤ C₁ * s ^ 2 by linarith only [hle, hhi]) (by norm_num : (0 : ℝ) ≤ 2)) h₂.le
    dsimp only [Cr]
    have h19 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hs₁) (by norm_num : (0 : ℝ) ≤ 19)
    calc
      _ ≤ 19 * s ^ 2 + 2 * (C₁ * s ^ 2) / Real.log 2 := by linarith only [hh, hmul, h19]
      _ = _ := by ring
  intro hPN hRT hK G A ι _ I K hI hIJ hupper z M₄ hM₄ hz hzM hzmeas Z
  let hRR' := hRR₁.trans hRT
  let T := planarChangedCellTileData hPN hr 0 hRR' hK
  let t := (Real.sqrt s)⁻¹
  have hts : t ^ 2 = s⁻¹ := by dsimp only [t]; rw [inv_pow, Real.sq_sqrt hs.le]
  let Y := CelnewGoodEvent.celnewMeanMatrix d
  let A₀' (q : Fin (P * N) × Fin (P * N)) (ω : Ω) := (T ω).oldMatrix ν hν₀ t q
  let A₁' (q : Fin (P * N) × Fin (P * N)) (ω : Ω) := (G ω).oldMatrix ν hν₀ t q
  let δ := Real.log s / (ν * s)
  have hδ : 0 ≤ δ := div_nonneg (zero_le_one.trans hlog) (by positivity)
  let U := largeSquare (P * N) r hPN hr
  let g₀ := RealRadiusCutoff.cellData (Iic (R - 2)) ⌈R'⌉₊
    (Iic_subset_Iic.mpr ((sub_le_sub_right hRR' 2).trans hK)) U 0
  let g₁ := RealRadiusCutoff.cellData (Iic (R₁ - 2)) ⌈R'⌉₊
    (Iic_subset_Iic.mpr ((sub_le_sub_right hRT 2).trans hK)) U 0
  have hA' (q) : MemLp (fun ω => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (A₀' q ω - Y))
      2 (law D) := g₀.memLp_comp 2 (fun b => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
      (normalizedCellMatrix4 Q (restrictTileFace (P * N) r hPN hr q b) ν hν₀ t - Y))
  have hB' (q) : MemLp (fun ω => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (A₁' q ω - Y))
      2 (law D) := g₁.memLp_comp 2 (fun b => Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
      (normalizedCellMatrix4 Q (restrictTileFace (P * N) r hPN hr q b) ν hν₀ t - Y))
  have h₀ := hOld 0 hRR' hK z hM₄ hz hzM
  refine (integral_tile_quadratic_add_le hPN hr A₀' A₁' Y Z (fun q => hz (enclosingTile q)) hA' hB'
    ((le_abs_self _).trans h₀) (E₁ := A₀ * δ * M₄ ^ 2) ?_).trans ?_
  · intro q
    simp_rw [A₀', A₁', G, T, ChangedCellTileData.oldMatrix,
      planarChangedCell_oldTile_eq hPN hr hRR' hK ((sub_le_sub_right hRR' 2).trans hK),
      planarChangedCell_oldTile_eq hPN hr hRT hK ((sub_le_sub_right hRT 2).trans hK)]
    exact (hgain hr (RealRadiusCutoff.tilePosition r q) hR hRR₁ ((sub_le_sub_right hRT 2).trans hK) hν hνs hsexp
      hts hlogR hfour hsmall hJ hrlog hsmall' hβ I K hI hIJ hupper (Z q) (hz (enclosingTile q))
      (hzmeas (enclosingTile q))).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ lpNorm_nonneg (hzM (enclosingTile q)) 2) (mul_nonneg hA₀.le hδ))
  · have hsm : s⁻¹ ^ 100 ≤ δ := by
      calc
        _ ≤ s⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hs₁)
          (by decide : 2 ≤ 100)
        _ = 1 / (s * s) := by rw [inv_pow, sq, one_div]
        _ ≤ Real.log s / (s * s) := div_le_div_of_nonneg_right hlog (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left (zero_le_one.trans hlog) (by positivity)
          (mul_le_mul_of_nonneg_right hνs hs.le)
    rw [add_mul, add_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsm hC.le) (sq_nonneg _)) _

end
end SquareIce.FiniteCell.ShortInterval
