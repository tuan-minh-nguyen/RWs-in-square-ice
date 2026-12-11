import SquareIce.Components.RadiusCutoffCellData
import SquareIce.Components.AEPhaseCellReversal
import SquareIce.Components.DihedralCellAveraging
import SquareIce.Components.NativeMeanCellDuality
import SquareIce.Analysis.CellChangedCutoffComparison

/-! # Square symmetry of the mean matrix at a real radius cutoff -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace
open MeasureTheory Set
open SquareIce Components InfiniteVolume PhaseAugmented StationaryCellTrial TorusLimit
open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell SquareIce.FiniteCell.Grid
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.FiniteCell.ShortInterval
open SquareIce.CelisoReflection SquareIce.CelisoTranspose
open SquareIce.CelisoReflection.AEObservableResponse SquareIce.CelisoTranspose.DihedralObservable
open SquareIce.CelisoReflection.PhaseResponse SquareIce.CelisoTranspose.BandResponse
open SquareIce.CelisoReflection.GridTranspose

namespace SquareIce.ComponentBandBridge.RealRadiusCutoff

noncomputable section

private theorem value_transform {I : Set ℝ} {K : ℕ} (hI : I ⊆ Iic ((K : ℝ) + 1))
    (e : OddFaceIndex ≃ OddFaceIndex) {x y : Lattice} {ω ω' : Environment} (a : ℝ)
    (hf : ∀ i, FiniteComponentAt (e i).1 ω' ↔ FiniteComponentAt i.1 ω)
    (hp : ∀ i h' h, componentPotential (normalizedHeight ω') (e i).1 h' y =
      componentPotential (normalizedHeight ω) i.1 h x)
    (hr : ∀ i h' h, dualRadius (normalizedHeight ω') (e i).1 h' =
      dualRadius (normalizedHeight ω) i.1 h)
    (hm : ∀ i, componentMultiplicity (normalizedHeight ω') (e i).1 =
      componentMultiplicity (normalizedHeight ω) i.1)
    (hs : ∀ i, (oddSpin (normalizedHeight ω') (e i).1 : ℝ) =
      a * (oddSpin (normalizedHeight ω) i.1 : ℝ)) :
    value I K y ω' = a * value I K x ω := by
  classical
  have ha (i : OddFaceIndex) : ActiveAt I (e i) y ω' ↔ ActiveAt I i x ω := by
    constructor
    · rintro ⟨h', ht, hL⟩
      let h := (hf i).mp h'
      rw [hp i h' h] at ht
      rw [hr i h' h] at hL
      exact ⟨h, ht, hL⟩
    · rintro ⟨h, ht, hL⟩
      let h' := (hf i).mpr h
      rw [← hp i h' h] at ht
      rw [← hr i h' h] at hL
      exact ⟨h', ht, hL⟩
  let u := (candidates K x).map e.toEmbedding
  have hv : value I K y ω' = cylinder I u y ω' := by
    apply cylinder_eq_of_active_subset
    · exact fun _ h => mem_candidates_of_active hI h
    · intro j hj
      obtain ⟨i, rfl⟩ := e.surjective j
      exact Finset.mem_map.mpr ⟨i, mem_candidates_of_active hI ((ha i).mp hj), rfl⟩
  rw [hv]
  unfold value cylinder
  simp only [u, Finset.sum_map, Equiv.toEmbedding_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ActiveAt I i x ω
  · rw [if_pos ((ha i).mpr hi), if_pos hi]
    obtain ⟨h, _, _⟩ := hi
    let h' := (hf i).mpr h
    unfold normalizedSummand AEActualBandData.saturatedSummand
    rw [hm i, hs i, componentPotentialOrZero_of_finite h', componentPotentialOrZero_of_finite h, hp i h' h]
    ring
  · simp [hi, (ha i).not.mpr hi]

private def reflectSeed : OddFaceIndex ≃ OddFaceIndex where
  toFun i := ⟨reflectPoint i.1, (oddFace_reflectPoint _).2 i.2⟩
  invFun i := ⟨reflectPoint i.1, (oddFace_reflectPoint _).2 i.2⟩
  left_inv _ := Subtype.ext (reflectPoint_involutive _)
  right_inv _ := Subtype.ext (reflectPoint_involutive _)

private def transposeSeed : OddFaceIndex ≃ OddFaceIndex where
  toFun i := ⟨swapPoint i.1, (oddFace_swapPoint _).2 i.2⟩
  invFun i := ⟨swapPoint i.1, (oddFace_swapPoint _).2 i.2⟩
  left_inv _ := Subtype.ext (swapPoint_involutive _)
  right_inv _ := Subtype.ext (swapPoint_involutive _)

private theorem value_reflect {I : Set ℝ} {K : ℕ} (hI : I ⊆ Iic ((K : ℝ) + 1))
    (x : Lattice) (ω : Environment) :
    value I K (reflectPoint x) (reflectEnvironment ω) = value I K x ω := by
  have h := value_transform hI reflectSeed (x := x) (y := reflectPoint x)
    (ω := ω) (ω' := reflectEnvironment ω) 1
      (fun i => finite_complementComponent_reflectEnvironment ω i.1)
      (fun i h' h => by simpa only [reflectSeed, Equiv.coe_fn_mk, reflectPoint_involutive] using
        componentPotential_reflectEnvironment ω i.1 (reflectPoint x) h' h)
      (fun i => dualRadius_reflectEnvironment ω i.1)
      (fun i => by
        change componentMultiplicity (normalizedHeight (reflectEnvironment ω)) (reflectPoint i.1) = _
        unfold componentMultiplicity
        rw [complementComponent_reflectEnvironment]
        exact Set.ncard_image_of_injective _ reflectPointEquiv.injective)
      (fun i => by simp [reflectSeed])
  simpa only [one_mul] using h

private theorem value_transpose {I : Set ℝ} {K : ℕ} (hI : I ⊆ Iic ((K : ℝ) + 1))
    (x : Lattice) (ω : Environment) :
    value I K (swapPoint x) (transposeEnvironment ω) = -value I K x ω := by
  have h := value_transform hI transposeSeed (x := x) (y := swapPoint x)
    (ω := ω) (ω' := transposeEnvironment ω) (-1)
      (fun i => finite_complementComponent_transposeEnvironment ω i.1)
      (fun i h' h => by simpa only [transposeSeed, Equiv.coe_fn_mk, swapPoint_involutive] using
        componentPotential_transposeEnvironment ω i.1 (swapPoint x) h' h)
      (fun i => dualRadius_transposeEnvironment ω i.1)
      (fun i => by
        change componentMultiplicity (normalizedHeight (transposeEnvironment ω)) (swapPoint i.1) = _
        unfold componentMultiplicity
        rw [complementComponent_transposeEnvironment]
        exact Set.ncard_image_of_injective _ transposePointEquiv.injective)
      (fun i => by
        rw [oddSpin_transposeEnvironment ω (transposeSeed i).2]
        simp [transposeSeed])
  simpa only [neg_one_mul] using h

private theorem value_reverse {I : Set ℝ} {K : ℕ} (hI : I ⊆ Iic ((K : ℝ) + 1))
    (x : Lattice) (ω : Environment) :
    value I K x (SquareIce.reverse ω) = -value I K x ω := by
  have h := value_transform hI (Equiv.refl OddFaceIndex) (x := x) (y := x)
    (ω := ω) (ω' := SquareIce.reverse ω) (-1)
      (fun i => finiteComponentAt_reverse_iff i.1 ω)
      (fun i h' h => CelisoSymmetry.componentPotential_reverse ω i.1 h' h x)
      (fun i => CelisoSymmetry.dualRadius_reverse ω i.1)
      (fun i => by simp only [Equiv.refl_apply, componentMultiplicity, CelisoSymmetry.complementComponent_reverse])
      (fun i => by simp [CelisoSymmetry.oddSpin_reverse ω i.2])
  simpa only [neg_one_mul] using h

private theorem phaseValue_reflect {I : Set ℝ} {K : ℕ} (hI : I ⊆ Iic ((K : ℝ) + 1))
    (σ : Phase) (x : Lattice) (ω : Environment) :
    phaseValue I K σ (reflectPoint x) (reflectEnvironment ω) = phaseValue I K σ x ω := by
  let a := phaseAnchor σ
  let d := reflectionAnchorDisplacement σ
  have hd : a + d = reflectPoint a := by dsimp only [d, reflectionAnchorDisplacement, a]; abel
  have hx : reflectPoint x - a = reflectPoint (x - reflectPoint a) := by
    apply Prod.ext <;> simp [reflectPoint]
    abel
  have he : translate a (reflectEnvironment ω) = reflectEnvironment (translate (reflectPoint a) ω) := by
    rw [reflectEnvironment_translate, reflectPoint_involutive]
  unfold phaseValue
  change value I K (reflectPoint x - a) (translate a (reflectEnvironment ω)) = value I K (x - a) (translate a ω)
  rw [hx, he, value_reflect hI, ← hd, add_comm a d, ← translate_translate]
  rw [value_translate I K _ (z := d) (evenFace_reflectionAnchorDisplacement σ)]
  congr 1
  abel

/-- Transposition preserves the phase and negates the oriented radius cutoff. -/
theorem phaseValue_transpose {I : Set ℝ} {K : ℕ} (hI : I ⊆ Iic ((K : ℝ) + 1))
    (σ : Phase) (x : Lattice) (ω : Environment) :
    phaseValue I K σ (swapPoint x) (transposeEnvironment ω) = -phaseValue I K σ x ω := by
  let a := phaseAnchor σ
  let d := transpositionAnchorDisplacement σ
  have hd : a + d = swapPoint a := by dsimp only [d, transpositionAnchorDisplacement, a]; abel
  have hx : swapPoint x - a = swapPoint (x - swapPoint a) := by
    apply Prod.ext <;> simp [swapPoint]
  have he : translate a (transposeEnvironment ω) = transposeEnvironment (translate (swapPoint a) ω) := by
    rw [transposeEnvironment_translate, swapPoint_involutive]
  unfold phaseValue
  change value I K (swapPoint x - a) (translate a (transposeEnvironment ω)) = -value I K (x - a) (translate a ω)
  rw [hx, he, value_transpose hI, ← hd, add_comm a d, ← translate_translate]
  rw [value_translate I K _ (z := d) (evenFace_transpositionAnchorDisplacement σ)]
  congr 2
  abel

private theorem phaseValue_reverse {I : Set ℝ} {K : ℕ} (hI : I ⊆ Iic ((K : ℝ) + 1))
    (σ : Phase) (x : Lattice) (ω : Environment) :
    phaseValue I K σ x (SquareIce.reverse ω) = -phaseValue I K σ x ω := by
  unfold phaseValue
  rw [AEActualBandData.translate_reverse]
  exact value_reverse hI (x - phaseAnchor σ) (translate (phaseAnchor σ) ω)

private theorem integral_rawCell_entry_eq_centre {D : StationaryModel}
    (I : Set ℝ) (K : ℕ) (hI : I ⊆ Iic ((K : ℝ) + 1)) {N : ℕ} (hN : 0 < N)
    {ν : ℝ} (hν : 0 < ν) (i j : Fin 4) :
    let U := smallSquare N hN
    let g := cellData I K hI U 0
    let P := datum2Basis (finSumFinEquiv.symm i)
    let Q := datum2Basis (finSumFinEquiv.symm j)
    (∫ ω, rawCellMatrix4 U (g.toFun ω) ν hν i j ∂law D) =
      ∫ σ, centreResponse D.π (fun x ω => phaseValue I K σ x ω) hN ν hν P Q ∂phaseLaw := by
  intro U g P Q
  let _ : NeZero U.m := ⟨U.hm.ne'⟩
  let _ : NeZero U.n := ⟨U.hn.ne'⟩
  let _ : IsProbabilityMeasure (offsetLaw U) := by unfold offsetLaw; infer_instance
  let f (ω : Ω) := rawCellMatrix4 U (g.toFun ω) ν hν i j
  let F (σ : Phase) (θ : GridOffset U) (ω : Environment) :=
    inner ℝ P (observableCoarse (fun x ω => phaseValue I K σ x ω) U ν hν θ 0 ω Q)
  let V (a : Phase × GridOffset U) := ∫ ω, F a.1 a.2 ω ∂D.π
  have vi : Integrable V (phaseLaw.prod (offsetLaw U)) := Integrable.of_finite
  have hsame (θ : GridOffset U) :
      (∫ σ, ∫ ω, F σ θ ω ∂D.π ∂phaseLaw) = ∫ ω, f ω ∂law D := by
    let z := cellAnchor U θ 0
    have hcov (ω : Environment) (σ : Phase) : F σ θ ω = f (augTranslate z (ω, σ)) := by
      have he : cellFaceData U θ 0 (fun x => phaseValue I K σ x ω) = (g.toFun (augTranslate z (ω, σ))) := by
        funext e
        let x : Lattice := ((e.1.val : ℤ), (e.2.val : ℤ))
        change phaseValue I K σ (z + x) ω = phaseValue I K (phaseIncrement z + σ) (0 + x) (translate z ω)
        rw [zero_add, add_comm (phaseIncrement z), phaseValue_translate, add_comm x z]
      rw [show F σ θ ω = inner ℝ P (CelisoDuality.cellCoarse U
        (cellFaceData U θ 0 (fun x => phaseValue I K σ x ω)) ν hν Q) from rfl, he]
      rfl
    simp_rw [hcov]
    have hi : Integrable f (law D) := g.integrable_comp (fun g₀ => rawCellMatrix4 U g₀ ν hν i j)
    let f₀ : Ω → ℝ := f ∘ augTranslate z
    have hi' : Integrable f₀ (law D) := (measurePreserving_augTranslate D z).integrable_comp_emb
      (augTranslateEquiv z).measurableEmbedding |>.2 hi
    calc
      _ = ∫ a, f₀ a ∂law D := (integral_prod_symm f₀ hi').symm
      _ = _ := MeasurePreserving.integral_comp' (f := augTranslateEquiv z) (measurePreserving_augTranslate D z) f
  change (∫ ω, f ω ∂law D) = ∫ σ, ∫ θ, V (σ, θ) ∂offsetLaw U ∂phaseLaw
  rw [integral_integral_swap vi]
  simp_rw [show ∀ θ, (∫ σ, V (σ, θ) ∂phaseLaw) = ∫ ω, f ω ∂law D from hsame]
  simp

private theorem centreResponse_mixed_eq_zero {μ : Measure Environment}
    (H : FaceObservable) (hodd : ∀ x ω, H x (SquareIce.reverse ω) = -H x ω)
    (hrev : MeasurePreserving SquareIce.reverse μ μ) {N : ℕ} (hN : 0 < N)
    {ν : ℝ} (hν : 0 < ν) (p q : EuclideanSpace ℝ (Fin 2)) :
    centreResponse μ H hN ν hν (pair p 0) (pair 0 q) = 0 ∧
      centreResponse μ H hN ν hν (pair 0 q) (pair p 0) = 0 := by
  have he θ (ω : Environment) :
      cellFaceData (squareRect N hN) θ 0 (fun x => H x (SquareIce.reverse ω)) =
        -cellFaceData (squareRect N hN) θ 0 (fun x => H x ω) := by
    funext f
    exact hodd _ _
  have hpq : centreResponse μ H hN ν hν (pair p 0) (pair 0 q) = 0 := by
    unfold centreResponse
    rw [← (show (∫ _ : GridOffset (squareRect N hN), (0 : ℝ) ∂offsetLaw (squareRect N hN)) = 0 by simp)]
    apply integral_congr_ae (ae_of_all _ fun θ => ?_)
    apply CelisoSignSymmetry.integral_eq_zero_of_sign InfiniteVolume.reverseEquiv hrev
    intro ω
    rw [show InfiniteVolume.reverseEquiv ω = SquareIce.reverse ω from rfl]
    unfold observableCoarse
    rw [he]
    exact FiniteCell.SignSymmetry.Grid.coarseOperator_streamNeg_pq _ _ ν hν p q
  exact ⟨hpq, (centreResponse_symm _ _ _ _ _ _ _).trans hpq⟩

private theorem centreResponse_scalar_matrix {μ : Measure Environment}
    (H : FaceObservable) (hodd : ∀ x ω, H x (SquareIce.reverse ω) = -H x ω)
    (hR : reflectObservable H = H) (hT : transposeObservable H = H)
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (hrev : MeasurePreserving SquareIce.reverse μ μ) {N : ℕ} (hN : 0 < N) {ν : ℝ} (hν : 0 < ν) :
    let M : Mat := fun i j => centreResponse μ H hN ν hν
      (datum2Basis (finSumFinEquiv.symm i)) (datum2Basis (finSumFinEquiv.symm j))
    M = Matrix.diagonal ![M 0 0, M 0 0, M 2 2, M 2 2] := by
  intro M
  let p₀ := AEObservableResponse.e0
  let p₁ := AEObservableResponse.e1
  let R := centreResponse μ H hN ν hν
  have hp : R (pair p₀ 0) (pair p₁ 0) = 0 := by
    have h := reflectionMean_pp01_zero H hreflect hN ν hν
    unfold reflectionMean at h
    rw [hR] at h
    change (R (pair p₀ 0) (pair p₁ 0) + R (pair p₀ 0) (pair p₁ 0)) / 2 = 0 at h
    linarith only [h]
  have hq : R (pair 0 p₀) (pair 0 p₁) = 0 := by
    have h := reflectionMean_qq01_zero H hreflect hN ν hν
    unfold reflectionMean at h
    rw [hR] at h
    change (R (pair 0 p₀) (pair 0 p₁) + R (pair 0 p₀) (pair 0 p₁)) / 2 = 0 at h
    linarith only [h]
  have hp' : R (pair p₁ 0) (pair p₀ 0) = 0 := (centreResponse_symm μ H hN ν hν _ _).trans hp
  have hq' : R (pair 0 p₁) (pair 0 p₀) = 0 := (centreResponse_symm μ H hN ν hν _ _).trans hq
  have hp₁ : R (pair p₁ 0) (pair p₁ 0) = R (pair p₀ 0) (pair p₀ 0) := by
    have h := centreResponse_transpose_pp H htrans hN ν hν p₀ p₀
    dsimp only [p₀] at h
    rw [hT, transpose_e0'] at h
    exact h
  have hq₁ : R (pair 0 p₁) (pair 0 p₁) = R (pair 0 p₀) (pair 0 p₀) := by
    have h := centreResponse_transpose_qq H htrans hN ν hν p₀ p₀
    dsimp only [p₀] at h
    rw [hT, transpose_e0'] at h
    exact h
  have hpq (p q) : R (pair p 0) (pair 0 q) = 0 := (centreResponse_mixed_eq_zero H hodd hrev hN hν p q).1
  have hqp (p q) : R (pair 0 q) (pair p 0) = 0 := (centreResponse_mixed_eq_zero H hodd hrev hN hν p q).2
  have he₀ : datum2Basis (finSumFinEquiv.symm (0 : Fin 4)) = pair p₀ 0 := by
    rw [show (finSumFinEquiv (m := 2) (n := 2)).symm (0 : Fin 4) = Sum.inl (0 : Fin 2) from rfl, datum2Basis_inl]
    congr 1
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;> simp [p₀, AEObservableResponse.e0, EuclideanSpace.single]
  have he₁ : datum2Basis (finSumFinEquiv.symm (1 : Fin 4)) = pair p₁ 0 := by
    rw [show (finSumFinEquiv (m := 2) (n := 2)).symm (1 : Fin 4) = Sum.inl (1 : Fin 2) from rfl, datum2Basis_inl]
    congr 1
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;> simp [p₁, AEObservableResponse.e1, EuclideanSpace.single]
  have he₂ : datum2Basis (finSumFinEquiv.symm (2 : Fin 4)) = pair 0 p₀ := by
    rw [show (finSumFinEquiv (m := 2) (n := 2)).symm (2 : Fin 4) = Sum.inr (0 : Fin 2) from rfl, datum2Basis_inr]
    congr 1
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;> simp [p₀, AEObservableResponse.e0, EuclideanSpace.single]
  have he₃ : datum2Basis (finSumFinEquiv.symm (3 : Fin 4)) = pair 0 p₁ := by
    rw [show (finSumFinEquiv (m := 2) (n := 2)).symm (3 : Fin 4) = Sum.inr (1 : Fin 2) from rfl, datum2Basis_inr]
    congr 1
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;> simp [p₁, AEObservableResponse.e1, EuclideanSpace.single]
  ext i j
  simp only [M, he₀, he₂]
  fin_cases i <;> fin_cases j <;>
    simp_all [R]

private theorem raw_mean_flux_and_product {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {U : Rect} (g : FiniteRangeMap α (Face U → ℝ))
    {ν : ℝ} (hν : 0 < ν) :
    let a := ∫ ω, rawCellMatrix4 U (g.toFun ω) ν hν 0 0 ∂μ
    let b := ∫ ω, rawCellMatrix4 U (g.toFun ω) ν hν 2 2 ∂μ
    0 < b ∧ 1 ≤ a * b ∧ b ≤ ν⁻¹ := by
  intro a b
  let A (ω : α) := rawCellMatrix4 U (g.toFun ω) ν hν
  have h₂ (ω : α) : 0 < A ω 2 2 := (rawCellMatrix4_posDef U (g.toFun ω) ν hν).diag_pos
  have hi₀ : Integrable (fun ω => A ω 0 0) μ := g.integrable_comp (fun z => rawCellMatrix4 U z ν hν 0 0)
  have hi₂ : Integrable (fun ω => A ω 2 2) μ := g.integrable_comp (fun z => rawCellMatrix4 U z ν hν 2 2)
  have hb : 0 < b := by
    refine (integral_pos_iff_support_of_nonneg (fun ω => (h₂ ω).le) hi₂).2 ?_
    have he : Function.support (fun ω => A ω 2 2) = univ := by
      ext ω
      simp [(h₂ ω).ne']
    rw [he, measure_univ]
    exact zero_lt_one
  let P := datum2Basis (Sum.inl 0)
  let Q := datum2Basis (Sum.inr 0)
  have hP (ω : α) : inner ℝ P (CelisoDuality.cellCoarse U (g.toFun ω) ν hν P) = A ω 0 0 := rfl
  have hQ (ω : α) : inner ℝ Q (CelisoDuality.cellCoarse U (g.toFun ω) ν hν Q) = A ω 2 2 := rfl
  have hQnorm : ‖Q‖ = 1 := datum2Basis.norm_eq_one _
  have hPQ : exchange (EuclideanSpace ℝ (Fin 2)) P = Q := by
    apply pair_ext <;> simp [P, Q]
  have hbound (ω : α) : A ω 2 2 ≤ ν⁻¹ := by
    rw [← hQ, show Q = pair 0 (EuclideanSpace.single 0 (1 : ℝ)) from datum2Basis_inr 0]
    simpa using CelisoDuality.cellCoarse_zeroTrial_qq_le U (g.toFun ω) ν hν (EuclideanSpace.single 0 (1 : ℝ))
  have hνb : b ≤ ν⁻¹ := (integral_mono hi₂ (integrable_const _) hbound).trans_eq (by simp)
  have hpoint (ω : α) : 2 * b⁻¹ ≤ A ω 0 0 + (b⁻¹) ^ 2 * A ω 2 2 := by
    have h := grid_coarse_pairing_le U (g.toFun ω) ν hν P (b⁻¹ • Q)
    change 2 * inner ℝ (exchange (EuclideanSpace ℝ (Fin 2)) P) (b⁻¹ • Q) ≤
      inner ℝ P (CelisoDuality.cellCoarse U (g.toFun ω) ν hν P) +
      inner ℝ (b⁻¹ • Q) (CelisoDuality.cellCoarse U (g.toFun ω) ν hν (b⁻¹ • Q)) at h
    rw [hPQ, real_inner_smul_right, real_inner_self_eq_norm_sq, hQnorm, one_pow, mul_one,
      hP, map_smul, real_inner_smul_right, real_inner_smul_left, ← mul_assoc, ← pow_two, hQ] at h
    exact h
  have h := integral_mono (integrable_const (2 * b⁻¹)) (hi₀.add (hi₂.const_mul ((b⁻¹) ^ 2))) hpoint
  have hcoef : 2 * b⁻¹ ≤ a + (b⁻¹) ^ 2 * b := by
    change (∫ _ : α, (2 * b⁻¹ : ℝ) ∂μ) ≤ (∫ ω, A ω 0 0 + (b⁻¹) ^ 2 * A ω 2 2 ∂μ) at h
    rwa [integral_const, integral_add hi₀ (hi₂.const_mul ((b⁻¹) ^ 2)), integral_const_mul,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  have he : (b⁻¹) ^ 2 * b = b⁻¹ := by rw [pow_two, mul_assoc, inv_mul_cancel₀ hb.ne', mul_one]
  rw [he] at hcoef
  exact ⟨hb, (div_le_iff₀ hb).1 (by rw [one_div]; linarith only [hcoef]), hνb⟩

/-- Reflection, transposition and height reversal give the scalar blocks of
the actual real-radius mean matrix on a square. -/
theorem cellData_raw_mean_scalar {D : StationaryModel}
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (L : ℝ) (K : ℕ) (hK : L ≤ (K : ℝ) + 1) {N : ℕ} (hN : 0 < N) {ν : ℝ} (hν : 0 < ν) :
    let U := smallSquare N hN
    let g := cellData (Iic L) K (Iic_subset_Iic.mpr hK) U 0
    ∃ a b : ℝ, 0 < b ∧ 1 ≤ a * b ∧ b ≤ ν⁻¹ ∧
      (fun i j => ∫ ω, rawCellMatrix4 U (g.toFun ω) ν hν i j ∂law D) = Matrix.diagonal ![a, a, b, b] := by
  intro U g
  let I := Iic L
  let hI : I ⊆ Iic ((K : ℝ) + 1) := Iic_subset_Iic.mpr hK
  let M : Mat := fun i j => ∫ ω, rawCellMatrix4 U (g.toFun ω) ν hν i j ∂law D
  let A (σ : Phase) : Mat := fun i j => centreResponse D.π (fun x ω => phaseValue I K σ x ω) hN ν hν
    (datum2Basis (finSumFinEquiv.symm i)) (datum2Basis (finSumFinEquiv.symm j))
  have hM (i j : Fin 4) : M i j = ∫ σ, A σ i j ∂phaseLaw := integral_rawCell_entry_eq_centre I K hI hN hν i j
  have hA (σ : Phase) : A σ = Matrix.diagonal ![A σ 0 0, A σ 0 0, A σ 2 2, A σ 2 2] := by
    apply centreResponse_scalar_matrix (fun x ω => phaseValue I K σ x ω) (phaseValue_reverse hI σ)
      _ _ hreflect htrans hrev hN hν
    · funext x ω
      exact phaseValue_reflect hI σ x ω
    · funext x ω
      change -phaseValue I K σ (swapPoint x) (transposeEnvironment ω) = phaseValue I K σ x ω
      rw [phaseValue_transpose hI, neg_neg]
  have hshape : M = Matrix.diagonal ![M 0 0, M 0 0, M 2 2, M 2 2] := by
    ext i j
    have h := fun σ => congrFun (congrFun (hA σ) i) j
    rw [hM i j, integral_congr_ae (ae_of_all _ h)]
    fin_cases i <;> fin_cases j <;> simp [hM]
  obtain ⟨hb, hab, hνb⟩ := raw_mean_flux_and_product (μ := law D) g hν
  exact ⟨M 0 0, M 2 2, hb, hab, hνb, hshape⟩

end
end SquareIce.ComponentBandBridge.RealRadiusCutoff
