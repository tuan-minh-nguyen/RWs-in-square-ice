import SquareIce.Analysis.O2RegularizedSymmetry
import SquareIce.Analysis.O2StationaryComparison
import SquareIce.Analysis.O2ForwardProjection
import SquareIce.Analysis.AxisInterchange

/-!
# Projected-energy square symmetry (celmult)

Use measure-preserving composition on the actual augmented law, not an
abstract periodic field. Under transposition the two source functions
are interchanged. Under reflection they are translated by the same
unit step, with opposite signs. Transport the massive resolvent first
and pass to the actual strong projection limits afterwards.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory RCLike InnerProductSpace Filter

namespace SquareIce.Analysis.O2ProjectionSymmetry

open SquareIce SquareIce.Environment SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open SquareIce.Analysis.O2StrongProjection
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2RegularizedSymmetry
open SquareIce.ComponentBandBridge SquareIce.Components
open SquareIce.CelisoReflection SquareIce.CelisoTranspose

noncomputable section

/-- Composition is an isometry on the same probability space. -/
def symmetryIsometry (D : StationaryModel) (f : Ω → Ω)
    (hf : MeasurePreserving f (law D) (law D)) : phaseH D →ₗᵢ[ℂ] phaseH D :=
  Lp.compMeasurePreservingₗᵢ ℂ f hf

theorem symmetryIsometry_translate (D : StationaryModel) (f : Ω → Ω)
    (hf : MeasurePreserving f (law D) (law D)) (e : Lattice → Lattice)
    (hcov : ∀ z a, augTranslate z (f a) = f (augTranslate (e z) a))
    (z : Lattice) (v : phaseH D) :
    symmetryIsometry D f hf (translateLp D 2 z v) =
      translateLp D 2 (e z) (symmetryIsometry D f hf v) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (translateLp D 2 z v) hf,
    ae_comp hf (coeFn_translateLp D 2 z v),
    coeFn_translateLp D 2 (e z) (symmetryIsometry D f hf v),
    ae_comp (measurePreserving_augTranslate D (e z))
      (Lp.coeFn_compMeasurePreserving v hf)] with a h₁ h₂ h₃ h₄
  change (Lp.compMeasurePreserving f hf (translateLp D 2 z v) : Ω → ℂ) a = _
  rw [h₁]
  simp only [Function.comp_def]
  rw [h₂, h₃]
  change _ = (Lp.compMeasurePreserving f hf v : Ω → ℂ) (augTranslate (e z) a)
  rw [h₄]
  simp only [Function.comp_def]
  rw [hcov]

/-- Commutation with the massive inverse follows from both exact inverse
identities; no operator spectral approximation is involved. -/
theorem symmetry_walkResolvent_comm (D : StationaryModel)
    (U : phaseH D →ₗᵢ[ℂ] phaseH D)
    (hU : ∀ v, U (phaseDirichlet D 2 v) = phaseDirichlet D 2 (U v))
    {μ : ℝ} (hμ : 0 < μ) (v : phaseH D) :
    U (walkResolvent D 2 μ v) = walkResolvent D 2 μ (U v) := by
  have hmass (x : phaseH D) :
      U (phaseMassiveOperator D 2 μ x) = phaseMassiveOperator D 2 μ (U x) := by
    simp only [phaseMassiveOperator,add_apply,smul_apply,ContinuousLinearMap.id_apply,
      map_add,map_smul,hU]
  have he : phaseMassiveOperator D 2 μ (U (walkResolvent D 2 μ v)) = U v := by
    rw [← hmass,phaseMassiveOperator_walkResolvent_apply D 2 hμ]
  have h := congrArg (fun x => walkResolvent D 2 μ x) he
  simpa only [walkResolvent_phaseMassiveOperator_apply D 2 hμ] using h

/-- The two diagonal energies coincide if the actual symmetry exchanges
the two source functions. -/
theorem massive_diagonal_energy_eq (D : StationaryModel)
    (U : phaseH D →ₗᵢ[ℂ] phaseH D)
    (hU : ∀ v, U (phaseDirichlet D 2 v) = phaseDirichlet D 2 (U v))
    (f g : phaseH D) (hfg : U f = g) {μ : ℝ} (hμ : 0 < μ) :
    ⟪f, walkResolvent D 2 μ f⟫_ℂ = ⟪g, walkResolvent D 2 μ g⟫_ℂ := by
  calc
    _ = ⟪U f, U (walkResolvent D 2 μ f)⟫_ℂ := (U.inner_map_map _ _).symm
    _ = _ := by rw [symmetry_walkResolvent_comm D U hU hμ,hfg]

/-- The mixed energy is zero when the reflection transports the sources
by the same translation and opposite signs. -/
theorem massive_mixed_energy_eq_zero (D : StationaryModel)
    (U : phaseH D →ₗᵢ[ℂ] phaseH D)
    (hU : ∀ v, U (phaseDirichlet D 2 v) = phaseDirichlet D 2 (U v))
    (f g : phaseH D) (z : Lattice)
    (hf : U f = translateLp D 2 z f) (hg : U g = -translateLp D 2 z g)
    {μ : ℝ} (hμ : 0 < μ) :
    ⟪f, walkResolvent D 2 μ g⟫_ℂ = 0 := by
  have hcomm : walkResolvent D 2 μ (translateLp D 2 z g) =
      translateLp D 2 z (walkResolvent D 2 μ g) := by
    exact congrArg (fun L : phaseH D →L[ℂ] phaseH D => L g)
      (convolutionOperator_comp_translate_comm D 2 z
        (summable_complexWalkKernel hμ))
  have he : ⟪f, walkResolvent D 2 μ g⟫_ℂ =
      -⟪f, walkResolvent D 2 μ g⟫_ℂ := by
    calc
      _ = ⟪U f, U (walkResolvent D 2 μ g)⟫_ℂ := (U.inner_map_map _ _).symm
      _ = _ := by
        rw [symmetry_walkResolvent_comm D U hU hμ,hf,hg,map_neg,hcomm,
          inner_neg_right,(translateLp D 2 z).inner_map_map]
  linear_combination he / 2

/-- The half-rate Dirichlet operator is invariant under a permutation
of the two axes. -/
theorem transpose_dirichlet (D : StationaryModel)
    (U : phaseH D →ₗᵢ[ℂ] phaseH D)
    (hU : ∀ z v, U (translateLp D 2 z v) = translateLp D 2 (swapPoint z) (U v))
    (v : phaseH D) :
    U (phaseDirichlet D 2 v) = phaseDirichlet D 2 (U v) := by
  simp only [phaseDirichlet,sub_apply,smul_apply,ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap,map_sub,map_smul,hU]
  rw [show swapPoint (step 0) = step 1 by rfl,
    show swapPoint (step 1) = step 0 by rfl,
    show swapPoint (-step 0) = -step 1 by rfl,
    show swapPoint (-step 1) = -step 0 by rfl]
  abel

theorem reflect_dirichlet (D : StationaryModel)
    (U : phaseH D →ₗᵢ[ℂ] phaseH D)
    (hU : ∀ z v, U (translateLp D 2 z v) = translateLp D 2 (reflectPoint z) (U v))
    (v : phaseH D) :
    U (phaseDirichlet D 2 v) = phaseDirichlet D 2 (U v) := by
  simp only [phaseDirichlet,sub_apply,smul_apply,ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap,map_sub,map_smul,hU]
  rw [show reflectPoint (step 0) = -step 0 by decide,
    show reflectPoint (step 1) = step 1 by decide,
    show reflectPoint (-step 0) = step 0 by decide,
    show reflectPoint (-step 1) = -step 1 by decide]
  abel

/-- For the oriented stream, transposition changes the sign of ψ and
interchanges the two physical source functions. -/
theorem transpose_forcing (D : StationaryModel)
    (U : phaseH D →ₗᵢ[ℂ] phaseH D)
    (hU : ∀ z v, U (translateLp D 2 z v) = translateLp D 2 (swapPoint z) (U v))
    (ψ : phaseH D) (hψ : U ψ = -ψ) :
    U (phaseForcingOne D 2 ψ) = phaseForcingTwo D 2 ψ ∧
      U (phaseForcingTwo D 2 ψ) = phaseForcingOne D 2 ψ := by
  constructor <;>
    simp only [phaseForcingOne,phaseForcingTwo,add_apply,sub_apply,
      ContinuousLinearMap.id_apply,LinearIsometry.coe_toContinuousLinearMap,
      map_add,map_sub,hU,hψ,map_neg] <;>
    rw [show swapPoint (-step 0) = -step 1 by rfl,
      show swapPoint (-step 1) = -step 0 by rfl,
      show swapPoint (-(step 0 + step 1)) = -(step 0 + step 1) by rfl] <;> abel

/-- Reflection fixes ψ and introduces exactly one common translation
and one opposite source sign. -/
theorem reflect_forcing (D : StationaryModel)
    (U : phaseH D →ₗᵢ[ℂ] phaseH D)
    (hU : ∀ z v, U (translateLp D 2 z v) = translateLp D 2 (reflectPoint z) (U v))
    (ψ : phaseH D) (hψ : U ψ = ψ) :
    U (phaseForcingOne D 2 ψ) = translateLp D 2 (step 0) (phaseForcingOne D 2 ψ) ∧
      U (phaseForcingTwo D 2 ψ) = -translateLp D 2 (step 0) (phaseForcingTwo D 2 ψ) := by
  constructor <;>
    simp only [phaseForcingOne,phaseForcingTwo,add_apply,sub_apply,
      ContinuousLinearMap.id_apply,LinearIsometry.coe_toContinuousLinearMap,
      map_add,map_sub,hU,hψ,← translateLp_add] <;>
    rw [show reflectPoint (-step 0) = step 0 by decide,
      show reflectPoint (-step 1) = -step 1 by decide,
      show reflectPoint (-(step 0 + step 1)) = step 0 - step 1 by decide,
      show -step 0 + step 0 = (0 : Lattice) by abel,
      translateLp_zero,
      show -step 1 + step 0 = step 0 - step 1 by abel,
      show -(step 0 + step 1) + step 0 = -step 1 by abel] <;> abel

/-- Mixed projection energy is the limit of the mixed massive dual energy. -/
theorem tendsto_projectionCrossEnergy
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (A : H →L[ℂ] V) (u : ℕ → H) (Y Z : V)
    (hfit : Tendsto (fun n => A (u n)) atTop
      (𝓝 (A.range.topologicalClosure.starProjection Z))) :
    Tendsto (fun n => ⟪A.adjoint Y, u n⟫_ℂ) atTop
      (𝓝 ⟪A.range.topologicalClosure.starProjection Y,
        A.range.topologicalClosure.starProjection Z⟫_ℂ) := by
  let K := A.range.topologicalClosure
  have horth : ⟪Y-K.starProjection Y,K.starProjection Z⟫_ℂ = 0 :=
    K.starProjection_inner_eq_zero Y _ (K.starProjection_apply_mem Z)
  rw [inner_sub_left,sub_eq_zero] at horth
  have h := (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => Y) atTop (𝓝 Y)).inner (𝕜 := ℂ) hfit
  rw [horth] at h
  simpa only [ContinuousLinearMap.adjoint_inner_left] using h

/-- Passing the massive diagonal and mixed equalities to the strong
projection limit proves the two square-symmetry identities in celmult. -/
theorem projection_energy_symmetry (D : StationaryModel) (ψ : phaseH D)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (hdiag : ∀ μ > 0, ⟪phaseForcingOne D 2 ψ,
        walkResolvent D 2 μ (phaseForcingOne D 2 ψ)⟫_ℂ =
      ⟪phaseForcingTwo D 2 ψ, walkResolvent D 2 μ (phaseForcingTwo D 2 ψ)⟫_ℂ)
    (hmix : ∀ μ > 0, ⟪phaseForcingOne D 2 ψ,
      walkResolvent D 2 μ (phaseForcingTwo D 2 ψ)⟫_ℂ = 0) :
    let K := (forwardGradient D).range.topologicalClosure
    let b₁ := K.starProjection (streamCurrentOne D ψ)
    let b₂ := K.starProjection (streamCurrentTwo D ψ)
    ‖b₁‖ ^ 2 = ‖b₂‖ ^ 2 ∧ ⟪b₁,b₂⟫_ℂ = 0 := by
  dsimp only
  have h₁ := tendsto_projectionEnergy_of_tendsto_fittedValue
    (forwardGradient D) (fun n => streamCorrectorOne D 2 (m n) ψ)
    (streamCurrentOne D ψ) (tendsto_forwardGradient_streamCorrectorOne D m hm hm0 ψ)
  have h₂ := tendsto_projectionEnergy_of_tendsto_fittedValue
    (forwardGradient D) (fun n => streamCorrectorTwo D 2 (m n) ψ)
    (streamCurrentTwo D ψ) (tendsto_forwardGradient_streamCorrectorTwo D m hm hm0 ψ)
  have h₃ := tendsto_projectionCrossEnergy
    (forwardGradient D) (fun n => streamCorrectorTwo D 2 (m n) ψ)
    (streamCurrentOne D ψ) (streamCurrentTwo D ψ)
    (tendsto_forwardGradient_streamCorrectorTwo D m hm hm0 ψ)
  simp only [adjoint_forwardGradient_streamCurrentOne,adjoint_forwardGradient_streamCurrentTwo,
    streamCorrectorOne,streamCorrectorTwo,ContinuousLinearMap.comp_apply] at h₁ h₂ h₃
  constructor
  · apply tendsto_nhds_unique h₁
    exact h₂.congr' (Eventually.of_forall fun n => congrArg re (hdiag (m n) (hm n)).symm)
  · apply tendsto_nhds_unique h₃
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)).congr'
      (Eventually.of_forall fun n => (hmix (m n) (hm n)).symm)

/-- On the phase product, swapping axes and reversing the horizontal axis
preserve the phase increment. -/
lemma phaseIncrement_swap (z : Lattice) :
    phaseIncrement (swapPoint z) = phaseIncrement z := by
  rcases z with ⟨a,b⟩
  exact add_comm _ _

lemma phaseIncrement_reflect (z : Lattice) :
    phaseIncrement (reflectPoint z) = phaseIncrement z := by
  rcases z with ⟨a,b⟩
  have h (c : Phase) : -c = c := by
    rcases phase_eq_zero_or_one c with h | h <;> simp [h]
  simp only [phaseIncrement,reflectPoint,Int.cast_neg,h]

/-- The augmented actions, including the checkerboard phase, intertwine
with the actual environment involutions. -/
theorem transpose_augTranslate (z : Lattice) (a : Ω) :
    augTranslate z (Prod.map transposeEnvironment (id : Phase → Phase) a) =
      Prod.map transposeEnvironment (id : Phase → Phase) (augTranslate (swapPoint z) a) := by
  apply Prod.ext
  · exact SquareIce.Analysis.AxisInterchange.translate_transpose z a.1
  · change phaseIncrement z + a.2 = phaseIncrement (swapPoint z) + a.2
    rw [phaseIncrement_swap]

theorem reflect_augTranslate (z : Lattice) (a : Ω) :
    augTranslate z (Prod.map reflectEnvironment (id : Phase → Phase) a) =
      Prod.map reflectEnvironment (id : Phase → Phase) (augTranslate (reflectPoint z) a) := by
  apply Prod.ext
  · change translate z (reflectEnvironment a.1) =
      reflectEnvironment (translate (reflectPoint z) a.1)
    rw [reflectEnvironment_translate,reflectPoint_involutive]
  · change phaseIncrement z + a.2 = phaseIncrement (reflectPoint z) + a.2
    rw [phaseIncrement_reflect]

/-- The actual averaged stream is odd for oriented transposition. -/
theorem symmetryIsometry_transpose_regularizedCutoff (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hs : ∀ j ∈ I, (s j).image swapPoint = s j)
    (hη : ∀ j ∈ I, ∀ z ∈ s j, η j (swapPoint z) = η j z) :
    let V := regularizedCutoff D hfinite I s η
    symmetryIsometry D (Prod.map transposeEnvironment (id : Phase → Phase))
      (htrans.prod (MeasurePreserving.id phaseLaw)) V = -V := by
  dsimp only
  let V := regularizedCutoff D hfinite I s η
  let f := Prod.map transposeEnvironment (id : Phase → Phase)
  have hf : MeasurePreserving f (law D) (law D) :=
    htrans.prod (MeasurePreserving.id phaseLaw)
  have hrep : (V : Ω → ℂ) =ᵐ[law D]
      fun a => (regularizedPhaseAt D hfinite I s η 0 a : ℂ) := by
    simpa only [translateLp_zero] using
      coeFn_translate_regularizedCutoff D hfinite I s η 0
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving V hf,ae_comp hf hrep,
    hrep,Lp.coeFn_neg V] with a h₁ h₂ h₃ h₄
  change (Lp.compMeasurePreserving f hf V : Ω → ℂ) a = (-V) a
  rw [h₁]
  simp only [Function.comp_def]
  rw [h₂, h₄, Pi.neg_apply, h₃]
  change ((regularizedPhaseAt D hfinite I s η 0
    (transposeEnvironment a.1,a.2) : ℝ) : ℂ) = _
  rw [regularizedPhaseAt_transpose D hfinite I s η htrans hs hη,
    show swapPoint (0 : Lattice) = 0 by rfl,Complex.ofReal_neg]

/-- The actual averaged stream is even for the vertical-axis reflection. -/
theorem symmetryIsometry_reflect_regularizedCutoff (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (hs : ∀ j ∈ I, (s j).image reflectPoint = s j)
    (hη : ∀ j ∈ I, ∀ z ∈ s j, η j (reflectPoint z) = η j z) :
    let V := regularizedCutoff D hfinite I s η
    symmetryIsometry D (Prod.map reflectEnvironment (id : Phase → Phase))
      (hreflect.prod (MeasurePreserving.id phaseLaw)) V = V := by
  dsimp only
  let V := regularizedCutoff D hfinite I s η
  let f := Prod.map reflectEnvironment (id : Phase → Phase)
  have hf : MeasurePreserving f (law D) (law D) :=
    hreflect.prod (MeasurePreserving.id phaseLaw)
  have hrep : (V : Ω → ℂ) =ᵐ[law D]
      fun a => (regularizedPhaseAt D hfinite I s η 0 a : ℂ) := by
    simpa only [translateLp_zero] using
      coeFn_translate_regularizedCutoff D hfinite I s η 0
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving V hf,ae_comp hf hrep,hrep] with a h₁ h₂ h₃
  change (Lp.compMeasurePreserving f hf V : Ω → ℂ) a = V a
  rw [h₁]
  simp only [Function.comp_def]
  rw [h₂, h₃]
  change ((regularizedPhaseAt D hfinite I s η 0
    (reflectEnvironment a.1,a.2) : ℝ) : ℂ) = _
  rw [regularizedPhaseAt_reflect D hfinite I s η hreflect hs hη,reflectPoint_zero]

/-- Square symmetry for the actual regularized stream, including its
projected fields, at every sequence of positive masses tending to zero.
Only the measure-preserving symmetries and finite-weight invariance
remain as explicit geometric hypotheses. -/
theorem regularizedCutoff_projection_energy_symmetry (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (hst : ∀ j ∈ I, (s j).image swapPoint = s j)
    (hsr : ∀ j ∈ I, (s j).image reflectPoint = s j)
    (hηt : ∀ j ∈ I, ∀ z ∈ s j, η j (swapPoint z) = η j z)
    (hηr : ∀ j ∈ I, ∀ z ∈ s j, η j (reflectPoint z) = η j z)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0)) :
    let ψ := regularizedCutoff D hfinite I s η
    let K := (forwardGradient D).range.topologicalClosure
    let b₁ := K.starProjection (streamCurrentOne D ψ)
    let b₂ := K.starProjection (streamCurrentTwo D ψ)
    ‖b₁‖ ^ 2 = ‖b₂‖ ^ 2 ∧ ⟪b₁,b₂⟫_ℂ = 0 := by
  dsimp only
  let ψ := regularizedCutoff D hfinite I s η
  let Ut := symmetryIsometry D (Prod.map transposeEnvironment (id : Phase → Phase))
    (htrans.prod (MeasurePreserving.id phaseLaw))
  let Ur := symmetryIsometry D (Prod.map reflectEnvironment (id : Phase → Phase))
    (hreflect.prod (MeasurePreserving.id phaseLaw))
  have ht : ∀ z v, Ut (translateLp D 2 z v) = translateLp D 2 (swapPoint z) (Ut v) :=
    symmetryIsometry_translate D _ _ swapPoint transpose_augTranslate
  have hr : ∀ z v, Ur (translateLp D 2 z v) = translateLp D 2 (reflectPoint z) (Ur v) :=
    symmetryIsometry_translate D _ _ reflectPoint reflect_augTranslate
  have htψ : Ut ψ = -ψ :=
    symmetryIsometry_transpose_regularizedCutoff D hfinite I s η htrans hst hηt
  have hrψ : Ur ψ = ψ :=
    symmetryIsometry_reflect_regularizedCutoff D hfinite I s η hreflect hsr hηr
  obtain ⟨ht₁,_ht₂⟩ := transpose_forcing D Ut ht ψ htψ
  obtain ⟨hr₁,hr₂⟩ := reflect_forcing D Ur hr ψ hrψ
  apply projection_energy_symmetry D ψ m hm hm0
  · intro μ hμ
    exact massive_diagonal_energy_eq D Ut (transpose_dirichlet D Ut ht) _ _ ht₁ hμ
  · intro μ hμ
    exact massive_mixed_energy_eq_zero D Ur (reflect_dirichlet D Ur hr) _ _
      (step 0) hr₁ hr₂ hμ

end

end SquareIce.Analysis.O2ProjectionSymmetry
