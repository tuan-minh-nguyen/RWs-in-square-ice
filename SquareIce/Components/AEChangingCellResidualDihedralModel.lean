/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEFourfoldMeanCellAssembly
import SquareIce.Components.AEChangingCellResidualDirectDefect

/-!
# Stationary dihedral/reversal augmentation

The existing `dihedralAverage` and `reversalAverage` are explicit measures.
Here they are packaged as a stationary model.  Translation stationarity is
proved from the original model; no transpose invariance is attributed to the
original law.  The all-odd finite-component field is transported separately
through the same explicit augmentation.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEChangingCellResidual.DihedralModel

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.PhaseAugmented
open SquareIce.CelisoReflection
open SquareIce.CelisoTranspose
open SquareIce.CelisoTranspose.DihedralObservable
open SquareIce.CelisoTranspose.BandResponse
open SquareIce.CelisoDuality.AEFourfoldMeanCell
open TorusLimit

noncomputable section

private lemma translate_reflect (z : Lattice) (ω : Environment) :
    translate z (reflectEnvironment ω) =
      reflectEnvironment (translate (reflectPoint z) ω) := by
  simpa using (reflectEnvironment_translate (reflectPoint z) ω).symm

private lemma translate_transpose (z : Lattice) (ω : Environment) :
    translate z (transposeEnvironment ω) =
      transposeEnvironment (translate (swapPoint z) ω) := by
  simpa using (transposeEnvironment_translate (swapPoint z) ω).symm

private lemma map_translate_push_of_commute {μ : Measure Environment}
    {f : Environment → Environment} (hf : Measurable f) (z z' : Lattice)
    (hcomm : ∀ ω, translate z (f ω) = f (translate z' ω))
    (hz' : Measure.map (translate z') μ = μ) :
    Measure.map (translate z) (Measure.map f μ) = Measure.map f μ := by
  rw [Measure.map_map (measurable_translate z) hf]
  simp only [Function.comp_def, hcomm]
  change Measure.map (f ∘ translate z') μ = _
  rw [← Measure.map_map hf (measurable_translate z'), hz']

private lemma map_translate_dihedralAverage (D : StationaryModel) (z : Lattice) :
    Measure.map (translate z) (dihedralAverage D.π) = dihedralAverage D.π := by
  let R := reflectEnvironment
  let T := transposeEnvironment
  have hR : ∀ y ω, translate y (R ω) = R (translate (reflectPoint y) ω) := by
    intro y ω
    exact translate_reflect y ω
  have hT : ∀ y ω, translate y (T ω) = T (translate (swapPoint y) ω) := by
    intro y ω
    exact translate_transpose y ω
  have hRT : ∀ ω, translate z ((R ∘ T) ω) =
      (R ∘ T) (translate (swapPoint (reflectPoint z)) ω) := by
    intro ω
    simp only [Function.comp_apply, hR, hT]
  have hTR : ∀ ω, translate z ((T ∘ R) ω) =
      (T ∘ R) (translate (reflectPoint (swapPoint z)) ω) := by
    intro ω
    simp only [Function.comp_apply, hR, hT]
  have hRTR : ∀ ω, translate z (((R ∘ T) ∘ R) ω) =
      ((R ∘ T) ∘ R) (translate (reflectPoint (swapPoint (reflectPoint z))) ω) := by
    intro ω
    simp only [Function.comp_apply, hR, hT]
  have hTRT : ∀ ω, translate z (((T ∘ R) ∘ T) ω) =
      ((T ∘ R) ∘ T) (translate (swapPoint (reflectPoint (swapPoint z))) ω) := by
    intro ω
    simp only [Function.comp_apply, hR, hT]
  have hRTRT : ∀ ω, translate z ((((R ∘ T) ∘ R) ∘ T) ω) =
      (((R ∘ T) ∘ R) ∘ T)
        (translate (swapPoint (reflectPoint (swapPoint (reflectPoint z)))) ω) := by
    intro ω
    simp only [Function.comp_apply, hR, hT]
  have h0 := (D.stationary z).map_eq
  have hRp := map_translate_push_of_commute measurable_reflectEnvironment z
    (reflectPoint z) (hR z) (D.stationary (reflectPoint z)).map_eq
  have hTp := map_translate_push_of_commute measurable_transposeEnvironment z
    (swapPoint z) (hT z) (D.stationary (swapPoint z)).map_eq
  have hRTp := map_translate_push_of_commute
    (measurable_reflectEnvironment.comp measurable_transposeEnvironment) z
    (swapPoint (reflectPoint z)) hRT
    (D.stationary (swapPoint (reflectPoint z))).map_eq
  have hTRp := map_translate_push_of_commute
    (measurable_transposeEnvironment.comp measurable_reflectEnvironment) z
    (reflectPoint (swapPoint z)) hTR
    (D.stationary (reflectPoint (swapPoint z))).map_eq
  have hRTRp := map_translate_push_of_commute
    ((measurable_reflectEnvironment.comp measurable_transposeEnvironment).comp
      measurable_reflectEnvironment) z
    (reflectPoint (swapPoint (reflectPoint z))) hRTR
    (D.stationary (reflectPoint (swapPoint (reflectPoint z)))).map_eq
  have hTRTp := map_translate_push_of_commute
    ((measurable_transposeEnvironment.comp measurable_reflectEnvironment).comp
      measurable_transposeEnvironment) z
    (swapPoint (reflectPoint (swapPoint z))) hTRT
    (D.stationary (swapPoint (reflectPoint (swapPoint z)))).map_eq
  have hRTRTp := map_translate_push_of_commute
    (((measurable_reflectEnvironment.comp measurable_transposeEnvironment).comp
      measurable_reflectEnvironment).comp measurable_transposeEnvironment) z
    (swapPoint (reflectPoint (swapPoint (reflectPoint z)))) hRTRT
    (D.stationary (swapPoint (reflectPoint (swapPoint (reflectPoint z))))).map_eq
  unfold dihedralAverage
  rw [Measure.map_smul]
  congr 1
  simp only [Measure.map_add _ _ (measurable_translate z)]
  rw [h0, hRp, hTp, hRTp, hTRp, hRTRp, hTRTp, hRTRTp]

private lemma map_translate_reversalAverage_dihedral
    (D : StationaryModel) (z : Lattice) :
    Measure.map (translate z) (reversalAverage (dihedralAverage D.π)) =
      reversalAverage (dihedralAverage D.π) := by
  unfold reversalAverage
  rw [Measure.map_smul]
  congr 1
  rw [Measure.map_add _ _ (measurable_translate z), map_translate_dihedralAverage]
  rw [Measure.map_map (measurable_translate z) InfiniteVolume.measurable_reverse]
  simp only [Function.comp_def]
  simp only [show ∀ ω : Environment, translate z (SquareIce.reverse ω) =
    SquareIce.reverse (translate z ω) from fun _ => rfl]
  change _ + Measure.map (SquareIce.reverse ∘ translate z) (dihedralAverage D.π) = _
  rw [← Measure.map_map InfiniteVolume.measurable_reverse (measurable_translate z),
    map_translate_dihedralAverage]

/-- The explicit dihedral-and-reversal average of a stationary model, again
as a stationary model on the original environment carrier. -/
noncomputable def model (D : StationaryModel) : StationaryModel where
  π := reversalAverage (dihedralAverage D.π)
  probability := inferInstance
  stationary z := ⟨measurable_translate z, map_translate_reversalAverage_dihedral D z⟩

@[simp] theorem model_pi (D : StationaryModel) :
    (model D).π = reversalAverage (dihedralAverage D.π) := rfl

/-- All odd faces have finite complementary components almost everywhere. -/
private def AllOddFinite (μ : Measure Environment) : Prop :=
  ∀ i : OddFaceIndex, ∀ᵐ ω ∂μ, FiniteComponentAt i.1 ω

private lemma allOddFinite_add {μ η : Measure Environment}
    (hμ : AllOddFinite μ) (hη : AllOddFinite η) : AllOddFinite (μ + η) := by
  intro i
  exact ae_add_measure_iff.mpr ⟨hμ i, hη i⟩

private lemma allOddFinite_smul {μ : Measure Environment}
    (hμ : AllOddFinite μ) (c : ℝ≥0∞) : AllOddFinite (c • μ) := by
  intro i
  exact Measure.ae_smul_measure (hμ i) c

private lemma allOddFinite_map_reflect {μ : Measure Environment}
    (hμ : AllOddFinite μ) : AllOddFinite (Measure.map reflectEnvironment μ) := by
  intro i
  rw [ae_map_iff measurable_reflectEnvironment.aemeasurable
    (measurableSet_finiteComponentAt i.1)]
  have hi := hμ ⟨reflectPoint i.1, (oddFace_reflectPoint i.1).2 i.2⟩
  filter_upwards [hi] with ω hω
  change (complementComponent (normalizedHeight ω) (reflectPoint i.1)).Finite at hω
  change (complementComponent (normalizedHeight (reflectEnvironment ω)) i.1).Finite
  have hf := (finite_complementComponent_reflectEnvironment ω (reflectPoint i.1)).mpr hω
  simpa only [reflectPoint_involutive] using hf

private lemma allOddFinite_map_transpose {μ : Measure Environment}
    (hμ : AllOddFinite μ) : AllOddFinite (Measure.map transposeEnvironment μ) := by
  intro i
  rw [ae_map_iff measurable_transposeEnvironment.aemeasurable
    (measurableSet_finiteComponentAt i.1)]
  have hi := hμ ⟨swapPoint i.1, (oddFace_swapPoint i.1).2 i.2⟩
  filter_upwards [hi] with ω hω
  change (complementComponent (normalizedHeight ω) (swapPoint i.1)).Finite at hω
  change (complementComponent (normalizedHeight (transposeEnvironment ω)) i.1).Finite
  have hf := (finite_complementComponent_transposeEnvironment ω (swapPoint i.1)).mpr hω
  simpa only [swapPoint_involutive] using hf

private lemma allOddFinite_map_reverse {μ : Measure Environment}
    (hμ : AllOddFinite μ) : AllOddFinite (Measure.map SquareIce.reverse μ) := by
  intro i
  rw [ae_map_iff InfiniteVolume.measurable_reverse.aemeasurable
    (measurableSet_finiteComponentAt i.1)]
  filter_upwards [hμ i] with ω hω
  exact (finiteComponentAt_reverse_iff i.1 ω).mpr hω

private lemma allOddFinite_map_comp {μ : Measure Environment}
    {f g : Environment → Environment} (hf : Measurable f) (hg : Measurable g)
    (h : AllOddFinite (Measure.map f (Measure.map g μ))) :
    AllOddFinite (Measure.map (f ∘ g) μ) := by
  simpa only [Measure.map_map hf hg] using h

private lemma allOddFinite_dihedralAverage {μ : Measure Environment}
    (hμ : AllOddFinite μ) : AllOddFinite (dihedralAverage μ) := by
  let R := reflectEnvironment
  let T := transposeEnvironment
  have h0 := hμ
  have hR := allOddFinite_map_reflect hμ
  have hT := allOddFinite_map_transpose hμ
  have hRT : AllOddFinite (Measure.map (R ∘ T) μ) :=
    allOddFinite_map_comp measurable_reflectEnvironment measurable_transposeEnvironment
      (allOddFinite_map_reflect hT)
  have hTR : AllOddFinite (Measure.map (T ∘ R) μ) :=
    allOddFinite_map_comp measurable_transposeEnvironment measurable_reflectEnvironment
      (allOddFinite_map_transpose hR)
  have hRTR : AllOddFinite (Measure.map ((R ∘ T) ∘ R) μ) := by
    apply allOddFinite_map_comp
      (measurable_reflectEnvironment.comp measurable_transposeEnvironment)
      measurable_reflectEnvironment
    apply allOddFinite_map_comp measurable_reflectEnvironment measurable_transposeEnvironment
    exact allOddFinite_map_reflect (allOddFinite_map_transpose hR)
  have hTRT : AllOddFinite (Measure.map ((T ∘ R) ∘ T) μ) := by
    apply allOddFinite_map_comp
      (measurable_transposeEnvironment.comp measurable_reflectEnvironment)
      measurable_transposeEnvironment
    apply allOddFinite_map_comp measurable_transposeEnvironment measurable_reflectEnvironment
    exact allOddFinite_map_transpose (allOddFinite_map_reflect hT)
  have hRTRT : AllOddFinite (Measure.map (((R ∘ T) ∘ R) ∘ T) μ) := by
    apply allOddFinite_map_comp
      ((measurable_reflectEnvironment.comp measurable_transposeEnvironment).comp
        measurable_reflectEnvironment) measurable_transposeEnvironment
    apply allOddFinite_map_comp
      (measurable_reflectEnvironment.comp measurable_transposeEnvironment)
      measurable_reflectEnvironment
    apply allOddFinite_map_comp measurable_reflectEnvironment measurable_transposeEnvironment
    exact allOddFinite_map_reflect (allOddFinite_map_transpose
      (allOddFinite_map_reflect hT))
  have hsum : AllOddFinite
      (μ + Measure.map R μ + Measure.map T μ + Measure.map (R ∘ T) μ +
        Measure.map (T ∘ R) μ + Measure.map ((R ∘ T) ∘ R) μ +
        Measure.map ((T ∘ R) ∘ T) μ + Measure.map (((R ∘ T) ∘ R) ∘ T) μ) :=
    allOddFinite_add (allOddFinite_add (allOddFinite_add (allOddFinite_add
      (allOddFinite_add (allOddFinite_add (allOddFinite_add h0 hR) hT) hRT) hTR)
      hRTR) hTRT) hRTRT
  exact allOddFinite_smul hsum (8 : ℝ≥0∞)⁻¹

/-- The all-odd finite-component premise survives the explicit augmentation. -/
theorem allOddFinite_model {D : StationaryModel}
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) :
    ∀ i : OddFaceIndex, ∀ᵐ ω ∂(model D).π, FiniteComponentAt i.1 ω := by
  have hd := allOddFinite_dihedralAverage hfinite
  unfold model
  exact allOddFinite_smul
    (allOddFinite_add hd (allOddFinite_map_reverse hd)) (2 : ℝ≥0∞)⁻¹

end
end SquareIce.CelisoDuality.AEChangingCellResidual.DihedralModel
