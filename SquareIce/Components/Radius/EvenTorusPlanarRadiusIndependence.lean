import SquareIce.Components.Radius.RealPlanarRadiusIndependence
import SquareIce.Components.Radius.RealRadiusCutoffCovariance
import SquareIce.Components.Geometry.BoxedComponentFlip
import SquareIce.Components.Signs.NativeJointComponentDLR
import SquareIce.Components.CellSymmetry.RawCumulativeMeanCellDihedral

/-!
# Planar-radius independence for the square-ice limit

The torus limit preserves every bounded-component flip. Using this
invariance, we obtain the coherent sign law and then the whole-field
conditional independence.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff

open SquareIce.Components SquareIce.InfiniteVolume SquareIce.TorusLimit
open CompatibleO1 CompatibleO1.NativeBoundedComponentDLR CompatibleO1.NativeJointComponentDLR
open PhaseAugmented

noncomputable section

theorem coherentSigns_of_evenTorusLimit {D : StationaryModel}
    (hπ : Tendsto evenTorusProbability atTop
      (𝓝 (⟨D.π, inferInstance⟩ : ProbabilityMeasure Environment))) :
    CoherentConsumer.CoherentE3Input D := by
  apply coherentE3Input_of_all_native_flips D
  intro i
  unfold boundedComponentFlip FiniteComponentAt
  exact measurePreserving_componentFlip_of_evenTorusLimit hπ i.1 i.2

/-- Corollary 3.8 for the arrow law specified by the unrestricted even-torus
limit. The coherent sign law follows from preservation of bounded-component
flips under that limit. -/
theorem iCondIndepFun_cylinder_of_evenTorusLimit {D : StationaryModel}
    (hπ : Tendsto evenTorusProbability atTop
      (𝓝 (⟨D.π, inferInstance⟩ : ProbabilityMeasure Environment)))
    {ι : Type*} (I : ι → Set ℝ) (M : ι → ℕ)
    (hI : ∀ j, (fun r : ℝ => r + 2) ⁻¹' I j ⊆ Set.Iic ((M j : ℝ) + 1))
    (hIJ : Pairwise fun j k => Disjoint (I j) (I k)) :
    iCondIndepFun selectedGeometrySigma selectedGeometrySigma_le
      (fun j ω x => cylinder (I j) (RealRadiusCutoff.candidates (M j) x) x ω) D.π :=
  iCondIndepFun_cylinder (coherentSigns_of_evenTorusLimit hπ) I M hI hIJ

private lemma selectedField_reverse (ω : Environment) :
    selectedField (SquareIce.reverse ω) = selectedField ω := by
  funext u
  exact CelisoSymmetry.evenSpin_reverse ω u.2

private lemma cylinder_reverse (I : Set ℝ) (s : Finset OddFaceIndex) (x : Lattice)
    (ω : Environment) : RealRadiusCutoff.cylinder I s x (SquareIce.reverse ω) =
      -RealRadiusCutoff.cylinder I s x ω := by
  unfold RealRadiusCutoff.cylinder
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [RealRadiusCutoff.activeAt_iff_of_selectedField_eq (selectedField_reverse ω),
    RawCumulativeMeanCellDihedral.normalizedSummand_reverse]
  split_ifs <;> simp

/-- Each planar radius band has conditional mean zero under the square-ice
limit. Global reversal preserves the selected spins and changes the sign of
the band. -/
theorem ae_condExp_cylinder_eq_zero_of_evenTorusLimit {D : StationaryModel}
    (hπ : Tendsto evenTorusProbability atTop
      (𝓝 (⟨D.π, inferInstance⟩ : ProbabilityMeasure Environment)))
    (I : Set ℝ) (M : ℕ) (x : Lattice)
    (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Set.Iic ((M : ℝ) + 1)) :
    D.π[(fun ω => cylinder I (RealRadiusCutoff.candidates M x) x ω) |
      selectedGeometrySigma] =ᵐ[D.π] 0 := by
  simp_rw [cylinder_eq_dual_cylinder]
  let J := (fun r : ℝ => r + 2) ⁻¹' I
  let f := RealRadiusCutoff.value J M x
  have hrev : MeasurePreserving SquareIce.reverse D.π D.π := by
    exact measurePreserving_reverse_of_torus_cluster (φ := fun k => 2 * k + 1)
      ((hπ.congr fun k => evenTorusProbability_eq_torusProbability k))
  have hint : Integrable f D.π := by
    let field := RealRadiusCutoff.phaseField J M hI
    apply Integrable.of_bound
      (RealRadiusCutoff.measurable_cylinder J (RealRadiusCutoff.candidates M x) x).aestronglyMeasurable
      field.bound
    filter_upwards [] with ω
    change ‖RealRadiusCutoff.value J M x ω‖ ≤ field.bound
    simpa [field, RealRadiusCutoff.phaseField, RealRadiusCutoff.phaseValue, phaseAnchor] using
      field.norm_le 0 ω x
  change D.π[f | selectedGeometrySigma] =ᵐ[D.π] 0
  apply Filter.EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq selectedGeometrySigma_le hint
    (fun _ _ _ => (integrable_zero Environment ℝ D.π).integrableOn) ?_ stronglyMeasurable_const.aestronglyMeasurable
  intro A hA _
  have hAinv (ω : Environment) : SquareIce.reverse ω ∈ A ↔ ω ∈ A := by
    obtain ⟨B, _, hB⟩ := hA
    rw [← hB]
    change selectedField (SquareIce.reverse ω) ∈ B ↔ selectedField ω ∈ B
    rw [selectedField_reverse]
  have hodd (ω : Environment) : A.indicator f (reverseEquiv ω) = -A.indicator f ω := by
    change A.indicator f (SquareIce.reverse ω) = -A.indicator f ω
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, Set.indicator_of_mem ((hAinv ω).mpr hω)]
      exact cylinder_reverse J (RealRadiusCutoff.candidates M x) x ω
    · simp only [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt (hAinv ω).mp hω), neg_zero]
  have h := MeasurePreserving.integral_comp' (f := reverseEquiv) hrev (A.indicator f)
  simp_rw [hodd, integral_neg, integral_indicator (selectedGeometrySigma_le A hA)] at h
  simp only [Pi.zero_apply, integral_zero]
  linarith

/-- Corollary 3.10 for the unrestricted even-torus limit. The product of two
cutoff values at a separation larger than the cutoff has zero conditional
and unconditional mean. -/
theorem planarCutoff_mul_eq_zero_of_dist_of_evenTorusLimit {D : StationaryModel}
    (hπ : Tendsto evenTorusProbability atTop
      (𝓝 (⟨D.π, inferInstance⟩ : ProbabilityMeasure Environment)))
    {L : ℝ} (hL : 0 ≤ L) {x y : Lattice} (hxy : L < lInfinityDist x y) :
    let f := fun ω =>
      cylinder (Set.Iic L) (RealRadiusCutoff.candidates ⌊L⌋₊ x) x ω *
        cylinder (Set.Iic L) (RealRadiusCutoff.candidates ⌊L⌋₊ y) y ω
    D.π[f | selectedGeometrySigma] =ᵐ[D.π] 0 ∧ (∫ ω, f ω ∂D.π) = 0 :=
  RealRadiusCutoff.planarCutoff_mul_eq_zero_of_dist_of_coherentSigns
    (coherentSigns_of_evenTorusLimit hπ) hL hxy

end

end SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
