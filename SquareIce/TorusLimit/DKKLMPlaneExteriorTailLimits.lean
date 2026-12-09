import SquareIce.TorusLimit.DKKLMPlaneCrossingLimits
import SquareIce.TorusLimit.DKKLMPlaneEvenSpinFiniteEnergy

set_option autoImplicit false

/-!
# Conditional bounds pass to the full-plane spin law

We first pass a division-free upper bound tested on finite exterior spin
cylinders to the common spin limit. Using finite-measure approximation, we
extend it to the entire exterior even-spin sigma-field.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client

open InfiniteVolume Entropy M7

noncomputable section

/-- An eventual upper bound on a clopen event against every finite exterior
spin observation on the zero-winding law extends to all exterior events on
the full-plane law. The bound also covers exterior events of zero mass. -/
theorem measureReal_inter_le_mul_exterior_of_eventually_zeroWinding
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (S : Finset Lattice) {A : Set PlaneSpinState} (hA : IsClopen A)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (hbound : ∀ (I : Finset {v : Lattice // EvenFace v ∧ v ∉ S}) (F : Set (I → Bool)),
      let B := exteriorEvenSpinField S ⁻¹' cylinder I F
      ∀ᶠ k in atTop,
        let μ := (zeroWindingPMF (2 * (k + 1)) 1 le_rfl).toMeasure
        μ.real (zeroWindingPlaneOfState ⁻¹' (B ∩ A)) ≤
          q * μ.real (zeroWindingPlaneOfState ⁻¹' B))
    {E : Set ({v : Lattice // EvenFace v ∧ v ∉ S} → Bool)} (hE : MeasurableSet E) :
    let μ : Measure PlaneSpinState := planeSpinLaw H.law
    let B := exteriorEvenSpinField S ⁻¹' E
    μ.real (B ∩ A) ≤ q * μ.real B := by
  let μ : Measure PlaneSpinState := planeSpinLaw H.law
  let B := exteriorEvenSpinField S ⁻¹' E
  have hsum (C : Set PlaneSpinState) : μ.real (C ∩ A) + μ.real (C ∩ Aᶜ) = μ.real C := by
    rw [← sdiff_eq, measureReal_inter_add_sdiff hA.1.measurableSet]
  have hlower : (1 - q) * μ.real B ≤ μ.real (B ∩ Aᶜ) := by
    refine mul_measureReal_exterior_le_inter_of_cylinders μ S hA.1.measurableSet.compl
      (sub_nonneg.mpr hq₁) (by linarith) ?_ hE
    intro I F
    let C := exteriorEvenSpinField S ⁻¹' cylinder I F
    have hC : IsClopen C := by
      apply (isClopen_discrete F).preimage
      exact continuous_pi fun v => continuous_planeSpin v.1.1
    have hlimit : μ.real (C ∩ A) ≤ q * μ.real C :=
      le_of_tendsto_of_tendsto
        (tendsto_zeroWinding_auxiliary_event H U (hC.inter hA))
        ((tendsto_zeroWinding_auxiliary_event H U hC).const_mul q)
        (hbound I F)
    linarith [hsum C]
  linarith [hsum B]

end

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
