import SquareIce.Components.NativeBoundedComponentDLR
import SquareIce.Components.NonSingletonActualComponentSigns

/-!
# Clients of the native bounded-component DLR transport

The integral client proves the actual odd-spin observable integrable and then
uses only flip invariance of the supplied law. The geometric client is the
existing four-point physical component: two distinct marked faces reverse
together. No independence or limiting-law assertion is made.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR.Client

open NativeBoundedComponentDLR CoherentE3 CoherentConsumer E3Integrity

noncomputable section

/-- The actual odd spin, honestly extended by zero outside its bounded
component. -/
def boundedOddSpin (seed : Lattice) (ω : Environment) : ℝ :=
  if FiniteComponentAt seed ω then (oddSpin (normalizedHeight ω) seed : ℝ) else 0

/-- This literal observable is arrow-cylinder measurable. -/
theorem measurable_boundedOddSpin (seed : Lattice) : Measurable (boundedOddSpin seed) := by
  apply Measurable.ite (measurableSet_finiteComponentAt seed)
  · exact Int.cast_continuous.measurable.comp (measurable_oddSpin_normalizedHeight seed)
  · exact measurable_const

/-- The spin values give an exact unit bound. -/
theorem abs_boundedOddSpin_le_one (seed : Lattice) (ω : Environment) :
    |boundedOddSpin seed ω| ≤ 1 := by
  by_cases hC : FiniteComponentAt seed ω
  · rw [boundedOddSpin, if_pos hC]
    rcases oddSpin_eq_or (normalizedHeight ω) seed with hs | hs <;> simp [hs]
  · simp [boundedOddSpin, hC]

/-- Integrability on every selected-event restriction follows from native
measurability and the unit bound, not from a fair-sign hypothesis. -/
theorem integrable_boundedOddSpin {μ : Measure Environment} [IsFiniteMeasure μ]
    (seed : Lattice) (A : Set Environment) :
    Integrable (boundedOddSpin seed) (μ.restrict A) := by
  apply Integrable.of_bound (measurable_boundedOddSpin seed).aestronglyMeasurable 1
  filter_upwards [] with ω
  simpa only [Real.norm_eq_abs] using abs_boundedOddSpin_le_one seed ω

/-- The unit coefficient is selected-field coherent. -/
theorem oneSignCoherent_spin : OneSignCoherent (fun _ ε => ComponentSigns.spin ε) := by
  intro ω η hgeom ε
  rfl

/-- The one-sign actual observable is precisely the literal odd spin. -/
theorem oneSignActual_spin_eq_boundedOddSpin (seed : Lattice) (ω : Environment) :
    oneSignActual (fun _ ε => ComponentSigns.spin ε) seed ω = boundedOddSpin seed ω := by
  by_cases hC : FiniteComponentAt seed ω
  · rw [oneSignActual, boundedOddSpin, if_pos hC, if_pos hC]
    exact ActualBandData.spin_spinBool (oddSpin_eq_or (normalizedHeight ω) seed)
  · rw [oneSignActual, boundedOddSpin, if_neg hC, if_neg hC]

/-- Its two-point fair average vanishes, also after the zero extension. -/
theorem oneSignFair_spin_eq_zero (seed : Lattice) (ω : Environment) :
    oneSignFair (fun _ ε => ComponentSigns.spin ε) seed ω = 0 := by
  by_cases hC : FiniteComponentAt seed ω <;>
    simp [oneSignFair, hC, ComponentSigns.spin]

/-- **Native one-spin integral client.** Under only the stated invariance of
`D.π` under the actual bounded-component flip, the literal odd spin has zero
integral on every selected-geometry event. Its integrability is proved here. -/
theorem integrable_boundedOddSpin_and_integral_eq_zero {D : StationaryModel}
    (seed : Lattice) (hseed : OddFace seed)
    (hflip : MeasurePreserving (boundedComponentFlip seed hseed) D.π D.π)
    {A : Set Environment} (hA : MeasurableSet[selectedGeometrySigma] A) :
    Integrable (boundedOddSpin seed) (D.π.restrict A) ∧
      (∫ ω in A, boundedOddSpin seed ω ∂D.π) = 0 := by
  refine ⟨integrable_boundedOddSpin seed A, ?_⟩
  have hactual : Integrable
      (oneSignActual (fun _ ε => ComponentSigns.spin ε) seed) (D.π.restrict A) := by
    apply (integrable_boundedOddSpin seed A).congr
    filter_upwards [] with ω
    exact (oneSignActual_spin_eq_boundedOddSpin seed ω).symm
  obtain ⟨_, hint⟩ := integrable_oneSignFair_and_integral oneSignCoherent_spin
    hA seed hseed hflip hactual
  calc
    (∫ ω in A, boundedOddSpin seed ω ∂D.π) =
        ∫ ω in A, oneSignActual (fun _ ε => ComponentSigns.spin ε) seed ω ∂D.π := by
      apply integral_congr_ae
      filter_upwards [] with ω
      exact (oneSignActual_spin_eq_boundedOddSpin seed ω).symm
    _ = ∫ ω in A, oneSignFair (fun _ ε => ComponentSigns.spin ε) seed ω ∂D.π := hint
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [] with ω
      exact oneSignFair_spin_eq_zero seed ω

open SquareIce.FiniteOrbitExample

/-- The outer point of the existing four-point component. -/
def outerDefectFace : Lattice := (3, 0)

/-- It is genuinely another point of the same component on the defect
cylinder. -/
theorem outerDefectFace_mem_component {ω : Environment}
    (hω : ω ∈ defectCylinder) :
    outerDefectFace ∈ complementComponent (normalizedHeight ω) seed := by
  rw [complementComponent_eq_envelope_of_mem_defectCylinder hω]
  simp +decide

/-- **Non-singleton native flip client.** Both the seed and the distinct outer
point of the four-point physical component reverse their odd spins together.
This is a shared component sign, not two independent resampled bits. -/
theorem oddSpin_boundedComponentFlip_defect_pair {ω : Environment}
    (hω : ω ∈ defectCylinder) :
    oddSpin (normalizedHeight (boundedComponentFlip seed odd_seed ω)) seed =
        -oddSpin (normalizedHeight ω) seed ∧
      oddSpin (normalizedHeight (boundedComponentFlip seed odd_seed ω)) outerDefectFace =
        -oddSpin (normalizedHeight ω) outerDefectFace := by
  have hC := finiteComponent_of_mem_defectCylinder hω
  constructor
  · rw [oddSpin_boundedComponentFlip_seed, if_pos hC]
  · rw [normalizedHeight_boundedComponentFlip_of_finite seed odd_seed ω hC]
    exact oddSpin_componentFlip_of_mem (normalizedHeight_zero ω)
      (normalizedHeight_oneLipschitz ω) odd_seed hC (outerDefectFace_mem_component hω)

end

end SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR.Client
