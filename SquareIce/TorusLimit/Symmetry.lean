import SquareIce.TorusLimit.ZeroWindingWeakLimit

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

@[simp] def swapPoint (x : ℤ × ℤ) : ℤ × ℤ := (x.2, x.1)

@[simp] lemma vertexMod_swapPoint (n : ℕ) (x : ℤ × ℤ) :
    vertexMod n (swapPoint x) = (vertexMod n x).swap := by
  simp [vertexMod, swapPoint, Prod.swap]

/-- Transposition in the full-plane ice configuration space, together with
 transposition of the two oriented arrow axes. -/
def transposeEnvironment (ω : Environment) : Environment where
  omega1 x := ω.omega2 (swapPoint x)
  omega2 x := ω.omega1 (swapPoint x)
  omega1_pm x := ω.omega2_pm _
  omega2_pm x := ω.omega1_pm _
  ice x := by
    have h := ω.ice (swapPoint x)
    dsimp [swapPoint] at h ⊢
    linarith

@[simp] lemma transposeEnvironment_transposeEnvironment (ω : Environment) :
    transposeEnvironment (transposeEnvironment ω) = ω := by
  apply Environment.ext <;> funext x <;> rfl

/-- Transpose the two oriented axes. -/
def axisSwap : Fin 2 → Fin 2 := ![1, 0]

@[simp] lemma axisSwap_axisSwap {i : Fin 2} : axisSwap (axisSwap i) = i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact Fin.eq_of_val_eq (by simp [axisSwap])

/-- The transposition acts as an involution on the actual finite state. -/
def transposeConfiguration {n : ℕ} (ω : Configuration n) : Configuration n where
  arrow x i := ω.arrow x.swap (axisSwap i)

lemma ice_transposeConfiguration {n : ℕ} (ω : Configuration n)
    (hω : IceConfiguration ω) : IceConfiguration (transposeConfiguration ω) := by
  intro x
  have h := hω x.swap
  simp only [IceAt, Fin.sum_univ_two] at h ⊢
  change
    (ω.arrow x.swap 1).value - (ω.arrow (x - Torus.step n 0).swap 1).value +
      ((ω.arrow x.swap 0).value - (ω.arrow (x - Torus.step n 1).swap 0).value) = 0
  have hx0 : (x - Torus.step n 0).swap = x.swap - Torus.step n 1 := by
    simp [Torus.step, Prod.swap]
  have hx1 : (x - Torus.step n 1).swap = x.swap - Torus.step n 0 := by
    simp [Torus.step, Prod.swap]
  rw [hx0, hx1]
  linarith

def transpose {n : ℕ} (ω : IceEnvironment n) : IceEnvironment n :=
  ⟨transposeConfiguration ω.1, ice_transposeConfiguration ω.1 ω.2⟩

def transposeEquiv (n : ℕ) : IceEnvironment n ≃ IceEnvironment n where
  toFun := transpose
  invFun := transpose
  left_inv ω := by
    apply Subtype.ext
    apply Configuration.ext
    funext x i
    simp [transpose, transposeConfiguration]
  right_inv ω := by
    apply Subtype.ext
    apply Configuration.ext
    funext x i
    simp [transpose, transposeConfiguration]

@[simp] lemma transpose_arrow {n : ℕ} (ω : IceEnvironment n)
    (x : Vertex n) (i : Fin 2) : (transpose ω).1.arrow x i =
      ω.1.arrow x.swap (axisSwap i) := rfl

@[simp] lemma periodicLift_transpose {n : ℕ} (ω : IceEnvironment n) :
    periodicLift (transpose ω) = transposeEnvironment (periodicLift ω) := by
  apply Environment.ext <;> funext x <;> rcases x with ⟨x, y⟩ <;>
    simp [periodicLift, transpose, transposeConfiguration, transposeEnvironment,
      vertexMod, axisSwap, swapPoint]

lemma transpose_translate {n : ℕ} (z : Vertex n) (ω : IceEnvironment n) :
    transpose (z +ᵥ ω) = z.swap +ᵥ transpose ω := by
  apply Subtype.ext
  apply Configuration.ext
  funext x i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

/-- Uniform finite-volume measures are transposition invariant. -/
theorem uniformMeasure_transpose (n : ℕ) [NeZero n] :
    Measure.map (transposeEquiv n) (uniformMeasure n) = uniformMeasure n :=
  uniformMeasure_map_equiv n (transposeEquiv n)

lemma measurable_transposeEnvironment : Measurable transposeEnvironment := by
  apply InfiniteVolume.measurable_toEnvironment
  intro i
  fin_cases i
  · intro x
    exact InfiniteVolume.measurable_arrow 1 (swapPoint x)
  · intro x
    exact InfiniteVolume.measurable_arrow 0 (swapPoint x)

@[continuity, fun_prop]
lemma continuous_transposeEnvironment : Continuous transposeEnvironment := by
  refine isInducing_bitField.continuous_iff.mpr ?_
  apply continuous_pi
  intro q
  rcases q with ⟨i, x⟩
  fin_cases i
  · change Continuous (fun ω : Environment =>
      bitOfInt (InfiniteVolume.arrow 1 ω (swapPoint x)))
    exact (show Continuous (bitOfInt : ℤ → Bool) from
      continuous_of_discreteTopology).comp (continuous_arrow 1 (swapPoint x))
  · change Continuous (fun ω : Environment =>
      bitOfInt (InfiniteVolume.arrow 0 ω (swapPoint x)))
    exact (show Continuous (bitOfInt : ℤ → Bool) from
      continuous_of_discreteTopology).comp (continuous_arrow 0 (swapPoint x))

theorem finiteVolumeMeasure_transpose (n : ℕ) [NeZero n] :
    Measure.map transposeEnvironment (finiteVolumeMeasure n) =
      finiteVolumeMeasure n := by
  unfold finiteVolumeMeasure
  rw [Measure.map_map measurable_transposeEnvironment (measurable_periodicLift n)]
  simp only [Function.comp_def]
  simp_rw [← periodicLift_transpose]
  calc
    Measure.map (fun ω => periodicLift (transpose ω)) (uniformMeasure n) =
        Measure.map periodicLift
          (Measure.map (transposeEquiv n) (uniformMeasure n)) := by
      rw [Measure.map_map (measurable_periodicLift n) Measurable.of_discrete]
      rfl
    _ = _ := by rw [uniformMeasure_transpose]

/-- Transposition invariance passes to any weak cluster point of the actual
 torus sequence, not merely to a hypothetical stationary measure. -/
theorem measurePreserving_transpose_of_torus_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (torusProbability ∘ φ) Filter.atTop (nhds π)) :
    MeasurePreserving transposeEnvironment (π : Measure Environment)
      (π : Measure Environment) := by
  refine ⟨measurable_transposeEnvironment, ?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (torusProbability ∘ φ) π hlim continuous_transposeEnvironment
  have heach (k : ℕ) :
      ((torusProbability (φ k)).map
        continuous_transposeEnvironment.measurable.aemeasurable) =
        torusProbability (φ k) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact finiteVolumeMeasure_transpose (φ k + 1)
  have hm' : Filter.Tendsto (torusProbability ∘ φ) Filter.atTop
      (nhds (π.map continuous_transposeEnvironment.measurable.aemeasurable)) := by
    simpa only [Function.comp_def, heach] using hm
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hm' hlim)

end SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.periodicLift_transpose
#print axioms SquareIce.TorusLimit.finiteVolumeMeasure_transpose
#print axioms SquareIce.TorusLimit.measurePreserving_transpose_of_torus_cluster
