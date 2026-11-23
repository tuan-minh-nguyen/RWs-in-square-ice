import SquareIce.InfiniteVolume.Basic
import SquareIce.Environment.Finite
import Mathlib.Probability.Distributions.Uniform

/-!
# Finite torus square-ice laws as full-plane cylinder laws

This file constructs the periodic lift of an arbitrary finite torus six-vertex
configuration to the full plane. Consequently local height observables are
defined on finite-volume samples without choosing a global torus height.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

noncomputable section

/-- Reduction of a full-plane vertex modulo `n` in both coordinates. -/
def vertexMod (n : ℕ) (x : ℤ × ℤ) : Vertex n :=
  ((x.1 : ZMod n), (x.2 : ZMod n))

@[simp] lemma vertexMod_add (n : ℕ) (x z : ℤ × ℤ) :
    vertexMod n (x + z) = vertexMod n x + vertexMod n z := by
  rcases x with ⟨x₁, x₂⟩
  rcases z with ⟨z₁, z₂⟩
  simp [vertexMod, Int.cast_add]

@[simp] lemma vertexMod_sub (n : ℕ) (x z : ℤ × ℤ) :
    vertexMod n (x - z) = vertexMod n x - vertexMod n z := by
  rcases x with ⟨x₁, x₂⟩
  rcases z with ⟨z₁, z₂⟩
  simp [vertexMod, Int.cast_sub]

/-- The integer value of a finite-torus arrow. -/
def arrowIntValue : Arrow → ℤ
  | .forward => 1
  | .backward => -1

@[simp] lemma coe_arrowIntValue (a : Arrow) :
    (arrowIntValue a : ℝ) = a.value := by
  cases a <;> norm_num [arrowIntValue, Arrow.value]

/-- The `n`-periodic full-plane arrow field determined by a torus
configuration. The zero-winding condition is deliberately not required. -/
def periodicLift {n : ℕ} (ω : IceEnvironment n) : Environment where
  omega1 x := arrowIntValue (ω.1.arrow (vertexMod n x) 0)
  omega2 x := arrowIntValue (ω.1.arrow (vertexMod n x) 1)
  omega1_pm x := by
    cases ω.1.arrow (vertexMod n x) 0 <;> simp [arrowIntValue]
  omega2_pm x := by
    cases ω.1.arrow (vertexMod n x) 1 <;> simp [arrowIntValue]
  ice x := by
    have h := ω.2 (vertexMod n x)
    simp only [IceAt, Fin.sum_univ_two] at h
    have hmod (i : Fin 2) :
        vertexMod n x - step n i = vertexMod n (x - InfiniteVolume.step i) := by
      fin_cases i <;> simp [vertexMod, step, InfiniteVolume.step]
    rw [hmod 0, hmod 1] at h
    simp only [InfiniteVolume.step_zero, InfiniteVolume.step_one] at h
    simp only [← coe_arrowIntValue] at h
    exact_mod_cast h

@[simp] lemma periodicLift_arrow (n : ℕ) (ω : IceEnvironment n)
    (i : InfiniteVolume.Axis) (x : InfiniteVolume.Lattice) :
    InfiniteVolume.arrow i (periodicLift ω) x =
      arrowIntValue (ω.1.arrow (vertexMod n x) i) := by
  fin_cases i <;> rfl

@[simp] lemma vertexMod_step (n : ℕ) (i : Fin 2) :
    vertexMod n (InfiniteVolume.step i) = step n i := by
  fin_cases i <;> simp [vertexMod, step, InfiniteVolume.step]

/-- Periodic lifting intertwines full-plane and torus translations. -/
theorem periodicLift_translate (n : ℕ) (ω : IceEnvironment n)
    (z : InfiniteVolume.Lattice) :
    periodicLift ((vertexMod n z) +ᵥ ω) = translate z (periodicLift ω) := by
  apply Environment.ext
  · funext x
    change arrowIntValue (ω.1.arrow (vertexMod n x + vertexMod n z) 0) = _
    rw [← vertexMod_add]
    rfl
  · funext x
    change arrowIntValue (ω.1.arrow (vertexMod n x + vertexMod n z) 1) = _
    rw [← vertexMod_add]
    rfl

/-- Flip one finite-torus arrow. -/
def arrowFlip : Arrow → Arrow
  | .forward => .backward
  | .backward => .forward

@[simp] lemma arrowIntValue_flip (a : Arrow) :
    arrowIntValue (arrowFlip a) = -arrowIntValue a := by
  cases a <;> rfl

@[simp] lemma arrowValue_flip (a : Arrow) :
    (arrowFlip a).value = -a.value := by
  cases a <;> norm_num [arrowFlip, Arrow.value]

@[simp] lemma arrowFlip_flip (a : Arrow) : arrowFlip (arrowFlip a) = a := by
  cases a <;> rfl

/-- Global arrow reversal on a finite torus. -/
def reverseConfiguration {n : ℕ} (ω : Configuration n) : Configuration n :=
  ⟨fun x i => arrowFlip (ω.arrow x i)⟩

lemma ice_reverseConfiguration {n : ℕ} (ω : Configuration n)
    (hω : IceConfiguration ω) : IceConfiguration (reverseConfiguration ω) := by
  intro x
  have h := hω x
  simp only [IceAt]
  have hs :
      (∑ i, (((reverseConfiguration ω).arrow x i).value -
        ((reverseConfiguration ω).arrow (x - step n i) i).value)) =
        -(∑ i, ((ω.arrow x i).value - (ω.arrow (x - step n i) i).value)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp [reverseConfiguration]
    ring
  rw [hs, h, neg_zero]

/-- Global arrow reversal as an involution on the six-vertex state space. -/
def reverse {n : ℕ} (ω : IceEnvironment n) : IceEnvironment n :=
  ⟨reverseConfiguration ω.1, ice_reverseConfiguration ω.1 ω.2⟩

@[simp] lemma reverse_reverse {n : ℕ} (ω : IceEnvironment n) :
    reverse (reverse ω) = ω := by
  apply Subtype.ext
  apply Configuration.ext
  funext x i
  exact arrowFlip_flip _

@[simp] lemma reverse_arrow {n : ℕ} (ω : IceEnvironment n)
    (x : Vertex n) (i : Fin 2) :
    (reverse ω).1.arrow x i = arrowFlip (ω.1.arrow x i) := rfl

@[simp] lemma periodicLift_reverse {n : ℕ} (ω : IceEnvironment n) :
    periodicLift (reverse ω) = SquareIce.reverse (periodicLift ω) := by
  apply Environment.ext <;> funext x <;> simp [periodicLift, SquareIce.reverse]

/-- Discrete measurable structure on the finite six-vertex state space. -/
instance iceEnvironmentMeasurableSpace (n : ℕ) : MeasurableSpace (IceEnvironment n) := ⊤

instance iceEnvironmentMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (IceEnvironment n) := ⟨fun _ => trivial⟩

/-- The normalized uniform square-ice probability mass function on the torus. -/
noncomputable def uniformPMF (n : ℕ) [NeZero n] : PMF (IceEnvironment n) :=
  PMF.uniformOfFintype _

/-- The actual uniform square-ice probability measure on the torus. -/
noncomputable def uniformMeasure (n : ℕ) [NeZero n] : Measure (IceEnvironment n) :=
  (uniformPMF n).toMeasure

instance uniformMeasure_isProbability (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformMeasure n) := by
  unfold uniformMeasure
  infer_instance

lemma uniformMeasure_apply (n : ℕ) [NeZero n] (s : Set (IceEnvironment n)) [Fintype s] :
    uniformMeasure n s = (Fintype.card s : ℝ≥0∞) / Fintype.card (IceEnvironment n) := by
  classical
  exact PMF.toMeasure_uniformOfFintype_apply s trivial

/-- The uniform torus law pushed forward to full-plane cylinder space. -/
noncomputable def finiteVolumeMeasure (n : ℕ) [NeZero n] : Measure Environment :=
  Measure.map periodicLift (uniformMeasure n)

lemma measurable_periodicLift (n : ℕ) : Measurable (periodicLift : IceEnvironment n → _) := by
  apply InfiniteVolume.measurable_toEnvironment
  intro i x
  exact Measurable.of_discrete

instance finiteVolumeMeasure_isProbability (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (finiteVolumeMeasure n) :=
  Measure.isProbabilityMeasure_map (measurable_periodicLift n).aemeasurable

/-- Invariance of the uniform law under any bijection of the finite state
space. This is a finite counting statement. -/
lemma uniformMeasure_map_equiv (n : ℕ) [NeZero n]
    (e : IceEnvironment n ≃ IceEnvironment n) :
    Measure.map e (uniformMeasure n) = uniformMeasure n := by
  classical
  ext s hs
  letI := Fintype.ofFinite s
  rw [Measure.map_apply Measurable.of_discrete hs]
  simp only [uniformMeasure_apply]
  have he : (e ⁻¹' s : Set (IceEnvironment n)) ≃ s :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr he]

/-- Translation is an automorphism of the finite six-vertex state space. -/
def translateEquiv (n : ℕ) [NeZero n] (z : Vertex n) :
    IceEnvironment n ≃ IceEnvironment n :=
  (AddAction.toPerm z)

lemma uniformMeasure_translate (n : ℕ) [NeZero n] (z : Vertex n) :
    Measure.map (translateEquiv n z) (uniformMeasure n) = uniformMeasure n :=
  uniformMeasure_map_equiv n (translateEquiv n z)

/-- Reversal preserves the uniform torus law. -/
def reverseEquiv (n : ℕ) [NeZero n] : IceEnvironment n ≃ IceEnvironment n where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse
  right_inv := reverse_reverse

lemma uniformMeasure_reverse (n : ℕ) [NeZero n] :
    Measure.map (reverseEquiv n) (uniformMeasure n) = uniformMeasure n :=
  uniformMeasure_map_equiv n (reverseEquiv n)

/-- Translation invariance after periodic lifting. -/
theorem finiteVolumeMeasure_translate (n : ℕ) [NeZero n]
    (z : InfiniteVolume.Lattice) :
    Measure.map (translate z) (finiteVolumeMeasure n) = finiteVolumeMeasure n := by
  unfold finiteVolumeMeasure
  rw [Measure.map_map (InfiniteVolume.measurable_translate z) (measurable_periodicLift n)]
  simp only [Function.comp_def]
  simp_rw [← periodicLift_translate]
  calc
    Measure.map (fun x => periodicLift (vertexMod n z +ᵥ x)) (uniformMeasure n) =
        Measure.map periodicLift
          (Measure.map (translateEquiv n (vertexMod n z)) (uniformMeasure n)) := by
      rw [Measure.map_map (measurable_periodicLift n) Measurable.of_discrete]
      rfl
    _ = _ := by rw [uniformMeasure_translate]

/-- Global arrow-reversal invariance after periodic lifting. -/
theorem finiteVolumeMeasure_reverse (n : ℕ) [NeZero n] :
    Measure.map SquareIce.reverse (finiteVolumeMeasure n) = finiteVolumeMeasure n := by
  unfold finiteVolumeMeasure
  rw [Measure.map_map InfiniteVolume.measurable_reverse (measurable_periodicLift n)]
  simp only [Function.comp_def]
  simp_rw [← periodicLift_reverse]
  calc
    Measure.map (fun x => periodicLift (reverse x)) (uniformMeasure n) =
        Measure.map periodicLift (Measure.map (reverseEquiv n) (uniformMeasure n)) := by
      rw [Measure.map_map (measurable_periodicLift n) Measurable.of_discrete]
      rfl
    _ = _ := by rw [uniformMeasure_reverse]

end
end SquareIce.TorusLimit
