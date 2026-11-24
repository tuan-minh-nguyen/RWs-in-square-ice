/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import SquareIce.Analysis.FullPlaneLocalBandSource
import SquareIce.TorusLimit.ZeroWindingFiniteDLR

/-!
# Finite DLR fibre support and a positive finite-box band cylinder

Uniform exterior-fibre resampling has a quantitative support property: an
invariant finite law propagates its mass with the explicit inverse fibre
normalization.  We specialize this mechanism to the actual zero-winding
exterior specification.

The theorem is also instantiated at the ordinary uniform finite-torus
square-ice law.  Its lift gives positive mass to every measurable full-plane
cylinder witnessed by an admissible torus configuration.  In particular the
literal `bandSkewCylinder` and the nonzero horizontal direct-skew event have
positive mass on the `3 × 3` torus.  This does not use a positive-mass
full-plane periodic singleton.

These are finite-volume results.  They neither construct an infinite-volume
exterior kernel nor prove `IsOpenPosMeasure` for a full-plane weak cluster
law; a positive finite-volume lower bound can degenerate in the limit.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set TopologicalSpace
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact
open SquareIce.Analysis.FullPlaneLocalBandSource
open SquareIce.Analysis.ReversibleSourceLargeMass

noncomputable section

local instance finiteDLRSupportPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- A DLR-invariant finite law propagates an explicit positive lower bound
along every uniformly resampled relation fibre. -/
theorem pmf_apply_mul_inv_card_le_of_bind_uniformRelationFiberLaw
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) {r : α → α → Prop}
    (hrefl : ∀ x, r x x)
    (hsymm : ∀ {x y}, r x y → r y x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (hp : p.bind (uniformRelationFiberLaw r hrefl) = p)
    {x z : α} (hzx : r z x) :
    p x * (Fintype.card (RelationFiber r z) : ℝ≥0∞)⁻¹ ≤ p z := by
  calc
    p x * (Fintype.card (RelationFiber r z) : ℝ≥0∞)⁻¹ =
        p x * uniformRelationFiberLaw r hrefl x z := by
      rw [uniformRelationFiberLaw_apply hrefl hsymm htrans, if_pos hzx]
    _ ≤ ∑ y, p y * uniformRelationFiberLaw r hrefl y z := by
      refine Finset.single_le_sum
        (f := fun y => p y * uniformRelationFiberLaw r hrefl y z) ?_
        (Finset.mem_univ x)
      intro y _
      exact zero_le
    _ = (p.bind (uniformRelationFiberLaw r hrefl)) z := by
      rw [PMF.bind_apply, tsum_fintype]
    _ = p z := congrArg (fun q : PMF α => q z) hp

/-- Positivity of a DLR-invariant finite law propagates to every configuration
compatible with a charged exterior fibre. -/
theorem pmf_apply_pos_of_bind_uniformRelationFiberLaw
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) {r : α → α → Prop}
    (hrefl : ∀ x, r x x)
    (hsymm : ∀ {x y}, r x y → r y x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (hp : p.bind (uniformRelationFiberLaw r hrefl) = p)
    {x z : α} (hzx : r z x) (hx : 0 < p x) :
    0 < p z := by
  have hinv : 0 < (Fintype.card (RelationFiber r z) : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  exact (ENNReal.mul_pos hx.ne' hinv.ne').trans_le
    (pmf_apply_mul_inv_card_le_of_bind_uniformRelationFiberLaw
      p hrefl hsymm htrans hp hzx)

/-- The actual zero-winding exterior specification charges every compatible
configuration, with its exact positive inverse-fibre-cardinality mass. -/
theorem zeroWindingExteriorConditionalLaw_pos_of_sameExterior
    {n : ℕ} [NeZero n] (D : Set Lattice)
    {ω η : ZeroWindingEnvironment n} (h : SameZeroWindingExterior D η ω) :
    0 < zeroWindingExteriorConditionalLaw n D ω η := by
  rw [zeroWindingExteriorConditionalLaw_apply, if_pos h]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- Support propagation for any finite law invariant under the actual
zero-winding exterior DLR kernel. -/
theorem pmf_zeroWinding_apply_pos_of_exteriorDLR
    {n : ℕ} [NeZero n] (p : PMF (ZeroWindingEnvironment n))
    (D : Set Lattice)
    (hp : p.bind (zeroWindingExteriorConditionalLaw n D) = p)
    {ω η : ZeroWindingEnvironment n} (h : SameZeroWindingExterior D η ω)
    (hω : 0 < p ω) :
    0 < p η := by
  exact pmf_apply_pos_of_bind_uniformRelationFiberLaw p
    (sameZeroWindingExterior_refl D) sameZeroWindingExterior_symm
    sameZeroWindingExterior_trans hp h hω

/-- The normalized uniform admissible finite-torus law is positive on every
nonempty measurable set; measurability is automatic on this finite state space. -/
theorem uniformMeasure_pos_of_nonempty (n : ℕ) [NeZero n]
    {U : Set (IceEnvironment n)} (hU : U.Nonempty) :
    0 < uniformMeasure n U := by
  classical
  obtain ⟨ω, hω⟩ := hU
  let _ : Fintype U := Fintype.ofFinite U
  rw [uniformMeasure_apply]
  have hnum : (Fintype.card U : ℝ≥0∞) ≠ 0 := by
    have hc : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨⟨ω, hω⟩⟩
    exact_mod_cast hc.ne'
  have hden : (Fintype.card (IceEnvironment n) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.natCast_ne_top _
  exact ENNReal.div_pos hnum hden

/-- Consequently the finite-torus uniform law is an open-positive measure for
any chosen topology on the finite state space. -/
theorem uniformMeasure_isOpenPosMeasure (n : ℕ) [NeZero n]
    (τ : TopologicalSpace (IceEnvironment n)) :
    @Measure.IsOpenPosMeasure _ τ _ (uniformMeasure n) := by
  let _ : TopologicalSpace (IceEnvironment n) := τ
  exact ⟨fun U _ hU => (uniformMeasure_pos_of_nonempty n hU).ne'⟩

/-- Any full-plane measurable cylinder witnessed by an admissible `n`-torus
configuration has positive mass under the actual finite-volume lift law. -/
theorem finiteVolumeMeasure_pos_of_periodicLift_mem (n : ℕ) [NeZero n]
    {C : Set Environment} (hC : MeasurableSet C) {ω : IceEnvironment n}
    (hω : periodicLift ω ∈ C) :
    0 < finiteVolumeMeasure n C := by
  rw [finiteVolumeMeasure, Measure.map_apply (measurable_periodicLift n) hC]
  exact uniformMeasure_pos_of_nonempty n ⟨ω, hω⟩

/-- In particular the literal finite band cylinder is charged by the genuine
uniform square-ice law on the `3 × 3` torus. -/
theorem finiteVolumeMeasure_three_bandSkewCylinder_pos :
    0 < finiteVolumeMeasure 3 bandSkewCylinder := by
  apply finiteVolumeMeasure_pos_of_periodicLift_mem 3
    isClopen_bandSkewCylinder.1.measurableSet
  exact fun q _ => rfl

/-- The same finite-box cylinder already gives positive mass to the actual
nonzero horizontal direct-skew event, without any full-plane singleton input. -/
theorem finiteVolumeMeasure_three_directSkewEvent_pos :
    0 < finiteVolumeMeasure 3 {ω | directSkewDrift 0 ω ≠ 0} :=
  finiteVolumeMeasure_three_bandSkewCylinder_pos.trans_le
    (measure_mono bandSkewCylinder_subset_directSkewEvent)

end
end SquareIce.TorusLimit
