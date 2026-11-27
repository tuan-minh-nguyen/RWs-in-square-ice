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

import SquareIce.TorusLimit.NativeRectangularBalancedSameLaw
import SquareIce.SixVertexBothWindingTwoPointCovariance

/-!
# An exact charged flat-pair sector on the native two-torus

The six exact normalized heights on the `2 × 2` both-zero-winding torus give
an explicit finite-volume flat-sector mass, rather than a lower bound of the
form `1 / card Ω`.  At the odd centres `(1,0)` and `(0,1)`, the flat-pair
certificate is exactly vanishing of the centre height `(1,1)`.  Four of the
six states have this property.  Consequently the unsigned mass is `2/3`, and
the four actual physical sign fibres have mass `1/6` each.

This is a finite-volume, fixed-index measured client.  No bound uniform in
the torus size, no eventual floor for `zeroWindingProbability`, no large-torus
limit, and no full-plane E1 statement is inferred.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeTwoTorusFlatSectorFloor

open InfiniteVolume EnvironmentCompact FlatStar
open SquareIce.CrossingFirstMoment.TwoTorus
open SquareIce.TorusLimit

noncomputable section

open Classical

/-- The first actual odd centre on the two-torus. -/
def east : Lattice := (1, 0)

/-- The second actual odd centre on the two-torus. -/
def north : Lattice := (0, 1)

lemma oddFace_east : OddFace east := by
  norm_num [east, OddFace, Int.odd_iff]

lemma oddFace_north : OddFace north := by
  norm_num [north, OddFace, Int.odd_iff]

lemma vertexMod_east_ne_north : vertexMod 2 east ≠ vertexMod 2 north := by
  norm_num [east, north, vertexMod]

/-- On the exact two-torus height classification, both flat-star certificates
and residue separation hold precisely when the remaining even face has height
zero. -/
theorem flatPairCertificateAt_two_iff_center_eq_zero (h : TorusHeight 2) :
    FlatPairCertificateAt 2 h.1.1 east north ↔
      SquareIce.CrossingFirstMoment.TwoTorus.center h = 0 := by
  obtain ⟨p, rfl⟩ := height_eq_pattern h
  cases p <;>
    norm_num [FlatPairCertificateAt, FlatStarAt,
      SquareIce.CrossingFirstMoment.TwoTorus.center, east, north,
      patternHeight, genericHeight, val, vertexMod,
      Pattern.b, Pattern.c, Pattern.d] <;> decide

/-- The same centre-zero dictionary for the full flat-pair event on a periodic
lift. -/
theorem flatPairAtHeight_two_iff_center_eq_zero (h : TorusHeight 2) :
    FlatPairAtHeight h.1.1 east north ↔
      SquareIce.CrossingFirstMoment.TwoTorus.center h = 0 := by
  constructor
  · intro hp
    exact (flatPairCertificateAt_two_iff_center_eq_zero h).mp
      ⟨hp.1, hp.2, vertexMod_east_ne_north⟩
  · intro hc
    have hp := (flatPairCertificateAt_two_iff_center_eq_zero h).mpr hc
    exact ⟨hp.1, hp.2.1⟩

/-- The native flat-pair indicator is just the centre-zero indicator on every
actual two-torus zero-winding configuration. -/
lemma finiteFlatPairObservable_two_lift (ω : ZeroWindingEnvironment 2) :
    finiteFlatPairObservable 2 east north (periodicLift ω.1) =
      if (zeroWindingHeight ω).1.1 (1, 1) = 0 then 1 else 0 := by
  rw [finiteFlatPairObservable_lift]
  by_cases hp : FlatPairCertificateAt 2 (zeroWindingHeight ω).1.1 east north
  · have hz : (zeroWindingHeight ω).1.1 (1, 1) = 0 :=
      (flatPairCertificateAt_two_iff_center_eq_zero _).mp hp
    simp only [hp, hz, if_true]
  · have hz : (zeroWindingHeight ω).1.1 (1, 1) ≠ 0 := by
      intro hz
      exact hp ((flatPairCertificateAt_two_iff_center_eq_zero _).mpr hz)
    simp only [hp, hz, if_false]

/-- Exactly four of the six native zero-winding heights carry the measured
flat pair. -/
lemma sum_flatPairCertificateAt_two :
    (∑ ω : ZeroWindingEnvironment 2,
      if FlatPairCertificateAt 2 (zeroWindingHeight ω).1.1 east north then
        (1 : ℝ) else 0) = 4 := by
  let P : TorusHeight 2 → Prop := fun h =>
    FlatPairCertificateAt 2 h.1.1 east north
  change (∑ ω : ZeroWindingEnvironment 2, if P (zeroWindingHeightEquiv 2 ω) then
    (1 : ℝ) else 0) = 4
  rw [Equiv.sum_comp (zeroWindingHeightEquiv 2)
    (fun h => if P h then (1 : ℝ) else 0)]
  simp_rw [show ∀ h : TorusHeight 2, P h ↔
    SquareIce.CrossingFirstMoment.TwoTorus.center h = 0 from
      flatPairCertificateAt_two_iff_center_eq_zero]
  rw [sum_ite_one_eq_card_subtype]
  norm_num [card_center_zero]

/-- The card of the native two-torus both-zero-winding state space, repeated
under a local name to keep the mass computation self-contained. -/
lemma card_zeroWinding_two : Fintype.card (ZeroWindingEnvironment 2) = 6 := by
  rw [Fintype.card_congr (zeroWindingHeightEquiv 2)]
  exact card_torusHeightTwo

/-- The actual size-two zero-winding law gives the full flat-pair event exact
strictly positive mass `2/3`. -/
theorem measureReal_zeroWindingProbability_zero_flatPair :
    (zeroWindingProbability 0 : Measure Environment).real
      (FlatPairEvent east north) = 2 / 3 := by
  have hfinite : FiniteFlatPairEvent 2 east north = FlatPairEvent east north := by
    ext ω
    simp [FiniteFlatPairEvent, FlatPairEvent, vertexMod_east_ne_north]
  change (zeroWindingFiniteVolumeMeasure (2 * (0 + 1))).real
    (FlatPairEvent east north) = 2 / 3
  norm_num only [Nat.zero_add, mul_one]
  rw [← hfinite]
  have hi : (∫ ω, finiteFlatPairObservable 2 east north ω
      ∂zeroWindingFiniteVolumeMeasure 2) = 2 / 3 := by
    rw [integral_zeroWindingFiniteVolumeMeasure_eq_average 2 _
      (finiteFlatPairObservable 2 east north).continuous.measurable]
    simp_rw [finiteFlatPairObservable_two_lift]
    have hsum := sum_flatPairCertificateAt_two
    simp_rw [show ∀ ω : ZeroWindingEnvironment 2,
      (zeroWindingHeight ω).1.1 (1, 1) = 0 ↔
        FlatPairCertificateAt 2 (zeroWindingHeight ω).1.1 east north from
      fun ω => (flatPairCertificateAt_two_iff_center_eq_zero _).symm]
    rw [hsum, card_zeroWinding_two]
    norm_num
  simpa only [finiteFlatPairObservable,
    BoundedContinuousFunction.indicator_apply, Pi.one_apply,
    integral_indicator_one
      (isClopen_finiteFlatPairEvent 2 east north).1.measurableSet] using hi

/-- The finite/full event dictionary at the two separated odd residues. -/
lemma finiteFlatPairEvent_two : FiniteFlatPairEvent 2 east north =
    FlatPairEvent east north := by
  ext ω
  simp [FiniteFlatPairEvent, FlatPairEvent, vertexMod_east_ne_north]

lemma finiteFlatSignedEvent_two (s : Bool → Bool) :
    FiniteFlatSignedEvent 2 east north s = FlatSignedEvent east north s := by
  ext ω
  simp [FiniteFlatSignedEvent, FlatSignedEvent, vertexMod_east_ne_north]

/-- Every complete pair of actual odd spins has exact unnormalized mass `1/6`.
Thus all four signed sectors are nonempty with a fixed numerical mass. -/
theorem measureReal_zeroWindingProbability_zero_flatSigned (s : Bool → Bool) :
    (zeroWindingProbability 0 : Measure Environment).real
      (FlatSignedEvent east north s) = 1 / 6 := by
  change (zeroWindingFiniteVolumeMeasure (2 * (0 + 1))).real
    (FlatSignedEvent east north s) = 1 / 6
  norm_num only [Nat.zero_add, mul_one]
  rw [← finiteFlatSignedEvent_two]
  rw [measureReal_zeroWinding_finiteFlatSigned_eq_quarter_flatPair]
  rw [finiteFlatPairEvent_two]
  change (1 / 4 : ℝ) * (zeroWindingProbability 0 : Measure Environment).real
    (FlatPairEvent east north) = 1 / 6
  rw [measureReal_zeroWindingProbability_zero_flatPair]
  norm_num

/-- Strict positivity of every signed sector, with its exact mass available in
the preceding theorem. -/
theorem measureReal_zeroWindingProbability_zero_flatSigned_pos (s : Bool → Bool) :
    0 < (zeroWindingProbability 0 : Measure Environment).real
      (FlatSignedEvent east north s) := by
  rw [measureReal_zeroWindingProbability_zero_flatSigned]
  norm_num

end

end SquareIce.TorusLimit.NativeTwoTorusFlatSectorFloor
