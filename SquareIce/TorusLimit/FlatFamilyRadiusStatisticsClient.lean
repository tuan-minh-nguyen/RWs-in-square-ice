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

import SquareIce.TorusLimit.FlatFamilyRadiusStatistics
import SquareIce.TorusLimit.FlatFamilySignsClient

/-!
# Nonconstant clients of the flat-family radius statistics

The existing three odd centres on the eight-torus give a genuine nonzero
check: every signed simultaneous-geometry fibre is charged, the numerical
factor is `1/8`, and the nonconstant alternating sign state has no marked
radius above two.  The last tail calculation is also evaluated under the
balanced finite law, rather than silently identifying that law with the
zero-winding law.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.FlatStar

open InfiniteVolume EnvironmentCompact ComponentBandBridge

noncomputable section

/-- Numerical three-seed form of the exact finite signed geometry law. -/
theorem measureReal_zeroWinding_eight_threeFlatSignedGeometry (s : Fin 3 → Bool) :
    (zeroWindingProbability 3 : Measure Environment).real
        (FiniteFlatFamilySignedEvent 8 threeFlatSeeds s ∩
          FlatFamilyGeometryEvent threeFlatSeeds) =
      (1 / 8 : ℝ) * (zeroWindingProbability 3 : Measure Environment).real
        (FiniteFlatFamilyEvent 8 threeFlatSeeds) := by
  change (zeroWindingFiniteVolumeMeasure (2 * (3 + 1))).real
      (FiniteFlatFamilySignedEvent 8 threeFlatSeeds s ∩
        FlatFamilyGeometryEvent threeFlatSeeds) =
    (1 / 8 : ℝ) * (zeroWindingFiniteVolumeMeasure (2 * (3 + 1))).real
      (FiniteFlatFamilyEvent 8 threeFlatSeeds)
  rw [measureReal_zeroWinding_finiteFlatFamilySigned_inter_geometry
    (2 * (3 + 1)) threeFlatSeeds_odd]
  norm_num

/-- All eight physical sign states remain strictly positive after requiring
all three actual components to be singletons of radius one. -/
theorem measureReal_zeroWinding_eight_threeFlatSignedGeometry_pos
    (s : Fin 3 → Bool) :
    0 < (zeroWindingProbability 3 : Measure Environment).real
      (FiniteFlatFamilySignedEvent 8 threeFlatSeeds s ∩
        FlatFamilyGeometryEvent threeFlatSeeds) := by
  change 0 < (zeroWindingFiniteVolumeMeasure (2 * (3 + 1))).real
    (FiniteFlatFamilySignedEvent 8 threeFlatSeeds s ∩
      FlatFamilyGeometryEvent threeFlatSeeds)
  exact measureReal_zeroWinding_finiteFlatFamilySigned_inter_geometry_pos
    (3 + 1) threeFlatSeeds threeFlatSeeds_odd
    (by simpa using threeFlatSeeds_separated_eight) s

/-- The nonconstant alternating physical sign state is a strictly positive
actual finite-volume signed geometry fibre. -/
theorem measureReal_zeroWinding_eight_alternatingSignedGeometry_pos :
    0 < (zeroWindingProbability 3 : Measure Environment).real
      (FiniteFlatFamilySignedEvent 8 threeFlatSeeds alternatingThreeSigns ∩
        FlatFamilyGeometryEvent threeFlatSeeds) :=
  measureReal_zeroWinding_eight_threeFlatSignedGeometry_pos alternatingThreeSigns

/-- On that same nonconstant sign fibre, the joint marked strict radius tail at
level two has exactly zero mass under the actual zero-winding eight-torus law. -/
theorem measureReal_zeroWinding_three_alternating_radiusTail_two :
    (zeroWindingProbability 3 : Measure Environment).real
      (FlatFamilySignedEvent threeFlatSeeds alternatingThreeSigns ∩
        FlatFamilyRadiusTailEvent threeFlatSeeds 2) = 0 := by
  exact measureReal_flatFamilySigned_inter_radiusTailEvent_eq_zero
    (zeroWindingProbability 3 : Measure Environment)
    threeFlatSeeds_odd (by norm_num) alternatingThreeSigns

/-- The same geometric exclusion under the distinct actual balanced
four-index law.  This does not assert a balanced sign-factorization law. -/
theorem measureReal_balanced_three_alternating_radiusTail_two :
    (balancedProbability 3 : Measure Environment).real
      (FlatFamilySignedEvent threeFlatSeeds alternatingThreeSigns ∩
        FlatFamilyRadiusTailEvent threeFlatSeeds 2) = 0 := by
  exact measureReal_flatFamilySigned_inter_radiusTailEvent_eq_zero
    (balancedProbability 3 : Measure Environment)
    threeFlatSeeds_odd (by norm_num) alternatingThreeSigns

end

end SquareIce.TorusLimit.FlatStar
