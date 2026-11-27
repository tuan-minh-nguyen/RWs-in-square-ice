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

/-!
# One-seed client of the same-law positive flat-sector package

This is a specialization to one actual odd lattice face, not a replacement
finite or independent law.  The rectangular limit, uniform slice floor,
balanced/winding comparison, and fixed finite-volume flat-star floor remain
exactly the inputs of the main theorem.  The client extracts a strictly
charged physical `true`-sign event, the normalized native flip law, and its
conditional probability `1/2`.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.Client

open InfiniteVolume EnvironmentCompact TorusLimit FlatStar
open OrderedBalancedSliceEstimate
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open NativeRectangularBalancedSameLaw

noncomputable section

/-- A one-face flat-sector client on the prescribed same full-sequence law.
No instance of `H`, the slice bounds, the mixing inputs, or the positive mass
floor is fabricated here. -/
theorem singleton_trueSign_conditional_same_law
    (H : RectangularTorusLimitInput)
    (S : (m l : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) (l + 1)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsub : ∀ m l n, S m l n ⊆ {ω | RectBalanced ω})
    (hcond : ∀ m l j, j < m + 1 → ε ≤
      ((rectUniformMeasure (m + 1) (l + 1))[|
        (sliceUnion (S m l) j)ᶜ]).real (S m l j))
    {p : ℝ}
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 p))
    (hp0 : p ≠ 0)
    (hmix : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k => balancedHorizontalPeriodIntersectionProbability k C -
        (balancedProbability k : Measure Environment).real C *
          balancedHorizontalPeriodProbability k) atTop (𝓝 0))
    (seed : Lattice) (hseed : OddFace seed)
    {δ : ℝ} (hδ : 0 < δ)
    (hfloor : ∀ᶠ k in atTop, δ ≤
      (zeroWindingProbability k : Measure Environment).real
        (FlatFamilyEvent (fun _ : Unit => seed))) :
    0 < (H.law : Measure Environment).real
        (FlatFamilySignedEvent (fun _ : Unit => seed) (fun _ => true)) ∧
    MeasurePreserving
        (fun ω : FlatFamilyEvent (fun _ : Unit => seed) =>
          boundedComponentFlip seed hseed ω.1)
        (((H.law : Measure Environment)
          (FlatFamilyEvent (fun _ : Unit => seed)))⁻¹ •
          Measure.comap
            (Subtype.val : FlatFamilyEvent (fun _ : Unit => seed) → Environment)
            (H.law : Measure Environment))
        ((H.law : Measure Environment)[|FlatFamilyEvent (fun _ : Unit => seed)]) ∧
    ((H.law : Measure Environment)[|FlatFamilyEvent (fun _ : Unit => seed)]).real
        (FlatFamilySignedEvent (fun _ : Unit => seed) (fun _ => true)) =
      (1 / 2 : ℝ) := by
  obtain ⟨hF, hflip, hsign, hsigned⟩ :=
    flatFamily_positive_conditional_data_same_law
      H S hε0 hε1 hsub hcond hp hp0 hmix
      (fun _ : Unit => seed) (fun _ _ _ => Subsingleton.elim _ _) () hseed hδ hfloor
  exact ⟨hsigned (fun _ => true), hflip, by simpa using hsign (fun _ => true)⟩

end

end SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.Client

#check @SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.balanced_and_zeroWinding_tendsto_same_law
#check @SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.zeroWinding_tendsto_same_law
#check @SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.measureReal_floor_of_tendsto_of_eventual_floor
#check @SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.flatFamily_real_pos_of_zeroWinding_limit_of_eventual_floor
#check @SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.measureReal_flatFamilySigned_of_zeroWinding_limit
#check @SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.cond_flatFamilySigned_of_zeroWinding_limit
#check @SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.map_nativeFlip_flatFamily_same_law
#check @SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.flatFamily_positive_conditional_data_same_law
#check @SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.Client.singleton_trueSign_conditional_same_law

#print axioms SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.Client.singleton_trueSign_conditional_same_law
