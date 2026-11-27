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

import SquareIce.TorusLimit.BalancedDiagonalUniformity
import SquareIce.TorusLimit.NativeFlatFamilyLimitFlip
import SquareIce.TorusLimit.ConditionalCylinderMixing

/-!
# One full-sequence law for balanced and both-zero-winding tori

The raw arbitrary-rectangle limit, the size-uniform slice floor, and the
fixed-cylinder winding-mixing gate are three separate statistical inputs.
Together they identify the complete positive-even balanced and
both-zero-winding sequences with the *same* rectangular limit law. This is
not a choice of a common weak cluster: every convergence statement below is
on the prescribed full sequence.

On that common law, the native flat-family flip and remote sign theorems can
therefore be used without introducing a second measure. A fixed eventual
lower bound on the actual finite zero-winding mass of the clopen flat-family
sector passes to the limit and proves the positivity needed for normalized
conditioning. Pointwise finite-volume positivity alone would not suffice.

The rectangular limit, the uniform slice family/floor, winding mixing and
nonzero limiting horizontal-period probability, and any eventual flat-sector
mass floor remain hypotheses. This module constructs none of those analytic
inputs and does not assert the full exterior DLR specification.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeRectangularBalancedSameLaw

open InfiniteVolume EnvironmentCompact TorusLimit FlatStar
open OrderedBalancedSliceEstimate
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open NativeFlatFamilyLimitFlip

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The full balanced and both-zero-winding positive-even sequences converge
to the law supplied by the raw full rectangular limit. The slice floor is
used only to obtain the balanced limit; `hp`, `hp0`, and `hmix` are the exact
balanced-to-zero-winding cylinder-conditioning inputs. -/
theorem balanced_and_zeroWinding_tendsto_same_law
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
          balancedHorizontalPeriodProbability k) atTop (𝓝 0)) :
    Tendsto balancedProbability atTop (𝓝 H.law) ∧
      Tendsto zeroWindingProbability atTop (𝓝 H.law) := by
  have hbal : Tendsto balancedProbability atTop (𝓝 H.law) :=
    balanced_tendsto_of_rectangularLimit_of_uniform_slice_floor
      H S hε0 hε1 hsub hcond
  exact ⟨hbal, zeroWinding_tendsto_of_balanced_mixing H.law hbal hp hp0 hmix⟩

/-- Projection of the preceding same-law theorem to the complete
both-zero-winding sequence. -/
theorem zeroWinding_tendsto_same_law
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
          balancedHorizontalPeriodProbability k) atTop (𝓝 0)) :
    Tendsto zeroWindingProbability atTop (𝓝 H.law) :=
  (balanced_and_zeroWinding_tendsto_same_law H S hε0 hε1 hsub hcond hp hp0 hmix).2

/-- A strictly positive eventual lower bound on one fixed clopen event passes
to a full weak limit. In particular, this upgrades an actual finite-volume
flat-sector floor to the nonzero denominator required by conditioning; no
limiting positivity is assumed. -/
theorem measureReal_floor_of_tendsto_of_eventual_floor
    {μ : ℕ → ProbabilityMeasure Environment} {π : ProbabilityMeasure Environment}
    (hlim : Tendsto μ atTop (𝓝 π)) {C : Set Environment} (hC : IsClopen C)
    {δ : ℝ} (hfloor : ∀ᶠ k in atTop, δ ≤ (μ k : Measure Environment).real C) :
    δ ≤ (π : Measure Environment).real C :=
  ge_of_tendsto (FlatStar.tendsto_measureReal_of_isClopen hlim hC) hfloor

/-- The same floor statement specialized to the literal full flat-family
sector of the actual positive-even both-zero-winding laws. -/
theorem flatFamily_real_pos_of_zeroWinding_limit_of_eventual_floor
    {π : ProbabilityMeasure Environment}
    (hlim : Tendsto zeroWindingProbability atTop (𝓝 π))
    (seeds : ι → Lattice) {δ : ℝ} (hδ : 0 < δ)
    (hfloor : ∀ᶠ k in atTop, δ ≤
      (zeroWindingProbability k : Measure Environment).real (FlatFamilyEvent seeds)) :
    0 < (π : Measure Environment).real (FlatFamilyEvent seeds) :=
  hδ.trans_le (measureReal_floor_of_tendsto_of_eventual_floor hlim
    (isClopen_flatFamilyEvent seeds) hfloor)

/-- On a full both-zero-winding limit, the complete physical sign vector on a
finite flat family has the exact fair-product marginal. Taking the remote
condition to be `Set.univ` and its height support to be empty is legitimate:
the signed event itself already contains the flat-family condition. -/
theorem measureReal_flatFamilySigned_of_zeroWinding_limit
    {π : ProbabilityMeasure Environment}
    (hlim : Tendsto zeroWindingProbability atTop (𝓝 π))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds) (s : ι → Bool) :
    (π : Measure Environment).real (FlatFamilySignedEvent seeds s) =
      (2 ^ Fintype.card ι : ℝ)⁻¹ *
        (π : Measure Environment).real (FlatFamilyEvent seeds) := by
  have h := measureReal_flatFamilySigned_inter_remote_of_zeroWinding_cluster
    (φ := id) tendsto_id (by simpa only [Function.comp_id] using hlim)
    (J := ∅) (C := Set.univ) isClopen_univ
    (by intro ω η _; rfl) seeds hinj (by intro i; simp) s
  simpa only [Function.comp_id, Set.inter_univ] using h

/-- Conditional fair-sign form under a proved-positive flat-family sector. -/
theorem cond_flatFamilySigned_of_zeroWinding_limit
    {π : ProbabilityMeasure Environment}
    (hlim : Tendsto zeroWindingProbability atTop (𝓝 π))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds) (s : ι → Bool)
    (hpos : 0 < (π : Measure Environment).real (FlatFamilyEvent seeds)) :
    ((π : Measure Environment)[|FlatFamilyEvent seeds]).real
      (FlatFamilySignedEvent seeds s) = (2 ^ Fintype.card ι : ℝ)⁻¹ := by
  have h := cond_flatFamilySigned_real_of_remote
    (φ := id) tendsto_id (by simpa only [Function.comp_id] using hlim)
    (J := ∅) (C := Set.univ) isClopen_univ
    (by intro ω η _; rfl) seeds hinj (by intro i; simp) s
    (by simpa only [Set.inter_univ] using hpos)
  simpa only [Set.inter_univ] using h

/-- The native flip preserves the restriction of the raw rectangular limit
law to every finite flat family with distinct marked centres.  Unlike the
original weak-cluster statement, the input here is the complete prescribed
positive-even sequence identified with `H.law` by the preceding theorem. -/
theorem map_nativeFlip_flatFamily_same_law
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
    (seeds : ι → Lattice) (hinj : Function.Injective seeds)
    (i : ι) (hseed : OddFace (seeds i)) :
    Measure.map
        (fun ω : FlatFamilyEvent seeds => boundedComponentFlip (seeds i) hseed ω.1)
        (Measure.comap (Subtype.val : FlatFamilyEvent seeds → Environment)
          (H.law : Measure Environment)) =
      (H.law : Measure Environment).restrict (FlatFamilyEvent seeds) := by
  have hlim := zeroWinding_tendsto_same_law H S hε0 hε1 hsub hcond hp hp0 hmix
  exact map_nativeFlip_flatFamily_of_zeroWinding_cluster
    (φ := id) tendsto_id (by simpa only [Function.comp_id] using hlim)
    seeds hinj i hseed

/-- **Positive same-law flat-family conditional package.**  A fixed positive
finite-volume mass floor gives a nonzero limiting sector.  On that sector the
literal native one-component flip is measure-preserving after normalization,
and every complete physical sign vector has the exact fair-product conditional
probability.  The final conjunct records nonvacuity of every unnormalized
signed sector as well. -/
theorem flatFamily_positive_conditional_data_same_law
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
    (seeds : ι → Lattice) (hinj : Function.Injective seeds)
    (i : ι) (hseed : OddFace (seeds i))
    {δ : ℝ} (hδ : 0 < δ)
    (hfloor : ∀ᶠ k in atTop, δ ≤
      (zeroWindingProbability k : Measure Environment).real (FlatFamilyEvent seeds)) :
    δ ≤ (H.law : Measure Environment).real (FlatFamilyEvent seeds) ∧
    MeasurePreserving
        (fun ω : FlatFamilyEvent seeds => boundedComponentFlip (seeds i) hseed ω.1)
        (((H.law : Measure Environment) (FlatFamilyEvent seeds))⁻¹ •
          Measure.comap (Subtype.val : FlatFamilyEvent seeds → Environment)
            (H.law : Measure Environment))
        ((H.law : Measure Environment)[|FlatFamilyEvent seeds]) ∧
    (∀ s : ι → Bool,
      ((H.law : Measure Environment)[|FlatFamilyEvent seeds]).real
        (FlatFamilySignedEvent seeds s) = (2 ^ Fintype.card ι : ℝ)⁻¹) ∧
    (∀ s : ι → Bool,
      0 < (H.law : Measure Environment).real (FlatFamilySignedEvent seeds s)) := by
  have hlim := zeroWinding_tendsto_same_law H S hε0 hε1 hsub hcond hp hp0 hmix
  have hpos : 0 < (H.law : Measure Environment).real (FlatFamilyEvent seeds) :=
    flatFamily_real_pos_of_zeroWinding_limit_of_eventual_floor hlim seeds hδ hfloor
  refine ⟨measureReal_floor_of_tendsto_of_eventual_floor hlim
    (isClopen_flatFamilyEvent seeds) hfloor, ?_, ?_, ?_⟩
  · exact measurePreserving_nativeFlip_flatFamily_cond_of_zeroWinding_cluster
      (φ := id) tendsto_id (by simpa only [Function.comp_id] using hlim)
      seeds hinj i hseed hpos
  · intro s
    exact cond_flatFamilySigned_of_zeroWinding_limit hlim seeds hinj s hpos
  · intro s
    rw [measureReal_flatFamilySigned_of_zeroWinding_limit hlim seeds hinj s]
    exact mul_pos (inv_pos.mpr (pow_pos (by norm_num) _)) hpos

end

end SquareIce.TorusLimit.NativeRectangularBalancedSameLaw

#print axioms SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.balanced_and_zeroWinding_tendsto_same_law
#print axioms SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.zeroWinding_tendsto_same_law
#print axioms SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.measureReal_floor_of_tendsto_of_eventual_floor
#print axioms SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.flatFamily_real_pos_of_zeroWinding_limit_of_eventual_floor
#print axioms SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.measureReal_flatFamilySigned_of_zeroWinding_limit
#print axioms SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.cond_flatFamilySigned_of_zeroWinding_limit
#print axioms SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.map_nativeFlip_flatFamily_same_law
#print axioms SquareIce.TorusLimit.NativeRectangularBalancedSameLaw.flatFamily_positive_conditional_data_same_law
