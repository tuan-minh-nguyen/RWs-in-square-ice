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

import SquareIce.TorusLimit.NativeTorusFlipDefect

/-!
# Native flips restricted to flat finite-component sectors

The period-residue flip transports to a literal native one-component flip on a
fixed finite height window. At a zero-winding weak cluster this gives exact
invariance of the law restricted to the full flat-family sector. This file
turns that cylinder statement into `MeasurePreserving` on the restricted
environment law, then restricts further to any marked `GoodSeeds` event.

Only the displayed restrictions are invariant. There is no assertion of
native-flip invariance on all environments, no vanishing finite-torus escape
hypothesis, and no positivity assumption on the flat-family sector. In
particular, the zero-measure case is included rather than hidden by a
conditional normalization.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeFlatFamilyGoodSeedsFlip

open InfiniteVolume EnvironmentCompact TorusLimit FlatStar
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentLocality
open SquareIce.ComponentBandBridge.CompatibleO1.RestrictedGoodSeedsDLR
open SquareIce.ComponentBandBridge.CompatibleO1.E3Integrity
open SquareIce.TorusLimit.NativeFlatFamilyLimitFlip

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The literal native one-component flip preserves the unnormalized
zero-winding weak-cluster law restricted to a flat-family sector. -/
theorem measurePreserving_nativeFlip_restrict_flatFamily_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds)
    (i : ι) (hseed : OddFace (seeds i)) :
    MeasurePreserving (boundedComponentFlip (seeds i) hseed)
      ((π : Measure Environment).restrict (FlatFamilyEvent seeds))
      ((π : Measure Environment).restrict (FlatFamilyEvent seeds)) := by
  let F : Set Environment := FlatFamilyEvent seeds
  let T : Environment → Environment := boundedComponentFlip (seeds i) hseed
  have hF : MeasurableSet F := (isClopen_flatFamilyEvent seeds).1.measurableSet
  have hT : Measurable T := measurable_boundedComponentFlip (seeds i) hseed
  refine ⟨hT, ?_⟩
  change Measure.map T ((π : Measure Environment).restrict F) =
    (π : Measure Environment).restrict F
  have hval : Measure.map (Subtype.val : F → Environment)
      (Measure.comap Subtype.val (π : Measure Environment)) =
      (π : Measure Environment).restrict F := by
    rw [(MeasurableEmbedding.subtype_coe hF).map_comap, Subtype.range_coe]
  calc
    Measure.map T ((π : Measure Environment).restrict F) =
        Measure.map T (Measure.map (Subtype.val : F → Environment)
          (Measure.comap Subtype.val (π : Measure Environment))) :=
      congrArg (Measure.map T) hval.symm
    _ = Measure.map (fun ω : F => T ω.1)
        (Measure.comap Subtype.val (π : Measure Environment)) :=
      Measure.map_map hT measurable_subtype_coe
    _ = (π : Measure Environment).restrict F := by
      simpa only [F, T] using
        (map_nativeFlip_flatFamily_of_zeroWinding_cluster
          hφ hlim seeds hinj i hseed)

/-- A marked finite-component event is exactly invariant under each native
flip, so it can be intersected with the flat-family restriction. -/
theorem nativeFlip_preimage_goodSeeds (s : Finset OddFaceIndex)
    (seed : Lattice) (hseed : OddFace seed) :
    boundedComponentFlip seed hseed ⁻¹' {ω : Environment | GoodSeeds s ω} =
      {ω : Environment | GoodSeeds s ω} := by
  ext ω
  change GoodSeeds s (boundedComponentFlip seed hseed ω) ↔ GoodSeeds s ω
  exact goodSeeds_iff_of_selectedField_eq
    (selectedField_boundedComponentFlip seed hseed ω) s

/-- Restricted native-flip invariance after intersecting the flat-family law
with an arbitrary finite marked-component event. -/
theorem measurePreserving_nativeFlip_restrict_flatFamily_goodSeeds_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds)
    (i : ι) (hseed : OddFace (seeds i))
    (s : Finset OddFaceIndex) :
    MeasurePreserving (boundedComponentFlip (seeds i) hseed)
      (((π : Measure Environment).restrict (FlatFamilyEvent seeds)).restrict
        {ω : Environment | GoodSeeds s ω})
      (((π : Measure Environment).restrict (FlatFamilyEvent seeds)).restrict
        {ω : Environment | GoodSeeds s ω}) := by
  have hbase := measurePreserving_nativeFlip_restrict_flatFamily_of_zeroWinding_cluster
    hφ hlim seeds hinj i hseed
  have hgood := hbase.restrict_preimage (measurableSet_goodSeeds s)
  rwa [nativeFlip_preimage_goodSeeds s (seeds i) hseed] at hgood

/-- The same restricted law as a single restriction of the original cluster
law to `GoodSeeds s ∩ FlatFamilyEvent seeds`. -/
theorem measurePreserving_nativeFlip_restrict_goodSeeds_inter_flatFamily_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds)
    (i : ι) (hseed : OddFace (seeds i))
    (s : Finset OddFaceIndex) :
    MeasurePreserving (boundedComponentFlip (seeds i) hseed)
      ((π : Measure Environment).restrict
        ({ω : Environment | GoodSeeds s ω} ∩ FlatFamilyEvent seeds))
      ((π : Measure Environment).restrict
        ({ω : Environment | GoodSeeds s ω} ∩ FlatFamilyEvent seeds)) := by
  have hgood := measurePreserving_nativeFlip_restrict_flatFamily_goodSeeds_of_zeroWinding_cluster
    hφ hlim seeds hinj i hseed s
  rwa [Measure.restrict_restrict (measurableSet_goodSeeds s)] at hgood

omit [Fintype ι] [DecidableEq ι] in
/-- A flat-family certificate at `seeds` separately proves finiteness of the
component launched at `seeds i`; no membership of `i` in an auxiliary mark
set is needed. -/
theorem finiteComponentAt_of_mem_flatFamily (seeds : ι → Lattice) (i : ι)
    {ω : Environment} (hω : ω ∈ FlatFamilyEvent seeds) :
    FiniteComponentAt (seeds i) ω := by
  exact flatStar_finiteComponent (hω i)

/-- Exact original/native-preimage cylinder relation on the restricted
finite-component flat-family law. -/
theorem measureReal_nativeFlip_restrict_goodSeeds_inter_flatFamily_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds)
    (i : ι) (hseed : OddFace (seeds i))
    (s : Finset OddFaceIndex) {C : Set Environment} (hC : MeasurableSet C) :
    (((π : Measure Environment).restrict
        ({ω : Environment | GoodSeeds s ω} ∩ FlatFamilyEvent seeds)).real
      (boundedComponentFlip (seeds i) hseed ⁻¹' C)) =
      (((π : Measure Environment).restrict
        ({ω : Environment | GoodSeeds s ω} ∩ FlatFamilyEvent seeds)).real C) := by
  exact (measurePreserving_nativeFlip_restrict_goodSeeds_inter_flatFamily_of_zeroWinding_cluster
    hφ hlim seeds hinj i hseed s).measureReal_preimage hC.nullMeasurableSet

/-- Expanded form of the exact native finite-component cylinder relation,
with the two restrictions displayed explicitly in the original cluster law. -/
theorem measureReal_nativeFlip_preimage_inter_goodSeeds_flatFamily_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds)
    (i : ι) (hseed : OddFace (seeds i))
    (s : Finset OddFaceIndex) {C : Set Environment} (hC : MeasurableSet C) :
    (π : Measure Environment).real
      (boundedComponentFlip (seeds i) hseed ⁻¹' C ∩
        ({ω : Environment | GoodSeeds s ω} ∩ FlatFamilyEvent seeds)) =
      (π : Measure Environment).real
        (C ∩ ({ω : Environment | GoodSeeds s ω} ∩ FlatFamilyEvent seeds)) := by
  have hT : Measurable (boundedComponentFlip (seeds i) hseed) :=
    measurable_boundedComponentFlip (seeds i) hseed
  have h := measureReal_nativeFlip_restrict_goodSeeds_inter_flatFamily_of_zeroWinding_cluster
    hφ hlim seeds hinj i hseed s hC
  simpa only [Measure.real_def, Measure.restrict_apply (hC.preimage hT),
    Measure.restrict_apply hC] using h

/-- Full-sequence form of restricted native-flip invariance for the intended
zero-winding weak-limit interface. Convergence of the complete prescribed
sequence is retained as an explicit input. -/
theorem measurePreserving_nativeFlip_restrict_goodSeeds_inter_flatFamily_of_zeroWinding_limit
    {π : ProbabilityMeasure Environment}
    (hlim : Tendsto zeroWindingProbability atTop (𝓝 π))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds)
    (i : ι) (hseed : OddFace (seeds i))
    (s : Finset OddFaceIndex) :
    MeasurePreserving (boundedComponentFlip (seeds i) hseed)
      ((π : Measure Environment).restrict
        ({ω : Environment | GoodSeeds s ω} ∩ FlatFamilyEvent seeds))
      ((π : Measure Environment).restrict
        ({ω : Environment | GoodSeeds s ω} ∩ FlatFamilyEvent seeds)) := by
  exact measurePreserving_nativeFlip_restrict_goodSeeds_inter_flatFamily_of_zeroWinding_cluster
    (φ := id) tendsto_id (by simpa only [Function.comp_id] using hlim)
      seeds hinj i hseed s

/-- Full-sequence original/native-preimage cylinder relation on the exact
finite-component flat-family restriction of the zero-winding limit law. -/
theorem measureReal_nativeFlip_preimage_inter_goodSeeds_flatFamily_of_zeroWinding_limit
    {π : ProbabilityMeasure Environment}
    (hlim : Tendsto zeroWindingProbability atTop (𝓝 π))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds)
    (i : ι) (hseed : OddFace (seeds i))
    (s : Finset OddFaceIndex) {C : Set Environment} (hC : MeasurableSet C) :
    (π : Measure Environment).real
      (boundedComponentFlip (seeds i) hseed ⁻¹' C ∩
        ({ω : Environment | GoodSeeds s ω} ∩ FlatFamilyEvent seeds)) =
      (π : Measure Environment).real
        (C ∩ ({ω : Environment | GoodSeeds s ω} ∩ FlatFamilyEvent seeds)) := by
  exact measureReal_nativeFlip_preimage_inter_goodSeeds_flatFamily_of_zeroWinding_cluster
    (φ := id) tendsto_id (by simpa only [Function.comp_id] using hlim)
      seeds hinj i hseed s hC

end

end SquareIce.TorusLimit.NativeFlatFamilyGoodSeedsFlip
