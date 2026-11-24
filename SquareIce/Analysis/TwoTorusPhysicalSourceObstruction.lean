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

The two-torus has nonzero physical drift but zero skew source and response defect.
-/
import SquareIce.Analysis.SkewRangeSourcePositiveMass
import SquareIce.Analysis.CelisoMixedCounterexample

open ComplexConjugate InnerProductSpace RCLike MeasureTheory
open scoped ComplexConjugate InnerProduct BigOperators ENNReal

noncomputable section

namespace SquareIce.Analysis.TwoTorusPhysicalSourceObstruction

open SquareIce SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew
open SquareIce.TorusLimit SquareIce.CelisoSymmetry
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair

/-- On the computable presentation of all eighteen actual two-torus ice
configurations, negative translations agree with their positive counterparts.
Moreover, either both incoming arrow pairs at the origin are constant, or the
two positive translations coincide. The kernel checks eighteen configurations,
with at most eight arrow entries per translation comparison. -/
lemma raw_twoTorus_neighbour_dichotomy :
    ∀ ω : TwoByTwo.Raw,
      (∀ x i, ω.1 (x + -Environment.Torus.step 2 0) i =
          ω.1 (x + Environment.Torus.step 2 0) i) ∧
      (∀ x i, ω.1 (x + -Environment.Torus.step 2 1) i =
          ω.1 (x + Environment.Torus.step 2 1) i) ∧
      (((ω.1 0 0 = ω.1 (0 - Environment.Torus.step 2 0) 0) ∧
          (ω.1 0 1 = ω.1 (0 - Environment.Torus.step 2 1) 1)) ∨
        (∀ x i, ω.1 (x + Environment.Torus.step 2 0) i =
          ω.1 (x + Environment.Torus.step 2 1) i)) := by
  decide

/-- The same dichotomy on the ordinary `IceEnvironment 2` state space,
transported through the proved raw-state equivalence. -/
theorem twoTorus_neighbour_dichotomy (ω : IceEnvironment 2) :
    (-Environment.Torus.step 2 0 +ᵥ ω = Environment.Torus.step 2 0 +ᵥ ω) ∧
      (-Environment.Torus.step 2 1 +ᵥ ω = Environment.Torus.step 2 1 +ᵥ ω) ∧
      (((ω.1.arrow 0 0 = ω.1.arrow (0 - Environment.Torus.step 2 0) 0) ∧
          (ω.1.arrow 0 1 = ω.1.arrow (0 - Environment.Torus.step 2 1) 1)) ∨
        (Environment.Torus.step 2 0 +ᵥ ω = Environment.Torus.step 2 1 +ᵥ ω)) := by
  let r : TwoByTwo.Raw := TwoByTwo.rawEquiv.symm ω
  obtain ⟨hnx, hny, hc⟩ := raw_twoTorus_neighbour_dichotomy r
  have htranslate {z w : Vertex 2}
      (h : ∀ x i, ω.1.arrow (x + z) i = ω.1.arrow (x + w) i) : z +ᵥ ω = w +ᵥ ω := by
    apply Subtype.ext
    apply Configuration.ext
    funext x i
    exact h x i
  refine ⟨htranslate hnx, htranslate hny, ?_⟩
  rcases hc with hboth | hxy
  · exact Or.inl hboth
  · exact Or.inr (htranslate hxy)

/-- Transport equal torus translations to equal full-plane periodic lifts. -/
lemma twoTorus_translate_eq_translate_of_torus (ω : IceEnvironment 2)
    {z w : Lattice}
    (h : vertexMod 2 z +ᵥ ω = vertexMod 2 w +ᵥ ω) :
    translate z (periodicLift ω) = translate w (periodicLift ω) := by
  rw [← periodicLift_translate, ← periodicLift_translate, h]

/-- The environment-only hypotheses which make the four-arrow skew sum
vanish. The two alternatives are pairwise cancellation and a common positive
translation; no functional independence or hidden symmetry is assumed. -/
def TwoTorusSkewGood (η : Environment) : Prop :=
  translate (-InfiniteVolume.step 0) η = translate (InfiniteVolume.step 0) η ∧
    translate (-InfiniteVolume.step 1) η = translate (InfiniteVolume.step 1) η ∧
    (((arrow 0 η 0 = arrow 0 η (-InfiniteVolume.step 0)) ∧
        (arrow 1 η 0 = arrow 1 η (-InfiniteVolume.step 1))) ∨
      translate (InfiniteVolume.step 0) η = translate (InfiniteVolume.step 1) η)

/-- Every lifted actual two-torus configuration satisfies the skew-cancellation
alternative. -/
theorem twoTorus_periodicLift_skewGood (ω : IceEnvironment 2) :
    TwoTorusSkewGood (periodicLift ω) := by
  obtain ⟨hnx, hny, hc⟩ := twoTorus_neighbour_dichotomy ω
  have hnx' : translate (-InfiniteVolume.step 0) (periodicLift ω) =
      translate (InfiniteVolume.step 0) (periodicLift ω) := by
    apply twoTorus_translate_eq_translate_of_torus
    simp [vertexMod, InfiniteVolume.step]
  have hny' : translate (-InfiniteVolume.step 1) (periodicLift ω) =
      translate (InfiniteVolume.step 1) (periodicLift ω) := by
    apply twoTorus_translate_eq_translate_of_torus
    simp [vertexMod, InfiniteVolume.step]
  refine ⟨hnx', hny', ?_⟩
  rcases hc with hboth | hxy
  · left
    simp only [periodicLift_arrow]
    rw [show vertexMod 2 (0 : Lattice) = (0 : Vertex 2) by decide,
      show vertexMod 2 (-InfiniteVolume.step 0) =
        (0 : Vertex 2) - Environment.Torus.step 2 0 by decide,
      show vertexMod 2 (-InfiniteVolume.step 1) =
        (0 : Vertex 2) - Environment.Torus.step 2 1 by decide]
    exact ⟨congrArg arrowIntValue hboth.1, congrArg arrowIntValue hboth.2⟩
  · right
    apply twoTorus_translate_eq_translate_of_torus
    simpa [vertexMod, Environment.Torus.step, InfiniteVolume.step] using hxy

/-- The skew-cancellation predicate is measurable in the cylinder sigma
algebra. -/
lemma measurableSet_twoTorusSkewGood :
    MeasurableSet {η : Environment | TwoTorusSkewGood η} := by
  unfold TwoTorusSkewGood
  exact
    (measurableSet_eq_fun
      (InfiniteVolume.measurable_translate (-InfiniteVolume.step 0))
      (InfiniteVolume.measurable_translate (InfiniteVolume.step 0))).inter
      ((measurableSet_eq_fun
        (InfiniteVolume.measurable_translate (-InfiniteVolume.step 1))
        (InfiniteVolume.measurable_translate (InfiniteVolume.step 1))).inter
        (((measurableSet_eq_fun (measurable_arrow 0 0)
          (measurable_arrow 0 (-InfiniteVolume.step 0))).inter
          (measurableSet_eq_fun (measurable_arrow 1 0)
            (measurable_arrow 1 (-InfiniteVolume.step 1)))).union
          (measurableSet_eq_fun
            (InfiniteVolume.measurable_translate (InfiniteVolume.step 0))
            (InfiniteVolume.measurable_translate (InfiniteVolume.step 1)))))

/-- The actual lifted uniform two-torus law is almost surely in the
skew-cancellation predicate. -/
theorem twoTorus_skewGood_ae :
    ∀ᵐ η ∂finiteVolumeMeasure 2, TwoTorusSkewGood η := by
  rw [finiteVolumeMeasure, ae_map_iff (measurable_periodicLift 2).aemeasurable
    measurableSet_twoTorusSkewGood]
  exact ae_of_all _ twoTorus_periodicLift_skewGood

/-- Pointwise four-arrow cancellation under the explicit two-torus
alternative. -/
theorem skew_sum_eq_zero_of_twoTorusSkewGood {η : Environment}
    (hη : TwoTorusSkewGood η) (f : Environment → ℂ) :
    (∑ k : Fin 4, (iceArrowCoefficient η k : ℂ) *
      (f (translate (iceNeighborStep k) η) - f η)) = 0 := by
  obtain ⟨hnx, hny, hc⟩ := hη
  simp only [Fin.sum_univ_four, iceNeighborStep, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons]
  rw [hnx, hny]
  rcases hc with hboth | hxy
  · simp only [iceArrowCoefficient, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons]
    rw [hboth.1, hboth.2]
    push_cast
    ring
  · rw [← hxy]
    have hi := iceArrowCoefficient_sum η
    simp only [Fin.sum_univ_four, iceArrowCoefficient, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons] at hi ⊢
    push_cast at hi ⊢
    linear_combination (f (translate (InfiniteVolume.step 0) η) - f η) * hi

/-- The all-forward configuration is an actual two-torus ice environment. -/
def allForwardEnvironment : IceEnvironment 2 where
  val := ⟨fun _ _ => .forward⟩
  property x := by simp [IceAt, Arrow.value]

/-- The physical horizontal drift is one at the all-forward witness. -/
theorem drift_allForwardEnvironment :
    drift 0 (periodicLift allForwardEnvironment) = 1 := by
  norm_num [drift, allForwardEnvironment, periodicLift, arrowIntValue,
    InfiniteVolume.arrow]

/-- The all-forward configuration has positive mass under the actual uniform
measure. -/
theorem allForwardEnvironment_pos :
    0 < uniformMeasure 2 {allForwardEnvironment} := by
  rw [uniformMeasure, uniformPMF,
    PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton allForwardEnvironment)]
  simp

/-- The original physical horizontal forcing is nonzero on the two-torus. -/
theorem finiteVolume_two_phi_zero_ne_zero :
    (finiteVolumeStationaryModel 2).phi 0 ≠ 0 := by
  intro hzero
  have hs : (finiteVolumeStationaryModel 2).phi 0 =ᵐ[finiteVolumeMeasure 2]
      (fun _ => (0 : ℂ)) := by
    rw [hzero]
    exact Lp.coeFn_zero ℂ 2 (finiteVolumeMeasure 2)
  have hae : drift 0 =ᵐ[finiteVolumeMeasure 2] 0 :=
    ((finiteVolumeStationaryModel 2).coeFn_phi 0).symm.trans hs
  have htorus : (fun ω => drift 0 (periodicLift ω)) =ᵐ[uniformMeasure 2]
      (fun _ => 0) :=
    ae_of_ae_map (measurable_periodicLift 2).aemeasurable hae
  change ∀ᵐ ω ∂uniformMeasure 2, drift 0 (periodicLift ω) = 0 at htorus
  rw [ae_iff] at htorus
  have hsingleton : uniformMeasure 2 {allForwardEnvironment} = 0 := by
    apply measure_mono_null (Set.singleton_subset_iff.mpr ?_) htorus
    change drift 0 (periodicLift allForwardEnvironment) ≠ 0
    rw [drift_allForwardEnvironment]
    exact one_ne_zero
  exact (ne_of_gt allForwardEnvironment_pos) hsingleton

/-- The entire skew part vanishes on the lifted uniform two-torus model. -/
theorem finiteVolume_two_skewPart_eq_zero (v : (finiteVolumeStationaryModel 2).H) :
    (finiteVolumeStationaryModel 2).skewPart v = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_skewPart_ice (finiteVolumeStationaryModel 2) v,
    Lp.coeFn_zero ℂ 2 (finiteVolumeMeasure 2), twoTorus_skewGood_ae]
      with ω hskew hzero hgood
  calc
    (finiteVolumeStationaryModel 2).skewPart v ω = _ := hskew
    _ = 0 := skew_sum_eq_zero_of_twoTorusSkewGood hgood (fun η => v η)
    _ = (0 : (finiteVolumeStationaryModel 2).H) ω := hzero.symm

/-- The lifted two-torus environment generator is exactly symmetric. -/
theorem finiteVolume_two_G_eq_symmetricPart :
    (finiteVolumeStationaryModel 2).G = (finiteVolumeStationaryModel 2).symmetricPart := by
  rw [← (finiteVolumeStationaryModel 2).symmetricPart_add_skewPart]
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, finiteVolume_two_skewPart_eq_zero, add_zero]

/-- In particular, the original physical reversible-minimizer source is zero
at every positive mass, even though `phi 0` itself is nonzero. -/
theorem finiteVolume_two_original_reversibleSource_eq_zero {lambda : ℝ}
    (hlambda : 0 < lambda) :
    (finiteVolumeStationaryModel 2).skewPart
      (((finiteVolumeStationaryModel 2).dissipativeSkewPair.hEquiv hlambda).symm
        ((finiteVolumeStationaryModel 2).phi 0)) = 0 :=
  finiteVolume_two_skewPart_eq_zero _

/-- The original physical forcing has zero dual-skew energy at every positive
mass on the lifted uniform two-torus. -/
theorem finiteVolume_two_original_dualSkewEnergy_eq_zero {lambda : ℝ}
    (hlambda : 0 < lambda) :
    (finiteVolumeStationaryModel 2).dissipativeSkewPair.dualSkewEnergy
      hlambda ((finiteVolumeStationaryModel 2).phi 0) = 0 := by
  apply ((finiteVolumeStationaryModel 2).dissipativeSkewPair.dualSkewEnergy_eq_zero_iff_skew_reversibleMinimizer
    hlambda ((finiteVolumeStationaryModel 2).phi 0)).2
  exact finiteVolume_two_original_reversibleSource_eq_zero hlambda

/-- The normalized physical response amplitude of the original drift is zero
at every positive mass on the lifted uniform two-torus. -/
theorem finiteVolume_two_original_responseAmplitude_eq_zero {lambda : ℝ}
    (hlambda : 0 < lambda) :
    2 * (finiteVolumeStationaryModel 2).dissipativeSkewPair.hMinusEnergy
        hlambda ((finiteVolumeStationaryModel 2).phi 0) /
      (finiteVolumeStationaryModel 2).massiveResponse hlambda
        ((finiteVolumeStationaryModel 2).phi 0) - 1 = 0 := by
  let D := finiteVolumeStationaryModel 2
  let P := D.dissipativeSkewPair
  rw [D.dualEnergy_responseAmplitude_eq_two_defect_div_massiveResponse hlambda
    finiteVolume_two_phi_zero_ne_zero]
  have hdef : P.responseMinimizerDefect hlambda (D.phi 0) = 0 := by
    rw [P.responseMinimizerDefect_eq_hMinusEnergy_skew]
    apply (P.hMinusEnergy_eq_zero_iff hlambda _).2
    exact finiteVolume_two_skewPart_eq_zero _
  change 2 * P.responseMinimizerDefect hlambda (D.phi 0) /
    D.massiveResponse hlambda (D.phi 0) = 0
  rw [hdef]
  simp

end SquareIce.Analysis.TwoTorusPhysicalSourceObstruction
