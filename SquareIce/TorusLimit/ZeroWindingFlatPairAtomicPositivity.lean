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

import SquareIce.TorusLimit.ZeroWindingRemoteConditionalSignLaw
import SquareIce.TorusLimit.BalancedWeakLimit

/-!
# Positive atomic flat-pair fibres in finite torus laws

The uniform finite torus laws assign strictly positive mass to every atom in
their state space. The genuine flat-odd zero-winding height supplies one atom
in the unsigned two-flat-star event at every pair of distinct odd residue
classes. This proves strict positivity for the actual finite-volume
zero-winding and balanced pushforward laws, including their intersection with
an explicit normalized-height cylinder containing that atom.

On the flat-odd cylinder, the existing exact remote sign identity therefore
specializes to a genuine conditional four-sign probability law. These are
finite-volume assertions. No volume-uniform lower bound, positivity at an
infinite-volume weak cluster point, full-plane DLR property, or open-support
statement is inferred.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.FlatStar

open InfiniteVolume EnvironmentCompact

noncomputable section

open Classical

/-- The explicit flat-odd representative in the zero-winding state space. -/
private noncomputable def flatOddZero (m : ℕ) [NeZero (2 * m)] :
    ZeroWindingEnvironment (2 * m) :=
  zeroWindingEnvironmentOfHeight (2 * m) (flatOddTorusHeight m)

/-- Its balanced projection. -/
private noncomputable def flatOddBalanced (m : ℕ) [NeZero (2 * m)] :
    BalancedEnvironment (2 * m) :=
  ⟨(flatOddZero m).1, (flatOddZero m).2.1⟩

private lemma flatOddZero_certificate (m : ℕ) [NeZero (2 * m)]
    {x y : Lattice} (hx : OddFace x) (hy : OddFace y)
    (hne : vertexMod (2 * m) x ≠ vertexMod (2 * m) y) :
    FlatPairCertificateAt (2 * m) (zeroWindingHeight (flatOddZero m)).1.1 x y := by
  rw [flatOddZero, zeroWindingHeight_environmentOfHeight]
  exact ⟨flatStarAt_flatOddHeight hx, flatStarAt_flatOddHeight hy, hne⟩

private lemma flatOddZero_mem_flatPair (m : ℕ) [NeZero (2 * m)]
    {x y : Lattice} (hx : OddFace x) (hy : OddFace y) :
    periodicLift (flatOddZero m).1 ∈ FlatPairEvent x y := by
  change FlatPairAtHeight (normalizedHeight (periodicLift (flatOddZero m).1)) x y
  rw [normalizedHeight_periodicLift_eq_zeroWindingHeight,
    flatOddZero, zeroWindingHeight_environmentOfHeight]
  exact ⟨flatStarAt_flatOddHeight hx, flatStarAt_flatOddHeight hy⟩

private lemma flatOddZero_mem_finiteFlatPair (m : ℕ) [NeZero (2 * m)]
    {x y : Lattice} (hx : OddFace x) (hy : OddFace y)
    (hne : vertexMod (2 * m) x ≠ vertexMod (2 * m) y) :
    periodicLift (flatOddZero m).1 ∈ FiniteFlatPairEvent (2 * m) x y :=
  (periodicLift_mem_finiteFlatPairEvent_iff (2 * m) x y (flatOddZero m)).mpr
    (flatOddZero_certificate m hx hy hne)

private lemma flatOddBalanced_mem_flatPair (m : ℕ) [NeZero (2 * m)]
    {x y : Lattice} (hx : OddFace x) (hy : OddFace y) :
    periodicLift (flatOddBalanced m).1 ∈ FlatPairEvent x y := by
  exact flatOddZero_mem_flatPair m hx hy

private lemma flatOddZero_height (m : ℕ) [NeZero (2 * m)] (z : Lattice) :
    normalizedHeight (periodicLift (flatOddZero m).1) z = flatOddHeight z := by
  rw [normalizedHeight_periodicLift_eq_zeroWindingHeight,
    flatOddZero, zeroWindingHeight_environmentOfHeight]
  rfl

private lemma flatOddZero_mem_normalizedHeightCylinder
    (m : ℕ) [NeZero (2 * m)] (I : Finset Lattice) (S : Set (I → ℤ))
    (hS : (fun z : I => flatOddHeight z.1) ∈ S) :
    periodicLift (flatOddZero m).1 ∈ normalizedHeightCylinder I S := by
  change (fun z : I => normalizedHeight (periodicLift (flatOddZero m).1) z.1) ∈ S
  simpa only [flatOddZero_height] using hS

/-- One known atom gives a positive normalized-cardinality mass after any
measurable pushforward of a finite uniform law. -/
private lemma measureReal_map_uniform_pos_of_mem
    {α β : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] {f : α → β} (hf : Measurable f)
    {A : Set β} (hA : MeasurableSet A) {a : α} (ha : f a ∈ A) :
    0 < (Measure.map f (PMF.uniformOfFintype α).toMeasure).real A := by
  rw [map_measureReal_apply hf hA]
  let _ : Fintype (f ⁻¹' A) := Fintype.ofFinite _
  rw [Measure.real_def, PMF.toMeasure_uniformOfFintype_apply _ (hA.preimage hf)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  have ha' : a ∈ f ⁻¹' A := ha
  have hnum : 0 < Fintype.card (f ⁻¹' A) :=
    Fintype.card_pos_iff.mpr ⟨⟨a, ha'⟩⟩
  have hden : 0 < Fintype.card α := Fintype.card_pos
  exact div_pos (by exact_mod_cast hnum) (by exact_mod_cast hden)

private lemma zeroWinding_pos_of_flatOdd_mem
    (m : ℕ) [NeZero (2 * m)] [Nonempty (ZeroWindingEnvironment (2 * m))]
    {A : Set Environment} (hA : MeasurableSet A)
    (hmem : periodicLift (flatOddZero m).1 ∈ A) :
    0 < (zeroWindingFiniteVolumeMeasure (2 * m)).real A := by
  unfold zeroWindingFiniteVolumeMeasure zeroWindingMeasure
  exact measureReal_map_uniform_pos_of_mem
    (measurable_zeroWindingLift (2 * m)) hA hmem

private lemma balanced_pos_of_flatOdd_mem
    (m : ℕ) [NeZero (2 * m)] [Nonempty (BalancedEnvironment (2 * m))]
    {A : Set Environment} (hA : MeasurableSet A)
    (hmem : periodicLift (flatOddBalanced m).1 ∈ A) :
    0 < (balancedFiniteVolumeMeasure (2 * m)).real A := by
  unfold balancedFiniteVolumeMeasure balancedMeasure
  exact measureReal_map_uniform_pos_of_mem
    (measurable_balancedLift (2 * m)) hA hmem

/-- The unsigned flat-pair event has strictly positive mass under every
positive-even finite zero-winding torus law, whenever the two odd centres have
distinct residues. -/
theorem measureReal_zeroWindingFiniteVolumeMeasure_flatPair_pos
    (m : ℕ) [NeZero (2 * m)] [Nonempty (ZeroWindingEnvironment (2 * m))]
    {x y : Lattice} (hx : OddFace x) (hy : OddFace y) :
    0 < (zeroWindingFiniteVolumeMeasure (2 * m)).real (FlatPairEvent x y) := by
  exact zeroWinding_pos_of_flatOdd_mem m
    (isClopen_flatPairEvent x y).1.measurableSet
    (flatOddZero_mem_flatPair m hx hy)

/-- The same unsigned event is nonnull for the larger balanced finite-volume
law. Balancedness itself imposes no second-winding condition here. -/
theorem measureReal_balancedFiniteVolumeMeasure_flatPair_pos
    (m : ℕ) [NeZero (2 * m)] [Nonempty (BalancedEnvironment (2 * m))]
    {x y : Lattice} (hx : OddFace x) (hy : OddFace y) :
    0 < (balancedFiniteVolumeMeasure (2 * m)).real (FlatPairEvent x y) := by
  exact balanced_pos_of_flatOdd_mem m
    (isClopen_flatPairEvent x y).1.measurableSet
    (flatOddBalanced_mem_flatPair m hx hy)

/-- Indexed form of finite zero-winding unsigned flat-pair positivity. -/
theorem measureReal_zeroWindingProbability_flatPair_pos
    (k : ℕ) {x y : Lattice} (hx : OddFace x) (hy : OddFace y) :
    0 < (zeroWindingProbability k : Measure Environment).real
      (FlatPairEvent x y) :=
  measureReal_zeroWindingFiniteVolumeMeasure_flatPair_pos (k + 1) hx hy

/-- Indexed form of finite balanced unsigned flat-pair positivity. -/
theorem measureReal_balancedProbability_flatPair_pos
    (k : ℕ) {x y : Lattice} (hx : OddFace x) (hy : OddFace y) :
    0 < (balancedProbability k : Measure Environment).real
      (FlatPairEvent x y) :=
  measureReal_balancedFiniteVolumeMeasure_flatPair_pos (k + 1) hx hy

/-- The flat-odd normalized-height cylinder has positive intersection with the
unsigned flat-pair event under the actual finite zero-winding law. -/
theorem measureReal_zeroWindingProbability_flatPair_inter_cylinder_pos
    (k : ℕ) (I : Finset Lattice) (S : Set (I → ℤ))
    {x y : Lattice} (hx : OddFace x) (hy : OddFace y)
    (hS : (fun z : I => flatOddHeight z.1) ∈ S) :
    0 < (zeroWindingProbability k : Measure Environment).real
      (FlatPairEvent x y ∩ normalizedHeightCylinder I S) := by
  exact zeroWinding_pos_of_flatOdd_mem (k + 1)
    ((isClopen_flatPairEvent x y).1.measurableSet.inter
      (isClopen_normalizedHeightCylinder I S).1.measurableSet)
    ⟨flatOddZero_mem_flatPair (k + 1) hx hy,
      flatOddZero_mem_normalizedHeightCylinder (k + 1) I S hS⟩

private lemma finiteFlatPairRemote_eq_full_of_ne
    {C : Set Environment} (n : ℕ) (x y : Lattice)
    (hne : vertexMod n x ≠ vertexMod n y) :
    FiniteFlatPairRemoteEvent C n x y = FlatPairEvent x y ∩ C := by
  ext ω
  simp [FiniteFlatPairRemoteEvent, FiniteFlatPairEvent, FlatPairEvent, hne]

private lemma finiteFlatSignedRemote_eq_full_of_ne
    {C : Set Environment} (n : ℕ) (x y : Lattice) (s : Bool → Bool)
    (hne : vertexMod n x ≠ vertexMod n y) :
    FiniteFlatSignedRemoteEvent C n x y s = FlatSignedEvent x y s ∩ C := by
  ext ω
  simp [FiniteFlatSignedRemoteEvent, FiniteFlatSignedEvent, FlatSignedEvent, hne]

private lemma flatPair_inter_flatSigned_cylinder
    (x y : Lattice) (s : Bool → Bool) (C : Set Environment) :
    (FlatPairEvent x y ∩ C) ∩ FlatSignedEvent x y s =
      FlatSignedEvent x y s ∩ C := by
  ext ω
  simp only [Set.mem_inter_iff, FlatSignedEvent, FlatSignedAtHeight,
    Set.mem_ofPred_eq]
  tauto

/-- On the proved-nonnull flat-odd cylinder, the finite zero-winding physical
sign pair has exact conditional probability `1/4` in every state. -/
theorem cond_zeroWindingProbability_flatSigned_of_flatOdd_cylinder
    (k : ℕ) (I : Finset Lattice) (S : Set (I → ℤ))
    {x y : Lattice} (hx : OddFace x) (hy : OddFace y)
    (hne : vertexMod (2 * (k + 1)) x ≠ vertexMod (2 * (k + 1)) y)
    (hsepX : ∀ z ∈ I, vertexMod (2 * (k + 1)) z ≠ vertexMod (2 * (k + 1)) x)
    (hsepY : ∀ z ∈ I, vertexMod (2 * (k + 1)) z ≠ vertexMod (2 * (k + 1)) y)
    (hS : (fun z : I => flatOddHeight z.1) ∈ S) (s : Bool → Bool) :
    ((zeroWindingProbability k : Measure Environment)[|
      FlatPairEvent x y ∩ normalizedHeightCylinder I S]).real
        (FlatSignedEvent x y s) = (1 / 4 : ℝ) := by
  let μ : Measure Environment := zeroWindingProbability k
  let C : Set Environment := normalizedHeightCylinder I S
  have hC : IsClopen C := isClopen_normalizedHeightCylinder I S
  have hcommon : MeasurableSet (FlatPairEvent x y ∩ C) :=
    (isClopen_flatPairEvent x y).1.measurableSet.inter hC.1.measurableSet
  have hpos : 0 < μ.real (FlatPairEvent x y ∩ C) :=
    measureReal_zeroWindingProbability_flatPair_inter_cylinder_pos
      k I S hx hy hS
  have hne' : μ.real (FlatPairEvent x y ∩ C) ≠ 0 := ne_of_gt hpos
  have hr :=
    measureReal_zeroWinding_finiteFlatSignedRemote_eq_quarter_flatPairRemote
      hC (2 * (k + 1)) I
      (fun ω η h => mem_normalizedHeightCylinder_iff_of_eqOn I S ω η h)
      x y hsepX hsepY s
  rw [finiteFlatSignedRemote_eq_full_of_ne (2 * (k + 1)) x y s hne,
    finiteFlatPairRemote_eq_full_of_ne (2 * (k + 1)) x y hne] at hr
  change μ.real (FlatSignedEvent x y s ∩ C) =
    (1 / 4 : ℝ) * μ.real (FlatPairEvent x y ∩ C) at hr
  change ((μ[|FlatPairEvent x y ∩ C]).real
    (FlatSignedEvent x y s) = (1 / 4 : ℝ))
  simp only [Measure.real_def, ProbabilityTheory.cond_apply hcommon,
    flatPair_inter_flatSigned_cylinder, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (μ (FlatPairEvent x y ∩ C)).toReal ≠ 0 at hne'
  change (μ (FlatSignedEvent x y s ∩ C)).toReal =
    (1 / 4 : ℝ) * (μ (FlatPairEvent x y ∩ C)).toReal at hr
  rw [hr]
  norm_num only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  field_simp

end

end SquareIce.TorusLimit.FlatStar
