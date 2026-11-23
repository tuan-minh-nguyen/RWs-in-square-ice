import SquareIce.TorusLimit.Symmetry
import SquareIce.Components.ActualComponentBandBridge

/-!
# Actual square-ice reversal and transposition identities for celiso

This module proves symmetry facts for the literal normalized heights and
`ActualBandData`, rather than adding an isotropy premise to a cell variational
problem.

* Global arrow reversal preserves selected spins, actual complementary
  components, their one-forms, finite-support potentials, dual fills and dual
  radii.  It negates opposite spins and hence negates the literal same-scale
  band, with exactly the same active component fibre.
* Consequently every reversal-even real observable has zero mixed integral
  against every actual band under every reversal-invariant law.  Finite torus
  and torus weak-cluster specializations use the already established uniform
  torus invariance; no Gibbs uniqueness is asserted.
* Transposition satisfies `h^T(x) = -h(swap x)`.  Together with stationarity,
  it proves equality of the two one-point quadratic forward-gradient entries
  at every lattice base point, both on finite tori and at every torus cluster.

Boundary: transposition alone does not prove cancellation of the mixed
forward-gradient `01` entry.  A one-axis reflection moves the forward vertical
edge, so that missing cancellation must not be smuggled into this theorem.
The results here are inputs to the actual celiso symmetry argument, not a
proof of the full cell matrix identity or of `thm:main`.
-/


open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce

namespace SquareIce
namespace CelisoSymmetry
open InfiniteVolume ComponentBandBridge

lemma signPow_neg (k : ℤ) : signPow (-k) = signPow k := by
  rcases Int.even_or_odd k with hk | hk
  · rw [signPow_of_even hk, signPow_of_even hk.neg]
  · rw [signPow_of_odd hk, signPow_of_odd hk.neg]

lemma evenSpin_neg_of_even {h : ℤ × ℤ → ℤ} {u : ℤ × ℤ}
    (hu : Even (h u)) : evenSpin (fun x => -h x) u = evenSpin h u := by
  obtain ⟨k, hk⟩ := hu
  have hq : (-h u) / 2 = -(h u / 2) := by omega
  unfold evenSpin
  dsimp only
  rw [hq, signPow_neg]

lemma oddSpin_neg_of_odd {h : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (hv : Odd (h v)) : oddSpin (fun x => -h x) v = -oddSpin h v := by
  obtain ⟨k, hk⟩ := hv
  have hq : (-h v - 1) / 2 = -((h v - 1) / 2 + 1) := by omega
  unfold oddSpin
  dsimp only
  rw [hq, signPow_neg, signPow_succ]

lemma evenSpin_reverse (ω : Environment) {u : ℤ × ℤ} (hu : EvenFace u) :
    evenSpin (normalizedHeight (SquareIce.reverse ω)) u = evenSpin (normalizedHeight ω) u := by
  rw [normalizedHeight_reverse]
  apply evenSpin_neg_of_even
  exact even_height (normalizedHeight_zero ω) (normalizedHeight_oneLipschitz ω) hu

lemma oddSpin_reverse (ω : Environment) {v : ℤ × ℤ} (hv : OddFace v) :
    oddSpin (normalizedHeight (SquareIce.reverse ω)) v = -oddSpin (normalizedHeight ω) v := by
  rw [normalizedHeight_reverse]
  apply oddSpin_neg_of_odd
  exact odd_height (normalizedHeight_zero ω) (normalizedHeight_oneLipschitz ω) hv

lemma oddOpenStep_reverse_iff (ω : Environment) (v w : ℤ × ℤ) :
    OddOpenStep (normalizedHeight (SquareIce.reverse ω)) v w ↔
      OddOpenStep (normalizedHeight ω) v w := by
  constructor <;>
    rintro ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
  · exact ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, by
      simpa only [evenSpin_reverse ω hu, evenSpin_reverse ω hz] using hs⟩
  · exact ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, by
      simpa only [evenSpin_reverse ω hu, evenSpin_reverse ω hz] using hs⟩

lemma complementComponent_reverse (ω : Environment) (seed : ℤ × ℤ) :
    complementComponent (normalizedHeight (SquareIce.reverse ω)) seed =
      complementComponent (normalizedHeight ω) seed := by
  ext w
  constructor <;> intro h
  · induction h with
    | rel x y hxy => exact Relation.EqvGen.rel _ _ ((oddOpenStep_reverse_iff ω x y).mp hxy)
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y q _ _ ihxy iyq => exact Relation.EqvGen.trans _ _ _ ihxy iyq
  · induction h with
    | rel x y hxy => exact Relation.EqvGen.rel _ _ ((oddOpenStep_reverse_iff ω x y).mpr hxy)
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y q _ _ ihxy iyq => exact Relation.EqvGen.trans _ _ _ ihxy iyq

lemma componentForm_reverse (ω : Environment) (seed : ℤ × ℤ) :
    componentForm 1 (evenSpin (normalizedHeight (SquareIce.reverse ω)))
        (complementComponent (normalizedHeight (SquareIce.reverse ω)) seed) =
      componentForm 1 (evenSpin (normalizedHeight ω))
        (complementComponent (normalizedHeight ω) seed) := by
  rw [complementComponent_reverse]
  funext u v
  rcases evenFace_or_oddFace u with hu | hu
  · rw [componentForm_even _ _ _ hu, componentForm_even _ _ _ hu,
      evenSpin_reverse ω hu]
  · have hu' := not_evenFace_of_oddFace hu
    rcases evenFace_or_oddFace v with hv | hv
    · simp only [componentForm, hu', if_false, hv, if_true,
        evenSpin_reverse ω hv]
    · have hv' := not_evenFace_of_oddFace hv
      simp [componentForm, hu', hv']

lemma componentPotential_reverse (ω : Environment) (seed : ℤ × ℤ)
    (hCr : (complementComponent (normalizedHeight (SquareIce.reverse ω)) seed).Finite)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) (x : ℤ × ℤ) :
    componentPotential (normalizedHeight (SquareIce.reverse ω)) seed hCr x =
      componentPotential (normalizedHeight ω) seed hC x := by
  have hgrad : HasGradient (componentPotential (normalizedHeight ω) seed hC)
      (componentForm 1 (evenSpin (normalizedHeight (SquareIce.reverse ω)))
        (complementComponent (normalizedHeight (SquareIce.reverse ω)) seed)) := by
    rw [componentForm_reverse]
    exact componentPotential_gradient _ _ _
  have heq := finiteSupported_primitive_unique
    (componentPotential_gradient (normalizedHeight (SquareIce.reverse ω)) seed hCr)
    hgrad
    (componentPotential_finite (normalizedHeight (SquareIce.reverse ω)) seed hCr)
    (componentPotential_finite (normalizedHeight ω) seed hC)
  exact congrFun heq x

lemma dualRadius_reverse (ω : Environment) (seed : ℤ × ℤ)
    (hCr : (complementComponent (normalizedHeight (SquareIce.reverse ω)) seed).Finite)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) :
    dualRadius (normalizedHeight (SquareIce.reverse ω)) seed hCr =
      dualRadius (normalizedHeight ω) seed hC := by
  have hsets : hCr.toFinset = hC.toFinset := by
    ext z
    simp only [Set.Finite.mem_toFinset]
    rw [complementComponent_reverse]
  have hbound : finiteCoordinateBound hCr = finiteCoordinateBound hC := by
    unfold finiteCoordinateBound
    rw [hsets]
  have hanchor : (exteriorGeometryOfFinite (s := 1)
      (sigma := evenSpin (normalizedHeight (SquareIce.reverse ω))) hCr).anchor =
      (exteriorGeometryOfFinite (s := 1)
        (sigma := evenSpin (normalizedHeight ω)) hC).anchor := by
    change exteriorAnchor (finiteCoordinateBound hCr) =
      exteriorAnchor (finiteCoordinateBound hC)
    rw [hbound]
  have hfill : dualFill (normalizedHeight (SquareIce.reverse ω)) seed hCr =
      dualFill (normalizedHeight ω) seed hC := by
    unfold dualFill
    rw [hanchor, componentForm_reverse]
  unfold dualRadius planeFill
  rw [hfill]

end CelisoSymmetry

namespace ComponentBandBridge.ActualBandData

variable {ι : Type*} (B : ActualBandData ι)

lemma components_reverse (x : ℤ × ℤ) (ω : Environment) :
    B.components x (SquareIce.reverse ω) = B.components x ω := by
  ext i
  rw [B.mem_components, B.mem_components]
  rw [CelisoSymmetry.componentPotential_reverse ω (B.seed i)
      (B.finiteComponent (SquareIce.reverse ω) i) (B.finiteComponent ω i) x,
    CelisoSymmetry.dualRadius_reverse ω (B.seed i)
      (B.finiteComponent (SquareIce.reverse ω) i) (B.finiteComponent ω i)]

lemma value_reverse (x : ℤ × ℤ) (ω : Environment) :
    B.value x (SquareIce.reverse ω) = -B.value x ω := by
  rw [B.value_eq_sum, B.value_eq_sum, B.components_reverse,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [CelisoSymmetry.oddSpin_reverse ω (B.oddSeed i),
    CelisoSymmetry.componentPotential_reverse ω (B.seed i)
      (B.finiteComponent (SquareIce.reverse ω) i) (B.finiteComponent ω i) x]
  push_cast
  ring

end ComponentBandBridge.ActualBandData

namespace CelisoSymmetry

open ComponentBandBridge

lemma integral_even_mul_odd_eq_zero {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (F G : Environment → ℝ) (hF : ∀ ω, F (SquareIce.reverse ω) = F ω)
    (hG : ∀ ω, G (SquareIce.reverse ω) = -G ω) :
    ∫ ω, F ω * G ω ∂μ = 0 := by
  have hcomp : ∫ ω, F (SquareIce.reverse ω) * G (SquareIce.reverse ω) ∂μ =
      ∫ ω, F ω * G ω ∂μ := by
    exact MeasurePreserving.integral_comp' (f := InfiniteVolume.reverseEquiv) hrev (fun ω : Environment => F ω * G ω)
  have hodd : ∫ ω, F (SquareIce.reverse ω) * G (SquareIce.reverse ω) ∂μ =
      -∫ ω, F ω * G ω ∂μ := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with ω
    rw [hF, hG]
    ring
  have hz := hcomp.symm.trans hodd
  linarith

lemma integral_even_mul_band_eq_zero {ι : Type*} {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (B : ActualBandData ι) (F : Environment → ℝ)
    (hF : ∀ ω, F (SquareIce.reverse ω) = F ω) (x : ℤ × ℤ) :
    ∫ ω, F ω * B.value x ω ∂μ = 0 := by
  exact integral_even_mul_odd_eq_zero hrev F (B.value x) hF (B.value_reverse x)

lemma integral_band_eq_zero {ι : Type*} {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (B : ActualBandData ι) (x : ℤ × ℤ) :
    ∫ ω, B.value x ω ∂μ = 0 := by
  have h := integral_even_mul_band_eq_zero hrev B (fun _ => 1) (fun _ => rfl) x
  simpa only [one_mul] using h


open TorusLimit

@[simp] lemma swapPoint_add_height (x y : ℤ × ℤ) :
    swapPoint (x + y) = swapPoint x + swapPoint y := by
  apply Prod.ext <;> rfl

@[simp] lemma swapPoint_sub_height (x y : ℤ × ℤ) :
    swapPoint (x - y) = swapPoint x - swapPoint y := by
  apply Prod.ext <;> rfl

@[simp] lemma swapPoint_zero_height : swapPoint (0 : ℤ × ℤ) = 0 := rfl

/-- Transposition reverses the normalized height and swaps its arguments.
The minus sign is forced by the orientation in `HeightRep`. -/
lemma normalizedHeight_transpose (ω : Environment) (x : ℤ × ℤ) :
    normalizedHeight (transposeEnvironment ω) x = -normalizedHeight ω (swapPoint x) := by
  let f : ℤ × ℤ → ℤ := fun y => -normalizedHeight ω (swapPoint y)
  have hf : f = normalizedHeight (transposeEnvironment ω) := by
    apply normalizedHeight_unique
    · simp only [f]
      exact neg_eq_zero.mpr (normalizedHeight_zero ω)
    · intro y
      have hs := normalizedHeight_rep ω (swapPoint y)
      constructor
      · change ω.omega2 (swapPoint y) = _
        rw [hs.2]
        dsimp only [f]
        rw [swapPoint_sub_height]
        simp only [swapPoint]
        ring
      · change ω.omega1 (swapPoint y) = _
        rw [hs.1]
        dsimp only [f]
        rw [swapPoint_sub_height]
        simp only [swapPoint]
        ring
  exact congrFun hf x |>.symm

/-- Forward normalized-height increment in an oriented coordinate. -/
def heightGradient (i : InfiniteVolume.Axis) (x : ℤ × ℤ) (ω : Environment) : ℝ :=
  (normalizedHeight ω (x + InfiniteVolume.step i) : ℝ) - normalizedHeight ω x

lemma heightGradient_reverse (i : InfiniteVolume.Axis) (x : ℤ × ℤ) (ω : Environment) :
    heightGradient i x (SquareIce.reverse ω) = -heightGradient i x ω := by
  simp only [heightGradient, normalizedHeight_reverse]
  push_cast
  ring

lemma heightGradient_translate (i : InfiniteVolume.Axis) (z x : ℤ × ℤ)
    (ω : Environment) :
    heightGradient i x (translate z ω) = heightGradient i (x + z) ω := by
  simp only [heightGradient, normalizedHeight_translate]
  push_cast
  rw [add_assoc]
  ring

lemma heightGradient_transpose (i : InfiniteVolume.Axis) (x : ℤ × ℤ)
    (ω : Environment) :
    heightGradient i x (transposeEnvironment ω) =
      -heightGradient (TorusLimit.axisSwap i) (swapPoint x) ω := by
  fin_cases i <;>
    simp [heightGradient, InfiniteVolume.step, normalizedHeight_transpose,
      TorusLimit.axisSwap] <;> abel

/-- The two-entry height-gradient covariance kernel. -/
noncomputable def heightGradientProductMoment (μ : Measure Environment)
    (i j : InfiniteVolume.Axis) (x y : ℤ × ℤ) : ℝ :=
  ∫ ω, heightGradient i x ω * heightGradient j y ω ∂μ

/-- A measurable equivalence for the already-proved transposition involution. -/
def transposeMeasurableEquiv : Environment ≃ᵐ Environment where
  toFun := transposeEnvironment
  invFun := transposeEnvironment
  left_inv := transposeEnvironment_transposeEnvironment
  right_inv := transposeEnvironment_transposeEnvironment
  measurable_toFun := measurable_transposeEnvironment
  measurable_invFun := measurable_transposeEnvironment

lemma measurePreserving_transpose_finiteVolume (n : ℕ) [NeZero n] :
    MeasurePreserving transposeEnvironment (finiteVolumeMeasure n) (finiteVolumeMeasure n) := by
  exact ⟨measurable_transposeEnvironment, finiteVolumeMeasure_transpose n⟩

lemma measurePreserving_reverse_finiteVolume (n : ℕ) [NeZero n] :
    MeasurePreserving SquareIce.reverse (finiteVolumeMeasure n) (finiteVolumeMeasure n) := by
  exact ⟨InfiniteVolume.measurable_reverse, finiteVolumeMeasure_reverse n⟩

lemma heightGradientProductMoment_transpose {μ : Measure Environment}
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (i j : InfiniteVolume.Axis) (x y : ℤ × ℤ) :
    heightGradientProductMoment μ i j x y =
      heightGradientProductMoment μ (TorusLimit.axisSwap i) (TorusLimit.axisSwap j)
        (swapPoint x) (swapPoint y) := by
  unfold heightGradientProductMoment
  have hcomp : ∫ ω, heightGradient i x (transposeEnvironment ω) *
      heightGradient j y (transposeEnvironment ω) ∂μ =
      ∫ ω, heightGradient i x ω * heightGradient j y ω ∂μ := by
    exact MeasurePreserving.integral_comp' (f := transposeMeasurableEquiv) htrans
      (fun ω : Environment => heightGradient i x ω * heightGradient j y ω)
  rw [← hcomp]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [heightGradient_transpose, heightGradient_transpose]
  ring

lemma heightGradientProductMoment_translate {μ : Measure Environment}
    (hstat : ∀ z : ℤ × ℤ, MeasurePreserving (translate z) μ μ)
    (i j : InfiniteVolume.Axis) (x y z : ℤ × ℤ) :
    heightGradientProductMoment μ i j (x + z) (y + z) =
      heightGradientProductMoment μ i j x y := by
  unfold heightGradientProductMoment
  have hcomp : ∫ ω, heightGradient i x (translate z ω) *
      heightGradient j y (translate z ω) ∂μ =
      ∫ ω, heightGradient i x ω * heightGradient j y ω ∂μ := by
    exact MeasurePreserving.integral_comp' (f := InfiniteVolume.translateEquiv z)
      (hstat z) (fun ω : Environment => heightGradient i x ω * heightGradient j y ω)
  simp only [heightGradient_translate] at hcomp
  exact hcomp

/-- At one base point the two diagonal quadratic entries agree.  Transposition
and stationarity are both used: transposition alone only moves the base point. -/
lemma integral_heightGradient_sq_isotropic
    {μ : Measure Environment}
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (hstat : ∀ z : ℤ × ℤ, MeasurePreserving (translate z) μ μ)
    (x : ℤ × ℤ) :
    (∫ ω, (heightGradient 0 x ω) ^ 2 ∂μ) =
      ∫ ω, (heightGradient 1 x ω) ^ 2 ∂μ := by
  have ht := heightGradientProductMoment_transpose htrans 0 0 x x
  have hs := heightGradientProductMoment_translate hstat 1 1
    (swapPoint x) (swapPoint x) (x - swapPoint x)
  have hx : swapPoint x + (x - swapPoint x) = x := by abel
  rw [hx] at hs
  simp only [TorusLimit.axisSwap] at ht
  unfold heightGradientProductMoment at ht hs
  simp only [pow_two]
  exact ht.trans hs.symm


lemma measurePreserving_translate_finiteVolume (n : ℕ) [NeZero n] (z : ℤ × ℤ) :
    MeasurePreserving (translate z) (finiteVolumeMeasure n) (finiteVolumeMeasure n) := by
  exact ⟨InfiniteVolume.measurable_translate z, finiteVolumeMeasure_translate n z⟩

/-- Actual finite-torus covariance diagonal: the two axes have the same
one-point quadratic gradient expectation. -/
lemma integral_heightGradient_sq_isotropic_finiteVolume (n : ℕ) [NeZero n]
    (x : ℤ × ℤ) :
    (∫ ω, (heightGradient 0 x ω) ^ 2 ∂finiteVolumeMeasure n) =
      ∫ ω, (heightGradient 1 x ω) ^ 2 ∂finiteVolumeMeasure n := by
  exact integral_heightGradient_sq_isotropic
    (measurePreserving_transpose_finiteVolume n)
    (measurePreserving_translate_finiteVolume n) x

/-- The same exact diagonal identity passes to every weak cluster point of the
actual unconditioned torus sequence. -/
lemma integral_heightGradient_sq_isotropic_of_torus_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (TorusLimit.torusProbability ∘ φ) Filter.atTop (nhds π))
    (x : ℤ × ℤ) :
    (∫ ω, (heightGradient 0 x ω) ^ 2 ∂(π : Measure Environment)) =
      ∫ ω, (heightGradient 1 x ω) ^ 2 ∂(π : Measure Environment) := by
  exact integral_heightGradient_sq_isotropic
    (TorusLimit.measurePreserving_transpose_of_torus_cluster hlim)
    (TorusLimit.measurePreserving_translate_of_torus_cluster hlim) x

/-- Reversal cancellation on each actual finite torus law. -/
lemma integral_even_mul_band_eq_zero_finiteVolume {ι : Type*}
    (n : ℕ) [NeZero n] (B : ActualBandData ι) (F : Environment → ℝ)
    (hF : ∀ ω, F (SquareIce.reverse ω) = F ω) (x : ℤ × ℤ) :
    ∫ ω, F ω * B.value x ω ∂finiteVolumeMeasure n = 0 := by
  exact integral_even_mul_band_eq_zero
    (measurePreserving_reverse_finiteVolume n) B F hF x

/-- Reversal cancellation at every weak cluster point, with no uniqueness or
Gibbs-law assertion. -/
lemma integral_even_mul_band_eq_zero_of_torus_cluster {ι : Type*}
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (TorusLimit.torusProbability ∘ φ) Filter.atTop (nhds π))
    (B : ActualBandData ι) (F : Environment → ℝ)
    (hF : ∀ ω, F (SquareIce.reverse ω) = F ω) (x : ℤ × ℤ) :
    ∫ ω, F ω * B.value x ω ∂(π : Measure Environment) = 0 := by
  exact integral_even_mul_band_eq_zero
    (TorusLimit.measurePreserving_reverse_of_torus_cluster hlim) B F hF x

lemma heightSecondFunction_reverse (x y : ℤ × ℤ) (ω : Environment) :
    heightSecondFunction x y (SquareIce.reverse ω) = heightSecondFunction x y ω := by
  simp only [heightSecondFunction, heightDifferenceFunction,
    normalizedHeight_reverse]
  push_cast
  ring

/-- A concrete cubic cancellation between the reversal-even height quadratic
and any actual same-scale component band. -/
lemma integral_heightSecond_mul_band_eq_zero {ι : Type*}
    {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (B : ActualBandData ι) (x a b : ℤ × ℤ) :
    ∫ ω, heightSecondFunction a b ω * B.value x ω ∂μ = 0 := by
  exact integral_even_mul_band_eq_zero hrev B (heightSecondFunction a b)
    (heightSecondFunction_reverse a b) x

#print axioms normalizedHeight_transpose
#print axioms ComponentBandBridge.ActualBandData.components_reverse
#print axioms ComponentBandBridge.ActualBandData.value_reverse
#print axioms integral_even_mul_band_eq_zero
#print axioms integral_heightSecond_mul_band_eq_zero
#print axioms integral_heightGradient_sq_isotropic
#print axioms integral_heightGradient_sq_isotropic_finiteVolume
#print axioms integral_heightGradient_sq_isotropic_of_torus_cluster
#print axioms integral_even_mul_band_eq_zero_of_torus_cluster

end CelisoSymmetry
end SquareIce
