import SquareIce.Components.Bands.MarkedActualBand
import SquareIce.Components.Geometry.ZeroEvenCircuit
import SquareIce.Components.Radius.Tails

/-!
# Almost-everywhere finite actual-component bands

The old `ActualBandData` interface requires all marked complementary components
to be finite on every environment. This module uses the literal components:
on the finite-component event it keeps the DKKLM potential and radius, and on
the infinite-component event its potential is zero. No law is constructed.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce
namespace ComponentBandBridge

open Components InfiniteVolume InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

/-- The literal event that the actual complementary component at `seed` is
finite. Its measurability is proved from finite-height-cylinder persistence. -/
def FiniteComponentAt (seed : Lattice) (ω : Environment) : Prop :=
  (complementComponent (normalizedHeight ω) seed).Finite

lemma heightLocallyPersistent_finiteComponentAt (seed : Lattice) :
    HeightLocallyPersistent (FiniteComponentAt seed) := by
  intro ω hC
  let R := finiteCoordinateBound hC
  refine ⟨boxFaces (R + 1), fun η hη => ?_⟩
  have hcomp := complementComponent_eq_of_agree_on_box hC
    (fun z hz => (hη z hz).symm) (containedInBox_finiteCoordinateBound hC)
  change (complementComponent (normalizedHeight η) seed).Finite
  rw [hcomp]
  exact hC

lemma measurableSet_finiteComponentAt (seed : Lattice) :
    MeasurableSet {ω | FiniteComponentAt seed ω} :=
  measurableSet_of_heightLocallyPersistent
    (heightLocallyPersistent_finiteComponentAt seed)

/-- The actual component potential on its finite-component event, extended by
zero only where that component is infinite. -/
noncomputable def componentPotentialOrZero (h : Lattice → ℤ) (seed x : Lattice) : ℤ :=
  if hC : (complementComponent h seed).Finite then
    componentPotential h seed hC x
  else 0

@[simp] lemma componentPotentialOrZero_of_finite {h : Lattice → ℤ} {seed x : Lattice}
    (hC : (complementComponent h seed).Finite) :
    componentPotentialOrZero h seed x = componentPotential h seed hC x := by
  simp [componentPotentialOrZero, hC]

@[simp] lemma componentPotentialOrZero_of_infinite {h : Lattice → ℤ} {seed x : Lattice}
    (hC : ¬ (complementComponent h seed).Finite) :
    componentPotentialOrZero h seed x = 0 := by
  simp [componentPotentialOrZero, hC]

lemma finite_of_componentPotentialOrZero_ne_zero {h : Lattice → ℤ} {seed x : Lattice}
    (hx : componentPotentialOrZero h seed x ≠ 0) :
    (complementComponent h seed).Finite := by
  by_contra hC
  exact hx (componentPotentialOrZero_of_infinite hC)

lemma heightLocallyPersistent_componentPotential_eq (seed x : Lattice) (n : ℤ) :
    HeightLocallyPersistent (fun ω => ∃ hC : FiniteComponentAt seed ω,
      componentPotential (normalizedHeight ω) seed hC x = n) := by
  rintro ω ⟨hC, hpot⟩
  let R := finiteCoordinateBound hC
  refine ⟨boxFaces (R + 1), fun η hη => ?_⟩
  have hagree : ∀ z ∈ boxFaces (R + 1),
      normalizedHeight ω z = normalizedHeight η z := fun z hz => (hη z hz).symm
  have hcomp := complementComponent_eq_of_agree_on_box hC hagree
    (containedInBox_finiteCoordinateBound hC)
  have hCη : FiniteComponentAt seed η := by
    change (complementComponent (normalizedHeight η) seed).Finite
    rw [hcomp]
    exact hC
  refine ⟨hCη, ?_⟩
  exact (componentData_eq_of_agree_on_box hC hCη hagree
    (containedInBox_finiteCoordinateBound hC) x).2.1.trans hpot

lemma measurableSet_componentPotential_eq (seed x : Lattice) (n : ℤ) :
    MeasurableSet {ω | ∃ hC : FiniteComponentAt seed ω,
      componentPotential (normalizedHeight ω) seed hC x = n} :=
  measurableSet_of_heightLocallyPersistent
    (heightLocallyPersistent_componentPotential_eq seed x n)

/-- The zero-on-infinite extension is genuinely measurable, not merely an
almost-everywhere measurable representative. -/
theorem measurable_componentPotentialOrZero (seed x : Lattice) :
    Measurable (fun ω => componentPotentialOrZero (normalizedHeight ω) seed x) := by
  apply measurable_to_countable
  intro y
  let n := componentPotentialOrZero (normalizedHeight y) seed x
  change MeasurableSet ((fun ω => componentPotentialOrZero (normalizedHeight ω) seed x) ⁻¹' {n})
  let A : Set Environment := {ω | ∃ hC : FiniteComponentAt seed ω,
    componentPotential (normalizedHeight ω) seed hC x = n}
  let F : Set Environment := {ω | FiniteComponentAt seed ω}
  have hA : MeasurableSet A := measurableSet_componentPotential_eq seed x n
  have hF : MeasurableSet F := measurableSet_finiteComponentAt seed
  have hpre : (fun ω => componentPotentialOrZero (normalizedHeight ω) seed x) ⁻¹' {n} =
      if n = 0 then A ∪ Fᶜ else A := by
    ext ω
    by_cases hC : FiniteComponentAt seed ω
    · have hval : componentPotentialOrZero (normalizedHeight ω) seed x =
          componentPotential (normalizedHeight ω) seed hC x :=
        componentPotentialOrZero_of_finite hC
      split_ifs with hn
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
          Set.mem_compl_iff]
        rw [hval]
        constructor
        · intro hp
          exact Or.inl ⟨hC, hp⟩
        · rintro (⟨hC', hp⟩ | hnF)
          · exact hp
          · exact (hnF hC).elim
      · simp only [Set.mem_preimage, Set.mem_singleton_iff]
        rw [hval]
        constructor
        · intro hp
          exact ⟨hC, hp⟩
        · rintro ⟨hC', hp⟩
          exact hp
    · have hval : componentPotentialOrZero (normalizedHeight ω) seed x = 0 :=
        componentPotentialOrZero_of_infinite hC
      split_ifs with hn
      · simp [hval, F, hC, hn]
      · have hn' : (0 : ℤ) ≠ n := Ne.symm hn
        simp [hval, hn', A, hC]
  rw [hpre]
  split_ifs
  · exact hA.union hF.compl
  · exact hA

/-- Marked actual-component data whose finiteness is supplied only almost
surely for `D.π`. The geometry remains the literal `normalizedHeight` geometry. -/
structure AEActualBandData (D : StationaryModel) (ι : Type*) where
  seed : ι → Lattice
  oddSeed : ∀ i, OddFace (seed i)
  seed_injective : Function.Injective seed
  scale : ℝ
  finiteComponent_ae : ∀ i, ∀ᵐ ω ∂D.π, FiniteComponentAt (seed i) ω

end
end ComponentBandBridge
end SquareIce


namespace SquareIce
namespace ComponentBandBridge

open Components InfiniteVolume InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

namespace AEActualBandData

variable {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)

/-- One component is active exactly when its literal complementary component
is finite, its actual potential is nonzero at `x`, and its actual dual radius
lies in `(scale, 2*scale]`. -/
def IsActiveAt (i : ι) (x : Lattice) (ω : Environment) : Prop :=
  ∃ hC : FiniteComponentAt (B.seed i) ω,
    componentPotential (normalizedHeight ω) (B.seed i) hC x ≠ 0 ∧
    B.scale < dualRadius (normalizedHeight ω) (B.seed i) hC ∧
    dualRadius (normalizedHeight ω) (B.seed i) hC ≤ 2 * B.scale

lemma heightLocallyPersistent_isActiveAt (i : ι) (x : Lattice) :
    HeightLocallyPersistent (B.IsActiveAt i x) := by
  rintro ω ⟨hC, hactive, hlow, hupp⟩
  let R := finiteCoordinateBound hC
  refine ⟨boxFaces (R + 1), fun η hη => ?_⟩
  have hagree : ∀ z ∈ boxFaces (R + 1),
      normalizedHeight ω z = normalizedHeight η z := fun z hz => (hη z hz).symm
  have hcomp := complementComponent_eq_of_agree_on_box hC hagree
    (containedInBox_finiteCoordinateBound hC)
  have hCη : FiniteComponentAt (B.seed i) η := by
    change (complementComponent (normalizedHeight η) (B.seed i)).Finite
    rw [hcomp]
    exact hC
  refine ⟨hCη, ?_⟩
  have hd := componentData_eq_of_agree_on_box hC hCη hagree
    (containedInBox_finiteCoordinateBound hC) x
  rw [hd.2.1, hd.2.2.2.1]
  exact ⟨hactive, hlow, hupp⟩

lemma measurableSet_isActiveAt (i : ι) (x : Lattice) :
    MeasurableSet {ω | B.IsActiveAt i x ω} :=
  measurableSet_of_heightLocallyPersistent (B.heightLocallyPersistent_isActiveAt i x)

/-- Only seeds in an explicit finite geometric box can be active.  This set
uses no finiteness assumption. -/
noncomputable def seedBoxCandidates (x : Lattice) : Finset ι :=
  (Set.Finite.preimage B.seed_injective.injOn
    (centeredFaceBox x ⌈2 * B.scale - 1⌉₊).finite_toSet).toFinset

@[simp] lemma mem_seedBoxCandidates {x : Lattice} {i : ι} :
    i ∈ B.seedBoxCandidates x ↔
      B.seed i ∈ centeredFaceBox x ⌈2 * B.scale - 1⌉₊ := by
  simp [seedBoxCandidates]

lemma mem_seedBoxCandidates_of_active {i : ι} {x : Lattice} {ω : Environment}
    (hi : B.IsActiveAt i x ω) : i ∈ B.seedBoxCandidates x := by
  obtain ⟨hC, hactive, _hlow, hupp⟩ := hi
  apply B.mem_seedBoxCandidates.mpr
  apply seed_mem_centeredFaceBox_of_active_of_dualRadius_le
    (B.oddSeed i) hC hactive
  have hn : 2 * B.scale - 1 ≤ (⌈2 * B.scale - 1⌉₊ : ℝ) := Nat.le_ceil _
  linarith

/-- A finite total representative of the actual same-scale component fibre. -/
noncomputable def components (x : Lattice) (ω : Environment) : Finset ι :=
  (B.seedBoxCandidates x).filter fun i => B.IsActiveAt i x ω

@[simp] lemma mem_components {x : Lattice} {ω : Environment} {i : ι} :
    i ∈ B.components x ω ↔ B.IsActiveAt i x ω := by
  simp only [components, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨B.mem_seedBoxCandidates_of_active h, h⟩⟩

/-- The literal signed actual-band values on finite components, with zero
contribution from an infinite component. -/
noncomputable def value (x : Lattice) (ω : Environment) : ℝ :=
  ∑ i ∈ B.components x ω,
    (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
      (componentPotentialOrZero (normalizedHeight ω) (B.seed i) x : ℝ)

lemma value_eq_sum_of_finite {i : ι} {x : Lattice} {ω : Environment}
    (hC : FiniteComponentAt (B.seed i) ω) :
    (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
        (componentPotentialOrZero (normalizedHeight ω) (B.seed i) x : ℝ) =
      (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
        (componentPotential (normalizedHeight ω) (B.seed i) hC x : ℝ) := by
  rw [componentPotentialOrZero_of_finite hC]

lemma value_eq_sum_seedBoxCandidates (x : Lattice) (ω : Environment) :
    B.value x ω = ∑ i ∈ B.seedBoxCandidates x,
      if B.IsActiveAt i x ω then
        (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
          (componentPotentialOrZero (normalizedHeight ω) (B.seed i) x : ℝ)
      else 0 := by
  simp only [value, components, Finset.sum_filter]

/-- The extended literal band is measurable at each fixed face. -/
theorem measurable_value (x : Lattice) :
    Measurable (fun ω => B.value x ω) := by
  rw [show (fun ω => B.value x ω) = fun ω => ∑ i ∈ B.seedBoxCandidates x,
      if B.IsActiveAt i x ω then
        (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
          (componentPotentialOrZero (normalizedHeight ω) (B.seed i) x : ℝ)
      else 0 by
    funext ω
    exact B.value_eq_sum_seedBoxCandidates x ω]
  apply Finset.measurable_sum
  intro i _hi
  apply Measurable.ite (B.measurableSet_isActiveAt i x)
  · have hs : Measurable (fun ω : Environment =>
        (oddSpin (normalizedHeight ω) (B.seed i) : ℝ)) :=
      Int.cast_continuous.measurable.comp
        (measurable_oddSpin_normalizedHeight (B.seed i))
    have hp : Measurable (fun ω : Environment =>
        (componentPotentialOrZero (normalizedHeight ω) (B.seed i) x : ℝ)) :=
      Int.cast_continuous.measurable.comp
        (measurable_componentPotentialOrZero (B.seed i) x)
    exact hs.mul hp
  · exact measurable_const

theorem value_eq_intCast_sum (x : Lattice) (ω : Environment) :
    B.value x ω = ((∑ i ∈ B.components x ω,
      oddSpin (normalizedHeight ω) (B.seed i) *
        componentPotentialOrZero (normalizedHeight ω) (B.seed i) x : ℤ) : ℝ) := by
  unfold value
  push_cast
  rfl

theorem abs_value_le_card (x : Lattice) (ω : Environment) :
    |B.value x ω| ≤ (B.components x ω).card * (2 * |B.scale|) := by
  unfold value
  calc
    |∑ i ∈ B.components x ω,
        (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
          (componentPotentialOrZero (normalizedHeight ω) (B.seed i) x : ℝ)| ≤
      ∑ i ∈ B.components x ω,
        |(oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
          (componentPotentialOrZero (normalizedHeight ω) (B.seed i) x : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ B.components x ω, (2 * |B.scale|) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hC, _hactive, _hlow, hupp⟩ := (B.mem_components).mp hi
      have hs : |(oddSpin (normalizedHeight ω) (B.seed i) : ℝ)| = 1 := by
        rcases oddSpin_eq_or (normalizedHeight ω) (B.seed i) with hs | hs <;>
          simp [hs]
      rw [abs_mul, hs, one_mul, componentPotentialOrZero_of_finite hC]
      exact (abs_componentPotential_le_dualRadius
        (normalizedHeight ω) (B.seed i) hC x).trans
        (hupp.trans (by linarith [le_abs_self B.scale]))
    _ = (B.components x ω).card * (2 * |B.scale|) := by
      simp [nsmul_eq_mul]

theorem card_components_le (x : Lattice) (ω : Environment) :
    (B.components x ω).card ≤ (2 * ⌈2 * B.scale - 1⌉₊ + 1) ^ 2 := by
  rw [← card_centeredFaceBox x ⌈2 * B.scale - 1⌉₊]
  apply Finset.card_le_card_of_injOn B.seed
  · intro i hi
    exact B.mem_seedBoxCandidates.mp
      (B.mem_seedBoxCandidates_of_active ((B.mem_components).mp hi))
  · intro i _hi j _hj hij
    exact B.seed_injective hij

/-- The same deterministic fixed-face bound as in the all-environment case. -/
noncomputable def sameScaleValueBound : ℝ :=
  (((2 * ⌈2 * B.scale - 1⌉₊ + 1) ^ 2 : ℕ) : ℝ) * (2 * |B.scale|)

lemma sameScaleValueBound_nonneg : 0 ≤ B.sameScaleValueBound := by
  unfold sameScaleValueBound
  positivity

theorem abs_value_le_sameScaleValueBound (x : Lattice) (ω : Environment) :
    |B.value x ω| ≤ B.sameScaleValueBound := by
  apply (B.abs_value_le_card x ω).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ 2 * |B.scale|)
  exact_mod_cast B.card_components_le x ω

theorem norm_value_le_sameScaleValueBound (x : Lattice) (ω : Environment) :
    ‖B.value x ω‖ ≤ B.sameScaleValueBound := by
  simpa only [Real.norm_eq_abs] using B.abs_value_le_sameScaleValueBound x ω

/-- Finite range at each fixed face, with no whole-field covariance or
whole-function finite-range assertion. -/
theorem finite_range_value (x : Lattice) :
    (Set.range (fun ω => B.value x ω)).Finite := by
  let K : ℕ := ⌈B.sameScaleValueBound⌉₊
  apply ((Set.finite_Icc (-(K : ℤ)) (K : ℤ)).image
    (fun z : ℤ => (z : ℝ))).subset
  rintro _ ⟨ω, rfl⟩
  let a : ℤ := ∑ i ∈ B.components x ω,
    oddSpin (normalizedHeight ω) (B.seed i) *
      componentPotentialOrZero (normalizedHeight ω) (B.seed i) x
  have hval : B.value x ω = (a : ℝ) := B.value_eq_intCast_sum x ω
  have ha : |(a : ℝ)| ≤ (K : ℝ) := by
    rw [← hval]
    exact (B.abs_value_le_sameScaleValueBound x ω).trans (Nat.le_ceil _)
  have haZ : |a| ≤ (K : ℤ) := by
    rw [← Int.cast_abs] at ha
    exact_mod_cast ha
  refine ⟨a, ?_, hval.symm⟩
  rw [abs_le] at haZ
  exact ⟨haZ.1, haZ.2⟩

end AEActualBandData
end
end ComponentBandBridge
end SquareIce


namespace SquareIce
namespace ComponentBandBridge

open Components InfiniteVolume InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

namespace AEActualBandData

variable {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)

/-- At each fixed face, all finitely many geometric seed candidates are finite
simultaneously almost surely.  No countability assumption on `ι` is needed. -/
theorem ae_finiteComponent_of_mem (s : Finset ι) :
    ∀ᵐ ω ∂D.π, ∀ i ∈ s, FiniteComponentAt (B.seed i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      filter_upwards [B.finiteComponent_ae a, ih] with ω hca hcs
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hca
      · exact hcs i his

/-- The common full-measure finite-component event at one face. -/
def GoodFaceAt (x : Lattice) (ω : Environment) : Prop :=
  ∀ i ∈ B.seedBoxCandidates x, FiniteComponentAt (B.seed i) ω

theorem ae_goodFaceAt (x : Lattice) : ∀ᵐ ω ∂D.π, B.GoodFaceAt x ω :=
  B.ae_finiteComponent_of_mem (B.seedBoxCandidates x)

noncomputable def finiteRangeValueMap (x : Lattice) :
    InfiniteVolume.StationaryCellTrial.FiniteRangeMap Environment ℝ where
  toFun := fun ω => B.value x ω
  measurable_toFun := B.measurable_value x
  finite_range := B.finite_range_value x

@[simp] lemma finiteRangeValueMap_toFun (x : Lattice) (ω : Environment) :
    (B.finiteRangeValueMap x).toFun ω = B.value x ω := rfl

/-- The exact bounded stationary-face representative. -/
noncomputable def stationaryFace (x : Lattice) : StreamBoundedFace D where
  toFun := fun ω => B.value x ω
  measurable_toFun := B.measurable_value x
  bound := B.sameScaleValueBound
  norm_le := B.norm_value_le_sameScaleValueBound x

@[simp] lemma stationaryFace_toFun (x : Lattice) (ω : Environment) :
    (B.stationaryFace x).toFun ω = B.value x ω := rfl

/-- The fixed-face representative in every stationary `Lp` space. -/
noncomputable def bandLp (x : Lattice) (p : ℝ≥0∞) : Lp ℂ p D.π :=
  (B.finiteRangeValueMap x).toLp (μ := D.π) p (fun r : ℝ => (r : ℂ))

lemma coeFn_bandLp (x : Lattice) (p : ℝ≥0∞) :
    B.bandLp x p =ᵐ[D.π] fun ω => (B.value x ω : ℂ) :=
  (B.finiteRangeValueMap x).coeFn_toLp (μ := D.π) p (fun r : ℝ => (r : ℂ))

lemma coeFn_stationaryFace_toLp (x : Lattice) (p : ℝ≥0∞) :
    (B.stationaryFace x).toLp p = B.bandLp x p := by
  apply Lp.ext
  filter_upwards [(B.stationaryFace x).coeFn_toLp p, B.coeFn_bandLp x p] with ω h₁ h₂
  rw [h₁, h₂]
  rfl

/-- Forget the stronger all-environment finiteness field without changing any
seed or scale. -/
def ofActualBandData (D : StationaryModel) (A : ActualBandData ι) :
    AEActualBandData D ι where
  seed := A.seed
  oddSeed := A.oddSeed
  seed_injective := A.seed_injective
  scale := A.scale
  finiteComponent_ae i := ae_of_all _ (fun ω => A.finiteComponent ω i)

@[simp] lemma ofActualBandData_seed (D : StationaryModel) (A : ActualBandData ι) (i : ι) :
    (ofActualBandData D A).seed i = A.seed i := rfl

@[simp] lemma ofActualBandData_scale (D : StationaryModel) (A : ActualBandData ι) :
    (ofActualBandData D A).scale = A.scale := rfl

@[simp] lemma seedBoxCandidates_ofActualBandData (D : StationaryModel)
    (A : ActualBandData ι) (x : Lattice) :
    (ofActualBandData D A).seedBoxCandidates x = A.seedBoxCandidates x := rfl

lemma components_ofActualBandData (D : StationaryModel) (A : ActualBandData ι)
    (x : Lattice) (ω : Environment) :
    (ofActualBandData D A).components x ω = A.components x ω := by
  classical
  ext i
  rw [AEActualBandData.mem_components, ActualBandData.mem_components]
  constructor
  · rintro ⟨hC, hp, hl, hu⟩
    exact ⟨hp, hl, hu⟩
  · rintro ⟨hp, hl, hu⟩
    exact ⟨A.finiteComponent ω i, hp, hl, hu⟩

/-- The extension is literally the old band wherever the old band is defined;
in particular no nonzero fixed-face datum is lost. -/
theorem value_ofActualBandData (D : StationaryModel) (A : ActualBandData ι)
    (x : Lattice) (ω : Environment) :
    (ofActualBandData D A).value x ω = A.value x ω := by
  rw [A.value_eq_sum]
  unfold AEActualBandData.value
  rw [components_ofActualBandData]
  apply Finset.sum_congr rfl
  intro i _hi
  change (oddSpin (normalizedHeight ω) (A.seed i) : ℝ) *
      (componentPotentialOrZero (normalizedHeight ω) (A.seed i) x : ℝ) = _
  rw [componentPotentialOrZero_of_finite (A.finiteComponent ω i)]

@[simp] lemma finiteRangeValueMap_toFun_ofActualBandData (D : StationaryModel)
    (A : ActualBandData ι) (x : Lattice) (ω : Environment) :
    ((ofActualBandData D A).finiteRangeValueMap x).toFun ω = A.value x ω :=
  value_ofActualBandData D A x ω

theorem nonzero_fixedFace_ofActualBandData (D : StationaryModel) (A : ActualBandData ι)
    (x : Lattice) (ω : Environment) (hne : A.value x ω ≠ 0) :
    ((ofActualBandData D A).finiteRangeValueMap x).toFun ω ≠ 0 := by
  simpa only [finiteRangeValueMap_toFun_ofActualBandData] using hne

/-- On a one-seed family an active component gives the exact signed potential,
not merely a nonzero bound. -/
theorem value_unit_eq_of_active (A : AEActualBandData D Unit) (x : Lattice)
    (ω : Environment) (hactive : A.IsActiveAt () x ω) :
    A.value x ω = (oddSpin (normalizedHeight ω) (A.seed ()) : ℝ) *
      (componentPotentialOrZero (normalizedHeight ω) (A.seed ()) x : ℝ) := by
  have hc : A.components x ω = {()} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨(A.mem_components).mpr hactive, fun i hi => ?_⟩
    exact Subsingleton.elim i ()
  rw [value, hc]
  simp

/-- Exact nonzero fixed-face data for the almost-everywhere realization. -/
theorem value_unit_ne_zero_of_active (A : AEActualBandData D Unit) (x : Lattice)
    (ω : Environment) (hactive : A.IsActiveAt () x ω) :
    A.value x ω ≠ 0 := by
  obtain ⟨hC, hp, hl, hu⟩ := hactive
  rw [value_unit_eq_of_active A x ω ⟨hC, hp, hl, hu⟩,
    componentPotentialOrZero_of_finite hC]
  rcases oddSpin_eq_or (normalizedHeight ω) (A.seed ()) with hs | hs <;>
    simp [hs, hp]

end AEActualBandData
end
end ComponentBandBridge
end SquareIce


namespace SquareIce
namespace ComponentBandBridge

open Components InfiniteVolume InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryModel.StreamEstimates
open Classical Filter
open scoped Topology

noncomputable section

/-- The literal dual radius on a finite component, and infinity on an infinite
component.  This top-valued correction is essential: an arbitrary real radius
assigned to an infinite component cannot carry the DKKLM a.s.-finiteness input. -/
noncomputable def componentRadiusTop (h : Lattice → ℤ) (seed : Lattice) : ℝ≥0∞ :=
  if hC : (complementComponent h seed).Finite then
    ENNReal.ofReal (dualRadius h seed hC)
  else ⊤

@[simp] lemma componentRadiusTop_of_finite {h : Lattice → ℤ} {seed : Lattice}
    (hC : (complementComponent h seed).Finite) :
    componentRadiusTop h seed = ENNReal.ofReal (dualRadius h seed hC) := by
  simp [componentRadiusTop, hC]

@[simp] lemma componentRadiusTop_of_infinite {h : Lattice → ℤ} {seed : Lattice}
    (hC : ¬ (complementComponent h seed).Finite) :
    componentRadiusTop h seed = ⊤ := by
  simp [componentRadiusTop, hC]

/-- A polynomial bound on the bad event itself gives a.e. finiteness. -/
theorem measure_infiniteComponent_eq_zero_of_tail (D : StationaryModel)
    (seed : Lattice) (C β : ℝ) (hβ : 0 < β)
    (hbad : ∀ L : ℝ, 64 ≤ L →
      D.π {ω | ¬ FiniteComponentAt seed ω} ≤ ENNReal.ofReal (C * L ^ (-β))) :
    D.π {ω | ¬ FiniteComponentAt seed ω} = 0 := by
  have hreal : Tendsto (fun L : ℝ => C * L ^ (-β)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hβ).const_mul C
  have hlim : Tendsto (fun L : ℝ => ENNReal.ofReal (C * L ^ (-β)))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hreal
  have hnonpos : D.π {ω | ¬ FiniteComponentAt seed ω} ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (64 : ℝ)] with L hL
    exact hbad L hL
  exact le_antisymm hnonpos bot_le

/-- The DKKLM polynomial radius-tail bound, applied to the top-valued literal
component radius, implies almost-sure finiteness of that same component. -/
theorem ae_finiteComponent_of_dkklm_radius_tail (D : StationaryModel)
    (seed : Lattice) (C β : ℝ) (hβ : 0 < β)
    (htail : ∀ L : ℝ, 64 ≤ L →
      D.π {ω | ENNReal.ofReal L <
          componentRadiusTop (normalizedHeight ω) seed} ≤
        ENNReal.ofReal (C * L ^ (-β))) :
    ∀ᵐ ω ∂D.π, FiniteComponentAt seed ω := by
  rw [ae_iff]
  apply measure_infiniteComponent_eq_zero_of_tail D seed C β hβ
  intro L hL
  calc
    D.π {ω | ¬ FiniteComponentAt seed ω} ≤
        D.π {ω | ENNReal.ofReal L <
          componentRadiusTop (normalizedHeight ω) seed} := by
      apply measure_mono
      intro ω hω
      change ¬ (complementComponent (normalizedHeight ω) seed).Finite at hω
      change ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed
      rw [componentRadiusTop_of_infinite hω]
      exact ENNReal.ofReal_lt_top
    _ ≤ ENNReal.ofReal (C * L ^ (-β)) := htail L hL

namespace AEActualBandData

variable {D : StationaryModel} {ι : Type*}

/-- Construct almost-everywhere actual band data from marked odd seeds and the
actual DKKLM tail at every marked seed.  The law is the supplied `D`; no
stationary or Gibbs measure is invented here. -/
noncomputable def ofDKKLMRadiusTail (D : StationaryModel)
    (seed : ι → Lattice) (oddSeed : ∀ i, OddFace (seed i))
    (seed_injective : Function.Injective seed) (scale : ℝ)
    (C β : ℝ) (hβ : 0 < β)
    (htail : ∀ (i : ι) (L : ℝ), 64 ≤ L →
      D.π {ω | ENNReal.ofReal L <
          componentRadiusTop (normalizedHeight ω) (seed i)} ≤
        ENNReal.ofReal (C * L ^ (-β))) :
    AEActualBandData D ι where
  seed := seed
  oddSeed := oddSeed
  seed_injective := seed_injective
  scale := scale
  finiteComponent_ae i :=
    ae_finiteComponent_of_dkklm_radius_tail D (seed i) C β hβ (htail i)

end AEActualBandData
end
end ComponentBandBridge
end SquareIce


namespace SquareIce
namespace ComponentBandBridge

open Components InfiniteVolume InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryModel.StreamEstimates
open Classical

noncomputable section

/-- The finite-component part of a real radius-tail level set. -/
def FiniteRadiusGtAt (seed : Lattice) (L : ℝ) (ω : Environment) : Prop :=
  ∃ hC : FiniteComponentAt seed ω,
    L < dualRadius (normalizedHeight ω) seed hC

lemma heightLocallyPersistent_finiteRadiusGtAt (seed : Lattice) (L : ℝ) :
    HeightLocallyPersistent (FiniteRadiusGtAt seed L) := by
  rintro ω ⟨hC, hL⟩
  let R := finiteCoordinateBound hC
  refine ⟨boxFaces (R + 1), fun η hη => ?_⟩
  have hagree : ∀ z ∈ boxFaces (R + 1),
      normalizedHeight ω z = normalizedHeight η z := fun z hz => (hη z hz).symm
  have hcomp := complementComponent_eq_of_agree_on_box hC hagree
    (containedInBox_finiteCoordinateBound hC)
  have hCη : FiniteComponentAt seed η := by
    change (complementComponent (normalizedHeight η) seed).Finite
    rw [hcomp]
    exact hC
  refine ⟨hCη, ?_⟩
  rw [(componentData_eq_of_agree_on_box hC hCη hagree
    (containedInBox_finiteCoordinateBound hC) seed).2.2.2.1]
  exact hL

lemma measurableSet_finiteRadiusGtAt (seed : Lattice) (L : ℝ) :
    MeasurableSet {ω | FiniteRadiusGtAt seed L ω} :=
  measurableSet_of_heightLocallyPersistent
    (heightLocallyPersistent_finiteRadiusGtAt seed L)

/-- Every real level set of the top-valued literal radius is measurable. -/
theorem measurableSet_componentRadiusTop_gt (seed : Lattice) (L : ℝ) :
    MeasurableSet {ω | ENNReal.ofReal L <
      componentRadiusTop (normalizedHeight ω) seed} := by
  have heq : {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} =
      {ω | FiniteRadiusGtAt seed L ω} ∪ {ω | FiniteComponentAt seed ω}ᶜ := by
    ext ω
    by_cases hC : FiniteComponentAt seed ω
    · have hr : 0 < dualRadius (normalizedHeight ω) seed hC :=
        lt_of_lt_of_le zero_lt_one (one_le_dualRadius _ _ _)
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
      rw [componentRadiusTop_of_finite hC, ENNReal.ofReal_lt_ofReal_iff hr]
      constructor
      · intro hL
        exact Or.inl ⟨hC, hL⟩
      · rintro (⟨hC', hL⟩ | hnF)
        · exact hL
        · exact (hnF hC).elim
    · have htop : componentRadiusTop (normalizedHeight ω) seed = ⊤ :=
        componentRadiusTop_of_infinite hC
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
      rw [htop]
      simp only [ENNReal.ofReal_lt_top, true_iff]
      exact Or.inr hC
  rw [heq]
  exact (measurableSet_finiteRadiusGtAt seed L).union
    (measurableSet_finiteComponentAt seed).compl

end
end ComponentBandBridge
end SquareIce
