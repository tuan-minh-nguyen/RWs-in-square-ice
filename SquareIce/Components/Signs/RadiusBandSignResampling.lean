/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.Moments.ActualNormalizedArbitraryBandMoments
import SquareIce.Components.Radius.RealRadiusCutoff

/-! # Sign resampling on real radius intervals -/

set_option autoImplicit false

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory Set Filter

namespace SquareIce.ComponentSigns

open Finset

variable {ι : Type*}

/-- Negate exactly the sign coordinates belonging to `s`. -/
noncomputable def flip (s : Finset ι) (ε : ι → Bool) : ι → Bool := by
  classical
  exact fun i => if i ∈ s then !(ε i) else ε i

/-- Coordinate negation on a finite set is an involutive equivalence. -/
noncomputable def flipEquiv (s : Finset ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun := flip s
  invFun := flip s
  left_inv ε := by
    funext i
    by_cases hi : i ∈ s <;> simp [flip, hi]
  right_inv ε := by
    funext i
    by_cases hi : i ∈ s <;> simp [flip, hi]

/-- Flipping the support of a signed band negates that band. -/
theorem band_flip_self [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ε : ι → Bool) : band s a (flip s ε) = -band s a ε := by
  classical
  unfold band
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [flip, hi, if_true]
  cases ε i <;> simp [spin]

/-- Flipping coordinates disjoint from a signed band leaves it unchanged. -/
theorem band_flip_of_disjoint [DecidableEq ι] {s t : Finset ι}
    (hst : Disjoint s t) (a : ι → ℝ) (ε : ι → Bool) :
    band s a (flip t ε) = band s a ε := by
  classical
  unfold band
  apply Finset.sum_congr rfl
  intro i hi
  have hit : i ∉ t := fun hit => Finset.disjoint_left.mp hst hi hit
  simp [flip, hit]

/-- General involutive sign cancellation against an arbitrary fixed old
observable and an arbitrary odd added observable. -/
theorem expect_mul_eq_zero_of_fixed_flip_of_neg [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (F c : (ι → Bool) → ℝ)
    (hF : ∀ ε, F (flip s ε) = F ε)
    (hc : ∀ ε, c (flip s ε) = -c ε) :
    (𝔼 ε : ι → Bool, F ε * c ε) = 0 := by
  classical
  have he : (𝔼 ε : ι → Bool, F ε * c ε) =
      𝔼 ε : ι → Bool, F (flip s ε) * c (flip s ε) := by
    symm
    apply Fintype.expect_equiv (flipEquiv s)
    intro ε
    rfl
  have hneg : (𝔼 ε : ι → Bool, F (flip s ε) * c (flip s ε)) =
      -(𝔼 ε : ι → Bool, F ε * c ε) := by
    rw [← Finset.expect_neg_distrib]
    apply Finset.expect_congr rfl
    intro ε _hε
    rw [hF, hc]
    ring
  rw [hneg] at he
  linarith

/-- **Added-sign resampling with arbitrary fixed old information.**  The old
observable `F` is allowed to be nonlinear and to depend on signs outside the
added band.  The same involution preserves the uniform conditional sign
average, so no conditional-expectation integrability argument is needed. -/
theorem expect_mul_band_eq_zero_of_fixed_flip [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ)
    (F : (ι → Bool) → ℝ) (hF : ∀ ε, F (flip s ε) = F ε) :
    (𝔼 ε : ι → Bool, F ε * band s a ε) = 0 := by
  exact expect_mul_eq_zero_of_fixed_flip_of_neg s F (band s a) hF
    (band_flip_self s a)

end SquareIce.ComponentSigns

namespace SquareIce.ComponentBandBridge.CumulativeChangingCellAddedSignResampling

open SquareIce Components InfiniteVolume
open ComponentBandBridge.ComponentNormalized
open ComponentBandBridge.ComponentConditionalOrthogonality
open ComponentBandBridge.ActualNormalizedArbitraryBandMoments
open ComponentBandBridge.CompatibleO1

noncomputable section

/-- The physical components having a marked representative active in `(R,L]`
at `x`.  This set depends on geometry only, not on the conditional signs. -/
noncomputable def activeComponentsBetween (R L : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) : Finset (physicalComponents s hgood) := by
  classical
  exact Finset.univ.filter fun c => ∃ i : s,
    componentIndex hgood i = c ∧ RadiusActiveBetween R L i.1 x ω

@[simp] theorem mem_activeComponentsBetween (R L : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) (c : physicalComponents s hgood) :
    c ∈ activeComponentsBetween R L s hgood x ↔ ∃ i : s,
      componentIndex hgood i = c ∧ RadiusActiveBetween R L i.1 x ω := by
  classical
  simp [activeComponentsBetween]

/-- Resampling exactly the physical components active in `(R,L]` at `x`
negates that interval's complete signed value. -/
theorem conditionalNormalizedBandBetween_flip_active (R L : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) (ε : physicalComponents s hgood → Bool) :
    conditionalNormalizedBandBetween R L s hgood x
        (ComponentSigns.flip (activeComponentsBetween R L s hgood x) ε) =
      -conditionalNormalizedBandBetween R L s hgood x ε := by
  classical
  unfold conditionalNormalizedBandBetween
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases ha : RadiusActiveBetween R L i.1 x ω
  · have hmem : componentIndex hgood i ∈ activeComponentsBetween R L s hgood x := by
      rw [mem_activeComponentsBetween]
      exact ⟨i, rfl, ha⟩
    simp only [markedTermBetween, if_pos ha, ComponentSigns.flip, hmem, if_true]
    cases ε (componentIndex hgood i) <;> simp [ComponentSigns.spin]
  · simp [markedTermBetween, ha]

/-- Flipping an interval leaves each disjoint interval unchanged at every
face. -/
theorem conditionalNormalizedDisjointBand_flip_active (R L a b : ℝ)
    (hd : Disjoint (Ioc R L) (Ioc a b))
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x y : Lattice) (ε : physicalComponents s hgood → Bool) :
    conditionalNormalizedBandBetween a b s hgood y
        (ComponentSigns.flip (activeComponentsBetween R L s hgood x) ε) =
      conditionalNormalizedBandBetween a b s hgood y ε := by
  classical
  unfold conditionalNormalizedBandBetween
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases ha : RadiusActiveBetween a b i.1 y ω
  · have hnot : componentIndex hgood i ∉ activeComponentsBetween R L s hgood x := by
      intro hmem
      obtain ⟨j, hji, hja⟩ := (mem_activeComponentsBetween R L s hgood x
        (componentIndex hgood i)).mp hmem
      have hia : RadiusActiveBetween R L i.1 x ω :=
        (radiusActiveBetween_eq_of_componentIndex_eq hgood hji).mp hja
      obtain ⟨hC, _hp, hlo, hhi⟩ := ha
      obtain ⟨_hC', _hp', hlt, hle⟩ := hia
      exact Set.disjoint_left.mp hd (mem_Ioc.mpr ⟨hlt, hle⟩) (mem_Ioc.mpr ⟨hlo, hhi⟩)
    simp [markedTermBetween, ha, ComponentSigns.flip, hnot]
  · simp [markedTermBetween, ha]

/-- Flipping the added signs fixes the complete lower-radius band. -/
theorem conditionalNormalizedLowerBand_flip_active (R L : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x y : Lattice) (ε : physicalComponents s hgood → Bool) :
    conditionalNormalizedBandBetween 0 R s hgood y
        (ComponentSigns.flip (activeComponentsBetween R L s hgood x) ε) =
      conditionalNormalizedBandBetween 0 R s hgood y ε :=
  conditionalNormalizedDisjointBand_flip_active R L 0 R
    (Ioc_disjoint_Ioc_of_le (le_refl R)).symm s hgood x y ε

end
end SquareIce.ComponentBandBridge.CumulativeChangingCellAddedSignResampling

namespace SquareIce.ComponentBandBridge.RealRadiusCutoff

open SquareIce Components InfiniteVolume
open ComponentBandBridge.ActualNormalizedArbitraryBandMoments
open ComponentBandBridge.ComponentConditionalOrthogonality
open ComponentBandBridge.CompatibleO1
open ComponentBandBridge.CompatibleO1.CoherentE3
open ComponentBandBridge.CompatibleO1.CoherentConsumer
open ComponentBandBridge.CumulativeChangingCellAddedSignResampling
open ComponentBandBridge.O1O3CoherentBatch

noncomputable section

private theorem normalizedBandBetween_zero_eq_cylinder_Iic (R : ℝ)
    (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) :
    normalizedBandBetween 0 R s x ω = cylinder (Iic R) s x ω := by
  have h (i : OddFaceIndex) : RadiusActiveBetween 0 R i x ω ↔ ActiveAt (Iic R) i x ω := by
    constructor
    · rintro ⟨hC, hp, _, hr⟩
      exact ⟨hC, hp, hr⟩
    · rintro ⟨hC, hp, hr⟩
      exact ⟨hC, hp, zero_lt_one.trans_le (one_le_dualRadius _ _ hC), hr⟩
  unfold normalizedBandBetween cylinder
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : RadiusActiveBetween 0 R i x ω
  · simp [hi, (h i).mp hi]
  · simp [hi, (h i).not.mp hi]

/-- A radius band has zero integral against a function of disjoint bands
observed at finitely many faces. We may restrict the integral to an event
determined by the selected spins. -/
theorem setIntegral_cylinder_Ioc_mul_eq_zero_of_disjoint {D : StationaryModel} (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {ι : Type*} (s : Finset OddFaceIndex) (R L : ℝ) (a b : ι → ℝ)
    (hd : ∀ i, Disjoint (Ioc R L) (Ioc (a i) (b i))) (x : ι → Lattice) (y : Lattice)
    (F : (ι → ℝ) → ℝ) {C : ℝ}
    {A : Set Environment} (hA : MeasurableSet[selectedGeometrySigma] A)
    (hbound : ∀ g, (∀ i, |g i| ≤ 2 * (s.card : ℝ)) → |F g| ≤ C)
    (hi : Integrable (fun ω =>
      F (fun i => cylinder (Ioc (a i) (b i)) s (x i) ω) * cylinder (Ioc R L) s y ω) (D.π.restrict A)) :
    (∫ ω in A, F (fun i => cylinder (Ioc (a i) (b i)) s (x i) ω) *
      cylinder (Ioc R L) s y ω ∂D.π) = 0 := by
  classical
  let other {ω : Environment} (h : GoodSeeds s ω) (ε : physicalComponents s h → Bool) (i : ι) :=
    conditionalNormalizedBandBetween (a i) (b i) s h (x i) ε
  let added {ω : Environment} (h : GoodSeeds s ω) (ε : physicalComponents s h → Bool) :=
    conditionalNormalizedBandBetween R L s h y ε
  let G : SelectedSignObservable s (C * (2 * (s.card : ℝ))) := {
    apply := fun h ε => F (other h ε) * added h ε
    bounded := by
      intro ω h ε
      rw [abs_mul]
      exact mul_le_mul (hbound (other h ε) fun i =>
        abs_conditionalNormalizedBandBetween_le (a i) (b i) s h (x i) ε)
        (abs_conditionalNormalizedBandBetween_le R L s h y ε) (abs_nonneg _) (by
          exact (abs_nonneg _).trans (hbound 0 fun _ => by simp))
    coherent := by
      intro ω η hω hη hgeom ε
      have hother : other hω ε = other hη
          (transportSigns (physicalComponents_eq_of_selectedField_eq hgeom hω hη) ε) :=
        funext fun i => selectedFieldCoherent_conditionalNormalizedBandBetween (a i) (b i) s (x i)
          hω hη hgeom ε
      exact congrArg₂ (· * ·) (congrArg F hother)
        (selectedFieldCoherent_conditionalNormalizedBandBetween R L s y hω hη hgeom ε)
  }
  have hzero {ω : Environment} (h : GoodSeeds s ω) :
      (𝔼 ε : physicalComponents s h → Bool, G.apply h ε) = 0 := by
    apply ComponentSigns.expect_mul_eq_zero_of_fixed_flip_of_neg (activeComponentsBetween R L s h y)
    · intro ε
      exact congrArg F (funext fun i =>
        conditionalNormalizedDisjointBand_flip_active R L (a i) (b i) (hd i) s h y (x i) ε)
    · exact conditionalNormalizedBandBetween_flip_active R L s h y
  have heq : (fun ω => if h : GoodSeeds s ω then G.apply h (actualComponentSigns h) else 0)
      =ᵐ[D.π.restrict A] fun ω =>
        F (fun i => cylinder (Ioc (a i) (b i)) s (x i) ω) * cylinder (Ioc R L) s y ω := by
    filter_upwards [ae_restrict_of_ae (ae_goodSeeds D hf s)] with ω h
    rw [dif_pos h]
    dsimp only [G, other, added]
    simp_rw [conditionalNormalizedBandBetween_actualComponentSigns]
    rfl
  have hfair := S.fair_sign_observable s _ G A hA (hi.congr heq.symm)
  simp_rw [hzero] at hfair
  simpa only [integral_congr_ae heq, dite_eq_ite, ite_self, integral_zero] using hfair

/-- The added height at one face has zero mean against a bounded observable
of the old field at any finite collection of faces. -/
theorem integral_cylinder_Ioc_mul_old_eq_zero {D : StationaryModel} (S : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {ι : Type*} (s : Finset OddFaceIndex) (R L : ℝ) (x : ι → Lattice) (y : Lattice)
    (F : (ι → ℝ) → ℝ) {C : ℝ}
    (hbound : ∀ g, (∀ i, |g i| ≤ 2 * (s.card : ℝ)) → |F g| ≤ C)
    (hi : Integrable (fun ω => F (fun i => cylinder (Iic R) s (x i) ω) * cylinder (Ioc R L) s y ω) D.π) :
    (∫ ω, F (fun i => cylinder (Iic R) s (x i) ω) * cylinder (Ioc R L) s y ω ∂D.π) = 0 := by
  have hc (ω : Environment) (z : Lattice) :
      cylinder (Ioc 0 R) s z ω = cylinder (Iic R) s z ω :=
    rfl.trans (normalizedBandBetween_zero_eq_cylinder_Iic R s z ω)
  simpa only [Measure.restrict_univ, hc] using
    setIntegral_cylinder_Ioc_mul_eq_zero_of_disjoint S hf s R L (fun _ => 0) (fun _ => R)
      (fun _ => (Ioc_disjoint_Ioc_of_le (le_refl R)).symm) x y F MeasurableSet.univ hbound
      (by simpa only [Measure.restrict_univ, hc] using hi)

end
end SquareIce.ComponentBandBridge.RealRadiusCutoff
