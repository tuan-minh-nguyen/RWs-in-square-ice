import SquareIce.Components.RestrictedGoodSeedsDLR
import SquareIce.Components.PhysicalComponentConditionalMoments

set_option autoImplicit false

open scoped BigOperators ENNReal ProbabilityTheory

namespace SquareIce.ComponentSigns

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] lemma spin_not (b : Bool) : spin (!b) = -spin b := by
  cases b <;> simp [spin]

lemma expect_eq_zero_of_toggle_neg (i : ι) (F : (ι → Bool) → ℝ)
    (hF : ∀ ε, F (SquareIce.ComponentBandBridge.CompatibleO1.PinnedE3.signToggle
      ε (fun q => if q = i then true else false)) = -F ε) :
    (𝔼 ε : ι → Bool, F ε) = 0 := by
  let s : ι → Bool := fun q => if q = i then true else false
  have h := SquareIce.ComponentBandBridge.CompatibleO1.PinnedE3.expect_signToggle F s
  have heq : (𝔼 ε : ι → Bool, F ε) = -(𝔼 ε : ι → Bool, F ε) := by
    calc
      _ = 𝔼 ε : ι → Bool, F
          (SquareIce.ComponentBandBridge.CompatibleO1.PinnedE3.signToggle ε s) := h.symm
      _ = 𝔼 ε : ι → Bool, -F ε := by
        apply Finset.expect_congr rfl
        intro ε _hε
        exact hF ε
      _ = _ := by simp
  linarith

lemma expect_spin_quad_delta (i j k l : ι) :
    (𝔼 ε : ι → Bool,
      spin (ε i) * spin (ε j) * spin (ε k) * spin (ε l)) =
      (if i = j then 1 else 0) * (if k = l then 1 else 0) +
      (if i = k then 1 else 0) * (if j = l then 1 else 0) +
      (if i = l then 1 else 0) * (if j = k then 1 else 0) -
      2 * (if i = j then 1 else 0) * (if i = k then 1 else 0) *
        (if i = l then 1 else 0) := by
  classical
  by_cases hij : i = j
  · subst j
    have hquad (ε : ι → Bool) :
        spin (ε i) * spin (ε i) * spin (ε k) * spin (ε l) =
          spin (ε k) * spin (ε l) := by rw [spin_mul_self, one_mul]
    simp_rw [hquad]
    rw [expect_spin_pair]
    by_cases hik : i = k <;> by_cases hil : i = l <;> by_cases hkl : k = l <;>
      simp_all [eq_comm]
    norm_num
  · by_cases hik : i = k
    · subst k
      have hquad (ε : ι → Bool) :
          spin (ε i) * spin (ε j) * spin (ε i) * spin (ε l) =
            spin (ε j) * spin (ε l) := by
        calc
          _ = (spin (ε i) * spin (ε i)) * (spin (ε j) * spin (ε l)) := by ring
          _ = _ := by rw [spin_mul_self, one_mul]
      simp_rw [hquad]
      rw [expect_spin_pair]
      by_cases hil : i = l <;> by_cases hjl : j = l <;> simp_all [eq_comm]
    · by_cases hil : i = l
      · subst l
        have hquad (ε : ι → Bool) :
            spin (ε i) * spin (ε j) * spin (ε k) * spin (ε i) =
              spin (ε j) * spin (ε k) := by
          calc
            _ = (spin (ε i) * spin (ε i)) * (spin (ε j) * spin (ε k)) := by ring
            _ = _ := by rw [spin_mul_self, one_mul]
        simp_rw [hquad]
        rw [expect_spin_pair]
        by_cases hjk : j = k <;> simp_all [eq_comm]
      · have hzero : (𝔼 ε : ι → Bool,
            spin (ε i) * spin (ε j) * spin (ε k) * spin (ε l)) = 0 := by
          apply expect_eq_zero_of_toggle_neg i
          intro ε
          simp [SquareIce.ComponentBandBridge.CompatibleO1.PinnedE3.signToggle,
            Ne.symm hij, Ne.symm hik, Ne.symm hil]
        rw [hzero]
        simp [hij, hik, hil]

end SquareIce.ComponentSigns

namespace SquareIce.ComponentSigns

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem expect_band_pow_four (s : Finset ι) (a : ι → ℝ) :
    (𝔼 ε : ι → Bool, (band s a ε) ^ 4) =
      3 * (energy s a) ^ 2 - 2 * ∑ i ∈ s, (a i) ^ 4 := by
  classical
  have hexpand (ε : ι → Bool) : (band s a ε) ^ 4 =
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s,
        (a i * a j * a k * a l) *
          (spin (ε i) * spin (ε j) * spin (ε k) * spin (ε l)) := by
    unfold band
    rw [show (∑ i ∈ s, a i * spin (ε i)) ^ 4 =
      ((∑ i ∈ s, a i * spin (ε i)) * (∑ j ∈ s, a j * spin (ε j))) *
        ((∑ k ∈ s, a k * spin (ε k)) * (∑ l ∈ s, a l * spin (ε l))) by ring]
    simp_rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    apply Finset.sum_congr rfl
    intro j _hj
    apply Finset.sum_congr rfl
    intro k _hk
    apply Finset.sum_congr rfl
    intro l _hl
    ring
  simp_rw [hexpand, Finset.expect_sum_comm, ← Finset.mul_expect,
    expect_spin_quad_delta]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [energy, pow_two]
  rw [Finset.sum_mul_sum]
  ring_nf
  have hdiagonal : (∑ i ∈ s, (a i) ^ 4) * 2 = ∑ i ∈ s, (a i) ^ 4 * 2 := by
    rw [Finset.sum_mul]
  rw [hdiagonal]

end SquareIce.ComponentSigns

namespace SquareIce.ComponentBandBridge.CompatibleO1.NativeFourthCovariance

open MeasureTheory ProbabilityTheory
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentE3
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CompatibleO1.E3Integrity
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR
open SquareIce.ComponentBandBridge.CompatibleO1.RestrictedGoodSeedsDLR
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments

set_option autoImplicit false

noncomputable section

/-- Exact grouped conditional fourth moment. The correction term subtracts
overcounting of quadruples supported on one physical component. -/
theorem expect_conditionalNormalizedBand_pow_four (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      (conditionalNormalizedBand t s hgood x ε) ^ 4) =
      3 * (componentMoment t s hgood x x) ^ 2 -
        2 * ∑ c : physicalComponents s hgood,
          (componentAmplitude t s hgood c x) ^ 4 := by
  classical
  simp_rw [conditionalNormalizedBand_eq_componentAmplitude]
  simpa only [ComponentSigns.band, ComponentSigns.energy, componentMoment,
    pow_two] using
    (ComponentSigns.expect_band_pow_four
      (Finset.univ : Finset (physicalComponents s hgood))
      (fun c => componentAmplitude t s hgood c x))

/-- Sign-free grouped fourth covariance, honestly extended by zero where a
marked component is not bounded. -/
noncomputable def nativeFourthCovariance (t : ℝ) (s : Finset OddFaceIndex)
    (x : Lattice) (ω : Environment) : ℝ := by
  classical
  exact if h : GoodSeeds s ω then
    3 * (componentMoment t s h x x) ^ 2 -
      2 * ∑ c : physicalComponents s h,
        (componentAmplitude t s h c x) ^ 4 else 0

/-- The fourth power of a native grouped band is a bounded selected-field
coherent observable, with the deterministic fourth-power envelope. -/
noncomputable def conditionalBandFourthObservable (t : ℝ)
    (s : Finset OddFaceIndex) (x : Lattice) :
    SelectedSignObservable s (((s.card : ℝ) * (2 * |t|)) ^ 4) where
  apply h ε := (conditionalNormalizedBand t s h x ε) ^ 4
  bounded h ε := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le t s h x ε) 4
  coherent := by
    intro ω η hω hη hgeom ε
    exact congrArg (· ^ 4)
      (selectedFieldCoherent_conditionalNormalizedBand t s x hω hη hgeom ε)

/-- Restricted native DLR transports the exact fourth-moment covariance on
one law. Every marked flip is invariant on the same `GoodSeeds s` restriction;
no global sign law or independent marked signs are assumed. -/
theorem integral_conditionalBandFourth_of_goodSeeds_native_flips
    {D : StationaryModel} (t : ℝ) (s : Finset OddFaceIndex) (x : Lattice)
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2)
        (D.π.restrict {ω : Environment | GoodSeeds s ω})
        (D.π.restrict {ω : Environment | GoodSeeds s ω}))
    {A : Set Environment} (hA : MeasurableSet[selectedGeometrySigma] A)
    (hactual : Integrable
      (actualSelectedSignObservable (conditionalBandFourthObservable t s x))
      (D.π.restrict A)) :
    (∫ ω in A,
        actualSelectedSignObservable (conditionalBandFourthObservable t s x) ω ∂D.π) =
      ∫ ω in A, nativeFourthCovariance t s x ω ∂D.π := by
  classical
  have htransport := fair_sign_observable_of_goodSeeds_native_flips
    (D := D) s hflip (((s.card : ℝ) * (2 * |t|)) ^ 4)
    (conditionalBandFourthObservable t s x) hA hactual
  refine htransport.2.trans ?_
  apply integral_congr_ae
  filter_upwards [] with ω
  by_cases hgood : GoodSeeds s ω
  · rw [fairSelectedSignObservable, dif_pos hgood, nativeFourthCovariance,
      dif_pos hgood]
    exact expect_conditionalNormalizedBand_pow_four t s hgood x
  · rw [fairSelectedSignObservable, dif_neg hgood, nativeFourthCovariance,
      dif_neg hgood]

end
end SquareIce.ComponentBandBridge.CompatibleO1.NativeFourthCovariance

namespace SquareIce.ComponentBandBridge.CompatibleO1.NativeFourthCovariance

open MeasureTheory ProbabilityTheory
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentE3
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CompatibleO1.E3Integrity
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open SquareIce.ComponentBandBridge.CompatibleO1.NativeJointComponentDLR
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments

set_option autoImplicit false
noncomputable section

/-- Literal original-law fourth moment from restricted native DLR. This
sharpens the conditional Khintchine upper bound to an exact identity on the
same `D.π`; it does not supply `hfinite`, the flip invariances, or DKKLM. -/
theorem integral_originalFourthMoment_of_goodSeeds_native_flips
    {D : StationaryModel}
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x : Lattice)
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2)
        (D.π.restrict {ω : Environment |
          GoodSeeds (commonDyadicCylinder D hfinite n n x x) ω})
        (D.π.restrict {ω : Environment |
          GoodSeeds (commonDyadicCylinder D hfinite n n x x) ω})) :
    (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 4 ∂D.π) =
      ∫ ω, nativeFourthCovariance (dyadicScale n)
        (commonDyadicCylinder D hfinite n n x x) x ω ∂D.π := by
  classical
  let B := AEActualBandData.dyadicBand D hfinite n
  let s := commonDyadicCylinder D hfinite n n x x
  have hleft (ω : Environment) (hgood : GoodSeeds s ω) :
      actualSelectedSignObservable
          (conditionalBandFourthObservable (dyadicScale n) s x) ω =
        (AEActualBandData.normalizedValue B x ω) ^ 4 := by
    rw [actualSelectedSignObservable, dif_pos hgood]
    change (conditionalNormalizedBand (dyadicScale n) s hgood x
      (actualComponentSigns hgood)) ^ 4 = _
    dsimp only [s, B]
    rw [conditionalNormalizedBand_actual_eq_normalizedValue_left
      D hfinite n n x x hgood]
  have hleft_ae :
      actualSelectedSignObservable
          (conditionalBandFourthObservable (dyadicScale n) s x) =ᵐ[D.π]
        fun ω => (AEActualBandData.normalizedValue B x ω) ^ 4 := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω hgood
    exact hleft ω hgood
  have hprod : Integrable (fun ω =>
      (AEActualBandData.normalizedValue B x ω) ^ 4) D.π := by
    apply Integrable.of_bound
      ((AEActualBandData.measurable_normalizedValue B x).pow_const
        4).aestronglyMeasurable (B.sameScaleValueBound ^ 4)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound B x ω) 4
  have hactual : Integrable
      (actualSelectedSignObservable
        (conditionalBandFourthObservable (dyadicScale n) s x)) D.π :=
    hprod.congr hleft_ae.symm
  have htransport := integral_conditionalBandFourth_of_goodSeeds_native_flips
    (D := D) (dyadicScale n) s x (by simpa only [s] using hflip)
    (A := Set.univ) MeasurableSet.univ (by simpa only [Measure.restrict_univ] using hactual)
  calc
    _ = ∫ ω, actualSelectedSignObservable
        (conditionalBandFourthObservable (dyadicScale n) s x) ω ∂D.π := by
      apply integral_congr_ae
      filter_upwards [hleft_ae] with ω hω
      exact hω.symm
    _ = _ := by simpa only [Measure.restrict_univ, s] using htransport

end
end SquareIce.ComponentBandBridge.CompatibleO1.NativeFourthCovariance
