import SquareIce.Analysis.O2RegularizedHigherMoments
import SquareIce.Components.CumulativeSameField

/-!
# Actual regularized cutoff symmetries

The normalized saturated bands obey the already audited fixed-phase
reflection and oriented transposition identities. Averaging with invariant
finite weights preserves these identities at every face. The covariance
argument below uses the original augmented product measure, without a
finite torus approximation. Pending elaboration and audit.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory InnerProductSpace RCLike
open Classical

namespace SquareIce.Analysis.O2RegularizedSymmetry

open SquareIce SquareIce.Environment SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CumulativeSameField
open SquareIce.CelisoReflection SquareIce.CelisoTranspose
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2RegularizedHigherMoments
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

noncomputable section

/-- The literal averaged field at an arbitrary face of the full plane. -/
def regularizedPhaseAt (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x : Lattice) (a : Ω) : ℝ :=
  ∑ j ∈ I, ∑ z ∈ s j, η j z *
    normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite j) a.2 (x - z) a.1

theorem regularizedPhaseAt_zero (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (a : Ω) :
    regularizedPhaseAt D hfinite I s η 0 a = phaseRegularizedValue D hfinite I s η a := by
  simp only [regularizedPhaseAt, phaseRegularizedValue, zero_sub]

theorem regularizedPhaseAt_translate (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x w : Lattice) (a : Ω) :
    regularizedPhaseAt D hfinite I s η x (augTranslate w a) =
      regularizedPhaseAt D hfinite I s η (x + w) a := by
  unfold regularizedPhaseAt
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro z hz
  simp only [augTranslate, AEActualBandData.dyadicBand]
  rw [add_comm (phaseIncrement w) a.2,
    normalizedPhaseValue_translate_of_isSeedSaturated _
      (AEActualBandData.saturated_isSeedSaturated D (dyadicScale j) hfinite)]
  rw [show x - z + w = x + w - z by abel]

/-- Finite averaging preserves a spatial symmetry, including its sign.
The support and its weights must be invariant under the same permutation. -/
theorem sum_symmetry (s : Finset Lattice) (η : Lattice → ℝ)
    (e : Lattice ≃ Lattice) (he : s.image e = s)
    (hη : ∀ z ∈ s, η (e z) = η z)
    (F G : Lattice → ℝ) (ε : ℝ)
    (hFG : ∀ z ∈ s, F z = ε * G (e z)) :
    (∑ z ∈ s, η z * F z) = ε * ∑ z ∈ s, η z * G z := by
  calc
    _ = ∑ z ∈ s, ε * (η (e z) * G (e z)) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [hFG z hz, hη z hz]
      ring
    _ = ε * ∑ z ∈ s, η (e z) * G (e z) := by rw [Finset.mul_sum]
    _ = _ := by
      rw [← Finset.sum_image (f := fun z => η z * G z) (g := e)
        e.injective.injOn, he]

/-- The sign reversal under oriented transposition survives averaging. -/
theorem regularizedPhaseAt_transpose (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hs : ∀ j ∈ I, (s j).image swapPoint = s j)
    (hη : ∀ j ∈ I, ∀ z ∈ s j, η j (swapPoint z) = η j z)
    (x : Lattice) (ω : Environment) (σ : Phase) :
    regularizedPhaseAt D hfinite I s η x (transposeEnvironment ω, σ) =
      -regularizedPhaseAt D hfinite I s η (swapPoint x) (ω, σ) := by
  unfold regularizedPhaseAt
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  change (∑ z ∈ s j, η j z *
    normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite j) σ (x - z)
      (transposeEnvironment ω)) = _
  have h := sum_symmetry (s j) (η j) transposePointEquiv (hs j hj) (hη j hj)
    (fun z => normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite j)
      σ (x - z) (transposeEnvironment ω))
    (fun z => normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite j)
      σ (swapPoint x - z) ω) (-1) (by
        intro z hz
        simp only [AEActualBandData.dyadicBand]
        rw [normalizedPhaseValue_transpose_of_isSeedSaturated _
          (AEActualBandData.saturated_isSeedSaturated D (dyadicScale j) hfinite)
          htrans, transposeEnvironment_involutive, neg_one_mul]
        rw [show swapPoint (x - z) = swapPoint x - swapPoint z by
          rcases x with ⟨a,b⟩
          rcases z with ⟨c,d⟩
          rfl]
        rfl)
  simpa only [neg_one_mul] using h

/-- Reflection without height reversal survives averaging without a sign. -/
theorem regularizedPhaseAt_reflect (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (hs : ∀ j ∈ I, (s j).image reflectPoint = s j)
    (hη : ∀ j ∈ I, ∀ z ∈ s j, η j (reflectPoint z) = η j z)
    (x : Lattice) (ω : Environment) (σ : Phase) :
    regularizedPhaseAt D hfinite I s η x (reflectEnvironment ω, σ) =
      regularizedPhaseAt D hfinite I s η (reflectPoint x) (ω, σ) := by
  unfold regularizedPhaseAt
  apply Finset.sum_congr rfl
  intro j hj
  have h := sum_symmetry (s j) (η j) reflectPointEquiv (hs j hj) (hη j hj)
    (fun z => normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite j)
      σ (x - z) (reflectEnvironment ω))
    (fun z => normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite j)
      σ (reflectPoint x - z) ω) 1 (by
        intro z hz
        simp only [AEActualBandData.dyadicBand]
        rw [one_mul]
        have he := normalizedPhaseValue_reflect_of_isSeedSaturated _
          (AEActualBandData.saturated_isSeedSaturated D (dyadicScale j) hfinite)
          hreflect σ (reflectPoint (x - z)) ω
        rw [reflectPoint_involutive] at he
        have hp : reflectPoint (x - z) = reflectPoint x - reflectPoint z := by
          rcases x with ⟨a,b⟩
          rcases z with ⟨c,d⟩
          apply Prod.ext <;> simp [reflectPoint] ; omega
        rw [hp] at he
        exact he)
  simpa only [one_mul] using h

/-- The actual translated L2 representative is the physical averaged field
at the translated face, with no changes of phase or norm convention. -/
theorem coeFn_translate_regularizedCutoff (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (z : Lattice) :
    (translateLp D 2 z (regularizedCutoff D hfinite I s η) : Ω → ℂ) =ᵐ[law D]
      fun a => (regularizedPhaseAt D hfinite I s η z a : ℂ) := by
  filter_upwards [coeFn_translateLp D 2 z (regularizedCutoff D hfinite I s η),
    ae_comp (measurePreserving_augTranslate D z)
      (coeFn_regularizedCutoff D hfinite I s η)] with a ha hb
  rw [ha, hb, ← regularizedPhaseAt_zero, regularizedPhaseAt_translate, zero_add]

/-- The scalar covariance of the actual augmented observable is the
integral of the literal physical field product. -/
theorem inner_translate_regularizedCutoff_eq_integral (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x y : Lattice) :
    ⟪translateLp D 2 x (regularizedCutoff D hfinite I s η),
      translateLp D 2 y (regularizedCutoff D hfinite I s η)⟫_ℂ =
      ∫ a, ((regularizedPhaseAt D hfinite I s η x a *
        regularizedPhaseAt D hfinite I s η y a : ℝ) : ℂ) ∂law D := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_translate_regularizedCutoff D hfinite I s η x,
    coeFn_translate_regularizedCutoff D hfinite I s η y] with a hx hy
  rw [hx, hy]
  simp only [RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

/-- The square-axis interchange of all two-point covariances, not only
the variance at a single face. -/
theorem inner_translate_regularizedCutoff_transpose (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hs : ∀ j ∈ I, (s j).image swapPoint = s j)
    (hη : ∀ j ∈ I, ∀ z ∈ s j, η j (swapPoint z) = η j z)
    (x y : Lattice) :
    ⟪translateLp D 2 x (regularizedCutoff D hfinite I s η),
      translateLp D 2 y (regularizedCutoff D hfinite I s η)⟫_ℂ =
    ⟪translateLp D 2 (swapPoint x) (regularizedCutoff D hfinite I s η),
      translateLp D 2 (swapPoint y) (regularizedCutoff D hfinite I s η)⟫_ℂ := by
  rw [inner_translate_regularizedCutoff_eq_integral,
    inner_translate_regularizedCutoff_eq_integral]
  have hp : MeasurePreserving (Prod.map transposeEnvironment (id : Phase → Phase))
      (law D) (law D) := htrans.prod (MeasurePreserving.id phaseLaw)
  calc
    _ = ∫ a, ((regularizedPhaseAt D hfinite I s η x (transposeEnvironment a.1,a.2) *
        regularizedPhaseAt D hfinite I s η y (transposeEnvironment a.1,a.2) : ℝ) : ℂ) ∂law D := by
      have hm : AEStronglyMeasurable (fun a : Ω =>
          ((regularizedPhaseAt D hfinite I s η x a *
            regularizedPhaseAt D hfinite I s η y a : ℝ) : ℂ)) (law D) := by
        apply (L2.integrable_inner (𝕜 := ℂ)
        (translateLp D 2 x (regularizedCutoff D hfinite I s η))
        (translateLp D 2 y (regularizedCutoff D hfinite I s η))).aestronglyMeasurable.congr
        filter_upwards [coeFn_translate_regularizedCutoff D hfinite I s η x,
          coeFn_translate_regularizedCutoff D hfinite I s η y] with a hx hy
        rw [hx,hy]
        simp only [RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul]
        ring
      have hmap := integral_map hp.measurable.aemeasurable
        (show AEStronglyMeasurable _ (Measure.map
          (Prod.map transposeEnvironment (id : Phase → Phase)) (law D)) by
          rw [hp.map_eq]
          exact hm)
      rw [hp.map_eq] at hmap
      exact hmap
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun a => by
        dsimp only
        rw [regularizedPhaseAt_transpose D hfinite I s η htrans hs hη,
          regularizedPhaseAt_transpose D hfinite I s η htrans hs hη, neg_mul_neg]

/-- Reflection invariance of the two-point covariances. -/
theorem inner_translate_regularizedCutoff_reflect (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (hs : ∀ j ∈ I, (s j).image reflectPoint = s j)
    (hη : ∀ j ∈ I, ∀ z ∈ s j, η j (reflectPoint z) = η j z)
    (x y : Lattice) :
    ⟪translateLp D 2 x (regularizedCutoff D hfinite I s η),
      translateLp D 2 y (regularizedCutoff D hfinite I s η)⟫_ℂ =
    ⟪translateLp D 2 (reflectPoint x) (regularizedCutoff D hfinite I s η),
      translateLp D 2 (reflectPoint y) (regularizedCutoff D hfinite I s η)⟫_ℂ := by
  rw [inner_translate_regularizedCutoff_eq_integral,
    inner_translate_regularizedCutoff_eq_integral]
  have hp : MeasurePreserving (Prod.map reflectEnvironment (id : Phase → Phase))
      (law D) (law D) := hreflect.prod (MeasurePreserving.id phaseLaw)
  calc
    _ = ∫ a, ((regularizedPhaseAt D hfinite I s η x (reflectEnvironment a.1,a.2) *
        regularizedPhaseAt D hfinite I s η y (reflectEnvironment a.1,a.2) : ℝ) : ℂ) ∂law D := by
      have hm : AEStronglyMeasurable (fun a : Ω =>
          ((regularizedPhaseAt D hfinite I s η x a *
            regularizedPhaseAt D hfinite I s η y a : ℝ) : ℂ)) (law D) := by
        apply (L2.integrable_inner (𝕜 := ℂ)
        (translateLp D 2 x (regularizedCutoff D hfinite I s η))
        (translateLp D 2 y (regularizedCutoff D hfinite I s η))).aestronglyMeasurable.congr
        filter_upwards [coeFn_translate_regularizedCutoff D hfinite I s η x,
          coeFn_translate_regularizedCutoff D hfinite I s η y] with a hx hy
        rw [hx,hy]
        simp only [RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul]
        ring
      have hmap := integral_map hp.measurable.aemeasurable
        (show AEStronglyMeasurable _ (Measure.map
          (Prod.map reflectEnvironment (id : Phase → Phase)) (law D)) by
          rw [hp.map_eq]
          exact hm)
      rw [hp.map_eq] at hmap
      exact hmap
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun a => by
        dsimp only
        rw [regularizedPhaseAt_reflect D hfinite I s η hreflect hs hη,
          regularizedPhaseAt_reflect D hfinite I s η hreflect hs hη]

end

end SquareIce.Analysis.O2RegularizedSymmetry
