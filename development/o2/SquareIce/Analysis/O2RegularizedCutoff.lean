import SquareIce.Analysis.O2ProjectionErrors
import SquareIce.Analysis.CumulativePhysicalCovarianceRange
import SquareIce.Analysis.CumulativeQaddUpper

/-!
# O2: covariance and second moment of the regularized dyadic cutoff

We use the native normalized component observables, the actual augmented
translations, and the previously audited physical E3 covariance identities.
Finite nonnegative averaging weights are allowed to differ at each level.
Their support and normalization are explicit hypotheses. No independence
of distinct spatial regions or periodic approximation is needed.
Pending elaboration and axiom audit.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory InnerProductSpace ComplexConjugate RCLike
open Classical

namespace SquareIce.Analysis.O2RegularizedCutoff

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.CumulativePhysicalCovarianceRange
open SquareIce.Analysis.CumulativeQaddUpper
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2HodgeProjection
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ProjectionErrors

noncomputable section

/-- Finite weighted average on the actual augmented action. The minus sign
agrees with the manuscript's spatial convolution. -/
def averageObservable (D : StationaryModel) (s : Finset Lattice)
    (η : Lattice → ℝ) (v : phaseH D) : phaseH D :=
  ∑ a ∈ s, (η a : ℂ) • translateLp D 2 (-a) v

/-- The averaged actual band, and then the sum of the specified bands. -/
def regularizedBand (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ) (n : ℕ) : phaseH D :=
  averageObservable D (s n) (η n) (dyadicObservable D hfinite n)

def regularizedCutoff (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ) : phaseH D :=
  ∑ n ∈ I, regularizedBand D hfinite s η n

/-- Exact translation of the averaged observable. -/
theorem translate_averageObservable (D : StationaryModel) (s : Finset Lattice)
    (η : Lattice → ℝ) (v : phaseH D) (z : Lattice) :
    translateLp D 2 z (averageObservable D s η v) =
      ∑ a ∈ s, (η a : ℂ) • translateLp D 2 (-a + z) v := by
  simp only [averageObservable, map_sum, map_smul, translateLp_add]

/-- Nonnegative averaging weights of total mass one contract the actual L2 norm. -/
theorem norm_averageObservable_le (D : StationaryModel) (s : Finset Lattice)
    (η : Lattice → ℝ) (v : phaseH D)
    (hη : ∀ a ∈ s, 0 ≤ η a) (hsum : ∑ a ∈ s, η a = 1) :
    ‖averageObservable D s η v‖ ≤ ‖v‖ := by
  calc
    _ ≤ ∑ a ∈ s, ‖(η a : ℂ) • translateLp D 2 (-a) v‖ :=
      norm_sum_le _ _
    _ = ∑ a ∈ s, η a * ‖v‖ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hη a ha), norm_translateLp]
    _ = ‖v‖ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Every pair of translated averaged bands retains the actual cross-band
orthogonality. The weights may be different on the two bands. -/
theorem inner_translate_regularizedBand_eq_zero_of_ne
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    {m n : ℕ} (hmn : m ≠ n) (z w : Lattice) :
    ⟪translateLp D 2 z (regularizedBand D hfinite s η m),
      translateLp D 2 w (regularizedBand D hfinite s η n)⟫_ℂ = 0 := by
  simp only [regularizedBand, translate_averageObservable, sum_inner, inner_sum]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  rw [inner_smul_left, inner_smul_right,
    inner_translate_dyadic_eq_zero_of_ne S hfinite hmn]
  simp

/-- Distance of the averaging shifts from their original arguments. -/
private lemma lInfinityDist_shift (x a : Lattice) :
    lInfinityDist (-a + x) x = lInfinityDist a 0 := by
  simp [lInfinityDist, Prod.fst_add, Prod.snd_add]

/-- A same-band averaged covariance is zero if every pair of sampled faces
is separated by the original band radius. -/
theorem inner_translate_regularizedBand_eq_zero_of_separation
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (n : ℕ) (z w : Lattice)
    (hsep : ∀ a ∈ s n, ∀ b ∈ s n,
      (2 : ℝ) ^ n ≤ lInfinityDist (-a + z) (-b + w)) :
    ⟪translateLp D 2 z (regularizedBand D hfinite s η n),
      translateLp D 2 w (regularizedBand D hfinite s η n)⟫_ℂ = 0 := by
  simp only [regularizedBand, translate_averageObservable, sum_inner, inner_sum]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  rw [inner_smul_left, inner_smul_right,
    inner_translate_dyadic_eq_zero_of_lInfinityDist S hfinite n (hsep a ha b hb)]
  simp

/-- Actual covariance range of the regularized finite band sum.
The additional radius is twice the averaging support radius. -/
theorem inner_translate_regularizedCutoff_eq_zero
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (N A : ℕ) (hI : ∀ n ∈ I, n ≤ N)
    (hs : ∀ n ∈ I, ∀ a ∈ s n, lInfinityDist a 0 ≤ A)
    (z w : Lattice) (hzw : (2 : ℝ) ^ N + 2 * A ≤ lInfinityDist z w) :
    ⟪translateLp D 2 z (regularizedCutoff D hfinite I s η),
      translateLp D 2 w (regularizedCutoff D hfinite I s η)⟫_ℂ = 0 := by
  simp only [regularizedCutoff, map_sum, sum_inner, inner_sum]
  apply Finset.sum_eq_zero
  intro m hm
  apply Finset.sum_eq_zero
  intro n hn
  by_cases hmn : m = n
  · subst n
    apply inner_translate_regularizedBand_eq_zero_of_separation S hfinite s η m z w
    intro a ha b hb
    have htri : lInfinityDist z w ≤ lInfinityDist a 0 +
        lInfinityDist (-a + z) (-b + w) + lInfinityDist b 0 := by
      have h1 := dist_triangle z (-a + z) w
      have h2 := dist_triangle (-a + z) (-b + w) w
      rw [dist_comm z (-a + z)] at h1
      rw [← lInfinityDist_eq_dist, ← lInfinityDist_eq_dist,
        ← lInfinityDist_eq_dist] at h1
      rw [← lInfinityDist_eq_dist, ← lInfinityDist_eq_dist,
        ← lInfinityDist_eq_dist] at h2
      rw [lInfinityDist_shift] at h1 h2
      linarith only [h1,h2]
    have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hI m hm)
    linarith only [htri, hpow, hzw, hs m hm a ha, hs m hm b hb]
  · exact inner_translate_regularizedBand_eq_zero_of_ne S hfinite s η hmn z w

/-- Exact second moment additivity survives regularization with a separate
averaging measure at each dyadic level. -/
theorem norm_regularizedCutoff_sq_eq_sum
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ) :
    ‖regularizedCutoff D hfinite I s η‖ ^ 2 =
      ∑ n ∈ I, ‖regularizedBand D hfinite s η n‖ ^ 2 := by
  classical
  unfold regularizedCutoff
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq (𝕜 := ℂ)]
    have hcross : ⟪regularizedBand D hfinite s η a,
        ∑ n ∈ I, regularizedBand D hfinite s η n⟫_ℂ = 0 := by
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro n hn
      have hne : a ≠ n := by
        intro h
        subst n
        exact ha hn
      simpa only [translateLp_zero] using
        inner_translate_regularizedBand_eq_zero_of_ne S hfinite s η hne 0 0
    rw [hcross, map_zero, mul_zero, add_zero, ih]

/-- The physical second moment is linear in the number of bands,
not quadratic in that number. -/
theorem norm_regularizedCutoff_sq_le
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hη : ∀ n ∈ I, ∀ a ∈ s n, 0 ≤ η n a)
    (hsum : ∀ n ∈ I, ∑ a ∈ s n, η n a = 1)
    (K : ℝ) (hK : ∀ n ∈ I, ‖dyadicObservable D hfinite n‖ ^ 2 ≤ K) :
    ‖regularizedCutoff D hfinite I s η‖ ^ 2 ≤ (I.card : ℝ) * K := by
  rw [norm_regularizedCutoff_sq_eq_sum S hfinite]
  calc
    _ ≤ ∑ _n ∈ I, K := by
      apply Finset.sum_le_sum
      intro n hn
      exact (pow_le_pow_left₀ (norm_nonneg _)
        (norm_averageObservable_le D (s n) (η n) _ (hη n hn) (hsum n hn)) 2).trans
          (hK n hn)
    _ = _ := by simp [nsmul_eq_mul]

/-- Uniform second moments of the regularized native bands follow from the
existing grouped component moment theorem at p=1. The statistical interfaces
are retained verbatim. -/
theorem exists_regularizedCutoff_secondMoment_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (I : Finset ℕ) (s : ℕ → Finset Lattice)
      (η : ℕ → Lattice → ℝ),
      (∀ n ∈ I, ∀ a ∈ s n, 0 ≤ η n a) →
      (∀ n ∈ I, ∑ a ∈ s n, η n a = 1) →
      ‖regularizedCutoff D (actualOddFiniteField D E hradius) I s η‖ ^ 2 ≤
        (I.card : ℝ) * K := by
  obtain ⟨K, hK, hbound⟩ :=
    exists_uniform_originalEvenMoment_allLevels_bound D E hradius hcross S 1
  refine ⟨K, hK, fun I s η hη hsum => ?_⟩
  apply norm_regularizedCutoff_sq_le S _ I s η hη hsum K
  intro n hn
  apply dyadic_norm_sq_le_of_originalSecondMoment_bound
  intro x
  simpa only [mul_one] using (hbound n x).2

/-- The covariance bound in the exact form consumed by the nonperiodic
mass-residual theorem. The dyadic radius and the averaging radius
are measured on the original integer lattice. -/
theorem regularizedCutoff_covarianceRange
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (N A : ℕ) (hI : ∀ n ∈ I, n ≤ N)
    (hs : ∀ n ∈ I, ∀ a ∈ s n, lInfinityDist a 0 ≤ A) :
    ∀ z : Lattice, ((2 ^ N + 2 * A : ℕ) : ℝ) ≤ lInfinityDist z 0 →
      re ⟪regularizedCutoff D hfinite I s η,
        translateLp D 2 z (regularizedCutoff D hfinite I s η)⟫_ℂ = 0 := by
  intro z hz
  have hd : (2 : ℝ) ^ N + 2 * A ≤ lInfinityDist (0 : Lattice) z := by
    rw [lInfinityDist_eq_dist, dist_comm, ← lInfinityDist_eq_dist]
    exact_mod_cast hz
  have h := inner_translate_regularizedCutoff_eq_zero S hfinite I s η N A hI hs 0 z hd
  rw [translateLp_zero] at h
  rw [h]
  simp

/-- The actual regularized comparison fields satisfy the quantitative
projection-error bound, using only the previously audited physical band
covariance and a uniform second moment of the unaveraged bands. -/
theorem regularizedCutoff_projection_errors
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (N A : ℕ) (hI : ∀ n ∈ I, n ≤ N)
    (hs : ∀ n ∈ I, ∀ a ∈ s n, lInfinityDist a 0 ≤ A)
    (hη : ∀ n ∈ I, ∀ a ∈ s n, 0 ≤ η n a)
    (hsum : ∀ n ∈ I, ∑ a ∈ s n, η n a = 1)
    (K : ℝ) (hK : ∀ n ∈ I, ‖dyadicObservable D hfinite n‖ ^ 2 ≤ K)
    {μ : ℝ} (hμ : 0 < μ) (a b : ℂ) :
    let ψ := regularizedCutoff D hfinite I s η
    let Y := streamCurrent D ψ a b
    let B := (forwardGradient D).range.topologicalClosure.starProjection Y
    ‖B - forwardGradient D (walkResolvent D 2 μ ((forwardGradient D)† Y))‖ ^ 2 +
      ‖Y - B - curlGradient D (walkResolvent D 2 μ ((curlGradient D)† Y))‖ ^ 2 ≤
      32 * μ * (((2 * (2 ^ N + 2 * A) + 1) ^ 2 : ℕ) : ℝ) *
        ((I.card : ℝ) * K) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  dsimp only
  have h := projection_errors_sq_le_linear_mass D hμ
    (regularizedCutoff D hfinite I s η) (2 ^ N + 2 * A)
    (regularizedCutoff_covarianceRange S hfinite I s η N A hI hs) a b
  dsimp only at h
  apply h.trans
  have hm := norm_regularizedCutoff_sq_le S hfinite I s η hη hsum K hK
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end

end SquareIce.Analysis.O2RegularizedCutoff
