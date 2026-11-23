import SquareIce.Probability.TiledCorrectorSkeletonMartingale
import SquareIce.Probability.PoissonClock
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Fixed-time subordination of the corrected square-ice skeleton

This file treats a fixed-time count law and the actual outgoing skeleton as two
independent coordinates of a concrete product probability space. It proves the
count-fibre disintegration and conditional expectation formulas for the sampled
corrected skeleton. The fixed-time count may be Poisson, but no claim is made
here about a trajectory of counts, independent increments, optional sampling,
or the continuous-time martingale property.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- The second coordinate of a probability product has its original law after
conditioning on the first coordinate. The equality is for the regular
conditional distribution, almost everywhere under the first marginal. -/
lemma condDistrib_snd_fst_probability_prod
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace B] [Nonempty B]
    (ν : Measure A) [IsProbabilityMeasure ν]
    (μ : Measure B) [IsProbabilityMeasure μ] :
    condDistrib (fun z : A × B => z.2) (fun z : A × B => z.1) (ν.prod μ) =ᵐ[
      (ν.prod μ).map Prod.fst] Kernel.const A μ := by
  apply condDistrib_ae_eq_of_measure_eq_compProd
    (fun z : A × B => z.1) measurable_snd.aemeasurable
  simp only [Prod.mk.eta, Measure.map_fst_prod,
    measure_univ, one_smul, Measure.compProd_const, Measure.map_id']

/-- Fubini disintegration of conditional expectation on the full first
coordinate of an independent product. -/
lemma condExp_probability_prod_given_fst
    {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace B] [Nonempty B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure A) [IsProbabilityMeasure ν]
    (μ : Measure B) [IsProbabilityMeasure μ]
    (f : A × B → E) (hf : StronglyMeasurable f)
    (hfi : Integrable f (ν.prod μ)) :
    (ν.prod μ)[f | MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace A)] =ᵐ[
      ν.prod μ] fun z => ∫ y, f (z.1, y) ∂μ := by
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := ν.prod μ) (X := fun z : A × B => z.1) (Y := fun z : A × B => z.2)
    (f := f) measurable_fst measurable_snd.aemeasurable hf hfi
  have hdist := condDistrib_snd_fst_probability_prod ν μ
  have hdist' : ∀ᵐ z ∂(ν.prod μ),
      condDistrib (fun z : A × B => z.2) (fun z : A × B => z.1) (ν.prod μ) z.1 =
        Kernel.const A μ z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable hdist
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk]
  rfl

/-- A fixed-time independent count/skeleton product. The first coordinate is
only a fixed-time count; it is not packaged as a stochastic clock trajectory. -/
def independentCountSkeletonLaw (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (ω : Environment) (start : Lattice) : Measure (ℕ × (ℕ → Choice)) :=
  ν.prod (skeletonLaw ω start)

instance (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (ω : Environment) (start : Lattice) :
    IsProbabilityMeasure (independentCountSkeletonLaw ν ω start) := by
  unfold independentCountSkeletonLaw
  infer_instance

/-- The actual corrected outgoing skeleton sampled at the count coordinate. -/
def subordinatedCorrectedSkeleton (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : ℕ × (ℕ → Choice)) : ℂ :=
  correctedSkeletonMartingale i F ω start z.2 z.1

lemma stronglyMeasurable_subordinatedCorrectedSkeleton
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    StronglyMeasurable (subordinatedCorrectedSkeleton i F ω start) := by
  apply Measurable.stronglyMeasurable
  apply measurable_from_prod_countable_right
  intro n
  change Measurable (fun C : ℕ → Choice => correctedSkeletonMartingale i F ω start C n)
  exact ((adapted_correctedSkeletonMartingale i F ω start n).mono
    (correctedSkeletonFiltration.le n)).measurable

/-- Every deterministic skeleton time has mean zero; this is an unconditional
integral of the existing genuine discrete martingale, not a fixed-time Poisson
mixture identity. -/
lemma integral_correctedSkeletonMartingale_eq_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (n : ℕ) :
    (∫ C, correctedSkeletonMartingale i F ω start C n ∂skeletonLaw ω start) = 0 := by
  have h := (martingale_correctedSkeleton i F ω start).setIntegral_eq
    (i := 0) (j := n) (Nat.zero_le n) (s := Set.univ) (by
      change MeasurableSet[⊥] (Set.univ : Set (ℕ → Choice))
      exact MeasurableSet.univ)
  simpa only [Set.ofPred_true, Measure.restrict_univ, correctedSkeletonMartingale_zero,
    integral_zero] using h.symm

/-- On the independent product, conditioning on the exact count leaves the
original skeleton law on each fibre. Consequently the sampled corrected
skeleton has zero conditional mean given the count. -/
theorem condExp_subordinatedCorrectedSkeleton_given_count
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hfi : Integrable (subordinatedCorrectedSkeleton i F ω start)
      (independentCountSkeletonLaw ν ω start)) :
    (independentCountSkeletonLaw ν ω start)[subordinatedCorrectedSkeleton i F ω start |
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace ℕ)] =ᵐ[
        independentCountSkeletonLaw ν ω start] 0 := by
  change (ν.prod (skeletonLaw ω start))[subordinatedCorrectedSkeleton i F ω start |
    MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace ℕ)] =ᵐ[
      ν.prod (skeletonLaw ω start)] 0
  have h := condExp_probability_prod_given_fst ν (skeletonLaw ω start)
    (subordinatedCorrectedSkeleton i F ω start)
    (stronglyMeasurable_subordinatedCorrectedSkeleton i F ω start) hfi
  filter_upwards [h] with z hz
  rw [hz]
  change (∫ C, correctedSkeletonMartingale i F ω start C z.1 ∂skeletonLaw ω start) = (0 : ℂ)
  exact integral_correctedSkeletonMartingale_eq_zero i F ω start z.1

/-- The corresponding exact fixed-time product expectation. -/
theorem integral_subordinatedCorrectedSkeleton
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (hfi : Integrable (subordinatedCorrectedSkeleton i F ω start)
      (independentCountSkeletonLaw ν ω start)) :
    (∫ z, subordinatedCorrectedSkeleton i F ω start z
      ∂independentCountSkeletonLaw ν ω start) = 0 := by
  unfold independentCountSkeletonLaw at hfi ⊢
  change Integrable (fun z : ℕ × (ℕ → Choice) =>
    correctedSkeletonMartingale i F ω start z.2 z.1) (ν.prod (skeletonLaw ω start)) at hfi
  change (∫ z : ℕ × (ℕ → Choice), correctedSkeletonMartingale i F ω start z.2 z.1
    ∂ν.prod (skeletonLaw ω start)) = 0
  rw [integral_prod _ hfi]
  simp only [integral_correctedSkeletonMartingale_eq_zero, integral_zero]

end

end SquareIce.FullPlaneWalk

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- The first moment of the fixed-time rate-two Poisson law is integrable.
The summability input is the existing square-ice formula, not a new trajectory
construction. -/
lemma integrable_natCast_poissonMeasure_two_mul (t : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure (2 * t)) := by
  rw [integrable_poissonMeasure_iff]
  apply (summable_nat_mul_rateTwoPoissonWeight (t : ℝ)).congr
  intro n
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  rw [rateTwoPoissonWeight]
  ring

lemma integral_natCast_poissonMeasure_two_mul (t : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure (2 * t)) = 2 * (t : ℝ) := by
  rw [integral_poissonMeasure' (integrable_natCast_poissonMeasure_two_mul t)]
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, rateTwoPoissonWeight,
    smul_eq_mul, mul_comm] using tsum_nat_mul_rateTwoPoissonWeight (t : ℝ)

/-- The fixed-time rate-two Poisson/square-ice product law. -/
def poissonCountSkeletonLaw (t : ℝ≥0) (ω : Environment) (start : Lattice) :
    Measure (ℕ × (ℕ → Choice)) :=
  independentCountSkeletonLaw (poissonMeasure (2 * t)) ω start

instance (t : ℝ≥0) (ω : Environment) (start : Lattice) :
    IsProbabilityMeasure (poissonCountSkeletonLaw t ω start) := by
  unfold poissonCountSkeletonLaw
  infer_instance

/-- Integrability of the genuine corrected outgoing skeleton sampled at the
rate-two Poisson fixed-time count.  The clock first moment controls the linear
skeleton bound. -/
theorem integrable_subordinatedCorrectedSkeleton_poisson
    (t : ℝ≥0) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    Integrable (subordinatedCorrectedSkeleton i F ω start)
      (poissonCountSkeletonLaw t ω start) := by
  let A : ℝ := 1 + (1 + 8 * F.bound) / 2
  let B : ℝ := 2 * F.bound
  have hB : 0 ≤ F.bound := (norm_nonneg _).trans (F.norm_le (translate start ω))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hN := integrable_natCast_poissonMeasure_two_mul t
  have hgN : Integrable (fun n : ℕ => A * (n : ℝ) + B) (poissonMeasure (2 * t)) :=
    (hN.const_mul A).add (integrable_const B)
  have hg : Integrable (fun z : ℕ × (ℕ → Choice) => A * (z.1 : ℝ) + B)
      (poissonCountSkeletonLaw t ω start) := hgN.comp_fst _
  apply Integrable.mono hg
    (stronglyMeasurable_subordinatedCorrectedSkeleton i F ω start).aestronglyMeasurable
  filter_upwards with z
  have hz := norm_correctedSkeletonMartingale_le i F ω start z.2 z.1
  have hgz : 0 ≤ A * (z.1 : ℝ) + B := add_nonneg
    (mul_nonneg hA (Nat.cast_nonneg _)) (by dsimp [B]; positivity)
  rw [Real.norm_of_nonneg hgz]
  change ‖correctedSkeletonMartingale i F ω start z.2 z.1‖ ≤ A * (z.1 : ℝ) + B
  calc
    _ ≤ (z.1 : ℝ) + 2 * F.bound + z.1 * ((1 + 8 * F.bound) / 2) := hz
    _ = _ := by dsimp [A, B]; ring

/-- The regular conditional skeleton law on the rate-two Poisson count fibres
is the original quenched `skeletonLaw`; no annealed environment law is used. -/
theorem condDistrib_poissonCountSkeletonLaw
    (t : ℝ≥0) (ω : Environment) (start : Lattice) :
    condDistrib (fun z : ℕ × (ℕ → Choice) => z.2) (fun z : ℕ × (ℕ → Choice) => z.1)
      (poissonCountSkeletonLaw t ω start) =ᵐ[(poissonCountSkeletonLaw t ω start).map Prod.fst]
        Kernel.const ℕ (skeletonLaw ω start) := by
  exact condDistrib_snd_fst_probability_prod (poissonMeasure (2 * t)) (skeletonLaw ω start)

/-- Fixed-time rate-two Poisson subordination has zero conditional mean given
its exact count.  This is not an independent-increments or optional-sampling
statement. -/
theorem condExp_poissonSubordinatedCorrectedSkeleton_given_count
    (t : ℝ≥0) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    (poissonCountSkeletonLaw t ω start)[subordinatedCorrectedSkeleton i F ω start |
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace ℕ)] =ᵐ[
        poissonCountSkeletonLaw t ω start] 0 := by
  exact condExp_subordinatedCorrectedSkeleton_given_count (poissonMeasure (2 * t))
    i F ω start (integrable_subordinatedCorrectedSkeleton_poisson t i F ω start)

/-- Exact fixed-time expectation on the independent rate-two Poisson/skeleton
product. -/
theorem integral_poissonSubordinatedCorrectedSkeleton
    (t : ℝ≥0) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    (∫ z, subordinatedCorrectedSkeleton i F ω start z
      ∂poissonCountSkeletonLaw t ω start) = 0 := by
  exact integral_subordinatedCorrectedSkeleton (poissonMeasure (2 * t)) i F ω start
    (integrable_subordinatedCorrectedSkeleton_poisson t i F ω start)

/-- The explicit linear-clock-moment bound for the fixed-time corrected
skeleton. -/
theorem integral_norm_poissonSubordinatedCorrectedSkeleton_le
    (t : ℝ≥0) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    (∫ z, ‖subordinatedCorrectedSkeleton i F ω start z‖
      ∂poissonCountSkeletonLaw t ω start) ≤
        (1 + (1 + 8 * F.bound) / 2) * (2 * (t : ℝ)) + 2 * F.bound := by
  let A : ℝ := 1 + (1 + 8 * F.bound) / 2
  let B : ℝ := 2 * F.bound
  have hB : 0 ≤ F.bound := (norm_nonneg _).trans (F.norm_le (translate start ω))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hN := integrable_natCast_poissonMeasure_two_mul t
  have hgN : Integrable (fun n : ℕ => A * (n : ℝ) + B) (poissonMeasure (2 * t)) :=
    (hN.const_mul A).add (integrable_const B)
  have hg : Integrable (fun z : ℕ × (ℕ → Choice) => A * (z.1 : ℝ) + B)
      (poissonCountSkeletonLaw t ω start) := hgN.comp_fst _
  calc
    _ ≤ ∫ z : ℕ × (ℕ → Choice), (A * (z.1 : ℝ) + B)
        ∂poissonCountSkeletonLaw t ω start := by
      apply integral_mono (integrable_subordinatedCorrectedSkeleton_poisson
        t i F ω start).norm hg
      intro z
      have hz := norm_correctedSkeletonMartingale_le i F ω start z.2 z.1
      change ‖correctedSkeletonMartingale i F ω start z.2 z.1‖ ≤ A * (z.1 : ℝ) + B
      calc
        _ ≤ (z.1 : ℝ) + 2 * F.bound + z.1 * ((1 + 8 * F.bound) / 2) := hz
        _ = _ := by dsimp [A, B]; ring
    _ = A * (2 * (t : ℝ)) + B := by
      change (∫ z : ℕ × (ℕ → Choice), (A * (z.1 : ℝ) + B)
        ∂(poissonMeasure (2 * t)).prod (skeletonLaw ω start)) = _
      rw [integral_prod _ hg]
      simp only [integral_add (hN.const_mul A) (integrable_const B),
        integral_const_mul, integral_natCast_poissonMeasure_two_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ = _ := rfl

end

end SquareIce.FullPlaneWalk

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- Skeleton sampling after truncating the fixed-time count at `K`. -/
def truncatedSubordinatedCorrectedSkeleton (K : ℕ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : ℕ × (ℕ → Choice)) : ℂ :=
  correctedSkeletonMartingale i F ω start z.2 (min z.1 K)

lemma stronglyMeasurable_truncatedSubordinatedCorrectedSkeleton
    (K : ℕ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    StronglyMeasurable (truncatedSubordinatedCorrectedSkeleton K i F ω start) := by
  change StronglyMeasurable (fun z : ℕ × (ℕ → Choice) =>
    subordinatedCorrectedSkeleton i F ω start (min z.1 K, z.2))
  have hmap : Measurable (fun z : ℕ × (ℕ → Choice) => (min z.1 K, z.2)) :=
    ((measurable_of_countable (fun n : ℕ => min n K)).comp measurable_fst).prodMk
      measurable_snd
  exact (stronglyMeasurable_subordinatedCorrectedSkeleton i F ω start).comp_measurable hmap

lemma norm_truncatedSubordinatedCorrectedSkeleton_le
    (K : ℕ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : ℕ × (ℕ → Choice)) :
    ‖truncatedSubordinatedCorrectedSkeleton K i F ω start z‖ ≤
      (K : ℝ) + 2 * F.bound + K * ((1 + 8 * F.bound) / 2) := by
  have hz := norm_correctedSkeletonMartingale_le i F ω start z.2 (min z.1 K)
  have hK : ((min z.1 K : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast min_le_right z.1 K
  have hB : 0 ≤ F.bound := (norm_nonneg _).trans (F.norm_le (translate start ω))
  have hc : 0 ≤ (1 + 8 * F.bound) / 2 := by positivity
  have hprod := mul_le_mul_of_nonneg_right hK hc
  exact hz.trans (by nlinarith)

/-- Count truncation makes the sampled corrected skeleton uniformly integrable
on any fixed-time independent product. -/
lemma integrable_truncatedSubordinatedCorrectedSkeleton
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (K : ℕ)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Integrable (truncatedSubordinatedCorrectedSkeleton K i F ω start)
      (independentCountSkeletonLaw ν ω start) := by
  apply Integrable.of_bound
    (stronglyMeasurable_truncatedSubordinatedCorrectedSkeleton K i F ω start
      ).aestronglyMeasurable
    ((K : ℝ) + 2 * F.bound + K * ((1 + 8 * F.bound) / 2))
  exact ae_of_all _ (norm_truncatedSubordinatedCorrectedSkeleton_le K i F ω start)

/-- Zero count-conditional mean at every truncated sampled time. -/
theorem condExp_truncatedSubordinatedCorrectedSkeleton_given_count
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (K : ℕ)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    (independentCountSkeletonLaw ν ω start)[
      truncatedSubordinatedCorrectedSkeleton K i F ω start |
        MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace ℕ)] =ᵐ[
          independentCountSkeletonLaw ν ω start] 0 := by
  change (ν.prod (skeletonLaw ω start))[truncatedSubordinatedCorrectedSkeleton K i F ω start |
    MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace ℕ)] =ᵐ[
      ν.prod (skeletonLaw ω start)] 0
  have h := condExp_probability_prod_given_fst ν (skeletonLaw ω start)
    (truncatedSubordinatedCorrectedSkeleton K i F ω start)
    (stronglyMeasurable_truncatedSubordinatedCorrectedSkeleton K i F ω start)
    (integrable_truncatedSubordinatedCorrectedSkeleton ν K i F ω start)
  filter_upwards [h] with z hz
  rw [hz]
  change (∫ C, correctedSkeletonMartingale i F ω start C (min z.1 K)
    ∂skeletonLaw ω start) = (0 : ℂ)
  exact integral_correctedSkeletonMartingale_eq_zero i F ω start (min z.1 K)

/-- Exact expectation of every count-truncated sampled skeleton. -/
theorem integral_truncatedSubordinatedCorrectedSkeleton
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (K : ℕ)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    (∫ z, truncatedSubordinatedCorrectedSkeleton K i F ω start z
      ∂independentCountSkeletonLaw ν ω start) = 0 := by
  have hfi := integrable_truncatedSubordinatedCorrectedSkeleton ν K i F ω start
  unfold independentCountSkeletonLaw at hfi ⊢
  change Integrable (fun z : ℕ × (ℕ → Choice) =>
    correctedSkeletonMartingale i F ω start z.2 (min z.1 K))
      (ν.prod (skeletonLaw ω start)) at hfi
  change (∫ z : ℕ × (ℕ → Choice),
    correctedSkeletonMartingale i F ω start z.2 (min z.1 K)
      ∂ν.prod (skeletonLaw ω start)) = 0
  rw [integral_prod _ hfi]
  simp only [integral_correctedSkeletonMartingale_eq_zero, integral_zero]

/-- The count-truncated samples converge in `L¹` to the actual fixed-time
rate-two sample.  This is a sampled-time approximation, not a continuous-time
optional-sampling theorem. -/
theorem tendsto_integral_norm_truncated_sub_poissonSubordinatedCorrectedSkeleton
    (t : ℝ≥0) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    Tendsto (fun K => ∫ z,
      ‖truncatedSubordinatedCorrectedSkeleton K i F ω start z -
        subordinatedCorrectedSkeleton i F ω start z‖
      ∂poissonCountSkeletonLaw t ω start) atTop (𝓝 0) := by
  let A : ℝ := 1 + (1 + 8 * F.bound) / 2
  let B : ℝ := 2 * F.bound
  let bound : (ℕ × (ℕ → Choice)) → ℝ := fun z => 2 * (A * (z.1 : ℝ) + B)
  have hN := integrable_natCast_poissonMeasure_two_mul t
  have hgN : Integrable (fun n : ℕ => 2 * (A * (n : ℝ) + B)) (poissonMeasure (2 * t)) :=
    ((hN.const_mul A).add (integrable_const B)).const_mul 2
  have hbound : Integrable bound (poissonCountSkeletonLaw t ω start) := hgN.comp_fst _
  have hlim : ∀ᵐ z ∂poissonCountSkeletonLaw t ω start,
      Tendsto (fun K => ‖truncatedSubordinatedCorrectedSkeleton K i F ω start z -
        subordinatedCorrectedSkeleton i F ω start z‖) atTop (𝓝 0) := by
    apply ae_of_all
    intro z
    apply (tendsto_congr' ?_).2 tendsto_const_nhds
    filter_upwards [eventually_ge_atTop z.1] with K hK
    simp [truncatedSubordinatedCorrectedSkeleton, subordinatedCorrectedSkeleton,
      min_eq_left hK]
  have hmain : Tendsto (fun K => ∫ z,
      ‖truncatedSubordinatedCorrectedSkeleton K i F ω start z -
        subordinatedCorrectedSkeleton i F ω start z‖
      ∂poissonCountSkeletonLaw t ω start) atTop (𝓝 (∫ _z : ℕ × (ℕ → Choice),
        (0 : ℝ) ∂poissonCountSkeletonLaw t ω start)) := by
    apply tendsto_integral_of_dominated_convergence bound
    · intro K
      exact ((stronglyMeasurable_truncatedSubordinatedCorrectedSkeleton K i F ω start).sub
        (stronglyMeasurable_subordinatedCorrectedSkeleton i F ω start)
        ).norm.aestronglyMeasurable
    · exact hbound
    · intro K
      apply ae_of_all
      intro z
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have ht := norm_truncatedSubordinatedCorrectedSkeleton_le K i F ω start z
      have ht' : ‖truncatedSubordinatedCorrectedSkeleton K i F ω start z‖ ≤
          A * (z.1 : ℝ) + B := by
        have hz := norm_correctedSkeletonMartingale_le i F ω start z.2 (min z.1 K)
        have hle : ((min z.1 K : ℕ) : ℝ) ≤ (z.1 : ℝ) := by
          exact_mod_cast min_le_left z.1 K
        have hB : 0 ≤ F.bound := (norm_nonneg _).trans (F.norm_le (translate start ω))
        have hc : 0 ≤ (1 + 8 * F.bound) / 2 := by positivity
        have hprod := mul_le_mul_of_nonneg_right hle hc
        calc
          _ ≤ ((min z.1 K : ℕ) : ℝ) + 2 * F.bound +
              (min z.1 K : ℕ) * ((1 + 8 * F.bound) / 2) := hz
          _ ≤ _ := by dsimp [A, B]; nlinarith
      have hf := norm_correctedSkeletonMartingale_le i F ω start z.2 z.1
      have hf' : ‖subordinatedCorrectedSkeleton i F ω start z‖ ≤
          A * (z.1 : ℝ) + B := by
        change ‖correctedSkeletonMartingale i F ω start z.2 z.1‖ ≤ _
        calc
          _ ≤ (z.1 : ℝ) + 2 * F.bound + z.1 * ((1 + 8 * F.bound) / 2) := hf
          _ = _ := by dsimp [A, B]; ring
      exact (norm_sub_le _ _).trans ((add_le_add ht' hf').trans_eq (by ring))
    · exact hlim
  simpa only [integral_zero] using hmain

end

end SquareIce.FullPlaneWalk

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- The first marginal is exactly the fixed-time rate-two Poisson count law. -/
theorem hasLaw_count_poissonCountSkeletonLaw
    (t : ℝ≥0) (ω : Environment) (start : Lattice) :
    HasLaw (fun z : ℕ × (ℕ → Choice) => z.1) (poissonMeasure (2 * t))
      (poissonCountSkeletonLaw t ω start) := by
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  simp [poissonCountSkeletonLaw, independentCountSkeletonLaw]

/-- The second marginal is exactly the original quenched outgoing skeleton law. -/
theorem hasLaw_skeleton_poissonCountSkeletonLaw
    (t : ℝ≥0) (ω : Environment) (start : Lattice) :
    HasLaw (fun z : ℕ × (ℕ → Choice) => z.2) (skeletonLaw ω start)
      (poissonCountSkeletonLaw t ω start) := by
  refine ⟨measurable_snd.aemeasurable, ?_⟩
  simp [poissonCountSkeletonLaw, independentCountSkeletonLaw]

/-- The fixed-time count and complete skeleton trajectory are independent on the
concrete product.  This one-product statement does not construct a temporal
clock process. -/
theorem indepFun_poissonCountSkeletonLaw
    (t : ℝ≥0) (ω : Environment) (start : Lattice) :
    IndepFun (fun z : ℕ × (ℕ → Choice) => z.1) (fun z : ℕ × (ℕ → Choice) => z.2)
      (poissonCountSkeletonLaw t ω start) := by
  exact indepFun_prod measurable_id measurable_id

/-- Count-conditional fixed-time formula for the actual bounded,
offset-marginal tiled-cell corrector. -/
theorem condExp_poissonSubordinatedTiledTrialCorrectedSkeleton_given_count
    (D : StationaryModel) (G : StationaryCellTrial.FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P : FiniteCell.Datum2)
    (t : ℝ≥0) (i : Axis) (ω : Environment) (start : Lattice) :
    (poissonCountSkeletonLaw t ω start)[
      subordinatedCorrectedSkeleton i (tiledTrialObservable D G U ν hν P) ω start |
        MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace ℕ)] =ᵐ[
          poissonCountSkeletonLaw t ω start] 0 := by
  exact condExp_poissonSubordinatedCorrectedSkeleton_given_count
    t i (tiledTrialObservable D G U ν hν P) ω start

/-- Exact fixed-time expectation for the actual bounded tiled-cell corrector,
with the environment still fixed (quenched), not integrated over `D.π`. -/
theorem integral_poissonSubordinatedTiledTrialCorrectedSkeleton
    (D : StationaryModel) (G : StationaryCellTrial.FiniteRangeFaceField)
    (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν) (P : FiniteCell.Datum2)
    (t : ℝ≥0) (i : Axis) (ω : Environment) (start : Lattice) :
    (∫ z, subordinatedCorrectedSkeleton i (tiledTrialObservable D G U ν hν P) ω start z
      ∂poissonCountSkeletonLaw t ω start) = 0 := by
  exact integral_poissonSubordinatedCorrectedSkeleton
    t i (tiledTrialObservable D G U ν hν P) ω start

end

end SquareIce.FullPlaneWalk
