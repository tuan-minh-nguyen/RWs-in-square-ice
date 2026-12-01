import SquareIce.Analysis.O2RegularizedCutoff
import SquareIce.Components.ActualNormalizedArbitraryBandMoments
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# O2: higher moments of finite regularized intervals

All samples of all averaged bands use the same finite physical-component
sign space. Orthogonality between distinct radii is applied after grouping
the contributions by physical component. Jensen is applied only within
each normalized average and to the sum of the component energies.
Pending elaboration and audit.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical

namespace SquareIce.Analysis.O2RegularizedHigherMoments

open SquareIce SquareIce.Components SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentE3
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

noncomputable section

set_option maxHeartbeats 4000000

/-- The native component amplitudes at distinct dyadic levels are orthogonal
on any common good finite set, at any two sampled faces. -/
theorem componentAmplitude_cross_eq_zero
    {m n : ℕ} (hmn : m ≠ n) (u : Finset OddFaceIndex)
    {ω : Environment} (hu : GoodSeeds u ω) (x y : Lattice) :
    (∑ c : physicalComponents u hu,
      componentAmplitude (dyadicScale m) u hu c x *
        componentAmplitude (dyadicScale n) u hu c y) = 0 := by
  have h := expect_conditionalNormalizedBand_mul_of_ne hmn u hu x y
  simp_rw [conditionalNormalizedBand_eq_componentAmplitude] at h
  change (𝔼 ε : physicalComponents u hu → Bool,
    ComponentSigns.band Finset.univ
      (fun c => componentAmplitude (dyadicScale m) u hu c x) ε *
    ComponentSigns.band Finset.univ
      (fun c => componentAmplitude (dyadicScale n) u hu c y) ε) = 0 at h
  rw [ComponentSigns.expect_band_mul, Finset.univ_inter] at h
  exact h

/-- The coefficient of one physical sign in one spatially averaged band. -/
def averagedAmplitude (u : Finset OddFaceIndex) {ω : Environment}
    (hu : GoodSeeds u ω) (s : ℕ → Finset Lattice)
    (η : ℕ → Lattice → ℝ) (x : Lattice) (j : ℕ)
    (c : physicalComponents u hu) : ℝ :=
  ∑ a ∈ s j, η j a * componentAmplitude (dyadicScale j) u hu c (x - a)

theorem averagedAmplitude_cross_eq_zero
    (u : Finset OddFaceIndex) {ω : Environment} (hu : GoodSeeds u ω)
    (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x : Lattice) {m n : ℕ} (hmn : m ≠ n) :
    (∑ c : physicalComponents u hu,
      averagedAmplitude u hu s η x m c * averagedAmplitude u hu s η x n c) = 0 := by
  unfold averagedAmplitude
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b hb
  calc
    _ = (η m a * η n b) *
        ∑ c : physicalComponents u hu,
          componentAmplitude (dyadicScale m) u hu c (x - a) *
            componentAmplitude (dyadicScale n) u hu c (x - b) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      ring
    _ = 0 := by rw [componentAmplitude_cross_eq_zero hmn u hu, mul_zero]

/-- Exact additivity of the grouped component energy over the averaged bands. -/
theorem energy_sum_averagedAmplitude
    (u : Finset OddFaceIndex) {ω : Environment} (hu : GoodSeeds u ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x : Lattice) :
    ComponentSigns.energy Finset.univ
      (fun c => ∑ j ∈ I, averagedAmplitude u hu s η x j c) =
      ∑ j ∈ I, ∑ c : physicalComponents u hu,
        averagedAmplitude u hu s η x j c ^ 2 := by
  unfold ComponentSigns.energy
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  apply Finset.sum_eq_single j
  · intro k hk hkj
    exact averagedAmplitude_cross_eq_zero u hu s η x (Ne.symm hkj)
  · intro hnot
    exact False.elim (hnot hj)

/-- Jensen's inequality for a single averaged physical-component energy. -/
theorem sum_averagedAmplitude_sq_le
    (u : Finset OddFaceIndex) {ω : Environment} (hu : GoodSeeds u ω)
    (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x : Lattice) (j : ℕ)
    (hη : ∀ a ∈ s j, 0 ≤ η j a) (hsum : ∑ a ∈ s j, η j a = 1) :
    (∑ c : physicalComponents u hu, averagedAmplitude u hu s η x j c ^ 2) ≤
      ∑ a ∈ s j, η j a * componentMoment (dyadicScale j) u hu (x - a) (x - a) := by
  calc
    _ ≤ ∑ c : physicalComponents u hu, ∑ a ∈ s j,
        η j a * componentAmplitude (dyadicScale j) u hu c (x - a) ^ 2 := by
      apply Finset.sum_le_sum
      intro c hc
      exact Real.pow_arith_mean_le_arith_mean_pow_of_even (s j) (η j)
        (fun a => componentAmplitude (dyadicScale j) u hu c (x - a))
        hη hsum (by decide : Even (2 : ℕ))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      unfold componentMoment
      rw [Finset.mul_sum]
      simp only [pow_two]

/-- One conditional signed sum, with all averages on the same sign space. -/
def conditionalRegularized (u : Finset OddFaceIndex) {ω : Environment}
    (hu : GoodSeeds u ω) (I : Finset ℕ) (s : ℕ → Finset Lattice)
    (η : ℕ → Lattice → ℝ) (x : Lattice)
    (ε : physicalComponents u hu → Bool) : ℝ :=
  ∑ j ∈ I, ∑ a ∈ s j,
    η j a * conditionalNormalizedBand (dyadicScale j) u hu (x - a) ε

theorem conditionalRegularized_eq_band
    (u : Finset OddFaceIndex) {ω : Environment} (hu : GoodSeeds u ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x : Lattice) (ε : physicalComponents u hu → Bool) :
    conditionalRegularized u hu I s η x ε =
      ComponentSigns.band Finset.univ
        (fun c => ∑ j ∈ I, averagedAmplitude u hu s η x j c) ε := by
  unfold conditionalRegularized
  simp_rw [conditionalNormalizedBand_eq_componentAmplitude, Finset.mul_sum]
  calc
    _ = ∑ j ∈ I, ∑ c : physicalComponents u hu, ∑ a ∈ s j,
        η j a * (componentAmplitude (dyadicScale j) u hu c (x - a) *
          ComponentSigns.spin (ε c)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm]
    _ = ∑ c : physicalComponents u hu, ∑ j ∈ I, ∑ a ∈ s j,
        η j a * (componentAmplitude (dyadicScale j) u hu c (x - a) *
          ComponentSigns.spin (ε c)) := Finset.sum_comm
    _ = _ := by
      unfold ComponentSigns.band averagedAmplitude
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro a ha
      ring

/-- Conditional higher moments have the sharp power of the number of bands,
with the average of the original grouped energy moments on the right. -/
theorem expect_conditionalRegularized_pow_le
    (u : Finset OddFaceIndex) {ω : Environment} (hu : GoodSeeds u ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x : Lattice) (q : ℕ)
    (hη : ∀ j ∈ I, ∀ a ∈ s j, 0 ≤ η j a)
    (hsum : ∀ j ∈ I, ∑ a ∈ s j, η j a = 1) :
    (𝔼 ε : physicalComponents u hu → Bool,
        conditionalRegularized u hu I s η x ε ^ (2 * (q + 1))) ≤
      (ComponentSigns.oddDF (q + 1) : ℝ) * (I.card : ℝ) ^ q *
        ∑ j ∈ I, ∑ a ∈ s j,
          η j a * componentMoment (dyadicScale j) u hu (x - a) (x - a) ^ (q + 1) := by
  simp_rw [conditionalRegularized_eq_band]
  let E : ℕ → ℝ := fun j =>
    ∑ a ∈ s j, η j a * componentMoment (dyadicScale j) u hu (x - a) (x - a)
  have hE : ∀ j ∈ I, 0 ≤ E j := by
    intro j hj
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (hη j hj a ha) (componentMoment_self_nonneg _ _ _ _)
  have henergy : ComponentSigns.energy Finset.univ
      (fun c => ∑ j ∈ I, averagedAmplitude u hu s η x j c) ≤ ∑ j ∈ I, E j := by
    rw [energy_sum_averagedAmplitude]
    exact Finset.sum_le_sum fun j hj => sum_averagedAmplitude_sq_le u hu s η x j
      (hη j hj) (hsum j hj)
  have hn : 0 ≤ ComponentSigns.energy Finset.univ
      (fun c => ∑ j ∈ I, averagedAmplitude u hu s η x j c) := by
    unfold ComponentSigns.energy
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hC : 0 ≤ (ComponentSigns.oddDF (q + 1) : ℝ) := by positivity
  calc
    _ ≤ (ComponentSigns.oddDF (q + 1) : ℝ) *
        (ComponentSigns.energy Finset.univ
          (fun c => ∑ j ∈ I, averagedAmplitude u hu s η x j c)) ^ (q + 1) :=
      ComponentSigns.expect_band_univ_pow_two_mul_le _ _
    _ ≤ (ComponentSigns.oddDF (q + 1) : ℝ) * (∑ j ∈ I, E j) ^ (q + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn henergy _) hC
    _ ≤ (ComponentSigns.oddDF (q + 1) : ℝ) *
        ((I.card : ℝ) ^ q * ∑ j ∈ I, E j ^ (q + 1)) :=
      mul_le_mul_of_nonneg_left (pow_sum_le_card_mul_sum_pow hE q) hC
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j hj
      exact Real.pow_arith_mean_le_arith_mean_pow (s j) (η j)
        (fun a => componentMoment (dyadicScale j) u hu (x - a) (x - a))
        (hη j hj) (hsum j hj) (fun a ha => componentMoment_self_nonneg _ _ _ _) (q + 1)

/-- All the sampled native candidate sets are included in a common finite
set. Its goodness follows from the existing common AE finiteness input. -/
def regularizedCandidates (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (x : Lattice) : Finset OddFaceIndex :=
  I.biUnion fun j => (s j).biUnion fun a =>
    (AEActualBandData.dyadicBand D hfinite j).seedBoxCandidates (x - a)

lemma candidates_subset_regularizedCandidates (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (x : Lattice)
    {j : ℕ} (hj : j ∈ I) {a : Lattice} (ha : a ∈ s j) :
    (AEActualBandData.dyadicBand D hfinite j).seedBoxCandidates (x - a) ⊆
      regularizedCandidates D hfinite I s x := by
  intro i hi
  exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr ⟨a, ha, hi⟩⟩

/-- The conditional regularized field specializes to the literal native
averaged field at the actual signs, with every inverse multiplicity retained. -/
theorem conditionalRegularized_actual (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x : Lattice) {ω : Environment}
    (hu : GoodSeeds (regularizedCandidates D hfinite I s x) ω) :
    conditionalRegularized _ hu I s η x (actualComponentSigns hu) =
      ∑ j ∈ I, ∑ a ∈ s j,
        η j a * AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite j) (x - a) ω := by
  unfold conditionalRegularized
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro a ha
  rw [conditionalNormalizedBand_actualComponentSigns,
    normalizedRadiusCylinder_eq_normalizedValue D hfinite j _ _ _
      (candidates_subset_regularizedCandidates D hfinite I s x hj ha)]

/-- On the common finite set, the grouped energy at each sampled face is
exactly the original source energy (the native index is j+2). -/
theorem componentMoment_regularizedCandidates_eq_source
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (x : Lattice)
    {j : ℕ} (hj : j + 2 ∈ I) {a : Lattice} (ha : a ∈ s (j + 2))
    {ω : Environment} (hu : GoodSeeds (regularizedCandidates D hfinite I s x) ω) :
    componentMoment (dyadicScale (j + 2)) _ hu (x - a) (x - a) =
      sourceDyadicEnergy (normalizedHeight ω) (x - a) (j + 1) := by
  let v := commonDyadicCylinder D hfinite (j + 2) (j + 2) (x - a) (x - a)
  have hv : v ⊆ regularizedCandidates D hfinite I s x := by
    intro i hi
    apply candidates_subset_regularizedCandidates D hfinite I s x hj ha
    simpa only [v, commonDyadicCylinder, Finset.mem_union, or_self] using hi
  have hactive : ∀ i ∈ regularizedCandidates D hfinite I s x,
      RadiusActiveAt (dyadicScale (j + 2)) i (x - a) ω → i ∈ v := by
    intro i hi hact
    exact Finset.mem_union_left _
      ((AEActualBandData.dyadicBand D hfinite (j + 2)).mem_seedBoxCandidates_of_active hact)
  rw [componentMoment_eq_of_subset_of_active_subset hv hu _ hactive]
  have h := physicalSameScaleMoment_add_two_eq_sourceDyadicEnergy_succ D hfinite j
    (x - a) (goodSeeds_mono hv hu)
  rw [physicalSameScaleMoment_of_good D hfinite (j + 2) (x - a) (x - a)
    (goodSeeds_mono hv hu)] at h
  exact h

/-- The conditional weighted observable is coherent under equality of the
selected fields; its powers are coherent as well. -/
theorem selectedFieldCoherent_conditionalRegularized
    (u : Finset OddFaceIndex) (I : Finset ℕ) (s : ℕ → Finset Lattice)
    (η : ℕ → Lattice → ℝ) (x : Lattice) (k : ℕ) :
    SelectedFieldCoherent (fun {ω} (hu : GoodSeeds u ω) ε =>
      conditionalRegularized u hu I s η x ε ^ k) := by
  intro ω ζ hω hζ hgeom ε
  apply congrArg (fun v : ℝ => v ^ k)
  unfold conditionalRegularized
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro a ha
  exact congrArg (fun v : ℝ => η j a * v)
    (selectedFieldCoherent_conditionalNormalizedBand (dyadicScale j) u (x - a)
      hω hζ hgeom ε)

/-- The original normalized, regularized finite interval at one face. -/
def originalRegularizedValue (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x : Lattice) (ω : Environment) : ℝ :=
  ∑ j ∈ I, ∑ a ∈ s j, η j a *
    AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite j) (x - a) ω

/-- A deterministic bound on the weighted conditional field; normalized
weights avoid any dependence on the cardinality of the averaging supports. -/
lemma abs_conditionalRegularized_le
    (u : Finset OddFaceIndex) {ω : Environment} (hu : GoodSeeds u ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x : Lattice) (ε : physicalComponents u hu → Bool)
    (hη : ∀ j ∈ I, ∀ a ∈ s j, 0 ≤ η j a)
    (hsum : ∀ j ∈ I, ∑ a ∈ s j, η j a = 1) :
    |conditionalRegularized u hu I s η x ε| ≤
      ∑ j ∈ I, (u.card : ℝ) * (2 * |dyadicScale j|) := by
  unfold conditionalRegularized
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  calc
    _ ≤ ∑ a ∈ s j, |η j a *
        conditionalNormalizedBand (dyadicScale j) u hu (x - a) ε| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ s j, η j a * ((u.card : ℝ) * (2 * |dyadicScale j|)) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [abs_mul, abs_of_nonneg (hη j hj a ha)]
      exact mul_le_mul_of_nonneg_left
        (E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le
          (dyadicScale j) u hu (x - a) ε) (hη j hj a ha)
    _ = _ := by rw [← Finset.sum_mul, hsum j hj, one_mul]

/-- The integrated higher-moment estimate for the actual regularized
interval. Only positive native levels n >= 2 are used, as in celcorep.
The uniform source-energy estimate is taken on the same stationary law. -/
theorem integral_originalRegularizedValue_even_le
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (x : Lattice) (q : ℕ) (hI : ∀ j ∈ I, 2 ≤ j)
    (hη : ∀ j ∈ I, ∀ a ∈ s j, 0 ≤ η j a)
    (hsum : ∀ j ∈ I, ∑ a ∈ s j, η j a = 1)
    (K : ℝ) (hK : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) y j) ^ (q + 1) ∂D.π) ≤ K) :
    (∫ ω, originalRegularizedValue D hfinite I s η x ω ^ (2 * (q + 1)) ∂D.π) ≤
      (ComponentSigns.oddDF (q + 1) : ℝ) * (I.card : ℝ) ^ (q + 1) * K := by
  classical
  let u := regularizedCandidates D hfinite I s x
  let C : ℝ := ∑ j ∈ I, (u.card : ℝ) * (2 * |dyadicScale j|)
  let k : ℕ := 2 * (q + 1)
  let f := originalRegularizedValue D hfinite I s η x
  let F : SelectedSignObservable u (C ^ k) :=
    { apply := fun hu ε => conditionalRegularized u hu I s η x ε ^ k
      bounded := by
        intro ω hu ε
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_conditionalRegularized_le u hu I s η x ε hη hsum) k
      coherent := selectedFieldCoherent_conditionalRegularized u I s η x k }
  have hgood := ae_goodSeeds D hfinite u
  have hleft : (fun ω => if hu : GoodSeeds u ω then
      F.apply hu (actualComponentSigns hu) else 0) =ᵐ[D.π] fun ω => f ω ^ k := by
    filter_upwards [hgood] with ω hu
    rw [dif_pos hu]
    change conditionalRegularized u hu I s η x (actualComponentSigns hu) ^ k = f ω ^ k
    rw [conditionalRegularized_actual D hfinite I s η x hu]
    rfl
  have hf : Measurable f := by
    unfold f originalRegularizedValue
    apply Finset.measurable_sum
    intro j hj
    apply Finset.measurable_sum
    intro a ha
    exact measurable_const.mul
      (AEActualBandData.measurable_normalizedValue (AEActualBandData.dyadicBand D hfinite j) (x - a))
  have hint : Integrable (fun ω => f ω ^ k) D.π := by
    apply Integrable.of_bound (hf.pow_const k).aestronglyMeasurable (C ^ k)
    filter_upwards [hgood, hleft] with ω hu he
    rw [Real.norm_eq_abs, ← he, dif_pos hu]
    exact F.bounded hu (actualComponentSigns hu)
  have hfair := S.fair_sign_observable u (C ^ k) F Set.univ
    MeasurableSet.univ (by simpa only [Measure.restrict_univ] using hint.congr hleft.symm)
  rw [Measure.restrict_univ] at hfair
  let G : Environment → ℝ := fun ω =>
    ∑ j ∈ I, ∑ a ∈ s j, η j a *
      (sourceDyadicEnergy (normalizedHeight ω) (x - a) (j - 1)) ^ (q + 1)
  let A : ℝ := (ComponentSigns.oddDF (q + 1) : ℝ) * (I.card : ℝ) ^ q
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hG_nonneg (ω : Environment) : 0 ≤ G ω := by
    unfold G
    apply Finset.sum_nonneg
    intro j hj
    apply Finset.sum_nonneg
    intro a ha
    exact mul_nonneg (hη j hj a ha) (pow_nonneg (sourceDyadicEnergy_nonneg _ _ _) _)
  have hgterm (j : ℕ) (a : Lattice) :
      Integrable (fun ω => η j a *
        (sourceDyadicEnergy (normalizedHeight ω) (x - a) (j - 1)) ^ (q + 1)) D.π :=
    (integrable_sourceDyadicEnergy_pow D E hcross (x - a) (j - 1) (q + 1)).const_mul _
  have hg : Integrable G D.π := by
    unfold G
    exact integrable_finsetSum I (fun j hj =>
      integrable_finsetSum (s j) (fun a ha => hgterm j a))
  have hright_nonneg (ω : Environment) :
      0 ≤ (if hu : GoodSeeds u ω then
        (𝔼 ε : physicalComponents u hu → Bool, F.apply hu ε) else 0) := by
    by_cases hu : GoodSeeds u ω
    · rw [dif_pos hu]
      apply Finset.expect_nonneg
      intro ε hε
      change 0 ≤ conditionalRegularized u hu I s η x ε ^ (2 * (q + 1))
      exact Even.pow_nonneg ⟨q + 1, by omega⟩ _
    · rw [dif_neg hu]
  have hright_le (ω : Environment) :
      (if hu : GoodSeeds u ω then
        (𝔼 ε : physicalComponents u hu → Bool, F.apply hu ε) else 0) ≤ A * G ω := by
    by_cases hu : GoodSeeds u ω
    · rw [dif_pos hu]
      change (𝔼 ε : physicalComponents u hu → Bool,
        conditionalRegularized u hu I s η x ε ^ (2 * (q + 1))) ≤ A * G ω
      apply (expect_conditionalRegularized_pow_le u hu I s η x q hη hsum).trans_eq
      change A * (∑ j ∈ I, ∑ a ∈ s j, η j a *
        componentMoment (dyadicScale j) u hu (x - a) (x - a) ^ (q + 1)) = A * G ω
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + 2 := ⟨j - 2, by have := hI j hj; omega⟩
      apply Finset.sum_congr rfl
      intro a ha
      rw [componentMoment_regularizedCandidates_eq_source D hfinite I s x hj ha hu,
        show n + 2 - 1 = n + 1 by omega]
    · rw [dif_neg hu]
      exact mul_nonneg hA (hG_nonneg ω)
  have hGint : (∫ ω, G ω ∂D.π) ≤ (I.card : ℝ) * K := by
    unfold G
    rw [integral_finsetSum I (fun j hj => integrable_finsetSum (s j) (fun a ha => hgterm j a))]
    calc
      _ ≤ ∑ j ∈ I, K := by
        apply Finset.sum_le_sum
        intro j hj
        rw [integral_finsetSum (s j) (fun a ha => hgterm j a)]
        calc
          _ ≤ ∑ a ∈ s j, η j a * K := by
            apply Finset.sum_le_sum
            intro a ha
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (hK (x - a) (j - 1)) (hη j hj a ha)
          _ = K := by rw [← Finset.sum_mul, hsum j hj, one_mul]
      _ = _ := by simp [nsmul_eq_mul]
  change (∫ ω, f ω ^ k ∂D.π) ≤ _
  calc
    _ = ∫ ω, (if hu : GoodSeeds u ω then F.apply hu (actualComponentSigns hu) else 0) ∂D.π :=
      integral_congr_ae hleft.symm
    _ = ∫ ω, (if hu : GoodSeeds u ω then
        (𝔼 ε : physicalComponents u hu → Bool, F.apply hu ε) else 0) ∂D.π := hfair
    _ ≤ ∫ ω, A * G ω ∂D.π :=
      integral_mono_of_nonneg (ae_of_all _ hright_nonneg) (hg.const_mul A)
        (ae_of_all _ hright_le)
    _ = A * (∫ ω, G ω ∂D.π) := integral_const_mul _ _
    _ ≤ A * ((I.card : ℝ) * K) := mul_le_mul_of_nonneg_left hGint hA
    _ = _ := by unfold A; rw [pow_succ]; ring

/-- Uniform higher moments of the actual regularized interval; the constant
does not depend on the number of bands, the averaging radii or the face. -/
theorem exists_originalRegularizedValue_even_bound
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℕ) (s : ℕ → Finset Lattice)
      (η : ℕ → Lattice → ℝ) (x : Lattice),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ a ∈ s j, 0 ≤ η j a) →
      (∀ j ∈ I, ∑ a ∈ s j, η j a = 1) →
      (∫ ω, originalRegularizedValue D hfinite I s η x ω ^ (2 * (q + 1)) ∂D.π) ≤
        C * (I.card : ℝ) ^ (q + 1) := by
  obtain ⟨K, hK, hbound⟩ := exists_uniform_sourceDyadicEnergy_momentBound D E hcross (q + 1)
  refine ⟨(ComponentSigns.oddDF (q + 1) : ℝ) * K,
    mul_pos (by exact_mod_cast ComponentSigns.oddDF_pos (q + 1)) hK, ?_⟩
  intro I s η x hI hη hsum
  apply (integral_originalRegularizedValue_even_le D S E hcross hfinite I s η x q
    hI hη hsum K hbound).trans_eq
  ring

/-- Evaluation of the regularized normalized field on the actual augmented
law, retaining the phase anchor and the same averaging weights. -/
def phaseRegularizedValue (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (a : Ω) : ℝ :=
  ∑ j ∈ I, ∑ z ∈ s j, η j z *
    normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite j) a.2 (-z) a.1

theorem phaseRegularizedValue_eq_original
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (ω : Environment) (σ : Phase) :
    phaseRegularizedValue D hfinite I s η (ω, σ) =
      originalRegularizedValue D hfinite I s η (-phaseAnchor σ)
        (translate (phaseAnchor σ) ω) := by
  unfold phaseRegularizedValue originalRegularizedValue
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro z hz
  simp only [normalizedPhaseValue]
  rw [show -z - phaseAnchor σ = -phaseAnchor σ - z by abel]

/-- The existing L2 cutoff and the physical field just estimated have the
same representative, including the negative spatial averaging shift. -/
theorem coeFn_regularizedCutoff
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ) :
    (regularizedCutoff D hfinite I s η : Ω → ℂ) =ᵐ[law D]
      fun a => (phaseRegularizedValue D hfinite I s η a : ℂ) := by
  have hband (j : ℕ) :
      (regularizedBand D hfinite s η j : Ω → ℂ) =ᵐ[law D]
        fun a => ((∑ z ∈ s j, η j z *
          normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite j) a.2 (-z) a.1 : ℝ) : ℂ) := by
    unfold regularizedBand averageObservable
    have hrow (z : Lattice) :
        ( (η j z : ℂ) • translateLp D 2 (-z) (dyadicObservable D hfinite j) :
          Lp ℂ 2 (law D)) =ᵐ[law D] fun a =>
          (η j z : ℂ) *
            (normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite j) a.2 (-z) a.1 : ℂ) := by
      filter_upwards [Lp.coeFn_smul (η j z : ℂ)
        (translateLp D 2 (-z) (dyadicObservable D hfinite j)),
        translateLp_fieldObservable D (dyadicNormalizedPhaseField D hfinite j) (-z)]
        with a hs ht
      rw [hs]
      change (η j z : ℂ) * _ = _
      change (translateLp D 2 (-z) (dyadicObservable D hfinite j)) a = _ at ht
      rw [ht]
      rfl
    filter_upwards [Lp.coeFn_fun_finsetSum (s j) (fun z =>
        (η j z : ℂ) • translateLp D 2 (-z) (dyadicObservable D hfinite j)),
      ae_all_iff.mpr hrow] with a hsum hrows
    rw [hsum]
    push_cast
    exact Finset.sum_congr rfl (fun z hz => hrows z)
  unfold regularizedCutoff
  filter_upwards [Lp.coeFn_fun_finsetSum I (fun j => regularizedBand D hfinite s η j),
    ae_all_iff.mpr hband] with a hsum hrows
  rw [hsum]
  unfold phaseRegularizedValue
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using hrows j

private lemma measurable_phaseRegularizedValue
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ) :
    Measurable (phaseRegularizedValue D hfinite I s η) := by
  unfold phaseRegularizedValue
  apply Finset.measurable_sum
  intro j hj
  apply Finset.measurable_sum
  intro z hz
  apply measurable_const.mul
  let B := AEActualBandData.dyadicBand D hfinite j
  have he : (fun a : Ω => normalizedPhaseValue B a.2 (-z) a.1) =
      fun a : Ω => if a.2 = 0 then AEActualBandData.normalizedValue B (-z) a.1
        else AEActualBandData.normalizedValue B (-z - phaseOneAnchor) (translate phaseOneAnchor a.1) := by
    funext a
    rcases phase_anchor_eq_zero_or_one a.2 with h | h
    · simp [h, normalizedPhaseValue_zero]
    · simp [h, normalizedPhaseValue_one]
  change Measurable (fun a : Ω => normalizedPhaseValue B a.2 (-z) a.1)
  rw [he]
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    ((AEActualBandData.measurable_normalizedValue B (-z)).comp measurable_fst)
    ((AEActualBandData.measurable_normalizedValue B (-z - phaseOneAnchor)).comp
      ((SquareIce.InfiniteVolume.measurable_translate phaseOneAnchor).comp measurable_fst))

private lemma abs_phaseRegularizedValue_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ) (a : Ω) :
    |phaseRegularizedValue D hfinite I s η a| ≤
      ∑ j ∈ I, ∑ z ∈ s j, |η j z| *
        (AEActualBandData.dyadicBand D hfinite j).sameScaleValueBound := by
  unfold phaseRegularizedValue
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro z hz
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  exact norm_normalizedPhaseValue_le _ _ _ _

/-- Membership at every exponent of the actual L2 regularized cutoff. -/
theorem memLp_regularizedCutoff (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (p : ℝ≥0∞) :
    MemLp (regularizedCutoff D hfinite I s η) p (law D) := by
  apply MemLp.of_bound (Lp.aestronglyMeasurable _)
    (∑ j ∈ I, ∑ z ∈ s j, |η j z| *
      (AEActualBandData.dyadicBand D hfinite j).sameScaleValueBound)
  filter_upwards [coeFn_regularizedCutoff D hfinite I s η] with a ha
  rw [ha, Complex.norm_real, Real.norm_eq_abs]
  exact abs_phaseRegularizedValue_le D hfinite I s η a

/-- Transfer the sharp original even moment to the actual augmented L2
representative; no new measure or independence assumption is used. -/
theorem exists_regularizedCutoff_augmented_even_bound
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℕ) (s : ℕ → Finset Lattice)
      (η : ℕ → Lattice → ℝ),
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      (∫ a, ‖regularizedCutoff D hfinite I s η a‖ ^ (2 * (q + 1)) ∂law D) ≤
        C * (I.card : ℝ) ^ (q + 1) := by
  obtain ⟨C, hC, hbound⟩ := exists_originalRegularizedValue_even_bound D S E hcross hfinite q
  refine ⟨C, hC, ?_⟩
  intro I s η hI hη hsum
  let f := phaseRegularizedValue D hfinite I s η
  have hint : Integrable (fun a => f a ^ (2 * (q + 1))) (law D) := by
    apply Integrable.of_bound ((measurable_phaseRegularizedValue D hfinite I s η).pow_const
      (2 * (q + 1))).aestronglyMeasurable
      ((∑ j ∈ I, ∑ z ∈ s j, |η j z| *
        (AEActualBandData.dyadicBand D hfinite j).sameScaleValueBound) ^ (2 * (q + 1)))
    exact ae_of_all _ fun a => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_phaseRegularizedValue_le D hfinite I s η a) _
  have he : (fun a => ‖regularizedCutoff D hfinite I s η a‖ ^ (2 * (q + 1))) =ᵐ[law D]
      fun a => f a ^ (2 * (q + 1)) := by
    filter_upwards [coeFn_regularizedCutoff D hfinite I s η] with a ha
    rw [ha, Complex.norm_real, Real.norm_eq_abs, BandMoments.abs_pow_two_mul]
  rw [integral_congr_ae he, integral_prod_symm _ hint]
  have hphase (σ : Phase) :
      (∫ ω, f (ω, σ) ^ (2 * (q + 1)) ∂D.π) ≤ C * (I.card : ℝ) ^ (q + 1) := by
    simp only [f, phaseRegularizedValue_eq_original]
    calc
      _ = ∫ ω, originalRegularizedValue D hfinite I s η
          (-phaseAnchor σ) ω ^ (2 * (q + 1)) ∂D.π :=
        MeasurePreserving.integral_comp' (f := translateEquiv (phaseAnchor σ))
          (D.stationary (phaseAnchor σ))
          (fun ω => originalRegularizedValue D hfinite I s η
            (-phaseAnchor σ) ω ^ (2 * (q + 1)))
      _ ≤ _ := hbound I s η (-phaseAnchor σ) hI hη hsum
  rw [phaseLaw, PMF.integral_eq_sum,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  have h0 := hphase 0
  have h1 := hphase 1
  simp [PMF.uniformOfFintype_apply, Finset.sum_insert, Finset.mem_singleton]
  linarith

/-- The even-exponent norm formula for the literal augmented cutoff.
Together with exponent monotonicity this gives celcorep at every finite
exponent, not just the even integers. -/
theorem exists_regularizedCutoff_eLpNorm_bound
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Finset ℕ) (s : ℕ → Finset Lattice)
      (η : ℕ → Lattice → ℝ) (p : ℝ≥0∞),
      p ≤ ((2 * (q + 1) : ℕ) : ℝ≥0∞) →
      (∀ j ∈ I, 2 ≤ j) →
      (∀ j ∈ I, ∀ z ∈ s j, 0 ≤ η j z) →
      (∀ j ∈ I, ∑ z ∈ s j, η j z = 1) →
      (eLpNorm (regularizedCutoff D hfinite I s η) p (law D)).toReal ≤
        C * Real.sqrt (I.card : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := exists_regularizedCutoff_augmented_even_bound D S E hcross hfinite q
  let n : ℕ := 2 * (q + 1)
  let c : ℝ := (n : ℝ)⁻¹
  have hn : 0 < n := by dsimp [n]; omega
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨K ^ c, Real.rpow_pos_of_pos hK _, ?_⟩
  intro I s η p hp hI hη hsum
  let u := regularizedCutoff D hfinite I s η
  have hu := memLp_regularizedCutoff D hfinite I s η (n : ℝ≥0∞)
  have hnorm := eLpNorm_le_eLpNorm_of_exponent_le hp (Lp.aestronglyMeasurable u)
  have he := hu.eLpNorm_eq_integral_rpow_norm
    (show (n : ℝ≥0∞) ≠ 0 by exact_mod_cast hn.ne') (by simp)
  have hnonneg : 0 ≤ ∫ a, ‖u a‖ ^ n ∂law D :=
    integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) _)
  have hnorm' : (eLpNorm u (n : ℝ≥0∞) (law D)).toReal =
      (∫ a, ‖u a‖ ^ n ∂law D) ^ c := by
    rw [he]
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast, c]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _)
  calc
    _ ≤ (eLpNorm u (n : ℝ≥0∞) (law D)).toReal :=
      ENNReal.toReal_mono hu.eLpNorm_ne_top hnorm
    _ = _ := hnorm'
    _ ≤ (K * (I.card : ℝ) ^ (q + 1)) ^ c :=
      Real.rpow_le_rpow hnonneg (hbound I s η hI hη hsum) hc.le
    _ = K ^ c * Real.sqrt (I.card : ℝ) := by
      rw [Real.mul_rpow hK.le (by positivity)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
      congr 1
      dsimp [c, n]
      push_cast
      field_simp


end

end SquareIce.Analysis.O2RegularizedHigherMoments
