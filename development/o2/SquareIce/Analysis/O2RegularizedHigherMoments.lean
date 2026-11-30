import SquareIce.Analysis.O2CoherentBandMoments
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
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ActualNormalizedHigherBandMoments
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentE3
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

noncomputable section

set_option maxHeartbeats 1000000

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
      rw [Finset.mul_sum]
      simp only [componentMoment, pow_two]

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
    positivity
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
  congr 1
  unfold conditionalRegularized
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro a ha
  rw [selectedFieldCoherent_conditionalNormalizedBand (dyadicScale j) u (x - a)
    hω hζ hgeom ε]

end

end SquareIce.Analysis.O2RegularizedHigherMoments
