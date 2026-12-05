import SquareIce.Probability.RaySpinkaExactAbsoluteObservation
import SquareIce.Probability.RaySpinkaObservationQuantile
import SquareIce.Probability.RaySpinkaCovariance

set_option warningAsError true
set_option maxHeartbeats 1600000

/-! The next absolute value in the actual uniform conditional height laws.
The quantile proof is reused in a separate generated module; the production
source is unchanged. -/

open scoped BigOperators ENNReal
open SquareIce InfiniteVolume ProbabilityTheory MeasureTheory
namespace SquareIce.RaySpinka.ExactAbsoluteObservation
open SquareIce.RaySpinkaPlanarFKG
noncomputable section
private local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {D : Set Lattice} [Fintype D]

abbrev BoundedValue (M : ℕ) := ↥(Finset.Icc (0 : ℤ) (M : ℤ))

/-- The exact observed absolute value, on the common bounded carrier. -/
def boundedAbsAt {M : ℕ} (h : SignedHom (boundedSignedData (D := D) M)) (v : D) :
    BoundedValue M :=
  ⟨|h.1.1 v|, Finset.mem_Icc.mpr ⟨abs_nonneg _,
    (boundedSignedCondition_iff M h.1).mp h.2 v⟩⟩

lemma boundedValue_strictMono (M : ℕ) : StrictMono (fun a : BoundedValue M => a.1) :=
  fun _ _ h => h

variable (M : ℕ) [Admissible (boundedSignedData (D := D) M)]

/-- The law of the next value, under the uniform law on the exact fibre. -/
def nextValueLaw (S : Set D) (a : D → ℤ)
    [Nonempty (ExactSignedFibre (boundedSignedData M) S a)] (v : D) : PMF (BoundedValue M) :=
  (PMF.uniformOfFintype (ExactSignedFibre (boundedSignedData M) S a)).map
    (fun h => boundedAbsAt h.1 v)

lemma uniform_expect {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    Coupling.expect (PMF.uniformOfFintype A) f = (∑ a, f a) / Fintype.card A := by
  unfold Coupling.expect
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The upper tail is increasing in every already observed absolute value. -/
theorem nextValue_upperTail_le (S : Set D) (a b : D → ℤ)
    [Nonempty (ExactSignedFibre (boundedSignedData M) S a)]
    [Nonempty (ExactSignedFibre (boundedSignedData M) S b)]
    (hab : ∀ v ∈ S, a v ≤ b v) (v : D) (k : ℤ) :
    (∑ i : BoundedValue M, if k < i.1 then (nextValueLaw M S a v i).toReal else 0) ≤
      ∑ i : BoundedValue M, if k < i.1 then (nextValueLaw M S b v i).toReal else 0 := by
  let F : PlanarProfile D → ℝ := fun x => if k < x.1 v then 1 else 0
  have hF : Monotone F := by
    intro x y hxy
    have hv : x.1 v ≤ y.1 v := hxy v
    dsimp [F]
    split_ifs <;> try norm_num <;> omega
  have hF0 : 0 ≤ F := by intro x; dsimp [F]; split_ifs <;> norm_num
  have h := exactSignedFibre_cbc (boundedSignedData M) S a b hab F hF hF0
  have hsum (c : D → ℤ) [Nonempty (ExactSignedFibre (boundedSignedData M) S c)] :
      (∑ i : BoundedValue M, if k < i.1 then (nextValueLaw M S c v i).toReal else 0) =
      (∑ h : ExactSignedFibre (boundedSignedData M) S c,
        F (absoluteOfSignedHom (boundedSignedData M) h.1).1) /
        Fintype.card (ExactSignedFibre (boundedSignedData M) S c) := by
    calc
      _ = Coupling.expect (nextValueLaw M S c v) (fun i => if k < i.1 then 1 else 0) := by
        unfold Coupling.expect
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : k < i.1
        · simp only [if_pos hi, mul_one]
        · simp only [if_neg hi, mul_zero]
      _ = _ := by
        unfold nextValueLaw
        rw [← Coupling.expect_comp_of_map _ _ _ rfl, uniform_expect]
        rfl
  rwa [hsum a, hsum b]

lemma cdf_add_upperTail {A : Type*} [Fintype A] (q : PMF A) (val : A → ℤ) (k : ℤ) :
    (∑ i, if val i ≤ k then (q i).toReal else 0) +
      (∑ i, if k < val i then (q i).toReal else 0) = 1 := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i, (q i).toReal := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : val i ≤ k
      · simp [h, not_lt.mpr h]
      · simp [h, lt_of_not_ge h]
    _ = 1 := by
      have hq : ∑ i, q i = 1 := by
        simpa only [tsum_fintype] using q.tsum_coe
      rw [← ENNReal.toReal_sum (fun i _ => q.apply_ne_top i), hq, ENNReal.toReal_one]

/-- A genuine ordered law for the next observed vertex, for arbitrary
charged ordered absolute observation histories on the same finite domain.
The first observation is the smaller one. -/
theorem exists_nextValue_orderedPMF (S : Set D) (a b : D → ℤ)
    [Nonempty (ExactSignedFibre (boundedSignedData M) S a)]
    [Nonempty (ExactSignedFibre (boundedSignedData M) S b)]
    (hab : ∀ v ∈ S, a v ≤ b v) (v : D) :
    ∃ p : PMF (BoundedValue M × BoundedValue M),
      p.map Prod.fst = nextValueLaw M S a v ∧ p.map Prod.snd = nextValueLaw M S b v ∧
      ∀ z ∈ p.support, z.1.1 ≤ z.2.1 := by
  apply exists_ordered_observationPMF (fun i : BoundedValue M => i.1)
    (boundedValue_strictMono M) (nextValueLaw M S a v) (nextValueLaw M S b v)
  intro k
  have h := nextValue_upperTail_le M S a b hab v k
  have ha := cdf_add_upperTail (nextValueLaw M S a v) (fun i => i.1) k
  have hb := cdf_add_upperTail (nextValueLaw M S b v) (fun i => i.1) k
  linarith

end
end SquareIce.RaySpinka.ExactAbsoluteObservation
