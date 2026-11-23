/-
Finite-cylinder composition for sequential independence and independent increments.

The induction uses `Measure.pi` and the measurable equivalence which separates the last
coordinate of a finite vector. No renewal, Poisson-increment, or full Poisson-process law is
assumed. The remaining renewal/prefix gate for the canonical rate-two count is explicit in the
final theorem. Public-source inspection and provenance are recorded in BACKGROUND.md.
-/
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import SquareIce.Probability.RateTwoFixedTime
import SquareIce.Probability.PartitionIndependence

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace SquareIce.FixedTimePoisson

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Mutual independence of a finite initial segment follows from independence of each
new variable from the whole vector of its predecessors. -/
theorem iIndepFun_fin_of_indepFun_prefix [MeasurableSpace E] [IsProbabilityMeasure P]
    (f : ℕ → Ω → E) (hf : ∀ i, Measurable (f i)) (n : ℕ)
    (hseq : ∀ m < n, IndepFun (fun ω (j : Fin m) ↦ f j ω) (f m) P) :
    iIndepFun (fun i : Fin n ↦ f i.1) P := by
  induction n with
  | zero => exact iIndepFun.of_subsingleton
  | succ n ih =>
      refine (iIndepFun_iff_map_fun_eq_pi_map (ι := Fin (n + 1))
        (f := fun i : Fin (n + 1) ↦ f i.1) (fun i ↦ (hf i.1).aemeasurable)).2 ?_
      let e : (Fin (n + 1) → E) ≃ᵐ E × (Fin n → E) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) (Fin.last n)
      have hF : Measurable (fun ω ↦ (fun i : Fin (n + 1) ↦ f i.1 ω)) :=
        measurable_pi_lambda _ fun i ↦ hf i.1
      have hmap_pair : P.map (fun ω ↦ (f n ω, fun j : Fin n ↦ f j.1 ω)) =
          (P.map (f n)).prod (P.map (fun ω (j : Fin n) ↦ f j.1 ω)) := by
        exact (hseq n (Nat.lt_succ_self n)).symm.map_prod_eq_prod_map_map
          (hf n).aemeasurable
          (measurable_pi_lambda _ fun j : Fin n ↦ hf j.1).aemeasurable
      have hpre : P.map (fun ω (j : Fin n) ↦ f j.1 ω) =
          Measure.pi (fun j : Fin n ↦ P.map (f j.1)) :=
        (ih (fun m hm ↦ hseq m (Nat.lt_trans hm (Nat.lt_succ_self n)))).map_fun_eq_pi_map
          (fun j : Fin n ↦ (hf j.1).aemeasurable)
      apply (show Function.Injective (fun μ : Measure (Fin (n + 1) → E) ↦ μ.map e) from
        fun μ ν h ↦ by
          have h' := congrArg (fun ρ : Measure (E × (Fin n → E)) ↦ ρ.map e.symm) h
          simpa [Measure.map_map] using h')
      calc
        (P.map (fun ω ↦ (fun i : Fin (n + 1) ↦ f i.1 ω))).map e =
            P.map (fun ω ↦ (f n ω, fun j : Fin n ↦ f j.1 ω)) := by
          rw [Measure.map_map e.measurable hF]
          congr 1
          funext ω
          ext
          · rfl
          · simp [e, Fin.init]
        _ = (P.map (f n)).prod (P.map (fun ω (j : Fin n) ↦ f j.1 ω)) := hmap_pair
        _ = (P.map (f n)).prod (Measure.pi (fun j : Fin n ↦ P.map (f j.1))) := by rw [hpre]
        _ = (Measure.pi (fun i : Fin (n + 1) ↦ P.map (f i.1))).map e := by
          have hp := (measurePreserving_piFinSuccAbove
            (fun i : Fin (n + 1) ↦ P.map (f i.1)) (Fin.last n)).map_eq
          simpa [e, Fin.succAbove_last] using hp.symm

/-- The prefix criterion for the whole infinite sequence.  Only one new coordinate is
required at each stage; mutual independence of the resulting family is proved, not assumed. -/
theorem iIndepFun_of_indepFun_prefix [MeasurableSpace E] [IsProbabilityMeasure P]
    (f : ℕ → Ω → E) (hf : ∀ i, Measurable (f i))
    (hseq : ∀ n, IndepFun (fun ω (j : Fin n) ↦ f j ω) (f n) P) :
    iIndepFun f P := by
  refine iIndepFun_iff_finset.2 fun s ↦ ?_
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact iIndepFun.of_subsingleton
  · let g (x : s) : Fin (s.max' hs + 1) :=
        ⟨x.1, Nat.lt_add_one_of_le (s.le_max' x.1 x.2)⟩
    exact iIndepFun.precomp (g := g) (by simp [g, Function.Injective])
      (iIndepFun_fin_of_indepFun_prefix f hf (s.max' hs + 1) (fun m _ ↦ hseq m))

/-- A natural-valued process has independent increments as soon as every next consecutive
increment is independent of the entire vector of preceding consecutive increments. -/
theorem hasIndepIncrements_of_indepFun_prefix_nat
    {T : Type*} [Preorder T] [IsProbabilityMeasure P]
    (X : T → Ω → ℕ) (hX : ∀ t, Measurable (X t))
    (hseq : ∀ (t : ℕ → T), Monotone t → ∀ n,
      IndepFun
        (fun ω (j : Fin n) ↦ X (t (j.1 + 1)) ω - X (t j.1) ω)
        (fun ω ↦ X (t (n + 1)) ω - X (t n) ω) P) :
    HasIndepIncrements X P := by
  rw [hasIndepIncrements_iff_nat]
  intro t ht
  let f (i : ℕ) (ω : Ω) := X (t (i + 1)) ω - X (t i) ω
  have hf : ∀ i, Measurable (f i) := fun i ↦ (hX _).sub (hX _)
  exact iIndepFun_of_indepFun_prefix f hf (fun n ↦ hseq t ht n)

/-- Conditional prefix independence on countable AE partitions combines with a common
conditional law of the last increment to give independent increments. -/
theorem hasIndepIncrements_of_conditional_prefix_aePartition_nat
    {T ι : Type*} [Preorder T] [Countable ι] [IsProbabilityMeasure P]
    (X : T → Ω → ℕ) (hX : ∀ t, Measurable (X t))
    (ν : (ℕ → T) → ℕ → Measure ℕ)
    (E : (ℕ → T) → ℕ → ι → Set Ω)
    (hE : ∀ t n k, MeasurableSet (E t n k))
    (hdisjoint : ∀ t n, Pairwise (Function.onFun (AEDisjoint P) (E t n)))
    (hcover : ∀ t n, ∀ᵐ ω ∂P, ω ∈ ⋃ k, E t n k)
    (hcondlaw : ∀ t n k, P (E t n k) ≠ 0 →
      HasLaw (fun ω ↦ X (t (n + 1)) ω - X (t n) ω) (ν t n) P[|E t n k])
    (hcondindep : ∀ t n k, P (E t n k) ≠ 0 →
      IndepFun
        (fun ω (j : Fin n) ↦ X (t (j.1 + 1)) ω - X (t j.1) ω)
        (fun ω ↦ X (t (n + 1)) ω - X (t n) ω) P[|E t n k]) :
    HasIndepIncrements X P := by
  apply hasIndepIncrements_of_indepFun_prefix_nat X hX
  intro t _ht n
  exact indepFun_of_conditional_aePartition
    (measurable_pi_lambda _ fun j : Fin n ↦ (hX _).sub (hX _))
    ((hX _).sub (hX _)) (hE t n) (hdisjoint t n) (hcover t n)
    (hcondlaw t n) (hcondindep t n)

/-- The concrete canonical count is measurable everywhere, not merely almost everywhere. -/
lemma measurable_canonicalCount (t : ℝ≥0) : Measurable (count canonicalGap t) := by
  change Measurable (fun ω ↦ {n : ℕ | arrivalTime canonicalGap (n + 1) ω ≤ (t : ℝ)}.ncard)
  apply measurable_ncard.comp
  apply MeasurableEquiv.setOfPred.measurable.comp
  apply measurable_pi_lambda
  intro n
  have hA : Measurable (arrivalTime canonicalGap (n + 1)) := by
    unfold arrivalTime
    apply Finset.measurable_sum
    intro i _
    exact measurable_canonicalGap i
  exact hA.le' (measurable_const : Measurable fun _ : ℕ → ℝ ↦ (t : ℝ))

/-- Exact remaining prefix-independence gate for the canonical rate-two process.  Unlike
`HasIndepIncrements`, its hypothesis compares only the last increment with earlier increments. -/
theorem hasIndepIncrements_canonicalCount_of_indepFun_prefix
    (hseq : ∀ (t : ℕ → ℝ≥0), Monotone t → ∀ n,
      IndepFun
        (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω -
          count canonicalGap (t j.1) ω)
        (fun ω ↦ count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω)
        canonicalGapMeasure) :
    HasIndepIncrements (fun t (g : ℕ → ℝ) ↦ count canonicalGap t g) canonicalGapMeasure :=
  hasIndepIncrements_of_indepFun_prefix_nat _
    (fun t ↦ measurable_canonicalCount t) hseq

end SquareIce.FixedTimePoisson
