/-
Exact finite-union count laws for the canonical arrival point measure.

The disjoint-atom mechanism in `ElboimSly/Foundations/PPP/Law.lean`
(scottnarmstrong/elboim-sly, commit
3191c5f9c55c0662ee0bc92b8c79ff27f22f7d46, Apache-2.0) was inspected as
background.  The nonempty finite-family induction below is independent and is
elaborated against Lean 4.33.1/Mathlib.  It uses the actual canonical interval
independence theorem; no PPP or arbitrary-Borel independence is assumed.
-/
import SquareIce.Probability.CanonicalArbitraryIntervalLaw

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace SquareIce.FullPlaneWalk.ArrivalPointProcess

/-- A nonempty finite sum of mutually independent extended-Poisson random
variables has the extended-Poisson law with the sum of the rates. -/
theorem hasLaw_sum_map_cast_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) (X : Fin (n + 1) → Ω → ℝ≥0∞) (r : Fin (n + 1) → ℝ≥0)
    (hind : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hlaw : ∀ i, HasLaw (X i)
      ((poissonMeasure (r i)).map (fun k : ℕ => (k : ℝ≥0∞))) P) :
    HasLaw (fun ω => ∑ i, X i ω)
      ((poissonMeasure (∑ i, r i)).map (fun k : ℕ => (k : ℝ≥0∞))) P := by
  induction n with
  | zero => simpa using hlaw 0
  | succ n ih =>
      have hrec : HasLaw (fun ω => ∑ i : Fin (n + 1), X i.castSucc ω)
          ((poissonMeasure (∑ i : Fin (n + 1), r i.castSucc)).map
            (fun k : ℕ => (k : ℝ≥0∞))) P := by
        apply ih (fun i => X i.castSucc) (fun i => r i.castSucc)
        · exact hind.precomp (Fin.castSucc_injective (n + 1))
        · exact fun i => hmeas i.castSucc
        · exact fun i => hlaw i.castSucc
      have hlast : Fin.last (n + 1) ∉
          (Finset.univ : Finset (Fin (n + 1))).image Fin.castSucc := by
        intro h
        obtain ⟨i, _hi, hieq⟩ := Finset.mem_image.mp h
        exact (Fin.castSucc_lt_last i).ne hieq
      have hsum_image :
          (∑ j ∈ (Finset.univ : Finset (Fin (n + 1))).image Fin.castSucc, X j) =
            (fun ω => ∑ i : Fin (n + 1), X i.castSucc ω) := by
        funext ω
        simp only [Finset.sum_apply]
        exact Finset.sum_image (Fin.castSucc_injective (n + 1)).injOn
      have hsplit0 := hind.indepFun_finsetSum_of_notMem hmeas hlast
      rw [hsum_image] at hsplit0
      have hadd := hsplit0.hasLaw_add_map_cast_poissonMeasure hrec (hlaw (Fin.last (n + 1)))
      have hfun : (fun ω => ∑ i, X i ω) =
          (fun ω => ∑ i : Fin (n + 1), X i.castSucc ω) + X (Fin.last (n + 1)) := by
        funext ω
        exact Fin.sum_univ_castSucc (fun i => X i ω)
      have hr : (∑ i, r i) =
          (∑ i : Fin (n + 1), r i.castSucc) + r (Fin.last (n + 1)) :=
        Fin.sum_univ_castSucc r
      rw [hfun, hr]
      exact hadd

/-- On any pairwise-disjoint finite family of half-open intervals, the count of
the union is exactly the sum of the individual counts. -/
theorem pointMeasure_iUnion_Ioc {n : ℕ} (a b : Fin n → ℝ≥0)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i))))
    (g : RateTwoClockSpace) :
    pointMeasure g (⋃ i, Set.Ioc (a i) (b i)) =
      ∑ i, pointMeasure g (Set.Ioc (a i) (b i)) := by
  rw [measure_iUnion hd (fun _ => measurableSet_Ioc), tsum_fintype]

/-- **Exact count law on the finite interval ring.**  The count on any finite
union of pairwise-disjoint half-open intervals, including the empty union, is
extended Poisson with rate twice the total truncated interval length. -/
theorem hasLaw_pointMeasure_iUnion_Ioc {n : ℕ} (a b : Fin n → ℝ≥0)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    HasLaw (fun g => pointMeasure g (⋃ i, Set.Ioc (a i) (b i)))
      ((poissonMeasure ((2 : ℝ≥0) * ∑ i, (b i - a i))).map
        (fun k : ℕ => (k : ℝ≥0∞))) rateTwoGapLaw := by
  cases n with
  | zero =>
      have h0 := hasLaw_pointMeasure_Ioc_any (0 : ℝ≥0) (0 : ℝ≥0)
      have hae : (fun g => pointMeasure g (⋃ i, Set.Ioc (a i) (b i))) =ᵐ[rateTwoGapLaw]
          (fun g => pointMeasure g (Set.Ioc 0 0)) :=
        Filter.Eventually.of_forall (fun g => by simp)
      have hc := h0.congr hae
      simpa using hc
  | succ n =>
      rw [Finset.mul_sum]
      have hsum := hasLaw_sum_map_cast_poissonMeasure rateTwoGapLaw n
        (fun i g => pointMeasure g (Set.Ioc (a i) (b i)))
        (fun i => (2 : ℝ≥0) * (b i - a i))
        (iIndepFun_pointMeasure_Ioc a b hd)
        (fun _ => measurable_pointMeasure_apply measurableSet_Ioc)
        (fun i => hasLaw_pointMeasure_Ioc_any (a i) (b i))
      apply hsum.congr
      exact Filter.Eventually.of_forall (pointMeasure_iUnion_Ioc a b hd)

/-- Exact avoidance probability on the finite interval ring.  This is the void
probability formula needed for a subsequent Borel extension; no such extension
is assumed here. -/
theorem prob_pointMeasure_iUnion_Ioc_eq_zero {n : ℕ} (a b : Fin n → ℝ≥0)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    rateTwoGapLaw {g | pointMeasure g (⋃ i, Set.Ioc (a i) (b i)) = 0} =
      ENNReal.ofReal (Real.exp
        (-(((2 : ℝ≥0) * ∑ i, (b i - a i) : ℝ≥0) : ℝ))) := by
  let r : ℝ≥0 := (2 : ℝ≥0) * ∑ i, (b i - a i)
  let X : RateTwoClockSpace → ℝ≥0∞ := fun g =>
    pointMeasure g (⋃ i, Set.Ioc (a i) (b i))
  have hlaw : HasLaw X ((poissonMeasure r).map (fun k : ℕ => (k : ℝ≥0∞)))
      rateTwoGapLaw := hasLaw_pointMeasure_iUnion_Ioc a b hd
  calc
    rateTwoGapLaw {g | pointMeasure g (⋃ i, Set.Ioc (a i) (b i)) = 0} =
        (rateTwoGapLaw.map X) {0} :=
      (Measure.map_apply_of_aemeasurable hlaw.aemeasurable
        (measurableSet_singleton 0)).symm
    _ = ((poissonMeasure r).map (fun k : ℕ => (k : ℝ≥0∞))) {0} := by rw [hlaw.map_eq]
    _ = poissonMeasure r {0} := by
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton 0)]
      congr 1
      ext k
      simp
    _ = ENNReal.ofReal (Real.exp (-(r : ℝ))) := by
      simp [poissonMeasure_singleton]
    _ = ENNReal.ofReal (Real.exp
        (-(((2 : ℝ≥0) * ∑ i, (b i - a i) : ℝ≥0) : ℝ))) := rfl

end SquareIce.FullPlaneWalk.ArrivalPointProcess
