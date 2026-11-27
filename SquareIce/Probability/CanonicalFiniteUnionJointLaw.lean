/-
Joint finite-union laws for the canonical arrival point measure.

The input is the already proved flat finite-interval independence theorem.
Indices are grouped into finite blocks, the corresponding processes are
independent, and pointwise countable additivity identifies each block sum
with the count of its union. Empty and reversed intervals need no separate
probabilistic argument.
-/
import SquareIce.Probability.CanonicalFiniteUnionLaw
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace SquareIce.FullPlaneWalk.ArrivalPointProcess

/-- Mutual independence is preserved by summation over finite blocks of an
independent doubly-indexed family. The proof reassociates the joint product
measure; it does not assume independence of the block sums. -/
theorem iIndepFun_blockSum {Ω ι : Type*} [MeasurableSpace Ω]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ∀ i, κ i → Ω → ℝ≥0∞) (hX : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun (p : (i : ι) × κ i) ω => X p.1 p.2 ω) P) :
    iIndepFun (fun i ω => ∑ j, X i j ω) P := by
  have hprocess : iIndepFun (fun i ω j => X i j ω) P := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun i => measurable_pi_lambda _ (hX i))).2
    have hmflat : Measurable (fun ω (p : (i : ι) × κ i) => X p.1 p.2 ω) :=
      measurable_pi_lambda _ (fun (p : (i : ι) × κ i) => hX p.1 p.2)
    calc
      P.map (fun ω i j => X i j ω) =
          (P.map (fun ω (p : (i : ι) × κ i) => X p.1 p.2 ω)).map
            (MeasurableEquiv.piCurry (fun i (_ : κ i) => ℝ≥0∞)) := by
        rw [Measure.map_map (MeasurableEquiv.piCurry _).measurable hmflat]
        rfl
      _ = (Measure.infinitePi (fun (p : (i : ι) × κ i) => P.map (X p.1 p.2))).map
            (MeasurableEquiv.piCurry (fun i (_ : κ i) => ℝ≥0∞)) := by
        rw [hind.map_fun_eq_infinitePi_map (fun (p : (i : ι) × κ i) => hX p.1 p.2)]
      _ = Measure.infinitePi (fun i =>
            Measure.infinitePi (fun j => P.map (X i j))) := by
        exact @Measure.infinitePi_map_piCurry ι κ
          (fun i (_ : κ i) => ℝ≥0∞) _ (fun i j => P.map (X i j))
          (fun i j => Measure.isProbabilityMeasure_map (hX i j).aemeasurable)
      _ = Measure.infinitePi (fun i => P.map (fun ω j => X i j ω)) := by
        congr 1
        funext i
        have hmk : Function.Injective (Sigma.mk i : κ i → (i : ι) × κ i) := by
          intro j k hjk
          exact eq_of_heq (Sigma.mk.inj_iff.mp hjk).2
        have hi : iIndepFun (X i) P := by
          simpa only using hind.precomp hmk
        exact (hi.map_fun_eq_infinitePi_map (hX i)).symm
  exact hprocess.comp (fun _ v => ∑ j, v j) (fun _ => by fun_prop)


/-- Within one block, pairwise disjointness follows from pairwise disjointness
of the flattened family. -/
theorem pairwise_disjoint_Ioc_of_flat_left {m : ℕ} {n : Fin m → ℕ}
    (a b : ∀ i, Fin (n i) → ℝ≥0)
    (hd : Pairwise (Function.onFun Disjoint
      (fun p : (i : Fin m) × Fin (n i) => Set.Ioc (a p.1 p.2) (b p.1 p.2))))
    (i : Fin m) :
    Pairwise (Function.onFun Disjoint (fun j => Set.Ioc (a i j) (b i j))) := by
  intro j k hjk
  have hne : (⟨i, j⟩ : (i : Fin m) × Fin (n i)) ≠ ⟨i, k⟩ := by
    intro heq
    exact hjk (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
  exact hd hne

/-- Counts on an arbitrary finite family of pairwise-disjoint finite unions of
half-open intervals are mutually independent. Intervals within a union are
also disjoint, and reversed endpoints are permitted throughout. -/
theorem iIndepFun_pointMeasure_iUnion_Ioc {m : ℕ} {n : Fin m → ℕ}
    (a b : ∀ i, Fin (n i) → ℝ≥0)
    (hd : Pairwise (Function.onFun Disjoint
      (fun p : (i : Fin m) × Fin (n i) => Set.Ioc (a p.1 p.2) (b p.1 p.2)))) :
    iIndepFun (fun i g => pointMeasure g (⋃ j, Set.Ioc (a i j) (b i j)))
      rateTwoGapLaw := by
  have hflat : iIndepFun
      (fun (p : (i : Fin m) × Fin (n i)) g =>
        pointMeasure g (Set.Ioc (a p.1 p.2) (b p.1 p.2))) rateTwoGapLaw := by
    let e : Fin (Fintype.card ((i : Fin m) × Fin (n i))) ≃
        ((i : Fin m) × Fin (n i)) := (Fintype.equivFin _).symm
    have hde : Pairwise (Function.onFun Disjoint (fun k =>
        Set.Ioc (a (e k).1 (e k).2) (b (e k).1 (e k).2))) := by
      intro k l hkl
      exact hd (e.injective.ne hkl)
    have hfin := iIndepFun_pointMeasure_Ioc
      (fun k => a (e k).1 (e k).2) (fun k => b (e k).1 (e k).2) hde
    exact iIndepFun.of_precomp e.surjective hfin
  have hsum : iIndepFun
      (fun i g => ∑ j, pointMeasure g (Set.Ioc (a i j) (b i j)))
      rateTwoGapLaw :=
    iIndepFun_blockSum rateTwoGapLaw
      (fun i j g => pointMeasure g (Set.Ioc (a i j) (b i j)))
      (fun _ _ => measurable_pointMeasure_apply measurableSet_Ioc) hflat
  apply hsum.congr
  intro i
  exact Filter.Eventually.of_forall fun g =>
    (pointMeasure_iUnion_Ioc (a i) (b i)
      (pairwise_disjoint_Ioc_of_flat_left a b hd i) g).symm

/-- The joint law of counts on pairwise-disjoint finite interval unions is the
product of extended-Poisson laws with rates twice the respective total
truncated interval lengths. -/
theorem map_pointMeasure_iUnion_Ioc {m : ℕ} {n : Fin m → ℕ}
    (a b : ∀ i, Fin (n i) → ℝ≥0)
    (hd : Pairwise (Function.onFun Disjoint
      (fun p : (i : Fin m) × Fin (n i) => Set.Ioc (a p.1 p.2) (b p.1 p.2)))) :
    rateTwoGapLaw.map (fun g i => pointMeasure g (⋃ j, Set.Ioc (a i j) (b i j))) =
      Measure.pi (fun i =>
        ((poissonMeasure ((2 : ℝ≥0) * ∑ j, (b i j - a i j))).map
          (fun k : ℕ => (k : ℝ≥0∞)))) := by
  rw [(iIndepFun_pointMeasure_iUnion_Ioc a b hd).map_fun_eq_pi_map
    (fun i => (measurable_pointMeasure_apply
      (MeasurableSet.iUnion fun j => measurableSet_Ioc)).aemeasurable)]
  congr 1
  funext i
  exact (hasLaw_pointMeasure_iUnion_Ioc (a i) (b i)
    (pairwise_disjoint_Ioc_of_flat_left a b hd i)).map_eq

/-- `HasLaw` packaging of the joint finite-union product law. -/
theorem hasLaw_pointMeasure_iUnion_Ioc_joint {m : ℕ} {n : Fin m → ℕ}
    (a b : ∀ i, Fin (n i) → ℝ≥0)
    (hd : Pairwise (Function.onFun Disjoint
      (fun p : (i : Fin m) × Fin (n i) => Set.Ioc (a p.1 p.2) (b p.1 p.2)))) :
    HasLaw (fun g i => pointMeasure g (⋃ j, Set.Ioc (a i j) (b i j)))
      (Measure.pi (fun i =>
        ((poissonMeasure ((2 : ℝ≥0) * ∑ j, (b i j - a i j))).map
          (fun k : ℕ => (k : ℝ≥0∞))))) rateTwoGapLaw := by
  refine ⟨?_, map_pointMeasure_iUnion_Ioc a b hd⟩
  exact (measurable_pi_lambda _ fun _ => measurable_pointMeasure_apply
    (MeasurableSet.iUnion fun _ => measurableSet_Ioc)).aemeasurable

end SquareIce.FullPlaneWalk.ArrivalPointProcess
