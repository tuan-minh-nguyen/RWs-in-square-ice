/-
Countable disjoint-interval unions for the canonical arrival point measure.

The interval family is proved independent by its finite restrictions.  For a
finite list of countable blocks, the existing `infinitePi` process theorem
allows the independent flattened family to be grouped before applying the
measurable countable sum.  Countable additivity identifies those sums with the
literal union counts.  Continuity from below then extends the exact void
formula when the truncated interval lengths are summable.

No infinite-Poisson convolution, arbitrary-Borel PPP, full path independence,
`qip`, or `thm:main` is asserted.
-/
import SquareIce.Probability.CanonicalFiniteUnionJointLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace SquareIce.FullPlaneWalk.ArrivalPointProcess

/-- Mutual independence of canonical counts on any family of pairwise-disjoint
half-open intervals.  The index type need not be finite or countable. -/
theorem iIndepFun_pointMeasure_Ioc_of_pairwise_disjoint {ι : Type*}
    (a b : ι → ℝ≥0)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    iIndepFun (fun i g => pointMeasure g (Set.Ioc (a i) (b i))) rateTwoGapLaw := by
  rw [iIndepFun_iff_finset]
  intro s
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  have hde : Pairwise (Function.onFun Disjoint
      (fun k => Set.Ioc (a (e k)) (b (e k)))) := by
    intro k l hkl
    exact hd (Subtype.val_injective.ne (e.injective.ne hkl))
  have hfin := iIndepFun_pointMeasure_Ioc
    (fun k => a (e k)) (fun k => b (e k)) hde
  exact iIndepFun.of_precomp e.surjective hfin

/-- Countable additivity in the exact form used for an infinite union of
pairwise-disjoint half-open intervals. -/
theorem pointMeasure_iUnion_Ioc_countable {ι : Type*} [Countable ι]
    (a b : ι → ℝ≥0)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i))))
    (g : RateTwoClockSpace) :
    pointMeasure g (⋃ i, Set.Ioc (a i) (b i)) =
      ∑' i, pointMeasure g (Set.Ioc (a i) (b i)) := by
  exact measure_iUnion hd (fun _ => measurableSet_Ioc)

/-- Independence is preserved by countable sums over disjoint blocks of an
independent doubly-indexed family. -/
theorem iIndepFun_blockTsum {Ω ι : Type*} [MeasurableSpace Ω]
    {κ : ι → Type*} [∀ i, Countable (κ i)] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (X : ∀ i, κ i → Ω → ℝ≥0∞) (hX : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun (p : (i : ι) × κ i) ω => X p.1 p.2 ω) P) :
    iIndepFun (fun i ω => ∑' j, X i j ω) P := by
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
  exact hprocess.comp (fun _ v => ∑' j, v j)
    (fun _ => Measurable.tsum (fun j => measurable_pi_apply j))

/-- Disjointness within one block of a pairwise-disjoint flattened family. -/
theorem pairwise_disjoint_Ioc_of_countable_flat_left {ι : Type*} {κ : ι → Type*}
    (a b : ∀ i, κ i → ℝ≥0)
    (hd : Pairwise (Function.onFun Disjoint
      (fun p : (i : ι) × κ i => Set.Ioc (a p.1 p.2) (b p.1 p.2)))) (i : ι) :
    Pairwise (Function.onFun Disjoint (fun j => Set.Ioc (a i j) (b i j))) := by
  intro j k hjk
  have hne : (⟨i, j⟩ : (i : ι) × κ i) ≠ ⟨i, k⟩ := by
    intro heq
    exact hjk (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
  exact hd hne

/-- Counts on any family of pairwise-disjoint countable unions of half-open
intervals are mutually independent.  Both the block index and the countable
inside indices are literal; no finite-union truncation is inserted. -/
theorem iIndepFun_pointMeasure_iUnion_Ioc_countable {ι : Type*} {κ : ι → Type*}
    [∀ i, Countable (κ i)] (a b : ∀ i, κ i → ℝ≥0)
    (hd : Pairwise (Function.onFun Disjoint
      (fun p : (i : ι) × κ i => Set.Ioc (a p.1 p.2) (b p.1 p.2)))) :
    iIndepFun (fun i g => pointMeasure g (⋃ j, Set.Ioc (a i j) (b i j)))
      rateTwoGapLaw := by
  have hflat : iIndepFun
      (fun (p : (i : ι) × κ i) g =>
        pointMeasure g (Set.Ioc (a p.1 p.2) (b p.1 p.2))) rateTwoGapLaw :=
    iIndepFun_pointMeasure_Ioc_of_pairwise_disjoint
      (ι := (i : ι) × κ i)
      (fun p => a p.1 p.2) (fun p => b p.1 p.2) hd
  have hsum : iIndepFun
      (fun i g => ∑' j, pointMeasure g (Set.Ioc (a i j) (b i j)))
      rateTwoGapLaw :=
    iIndepFun_blockTsum rateTwoGapLaw
      (fun i j g => pointMeasure g (Set.Ioc (a i j) (b i j)))
      (fun _ _ => measurable_pointMeasure_apply measurableSet_Ioc) hflat
  apply hsum.congr
  intro i
  exact Filter.Eventually.of_forall fun g =>
    (pointMeasure_iUnion_Ioc_countable (a i) (b i)
      (pairwise_disjoint_Ioc_of_countable_flat_left a b hd i) g).symm

/-- The finite-dimensional joint law of countable disjoint-union counts is the
product of their literal marginal laws. -/
theorem map_pointMeasure_iUnion_Ioc_countable {m : ℕ} {κ : Fin m → Type*}
    [∀ i, Countable (κ i)] (a b : ∀ i, κ i → ℝ≥0)
    (hd : Pairwise (Function.onFun Disjoint
      (fun p : (i : Fin m) × κ i => Set.Ioc (a p.1 p.2) (b p.1 p.2)))) :
    rateTwoGapLaw.map (fun g i => pointMeasure g (⋃ j, Set.Ioc (a i j) (b i j))) =
      Measure.pi (fun i => rateTwoGapLaw.map
        (fun g => pointMeasure g (⋃ j, Set.Ioc (a i j) (b i j)))) := by
  exact (iIndepFun_pointMeasure_iUnion_Ioc_countable a b hd).map_fun_eq_pi_map
    (fun i => (measurable_pointMeasure_apply
      (MeasurableSet.iUnion fun _ => measurableSet_Ioc)).aemeasurable)

/-- Exact void probability on a countable pairwise-disjoint union of half-open
intervals with summable total truncated length. -/
theorem prob_pointMeasure_iUnion_Ioc_countable_eq_zero
    (a b : ℕ → ℝ≥0)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i))))
    (hr : Summable (fun i => b i - a i)) :
    rateTwoGapLaw {g | pointMeasure g (⋃ i, Set.Ioc (a i) (b i)) = 0} =
      ENNReal.ofReal (Real.exp
        (-(((2 : ℝ≥0) * ∑' i, (b i - a i) : ℝ≥0) : ℝ))) := by
  let A : ℕ → Set ℝ≥0 := fun n => ⋃ i : Fin n, Set.Ioc (a i) (b i)
  let E : ℕ → Set RateTwoClockSpace := fun n => {g | pointMeasure g (A n) = 0}
  let Einf : Set RateTwoClockSpace :=
    {g | pointMeasure g (⋃ i, Set.Ioc (a i) (b i)) = 0}
  have hA : Monotone A := by
    intro m n hmn
    apply Set.iUnion_mono'
    intro i
    exact ⟨⟨i.1, lt_of_lt_of_le i.2 hmn⟩, Set.Subset.rfl⟩
  have hAunion : (⋃ n, A n) = ⋃ i, Set.Ioc (a i) (b i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, i, hi⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion.mpr ⟨i.1, hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr
        ⟨i + 1, Set.mem_iUnion.mpr ⟨⟨i, Nat.lt_succ_self i⟩, hi⟩⟩
  have hEanti : Antitone E := by
    intro m n hmn g hg
    exact measure_mono_null (hA hmn) hg
  have hEm (n : ℕ) : MeasurableSet (E n) := by
    have hAm : MeasurableSet (A n) :=
      MeasurableSet.iUnion (fun _ => measurableSet_Ioc)
    change MeasurableSet ((fun g => pointMeasure g (A n)) ⁻¹' {0})
    exact measurable_pointMeasure_apply hAm (measurableSet_singleton 0)
  have hEinter : (⋂ n, E n) = Einf := by
    ext g
    simp only [Set.mem_iInter, E, Einf, Set.mem_ofPred_eq]
    constructor
    · intro hg
      rw [← hAunion]
      exact measure_iUnion_null hg
    · intro hg n
      apply measure_mono_null ?_ hg
      rw [← hAunion]
      exact Set.subset_iUnion A n
  have hlim : Tendsto (fun n => rateTwoGapLaw (E n)) atTop
      (𝓝 (rateTwoGapLaw Einf)) := by
    have h := tendsto_measure_iInter_atTop (μ := rateTwoGapLaw)
      (fun n => (hEm n).nullMeasurableSet) hEanti
      ⟨0, measure_ne_top _ _⟩
    rw [hEinter] at h
    simpa only [Function.comp_def] using h
  have hfinlaw (n : ℕ) : rateTwoGapLaw (E n) =
      ENNReal.ofReal (Real.exp
        (-(((2 : ℝ≥0) * ∑ i : Fin n, (b i - a i) : ℝ≥0) : ℝ))) := by
    have hdfin : Pairwise (Function.onFun Disjoint
        (fun i : Fin n => Set.Ioc (a i) (b i))) := by
      intro i j hij
      exact hd (Fin.val_injective.ne hij)
    simpa only [E, A] using prob_pointMeasure_iUnion_Ioc_eq_zero
      (fun i : Fin n => a i) (fun i : Fin n => b i) hdfin
  have hsum : Tendsto (fun n => ∑ i : Fin n, (b i - a i)) atTop
      (𝓝 (∑' i, (b i - a i))) := by
    have hrange : Tendsto (fun n => ∑ i ∈ Finset.range n, (b i - a i)) atTop
        (𝓝 (∑' i, (b i - a i))) := hr.hasSum.tendsto_sum_nat
    apply hrange.congr'
    filter_upwards [] with n
    exact (Fin.sum_univ_eq_sum_range (fun i => b i - a i) n).symm
  have hreal : Tendsto
      (fun n => (((2 : ℝ≥0) * ∑ i : Fin n, (b i - a i) : ℝ≥0) : ℝ)) atTop
      (𝓝 (((2 : ℝ≥0) * ∑' i, (b i - a i) : ℝ≥0) : ℝ)) := by
    exact NNReal.tendsto_coe.2 (hsum.const_mul (2 : ℝ≥0))
  have hformula : Tendsto
      (fun n => ENNReal.ofReal (Real.exp
        (-(((2 : ℝ≥0) * ∑ i : Fin n, (b i - a i) : ℝ≥0) : ℝ)))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp
        (-(((2 : ℝ≥0) * ∑' i, (b i - a i) : ℝ≥0) : ℝ))))) := by
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp hreal.neg)
  have heq : (fun n => rateTwoGapLaw (E n)) =
      (fun n => ENNReal.ofReal (Real.exp
        (-(((2 : ℝ≥0) * ∑ i : Fin n, (b i - a i) : ℝ≥0) : ℝ)))) :=
    funext hfinlaw
  rw [heq] at hlim
  exact tendsto_nhds_unique hlim hformula

end SquareIce.FullPlaneWalk.ArrivalPointProcess
