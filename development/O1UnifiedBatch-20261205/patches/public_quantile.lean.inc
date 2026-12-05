/-- Public PMF form of the finite integer quantile coupling. The private
quantile proof above is unchanged. -/
theorem exists_ordered_observationPMF {A : Type*} [Fintype A] [LinearOrder A]
    (val : A → ℤ) (hv : StrictMono val) (μ ν : PMF A)
    (hcdf : ∀ z : ℤ,
      (∑ i, if val i ≤ z then (ν i).toReal else 0) ≤
      ∑ i, if val i ≤ z then (μ i).toReal else 0) :
    ∃ p : PMF (A × A), p.map Prod.fst = μ ∧ p.map Prod.snd = ν ∧
      ∀ z ∈ p.support, val z.1 ≤ val z.2 := by
  have total (q : PMF A) : ∑ i, (q i).toReal = 1 := by
    rw [← ENNReal.toReal_sum]
    · rw [← tsum_fintype, q.tsum_coe, ENNReal.toReal_one]
    · intro i _
      exact q.apply_ne_top i
  obtain ⟨c, hc0, hc1, hrow, hcol, horder⟩ := exists_integer_quantile_coupling
    val val hv hv (fun i => (μ i).toReal) (fun i => (ν i).toReal)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (total μ) (total ν) hcdf
  let p := PMF.ofFintype (fun z => ENNReal.ofReal (c z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hc0 z), hc1, ENNReal.ofReal_one])
  refine ⟨p, ?_, ?_, ?_⟩
  · apply PMF.ext
    intro a
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    change (∑ i : A, ∑ j : A, if a = i then ENNReal.ofReal (c (i,j)) else 0) = μ a
    calc
      _ = ∑ i : A, if a = i then ∑ j : A, ENNReal.ofReal (c (i,j)) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : a = i <;> simp [h]
      _ = ∑ j : A, ENNReal.ofReal (c (a,j)) := by simp
      _ = μ a := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hc0 (a,j)), hrow]
        exact ENNReal.ofReal_toReal (μ.apply_ne_top a)
  · apply PMF.ext
    intro a
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
    change (∑ j : A, ∑ i : A, if a = j then ENNReal.ofReal (c (i,j)) else 0) = ν a
    calc
      _ = ∑ j : A, if a = j then ∑ i : A, ENNReal.ofReal (c (i,j)) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : a = j <;> simp [h]
      _ = ∑ i : A, ENNReal.ofReal (c (i,a)) := by simp
      _ = ν a := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hc0 (i,a)), hcol]
        exact ENNReal.ofReal_toReal (ν.apply_ne_top a)
  · intro z hz
    apply horder z.1 z.2
    intro h
    exact (p.mem_support_iff z).mp hz (by change ENNReal.ofReal (c z) = 0; simp [h])

