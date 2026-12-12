import SquareIce.Probability.Whitt.ContinuousLimit
import SquareIce.Probability.Whitt.Polygon
import SquareIce.Probability.Whitt.Scalar.SmallSteps

/-! # Joint convergence of planar martingale interpolations

We use the marginal tightness estimates for the two martingales. For each
finite set of times the error of linear interpolation in the product norm
is bounded by the larger of the two maximal steps. We apply the continuous
path convergence criterion to the joint laws.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace SquareIce.Whitt

noncomputable section

scoped instance planarPathMeasurableSpace :
    MeasurableSpace C(Set.Icc (0 : ℝ) 1, ℝ × ℝ) := borel _

scoped instance planarPathBorelSpace : BorelSpace C(Set.Icc (0 : ℝ) 1, ℝ × ℝ) := ⟨rfl⟩

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem continuous_pairPath : Continuous
    (fun p : C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ) => p.1.prodMk p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_fst.fst.eval continuous_snd).prodMk (continuous_fst.snd.eval continuous_snd)

omit [IsProbabilityMeasure P] in
private theorem tight_pairPath {X Z : ℕ → Ω → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hX : ∀ n, Measurable (X n)) (hZ : ∀ n, Measurable (Z n))
    (hA : IsTightMeasureSet (Set.range fun n => P.map (X n)))
    (hD : IsTightMeasureSet (Set.range fun n => P.map (Z n))) :
    IsTightMeasureSet (Set.range fun n => P.map (fun ω => (X n ω).prodMk (Z n ω))) := by
  let W n ω := (X n ω, Z n ω)
  have hW (n : ℕ) : Measurable (W n) := (hX n).prodMk (hZ n)
  have ht : IsTightMeasureSet (Set.range fun n => P.map (W n)) := by
    apply IsTightMeasureSet.prodMk
    · apply hA.subset
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (Measure.map_map measurable_fst (hW n)).symm⟩
    · apply hD.subset
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (Measure.map_map measurable_snd (hW n)).symm⟩
  apply (ht.map continuous_pairPath).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨_, ⟨n, rfl⟩, Measure.map_map continuous_pairPath.measurable (hW n)⟩

/-- Joint convergence of the linearly interpolated paths from joint convergence
of the partial sums, with the variance and Lindeberg conditions on each component. -/
theorem tendstoInDistribution_planarPolygon (A D : Scalar.MartDiffArray P)
    (hk : Tendsto A.k atTop atTop) (hk' : D.k = A.k)
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure P
      (fun n ω => ∑ j ∈ Finset.range ⌊(A.k n : ℝ) * t⌋₊, A.condVar n j ω)
      atTop (fun _ => t))
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure P
      (fun n ω => ∑ j ∈ Finset.range ⌊(D.k n : ℝ) * t⌋₊, D.condVar n j ω)
      atTop (fun _ => t))
    (hLA : ∀ ε, 0 < ε → TendstoInMeasure P (fun n => A.lindeberg n ε) atTop 0)
    (hLD : ∀ ε, 0 < ε → TendstoInMeasure P (fun n => D.lindeberg n ε) atTop 0)
    {Y : Ω' → C(Set.Icc (0 : ℝ) 1, ℝ × ℝ)} (hY : AEMeasurable Y Q)
    (hfdd : ∀ I : Finset (Set.Icc (0 : ℝ) 1), TendstoInDistribution
      (fun n ω (i : Fin 2 × I) => if i.1 = 0 then
        ∑ j ∈ Finset.range ⌊(A.k n : ℝ) * (i.2 : ℝ)⌋₊, A.d n j ω
        else ∑ j ∈ Finset.range ⌊(D.k n : ℝ) * (i.2 : ℝ)⌋₊, D.d n j ω)
      atTop (fun ω (i : Fin 2 × I) => if i.1 = 0 then (Y ω i.2).1 else (Y ω i.2).2)
      (fun _ => P) Q) :
    TendstoInDistribution (fun n ω =>
      (arrayPolygon (A.k n) (A.d n) ω).prodMk (arrayPolygon (D.k n) (D.d n) ω))
      atTop Y (fun _ => P) Q := by
  have hX n := measurable_arrayPolygon (A.k n) (A.d n) (A.measurable_d n)
  have hZ n := measurable_arrayPolygon (D.k n) (D.d n) (D.measurable_d n)
  have hW n := continuous_pairPath.measurable.comp ((hX n).prodMk (hZ n))
  have hJA := A.smallSteps_of_lindeberg hLA
  have hJD := D.smallSteps_of_lindeberg hLD
  refine tendstoInDistribution_continuousPath (fun n => (hW n).aemeasurable) hY
    (tight_pairPath hX hZ
      (isTightMeasureSet_arrayPolygon_of_martingaleDifference hk A.adapted A.mgdiff A.memLp hA hJA)
      (isTightMeasureSet_arrayPolygon_of_martingaleDifference (hk' ▸ hk)
        D.adapted D.mgdiff D.memLp hD hJD)) ?_
  intro I
  have hc : Continuous (fun x : Fin 2 × I → ℝ => fun t : I => (x (0, t), x (1, t))) :=
    continuous_pi fun t => (continuous_apply (0, t)).prodMk (continuous_apply (1, t))
  have hsum : TendstoInDistribution (fun n ω (t : I) =>
      (∑ j ∈ Finset.range ⌊(A.k n : ℝ) * (t : ℝ)⌋₊, A.d n j ω,
       ∑ j ∈ Finset.range ⌊(D.k n : ℝ) * (t : ℝ)⌋₊, D.d n j ω))
      atTop (fun ω (t : I) => Y ω t) (fun _ => P) Q := by
    simpa [Function.comp_def] using (hfdd I).continuous_comp hc
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hsum ?_
    (fun n => (measurable_pi_iff.mpr fun t : I =>
      (continuous_eval_const (t : Set.Icc (0 : ℝ) 1)).measurable.comp (hW n)).aemeasurable)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hδ := half_pos hε
  have h := (hJA _ hδ).add (hJD _ hδ)
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun n => (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_contra hbad
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hbad
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω
  apply (not_lt.mpr hω)
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hδ.le).mpr fun t => ?_) (half_lt_self hε)
  rw [Prod.norm_def]
  apply max_le
  · rw [Real.norm_eq_abs]
    exact (abs_sub_comm _ _).le.trans
      (abs_sum_sub_arrayPolygon_le (A.k n) (A.d n) ω hδ.le hbad.1 t)
  · rw [Real.norm_eq_abs]
    exact (abs_sub_comm _ _).le.trans
      (abs_sum_sub_arrayPolygon_le (D.k n) (D.d n) ω hδ.le hbad.2 t)

end
end SquareIce.Whitt
