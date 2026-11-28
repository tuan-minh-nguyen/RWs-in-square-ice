import SquareIce.Probability.WhittContinuousBracketJump

/-!
# Compact-window convergence for monotone diagonal brackets

Whitt 2.1(ii) uses pointwise convergence of predictable brackets to a
deterministic covariance. The manuscript's `qbrsum` records the stronger
compact-window error probabilities. This module proves the topological
reduction for diagonal brackets: deterministic weak limits become limits in
probability, and monotone paths make finitely many fixed-time errors control
a whole time window. A separate corollary uses the literal supremum.

The actual covariation, monotonicity, zero initialization and statistical
pointwise convergence remain hypotheses. No summable `qbrsum` rate,
off-diagonal polarization, tightness, FCLT, corrector removal or QIP follows.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

noncomputable section

/-- A deterministic distributional limit of real random variables is also a
limit in probability. -/
theorem tendstoInMeasure_of_tendstoInDistribution_const_real
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (c : ℝ)
    (h : TendstoInDistribution X atTop (fun _ : Unit => c)
      (fun _ => μ) (Measure.dirac ())) :
    TendstoInMeasure μ X atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let F : Set ℝ := {x | ε ≤ dist x c}
  have hF : IsClosed F := isClosed_le (by fun_prop) (by fun_prop)
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF
  have hmap (n : ℕ) :
      (μ.map (X n)) F = μ {z | ε ≤ dist (X n z) c} := by
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hF.measurableSet]
    rfl
  have hzero : ((Measure.dirac () : Measure Unit).map (fun _ : Unit => c)) F = 0 := by
    rw [Measure.map_dirac]
    simp [Measure.dirac_apply' _ hF.measurableSet, F, hε, not_le.mpr]
  change Tendsto (fun n => μ {z | ε ≤ dist (X n z) c}) atTop (𝓝 0)
  apply tendsto_of_le_liminf_of_limsup_le zero_le
  have heq : (fun n => (μ.map (X n)) F) =
      (fun n => μ {z | ε ≤ dist (X n z) c}) := funext hmap
  rw [← heq]
  refine hlim.trans_eq ?_
  change ((Measure.dirac () : Measure Unit).map (fun _ : Unit => c)) F = 0
  exact hzero

end

end SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

namespace SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

noncomputable section

/-- Equal-grid neighbours of a point in a nonnegative real interval. -/
lemma exists_nat_grid_neighbours {T t : ℝ} (hT : 0 < T)
    (ht0 : 0 ≤ t) (htT : t ≤ T) {K : ℕ} (hK : 0 < K) :
    ∃ k l : ℕ, k ≤ K ∧ l ≤ K ∧
      (k : ℝ) * T / K ≤ t ∧ t ≤ (l : ℝ) * T / K ∧
      (l : ℝ) * T / K - (k : ℝ) * T / K ≤ T / K := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hKne : (K : ℝ) ≠ 0 := hK0.ne'
  have hTne : T ≠ 0 := hT.ne'
  let q : ℝ := (K : ℝ) * t / T
  have hq0 : 0 ≤ q := by positivity
  have hqK : q ≤ K := by
    rw [show q = (K : ℝ) * t / T from rfl, div_le_iff₀ hT]
    have htK : t * (K : ℝ) ≤ T * K := mul_le_mul_of_nonneg_right htT hK0.le
    nlinarith
  let k := ⌊q⌋₊
  have hkK : k ≤ K := by
    exact (Nat.floor_le_floor hqK).trans_eq (Nat.floor_natCast K)
  have hkq : (k : ℝ) ≤ q := Nat.floor_le hq0
  have hqk : q < (k : ℝ) + 1 := Nat.lt_floor_add_one q
  have hlower : (k : ℝ) * T / K ≤ t := by
    rw [div_le_iff₀ hK0]
    have hkT := mul_le_mul_of_nonneg_right hkq hT.le
    have hmul : q * T = (K : ℝ) * t := by
      dsimp [q]
      exact div_mul_cancel₀ _ hTne
    rw [hmul] at hkT
    nlinarith
  rcases lt_or_eq_of_le hkK with hklt | hkeq
  · refine ⟨k, k + 1, hkK, hklt, hlower, ?_, ?_⟩
    · rw [le_div_iff₀ hK0]
      have hqT := mul_lt_mul_of_pos_right hqk hT
      have hmul : q * T = (K : ℝ) * t := by
        dsimp [q]
        exact div_mul_cancel₀ _ hTne
      rw [hmul] at hqT
      push_cast
      nlinarith
    · have heq : ((k + 1 : ℕ) : ℝ) * T / K - (k : ℝ) * T / K = T / K := by
        push_cast
        field_simp
        ring
      rw [heq]
  · have hKq : (K : ℝ) ≤ q := by simpa [hkeq] using hkq
    have hq : q = K := le_antisymm hqK hKq
    have htq : t = T := by
      apply mul_left_cancel₀ hKne
      calc
        (K : ℝ) * t = q * T := (div_mul_cancel₀ _ hTne).symm
        _ = K * T := by rw [hq]
    refine ⟨k, k, hkK, hkK, hlower, ?_, ?_⟩
    · rw [htq]
      have hgrid : (k : ℝ) * T / K = T := by
        rw [hkeq]
        field_simp
      exact hgrid.symm.le
    · simp only [sub_self]
      positivity

end

end SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

namespace SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

noncomputable section

/-- A monotone path is controlled on a grid cell by its two grid errors and
by the length of the cell. -/
lemma dist_le_grid_errors_of_monotone {F : ℝ≥0 → ℝ} (hF : Monotone F)
    {a t b : ℝ≥0} (hat : a ≤ t) (htb : t ≤ b) :
    dist (F t) (t : ℝ) ≤
      dist (F a) (a : ℝ) + dist (F b) (b : ℝ) + ((b : ℝ) - (a : ℝ)) := by
  have hleft : F a ≤ F t := hF hat
  have hright : F t ≤ F b := hF htb
  have hat' : (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast hat
  have htb' : (t : ℝ) ≤ (b : ℝ) := by exact_mod_cast htb
  have ha_low := neg_abs_le (F a - (a : ℝ))
  have ha_high := le_abs_self (F a - (a : ℝ))
  have hb_low := neg_abs_le (F b - (b : ℝ))
  have hb_high := le_abs_self (F b - (b : ℝ))
  simp only [Real.dist_eq]
  apply abs_le.2
  constructor <;> linarith

end

end SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

namespace SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

noncomputable section

/-- Pointwise convergence in probability upgrades to convergence in probability
on every fixed compact time window for paths which are nondecreasing in time.
The conclusion is phrased directly with the probability of the existence of a
large time-window error, so it needs no separate measurability of a supremum. -/
theorem tendsto_measureReal_window_error_of_monotone
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (F : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (hT : 0 < T)
    (hmono : ∀ n z, Monotone (fun t => F n t z))
    (hpoint : ∀ t, TendstoInMeasure P (fun n z => F n t z) atTop
      (fun _ => (t : ℝ))) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P.real
      {z | ∃ t ∈ Set.Icc (0 : ℝ≥0) T, ε ≤ dist (F n t z) (t : ℝ)})
      atTop (𝓝 0) := by
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hTreal : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  obtain ⟨K, hK⟩ := exists_nat_gt ((T : ℝ) / (ε / 3))
  have hKpos : 0 < K := by
    by_contra hn
    have hK0 : K = 0 := Nat.eq_zero_of_not_pos hn
    subst K
    simp only [Nat.cast_zero] at hK
    have hn : 0 ≤ (T : ℝ) / (ε / 3) := by positivity
    linarith
  have hKreal : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hTK : (T : ℝ) / K < ε / 3 := by
    rw [div_lt_iff₀ hKreal]
    have hK' := (div_lt_iff₀ hε3).mp hK
    nlinarith
  let grid : Fin (K + 1) → ℝ≥0 := fun k =>
    (k : ℕ) * T / (K : ℝ≥0)
  let badGrid (n : ℕ) (k : Fin (K + 1)) : Set Ω :=
    {z | ε / 3 ≤ dist (F n (grid k) z) (grid k : ℝ)}
  have hmeasure (k : Fin (K + 1)) :
      Tendsto (fun n => P.real (badGrid n k)) atTop (𝓝 0) := by
    exact (tendstoInMeasure_iff_measureReal_dist.mp (hpoint (grid k)))
      (ε / 3) hε3
  have hsum : Tendsto (fun n => ∑ k : Fin (K + 1), P.real (badGrid n k))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun k _ => hmeasure k)
  apply squeeze_zero (fun _ => measureReal_nonneg)
  swap
  · exact hsum
  intro n
  refine (MeasureTheory.measureReal_mono ?_).trans
    (measureReal_iUnion_fintype_le (badGrid n))
  intro z hz
  rcases hz with ⟨t, ht, hεt⟩
  obtain ⟨k, l, hkK, hlK, hkt, htl, hmesh⟩ :=
    exists_nat_grid_neighbours hTreal ht.1 ht.2 hKpos
  let a : Fin (K + 1) := ⟨k, Nat.lt_succ_of_le hkK⟩
  let b : Fin (K + 1) := ⟨l, Nat.lt_succ_of_le hlK⟩
  have hat : grid a ≤ t := by
    exact_mod_cast hkt
  have htb : t ≤ grid b := by
    exact_mod_cast htl
  have hmesh' : ((grid b : ℝ) - (grid a : ℝ)) < ε / 3 := by
    have hm : ((grid b : ℝ) - (grid a : ℝ)) ≤ (T : ℝ) / K := by
      simpa [grid, a, b] using hmesh
    exact hm.trans_lt hTK
  by_cases ha : z ∈ badGrid n a
  · exact Set.mem_iUnion.2 ⟨a, ha⟩
  by_cases hb : z ∈ badGrid n b
  · exact Set.mem_iUnion.2 ⟨b, hb⟩
  have ha' : dist (F n (grid a) z) (grid a : ℝ) < ε / 3 :=
    lt_of_not_ge ha
  have hb' : dist (F n (grid b) z) (grid b : ℝ) < ε / 3 :=
    lt_of_not_ge hb
  have hdist := dist_le_grid_errors_of_monotone (hmono n z) hat htb
  have hlt : dist (F n t z) (t : ℝ) < ε := by
    calc
      dist (F n t z) (t : ℝ) ≤
          dist (F n (grid a) z) (grid a : ℝ) +
            dist (F n (grid b) z) (grid b : ℝ) +
              ((grid b : ℝ) - (grid a : ℝ)) := hdist
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add ha' hb') hmesh'
      _ = ε := by ring
  exact (not_lt_of_ge hεt hlt).elim

end

end SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

namespace SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

noncomputable section

/-- The actual Whitt bracket interface's pointwise weak diagonal convergence,
together with the structural zero and monotonicity properties of a bracket,
gives `qbrsum`-shaped compact-window error probabilities. No martingale,
integrability, tightness, or further statistical convergence premise is added
beyond the explicitly displayed pointwise bracket hypothesis. -/
theorem correctedDiagonalBracketConvergence_window_of_monotone
    (B : ℕ → InfiniteVolume.Axis → InfiniteVolume.Axis → ℝ≥0 →
      (RateTwoClockSpace × (ℕ → Choice)) → ℝ)
    (P : Measure (RateTwoClockSpace × (ℕ → Choice))) [IsProbabilityMeasure P]
    (hzero : ∀ n i z, B n i i 0 z = 0)
    (hmono : ∀ n i z, Monotone (fun t => B n i i t z))
    (hbracket : CorrectedBracketConvergence B P) :
    ∀ (i : InfiniteVolume.Axis) (T : ℝ≥0), 0 < T → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P.real {z | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
        ε ≤ dist (B n i i t z) (t : ℝ)}) atTop (𝓝 0) := by
  intro i T hT
  apply tendsto_measureReal_window_error_of_monotone
    (fun n t z => B n i i t z) T hT
  · exact fun n z => hmono n i z
  · intro t
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht | ht
    · subst t
      rw [tendstoInMeasure_iff_dist]
      intro ε hε
      have hset (n : ℕ) :
          {z | ε ≤ dist (B n i i 0 z) ((0 : ℝ≥0) : ℝ)} = ∅ := by
        ext z
        simp [hzero, not_le_of_gt hε]
      simp_rw [hset]
      simpa only [measure_empty] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    · apply tendstoInMeasure_of_tendstoInDistribution_const_real
        (fun n z => B n i i t z) (t : ℝ)
      simpa using hbracket i i t ht

end

end SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

namespace SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

noncomputable section

/-- The maximum window distance from a real path to the identity, represented
as a literal supremum over the bounded interval. -/
noncomputable def realPathWindowError (X : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ :=
  sSup (Set.range fun t : Set.Icc (0 : ℝ≥0) T => dist (X t.1) (t.1 : ℝ))

/-- The same monotone-window conclusion in the literal `sup`-error form used by
`qbrsum`. The proof uses no attainment of the supremum. -/
theorem correctedDiagonalBracketConvergence_sup_of_monotone
    (B : ℕ → InfiniteVolume.Axis → InfiniteVolume.Axis → ℝ≥0 →
      (RateTwoClockSpace × (ℕ → Choice)) → ℝ)
    (P : Measure (RateTwoClockSpace × (ℕ → Choice))) [IsProbabilityMeasure P]
    (hzero : ∀ n i z, B n i i 0 z = 0)
    (hmono : ∀ n i z, Monotone (fun t => B n i i t z))
    (hbracket : CorrectedBracketConvergence B P) :
    ∀ (i : InfiniteVolume.Axis) (T : ℝ≥0), 0 < T → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P.real {z |
        ε < realPathWindowError (fun t => B n i i t z) T}) atTop (𝓝 0) := by
  intro i T hT ε hε
  apply squeeze_zero (fun _ => measureReal_nonneg)
  swap
  · exact correctedDiagonalBracketConvergence_window_of_monotone
      B P hzero hmono hbracket i T hT ε hε
  intro n
  refine MeasureTheory.measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  by_contra hn
  change ¬ ∃ t ∈ Set.Icc (0 : ℝ≥0) T, ε ≤ dist (B n i i t z) (t : ℝ) at hn
  have hn' (t : ℝ≥0) (ht : t ∈ Set.Icc (0 : ℝ≥0) T) :
      dist (B n i i t z) (t : ℝ) < ε :=
    lt_of_not_ge (fun h => hn ⟨t, ht, h⟩)
  have hle : realPathWindowError (fun t => B n i i t z) T ≤ ε := by
    apply csSup_le
    · let _ : Nonempty (Set.Icc (0 : ℝ≥0) T) :=
        ⟨⟨0, zero_le, hT.le⟩⟩
      exact Set.range_nonempty _
    · rintro r ⟨t, rfl⟩
      exact (hn' t.1 t.2).le
  exact (not_lt_of_ge hle) hz

end

end SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
