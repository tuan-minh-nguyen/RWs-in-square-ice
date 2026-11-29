import SquareIce.TorusLimit.DKKLMAuxiliary

/-!
# Normalization of the weighted auxiliary-edge law

The finite state records the actual E8 arrow field, the two spin gauges,
and the open even edges. We retain the full set of auxiliary choices for
`c > 1`. The zero-winding restriction is a restriction of these same
weights to the actual zero-period sector.
-/

open scoped BigOperators NNReal ENNReal
open SquareIce.Environment.Torus
open MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary

/-- The actual E8 arrows with a choice of sign at the reference even face,
and a set of open even edges. Each edge is indexed by its unit square. -/
abbrev State (L : ℕ) := (E8Environment L × Bool) × Finset (Vertex L)

/-- The same auxiliary space over both-zero-winding arrows. -/
abbrev ZeroWindingState (L : ℕ) [NeZero L] :=
  (ZeroWindingEnvironment L × Bool) × Finset (Vertex L)

/-- The injection retaining the gauge and every open auxiliary edge. -/
def includeZeroWinding {L : ℕ} [NeZero L] : ZeroWindingState L → State L :=
  fun a => ((ofZeroWinding a.1.1, a.1.2), a.2)

/-- The weight of a state in the E8 sector. -/
noncomputable def stateWeight {L : ℕ} [NeZero L] (c : ℝ≥0) (a : State L) : ℝ≥0 :=
  auxiliaryWeight c (evenAgreements a.1.1.1) (oddAgreements a.1.1.1) a.2

/-- The normalizing sum in the E8 sector. -/
noncomputable def normalizer (L : ℕ) [NeZero L] (c : ℝ≥0) : ℝ≥0 := by
  classical
  exact ∑ a : State L, stateWeight c a

/-- The normalizing sum with both windings prescribed to be zero. -/
noncomputable def zeroWindingNormalizer (L : ℕ) [NeZero L] (c : ℝ≥0) : ℝ≥0 := by
  classical
  exact ∑ a : ZeroWindingState L, stateWeight c (includeZeroWinding a)

theorem normalizer_eq (L : ℕ) [NeZero L] (c : ℝ≥0) (hc : 1 ≤ c) :
    normalizer L c = 2 * ∑ ω : E8Environment L,
      c ^ (evenAgreements ω.1 ∩ oddAgreements ω.1).card := by
  classical
  rw [normalizer, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [stateWeight, sum_auxiliaryWeight c hc (evenAgreements_union_oddAgreements _),
    Fintype.sum_bool, two_mul, Finset.sum_add_distrib]

theorem zeroWindingNormalizer_eq (L : ℕ) [NeZero L] (c : ℝ≥0) (hc : 1 ≤ c) :
    zeroWindingNormalizer L c = 2 * ∑ ω : ZeroWindingEnvironment L,
      c ^ (evenAgreements ω.1 ∩ oddAgreements ω.1).card := by
  classical
  rw [zeroWindingNormalizer, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [includeZeroWinding, ofZeroWinding, stateWeight,
    sum_auxiliaryWeight c hc (evenAgreements_union_oddAgreements _), Fintype.sum_bool,
    two_mul, Finset.sum_add_distrib]

/-- The zero-period normalizer is positive for every nonempty actual sector. -/
theorem zeroWindingNormalizer_pos (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) : 0 < zeroWindingNormalizer L c := by
  classical
  rw [zeroWindingNormalizer_eq L c hc]
  obtain ⟨ω⟩ := (inferInstance : Nonempty (ZeroWindingEnvironment L))
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  apply mul_pos (by norm_num)
  exact Finset.sum_pos' (fun _ _ => zero_le) ⟨ω, Finset.mem_univ ω, pow_pos hc0 _⟩

theorem normalizer_pos (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) : 0 < normalizer L c := by
  classical
  rw [normalizer_eq L c hc]
  obtain ⟨ω⟩ := (inferInstance : Nonempty (ZeroWindingEnvironment L))
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  apply mul_pos (by norm_num)
  exact Finset.sum_pos' (fun _ _ => zero_le)
    ⟨ofZeroWinding ω, Finset.mem_univ _, pow_pos hc0 _⟩

/-- The exact normalization at square ice within the both-zero sector. -/
theorem zeroWindingNormalizer_one (L : ℕ) [NeZero L] :
    zeroWindingNormalizer L 1 = 2 * (Fintype.card (ZeroWindingEnvironment L) : ℝ≥0) := by
  rw [zeroWindingNormalizer_eq L 1 le_rfl]
  simp

/-- The normalized E8 law on the torus, with open auxiliary edges. -/
noncomputable def e8PMF (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) : PMF (State L) := by
  classical
  have hsum : (∑' a : State L, (stateWeight c a : ℝ≥0∞)) = (normalizer L c : ℝ≥0∞) := by
    rw [tsum_fintype, normalizer, ENNReal.ofNNReal_finsetSum]
  exact PMF.normalize (fun a => stateWeight c a)
    (by rw [hsum]; exact_mod_cast (normalizer_pos L c hc).ne')
    (by rw [hsum]; exact ENNReal.coe_ne_top)

theorem e8PMF_apply (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) (a : State L) :
    e8PMF L c hc a = (stateWeight c a : ℝ≥0∞) / (normalizer L c : ℝ≥0∞) := by
  classical
  rw [e8PMF, PMF.normalize_apply, div_eq_mul_inv, tsum_fintype, normalizer,
    ENNReal.ofNNReal_finsetSum]

/-- The normalized auxiliary law over actual zero-winding arrows. -/
noncomputable def zeroWindingPMF (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) : PMF (ZeroWindingState L) := by
  classical
  have hsum : (∑' a : ZeroWindingState L, (stateWeight c (includeZeroWinding a) : ℝ≥0∞)) =
      (zeroWindingNormalizer L c : ℝ≥0∞) := by
    rw [tsum_fintype, zeroWindingNormalizer, ENNReal.ofNNReal_finsetSum]
  exact PMF.normalize (fun a => stateWeight c (includeZeroWinding a))
    (by rw [hsum]; exact_mod_cast (zeroWindingNormalizer_pos L c hc).ne')
    (by rw [hsum]; exact ENNReal.coe_ne_top)

theorem zeroWindingPMF_apply (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) (a : ZeroWindingState L) :
    zeroWindingPMF L c hc a =
      (stateWeight c (includeZeroWinding a) : ℝ≥0∞) / (zeroWindingNormalizer L c : ℝ≥0∞) := by
  classical
  rw [zeroWindingPMF, PMF.normalize_apply, div_eq_mul_inv, tsum_fintype,
    zeroWindingNormalizer, ENNReal.ofNNReal_finsetSum]

/-- At square ice the unique open set is the full even agreement set. Each
of the two gauges of every zero-winding arrow configuration occurs with
exactly the same mass. -/
theorem zeroWindingPMF_one_apply (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (a : ZeroWindingState L) :
    zeroWindingPMF L 1 le_rfl a =
      if a.2 = evenAgreements a.1.1.1
      then (2 * (Fintype.card (ZeroWindingEnvironment L) : ℝ≥0∞))⁻¹ else 0 := by
  classical
  rw [zeroWindingPMF_apply, zeroWindingNormalizer_one]
  simp only [stateWeight, includeZeroWinding, ofZeroWinding,
    auxiliaryWeight_one (evenAgreements_union_oddAgreements _) _]
  split <;> simp

/-- The winding condition on the full auxiliary state. -/
def zeroWindingEvent (L : ℕ) [NeZero L] : Set (State L) :=
  {a | ZeroWinding a.1.1.1}

private def zeroWindingStateEquiv (L : ℕ) [NeZero L] :
    ZeroWindingState L ≃ zeroWindingEvent L where
  toFun a := ⟨includeZeroWinding a, a.1.1.2⟩
  invFun a := ((⟨a.1.1.1.1, a.2⟩, a.1.1.2), a.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The full weighted PMF assigns positive mass to the zero-period event. -/
theorem zeroWindingEvent_meets_support (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) : ∃ a ∈ zeroWindingEvent L, a ∈ (e8PMF L c hc).support := by
  classical
  obtain ⟨ω⟩ := (inferInstance : Nonempty (ZeroWindingEnvironment L))
  let a : ZeroWindingState L := ((ω, false), evenAgreements ω.1)
  refine ⟨includeZeroWinding a, ω.2, ?_⟩
  have hw : stateWeight c (includeZeroWinding a) = 1 := by
    simp [stateWeight, includeZeroWinding, a, ofZeroWinding, auxiliaryWeight,
      evenAgreements_union_oddAgreements]
  rw [PMF.mem_support_iff, e8PMF_apply, hw, ENNReal.coe_one, div_eq_mul_inv, one_mul]
  exact ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top

/-- The mass used to normalize conditioning on the zero-period event. -/
theorem tsum_indicator_zeroWindingEvent (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) :
    (∑' a, (zeroWindingEvent L).indicator (e8PMF L c hc) a) =
      (zeroWindingNormalizer L c : ℝ≥0∞) / (normalizer L c : ℝ≥0∞) := by
  classical
  calc
    (∑' a, (zeroWindingEvent L).indicator (e8PMF L c hc) a) =
        ∑' a : ZeroWindingState L, e8PMF L c hc (includeZeroWinding a) := by
          rw [← tsum_subtype]
          exact (zeroWindingStateEquiv L).symm.tsum_eq
            (fun a : ZeroWindingState L => e8PMF L c hc (includeZeroWinding a))
    _ = _ := by
      simp_rw [e8PMF_apply, div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, tsum_fintype, zeroWindingNormalizer, ENNReal.ofNNReal_finsetSum]

/-- Conditioning the full E8 ensemble on zero winding produces the
normalized law over the actual both-zero-winding arrow states. -/
theorem filter_zeroWindingEvent_apply (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (c : ℝ≥0) (hc : 1 ≤ c) (a : ZeroWindingState L) :
    ((e8PMF L c hc).filter (zeroWindingEvent L) (zeroWindingEvent_meets_support L c hc))
        (includeZeroWinding a) = zeroWindingPMF L c hc a := by
  have ha : includeZeroWinding a ∈ zeroWindingEvent L := a.1.1.2
  have hZ : (normalizer L c : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (normalizer_pos L c hc).ne'
  rw [PMF.filter_apply, Set.indicator_of_mem ha, tsum_indicator_zeroWindingEvent,
    e8PMF_apply, zeroWindingPMF_apply, ← div_eq_mul_inv]
  exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
    (ENNReal.inv_ne_top.mpr hZ)

/-- At square ice, forgetting the auxiliary set on the conditioned space
gives exactly the existing uniform two-gauge law. -/
theorem zeroWindingPMF_one_map_fst (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)] :
    (zeroWindingPMF L 1 le_rfl).map Prod.fst = PMF.uniformOfFintype (ZeroWindingEnvironment L × Bool) := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, PMF.uniformOfFintype_apply]
  simp only [zeroWindingPMF_one_apply, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, Fintype.card_prod, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat, mul_comm]

/-- The arrow marginal of the conditioned square-ice law is the existing
uniform law on actual both-zero-winding tori. -/
theorem zeroWindingPMF_one_arrow_measure (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] :
    Measure.map Prod.fst ((zeroWindingPMF L 1 le_rfl).map Prod.fst).toMeasure =
      zeroWindingMeasure L := by
  rw [zeroWindingPMF_one_map_fst]
  exact twoGaugeMeasure_map_fst L

end SquareIce.TorusLimit.DKKLMAuxiliary
