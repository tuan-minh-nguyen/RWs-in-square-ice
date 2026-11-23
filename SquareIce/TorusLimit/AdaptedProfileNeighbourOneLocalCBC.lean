import SquareIce.TorusLimit.AdaptedProfileCrossFibers
import SquareIce.TorusLimit.AbsoluteProfileOuterLawThroughSumWeight

/-!
# Adapted neighbour-one fibres and ordered local CBC

This file uses the exact raw-weight ratio for an insertion fibre. Unlike the
`m ≥ 2` optional two-point formula, the ratio also records changing component
counts. If both candidates on both sides are admissible, the ratio comparison
is the already verified nested-wiring insertion theorem.
-/

open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

local instance adaptedProfileNeighbourOneLocalCBCPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1600000

/-- Lower mass in any nonempty two-point raw fibre. -/
def adaptedRawLowerRatio {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    (ξ η : NonnegativeTorusHeight n) : ℝ :=
  adaptedRawWeight D ξ / (adaptedRawWeight D ξ + adaptedRawWeight D η)

lemma adaptedRawLowerRatio_nonneg {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (ξ η : NonnegativeTorusHeight n) :
    0 ≤ adaptedRawLowerRatio D ξ η := by
  exact div_nonneg (adaptedRawWeight_nonneg D ξ)
    (add_nonneg (adaptedRawWeight_nonneg D ξ) (adaptedRawWeight_nonneg D η))

lemma adaptedRawWeight_sum_pos_of_admissible {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (ξ η : NonnegativeTorusHeight n)
    (h : AbsoluteAdaptedCondition D ξ ∨ AbsoluteAdaptedCondition D η) :
    0 < adaptedRawWeight D ξ + adaptedRawWeight D η := by
  rcases h with hξ | hη
  · exact add_pos_of_pos_of_nonneg ((adaptedRawWeight_pos_iff D ξ).mpr hξ)
      (adaptedRawWeight_nonneg D η)
  · exact add_pos_of_nonneg_of_pos (adaptedRawWeight_nonneg D ξ)
      ((adaptedRawWeight_pos_iff D η).mpr hη)

lemma adaptedRawLowerRatio_le_one {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (ξ η : NonnegativeTorusHeight n)
    (h : AbsoluteAdaptedCondition D ξ ∨ AbsoluteAdaptedCondition D η) :
    adaptedRawLowerRatio D ξ η ≤ 1 := by
  apply (div_le_one (adaptedRawWeight_sum_pos_of_admissible D ξ η h)).mpr
  exact le_add_of_nonneg_right (adaptedRawWeight_nonneg D η)

lemma one_sub_adaptedRawLowerRatio {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (ξ η : NonnegativeTorusHeight n)
    (h : AbsoluteAdaptedCondition D ξ ∨ AbsoluteAdaptedCondition D η) :
    1 - adaptedRawLowerRatio D ξ η =
      adaptedRawWeight D η / (adaptedRawWeight D ξ + adaptedRawWeight D η) := by
  have hs := ne_of_gt (adaptedRawWeight_sum_pos_of_admissible D ξ η h)
  unfold adaptedRawLowerRatio
  field_simp
  ring

/-- Exact kernel on a raw adapted two-point fibre, including forbidden
candidates. This form avoids dividing after each support case separately. -/
theorem adaptedRaw_fiberKernel_of_twoPointClass {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (ξ η : NonnegativeTorusHeight n) {v : Vertex n}
    (hne : ξ ≠ η)
    (hclass : ∀ ζ, AdaptedSameOutside v ξ ζ ↔ ζ = ξ ∨ ζ = η)
    (hsource : AbsoluteAdaptedCondition D ξ ∨ AbsoluteAdaptedCondition D η)
    (ζ : NonnegativeTorusHeight n) :
    fiberKernel (adaptedRawWeight D) (AdaptedSameOutside v) ξ ζ =
      if ζ = ξ then adaptedRawLowerRatio D ξ η
      else if ζ = η then 1 - adaptedRawLowerRatio D ξ η else 0 := by
  have hs := ne_of_gt (adaptedRawWeight_sum_pos_of_admissible D ξ η hsource)
  rw [fiberKernel_twoPoint_ratio (adaptedRawWeight D) (AdaptedSameOutside v)
    ξ η ζ hne hclass hs]
  by_cases hζξ : ζ = ξ
  · subst ζ
    simp [adaptedRawLowerRatio]
  · by_cases hζη : ζ = η
    · subst ζ
      simp only [if_neg hζξ, Or.inr, ↓reduceIte]
      exact one_sub_adaptedRawLowerRatio D ξ η hsource |>.symm
    · simp [hζξ, hζη]

/-- At an insertion all of whose old neighbours have height one, the inserted
value is exactly two. -/
theorem insertion_new_value_eq_two {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v)
    (hnbr : ∀ u : Vertex n, (torusGraph n).Adj u v → torusHeightAt ξ.1 u = 1)
    (hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v) :
    torusHeightAt η.1 v = 2 := by
  obtain ⟨u, huv⟩ := hu0
  have h1 : torusHeightAt η.1 u = 1 := by
    rw [hins.eq_of_ne u huv.ne]
    exact hnbr u huv
  have h2 : |torusHeightAt η.1 v - torusHeightAt η.1 u| = 1 :=
    (abs_sub_comm _ _).trans (abs_torusHeightAt_adj η.1 huv)
  rw [h1] at h2
  have hp := hins.new_pos
  rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp h2 with h | h <;> omega

/-- When both insertion candidates are adapted, the raw lower ratio is the
actual positively wired old-zero mass. -/
lemma adaptedRawLowerRatio_eq_insertionOldZeroMass {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (D : AdaptedBoundaryData n) (hins : ProfileInsertion ξ η v)
    (hξ : AbsoluteAdaptedCondition D ξ) (hη : AbsoluteAdaptedCondition D η)
    (hB : ∀ u ∈ D.Bpos, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ D.Bpos) :
    adaptedRawLowerRatio D ξ η = insertionOldZeroMass hins D.Bpos hB hvB := by
  unfold adaptedRawLowerRatio insertionOldZeroMass
  dsimp only
  rw [insertionOldProfileAverage_eq_weight_ratio]
  simp [adaptedRawWeight, positiveBoundaryWeight, hξ, hη]

/-- The support-only part of the two-fibre tail comparison. If the lower
candidate is present on the target it is present on the source, and the
presence of the lower target candidate covers every remaining normalisation
case except both/all-admissible. -/
lemma adaptedRawLowerRatio_target_le_source {n : ℕ} [NeZero n]
    {ξ η ρ τ : NonnegativeTorusHeight n} (D D' : AdaptedBoundaryData n)
    (hμ : AbsoluteAdaptedCondition D ξ ∨ AbsoluteAdaptedCondition D η)
    (hν : AbsoluteAdaptedCondition D' ρ ∨ AbsoluteAdaptedCondition D' τ)
    (hupper : AbsoluteAdaptedCondition D η → AbsoluteAdaptedCondition D' τ)
    (hlower : AbsoluteAdaptedCondition D' ρ → AbsoluteAdaptedCondition D ξ)
    (hboth : AbsoluteAdaptedCondition D ξ → AbsoluteAdaptedCondition D η →
      AbsoluteAdaptedCondition D' ρ → AbsoluteAdaptedCondition D' τ →
      adaptedRawLowerRatio D' ρ τ ≤ adaptedRawLowerRatio D ξ η) :
    adaptedRawLowerRatio D' ρ τ ≤ adaptedRawLowerRatio D ξ η := by
  have hp0 := adaptedRawLowerRatio_nonneg D ξ η
  have hq0 := adaptedRawLowerRatio_nonneg D' ρ τ
  have hp1 := adaptedRawLowerRatio_le_one D ξ η hμ
  by_cases hρ : AbsoluteAdaptedCondition D' ρ
  · have hξ := hlower hρ
    by_cases hτ : AbsoluteAdaptedCondition D' τ
    · by_cases hη : AbsoluteAdaptedCondition D η
      · exact hboth hξ hη hρ hτ
      · have hp : adaptedRawLowerRatio D ξ η = 1 := by
          have ha := (adaptedRawWeight_pos_iff D ξ).mpr hξ
          have hb := (adaptedRawWeight_eq_zero_iff D η).mpr hη
          simp [adaptedRawLowerRatio, hb, ne_of_gt ha]
        rw [hp]
        exact adaptedRawLowerRatio_le_one D' ρ τ hν
    · have hη : ¬ AbsoluteAdaptedCondition D η := fun hη => hτ (hupper hη)
      have hq : adaptedRawLowerRatio D' ρ τ = 1 := by
        have ha := (adaptedRawWeight_pos_iff D' ρ).mpr hρ
        have hb := (adaptedRawWeight_eq_zero_iff D' τ).mpr hτ
        simp [adaptedRawLowerRatio, hb, ne_of_gt ha]
      have hp : adaptedRawLowerRatio D ξ η = 1 := by
        have ha := (adaptedRawWeight_pos_iff D ξ).mpr hξ
        have hb := (adaptedRawWeight_eq_zero_iff D η).mpr hη
        simp [adaptedRawLowerRatio, hb, ne_of_gt ha]
      rw [hq, hp]
  · have hq : adaptedRawLowerRatio D' ρ τ = 0 := by
      have ha := (adaptedRawWeight_eq_zero_iff D' ρ).mpr hρ
      simp [adaptedRawLowerRatio, ha]
    rw [hq]
    exact hp0


/-- An insertion is pointwise above its old profile. -/
lemma nonnegativeProfile_le_of_insertion {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) : ξ ≤ η := by
  intro x
  change ξ.1.1.1 x ≤ η.1.1.1 x
  rw [← torusHeightAt_vertexMod ξ.1 x, ← torusHeightAt_vertexMod η.1 x]
  by_cases hx : vertexMod n x = v
  · rw [hx, hins.old_zero]
    exact η.2 (planeRepresentative v)
  · rw [hins.eq_of_ne _ hx]

/-- Upper candidates of two ordered neighbour-one insertions are ordered. -/
lemma insertion_new_le_new_of_ordered {n : ℕ} [NeZero n]
    {ξ η ρ τ : NonnegativeTorusHeight n} {v : Vertex n}
    (hinsξ : ProfileInsertion ξ η v) (hinsρ : ProfileInsertion ρ τ v)
    (hξnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = 1)
    (hρnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ρ.1 w = 1)
    (hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v)
    (hsource : ξ ≤ ρ) : η ≤ τ := by
  have hηv := insertion_new_value_eq_two hinsξ hξnbr hu0
  have hτv := insertion_new_value_eq_two hinsρ hρnbr hu0
  intro x
  change η.1.1.1 x ≤ τ.1.1.1 x
  rw [← torusHeightAt_vertexMod η.1 x, ← torusHeightAt_vertexMod τ.1 x]
  by_cases hx : vertexMod n x = v
  · rw [hx, hηv, hτv]
  · rw [hinsξ.eq_of_ne _ hx, hinsρ.eq_of_ne _ hx]
    exact hsource (planeRepresentative (vertexMod n x))

/-- Nested insertion fibres, including interval-forbidden candidates. The
all-admissible case uses changing component counts through the exact insertion
mass comparison; the other cases are discharged by support implications. -/
def adaptedRaw_orderedCoupling_neighbours_one
    {n : ℕ} [NeZero n]
    {ξ η ρ τ : NonnegativeTorusHeight n} {v u : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    (hinsξ : ProfileInsertion ξ η v) (hinsρ : ProfileInsertion ρ τ v)
    (huv : (torusGraph n).Adj u v)
    (hξnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = 1)
    (hρnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ρ.1 w = 1)
    (hsource : ξ ≤ ρ)
    (hμ : AbsoluteAdaptedCondition D ξ ∨ AbsoluteAdaptedCondition D η)
    (hν : AbsoluteAdaptedCondition D' ρ ∨ AbsoluteAdaptedCondition D' τ)
    (hupper : AbsoluteAdaptedCondition D η → AbsoluteAdaptedCondition D' τ)
    (hlower : AbsoluteAdaptedCondition D' ρ → AbsoluteAdaptedCondition D ξ) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ := by
  have hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v := ⟨u, huv⟩
  have hne : ξ ≠ η := by
    intro h
    have hv := congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 v) h
    rw [hinsξ.old_zero] at hv
    exact (ne_of_gt hinsξ.new_pos) hv.symm
  have hρτne : ρ ≠ τ := by
    intro h
    have hv := congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 v) h
    rw [hinsρ.old_zero] at hv
    exact (ne_of_gt hinsρ.new_pos) hv.symm
  have hclassξ : ∀ ζ, AdaptedSameOutside v ξ ζ ↔ ζ = ξ ∨ ζ = η := by
    intro ζ
    have hc := agree_off_iff_eq_old_or_new hinsξ hξnbr hu0 ζ
    constructor
    · intro h
      apply hc.mp
      intro w hw
      exact (h w hw).symm
    · intro h w hw
      exact (hc.mpr h w hw).symm
  have hclassρ : ∀ ζ, AdaptedSameOutside v ρ ζ ↔ ζ = ρ ∨ ζ = τ := by
    intro ζ
    have hc := agree_off_iff_eq_old_or_new hinsρ hρnbr hu0 ζ
    constructor
    · intro h
      apply hc.mp
      intro w hw
      exact (h w hw).symm
    · intro h w hw
      exact (hc.mpr h w hw).symm
  have hρτ : ρ ≤ τ := nonnegativeProfile_le_of_insertion hinsρ
  have hξτ : ξ ≤ τ := hsource.trans hρτ
  have hητ : η ≤ τ := insertion_new_le_new_of_ordered hinsξ hinsρ
    hξnbr hρnbr hu0 hsource
  have hqp : adaptedRawLowerRatio D' ρ τ ≤ adaptedRawLowerRatio D ξ η :=
    adaptedRawLowerRatio_target_le_source D D' hμ hν hupper hlower (by
      intro hξD hηD hρD' hτD'
      have hBξ : ∀ w ∈ D.Bpos, 0 < torusHeightAt ξ.1 w := by
        intro w hw
        exact D.value_pos hw (hξD w (Or.inl hw))
      have hBρ : ∀ w ∈ D'.Bpos, 0 < torusHeightAt ρ.1 w := by
        intro w hw
        exact D'.value_pos hw (hρD' w (Or.inl hw))
      have hvBξ : v ∉ D.Bpos := by
        intro hv
        have hp := D.value_pos hv (hξD v (Or.inl hv))
        rw [hinsξ.old_zero] at hp
        exact lt_irrefl 0 hp
      have hvBρ : v ∉ D'.Bpos := by
        intro hv
        have hp := D'.value_pos hv (hρD' v (Or.inl hv))
        rw [hinsρ.old_zero] at hp
        exact lt_irrefl 0 hp
      rw [adaptedRawLowerRatio_eq_insertionOldZeroMass D hinsξ hξD hηD hBξ hvBξ,
        adaptedRawLowerRatio_eq_insertionOldZeroMass D' hinsρ hρD' hτD' hBρ hvBρ]
      exact insertionOldZeroMass_ordered_of_ordered hinsξ hinsρ D.Bpos D'.Bpos
        hBξ hBρ hvBξ hvBρ (fun w => hsource (planeRepresentative w))
        (fun w hw _ => by rw [hξnbr w hw]; norm_num) horder.Bpos_nested)
  exact twoPointNorthWestCoupling (adaptedRawWeight D) (adaptedRawWeight D')
    (AdaptedSameOutside v) (AdaptedSameOutside v) ξ η ρ τ
    (adaptedRawLowerRatio D ξ η) (adaptedRawLowerRatio D' ρ τ)
    hne hρτne (adaptedRawLowerRatio_nonneg D ξ η)
    (adaptedRawLowerRatio_le_one D ξ η hμ) (adaptedRawLowerRatio_nonneg D' ρ τ)
    hqp hsource hξτ hητ
    (adaptedRaw_fiberKernel_of_twoPointClass D ξ η hne hclassξ hμ)
    (adaptedRaw_fiberKernel_of_twoPointClass D' ρ τ hρτne hclassρ hν)



/-- Optional upper support for two adapted neighbour-one insertions. Both
fibres have the same two local candidates, so endpoint order discharges the
implication without any extra unequal-height guard. -/
theorem adaptedCondition_upper_of_nonnegativeOrder_neighbours_one
    {n : ℕ} [NeZero n]
    {η ρ τ : NonnegativeTorusHeight n} {v : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    (hηv : torusHeightAt η.1 v = 2)
    (hρv : torusHeightAt ρ.1 v = 0)
    (hτv : torusHeightAt τ.1 v = 2)
    (hτ : ∀ w : Vertex n, w ≠ v → torusHeightAt τ.1 w = torusHeightAt ρ.1 w)
    (hν : AbsoluteAdaptedCondition D' ρ ∨ AbsoluteAdaptedCondition D' τ)
    (hηD : AbsoluteAdaptedCondition D η) : AbsoluteAdaptedCondition D' τ := by
  rcases hν with hρD' | hτD'
  · intro w hw
    by_cases hwv : w = v
    · subst w
      rw [hτv]
      have hvD : v ∈ D.boundary := by rwa [horder.same_boundary]
      have hηval : (2 : ℤ) ∈ D.κ v := by
        have h := hηD v hvD
        rwa [hηv] at h
      have hρval : (0 : ℤ) ∈ D'.κ v := by
        have h := hρD' v hw
        rwa [hρv] at h
      constructor
      · exact hρval.1.trans (WithBotTop.coe_le_coe.mpr (by norm_num))
      · exact hηval.2.trans (horder.upper_le v hvD)
    · rw [hτ w hwv]
      exact hρD' w hw
  · exact hτD'

/-- Optional lower support for two adapted neighbour-one insertions. -/
theorem adaptedCondition_lower_of_nonnegativeOrder_neighbours_one
    {n : ℕ} [NeZero n]
    {ξ η ρ : NonnegativeTorusHeight n} {v : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    (hξv : torusHeightAt ξ.1 v = 0)
    (hηv : torusHeightAt η.1 v = 2)
    (hρv : torusHeightAt ρ.1 v = 0)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hμ : AbsoluteAdaptedCondition D ξ ∨ AbsoluteAdaptedCondition D η)
    (hρD' : AbsoluteAdaptedCondition D' ρ) : AbsoluteAdaptedCondition D ξ := by
  rcases hμ with hξD | hηD
  · exact hξD
  · intro w hw
    by_cases hwv : w = v
    · subst w
      rw [hξv]
      have hvD' : v ∈ D'.boundary := by rwa [← horder.same_boundary]
      have hηval : (2 : ℤ) ∈ D.κ v := by
        have h := hηD v hw
        rwa [hηv] at h
      have hρval : (0 : ℤ) ∈ D'.κ v := by
        have h := hρD' v hvD'
        rwa [hρv] at h
      apply (nonneg_mem_κ_iff_endpoints D hw ⟨2, hηval⟩ (by norm_num)).mpr
      constructor
      · exact (horder.lower_le v hw).trans
          (((nonneg_mem_κ_iff_endpoints D' hvD' ⟨0, hρval⟩
            (by norm_num)).mp hρval).1)
      · exact (WithBotTop.coe_le_coe.mpr (show (0 : ℤ) ≤ 2 by norm_num)).trans hηval.2
    · rw [← hη w hwv]
      exact hηD w hw

/-- The complete adapted neighbour-one ordered local comparison. There are no
residual component-count or optional-support hypotheses: nested wiring and
ordered nonnegative intervals discharge them from the same old/new values. -/
def adaptedRaw_orderedCoupling_of_nonnegativeOrder_neighbours_one
    {n : ℕ} [NeZero n]
    {ξ η ρ τ : NonnegativeTorusHeight n} {v u : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    (hinsξ : ProfileInsertion ξ η v) (hinsρ : ProfileInsertion ρ τ v)
    (huv : (torusGraph n).Adj u v)
    (hξnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = 1)
    (hρnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ρ.1 w = 1)
    (hsource : ξ ≤ ρ)
    (hμ : AbsoluteAdaptedCondition D ξ ∨ AbsoluteAdaptedCondition D η)
    (hν : AbsoluteAdaptedCondition D' ρ ∨ AbsoluteAdaptedCondition D' τ) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ := by
  have hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v := ⟨u, huv⟩
  have hηv := insertion_new_value_eq_two hinsξ hξnbr hu0
  have hτv := insertion_new_value_eq_two hinsρ hρnbr hu0
  apply adaptedRaw_orderedCoupling_neighbours_one D D' horder hinsξ hinsρ huv
    hξnbr hρnbr hsource hμ hν
  · exact adaptedCondition_upper_of_nonnegativeOrder_neighbours_one D D' horder
      hηv hinsρ.old_zero hτv hinsρ.eq_of_ne hν
  · exact adaptedCondition_lower_of_nonnegativeOrder_neighbours_one D D' horder
      hinsξ.old_zero hηv hinsρ.old_zero hinsξ.eq_of_ne hμ


end
end SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.adaptedRaw_fiberKernel_of_twoPointClass
#print axioms SquareIce.TorusLimit.insertion_new_value_eq_two
#print axioms SquareIce.TorusLimit.adaptedRawLowerRatio_eq_insertionOldZeroMass
#print axioms SquareIce.TorusLimit.adaptedRawLowerRatio_target_le_source
#print axioms SquareIce.TorusLimit.adaptedRaw_orderedCoupling_neighbours_one
#print axioms SquareIce.TorusLimit.adaptedRaw_orderedCoupling_of_nonnegativeOrder_neighbours_one
