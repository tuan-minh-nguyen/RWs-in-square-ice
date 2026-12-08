import SquareIce.Probability.RaySpinkaCor43GenuineProbability
import SquareIce.Probability.RaySpinkaWalkHitting
import SquareIce.Probability.RaySpinkaProposition41StoppedApplicability
import SquareIce.Probability.RaySpinkaCertifiedEvenDomain
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# The sign estimate for a block of essential loops

We bound the chance that the levels in a specified block of successive
essential loops avoid multiples of six. The bound is uniform in the number
of signs preceding the block and in the initial height. The history-weighted
form applies the estimate on each of the domain histories used in the
proof of Ray--Spinka Corollary 4.2.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Classical

namespace SquareIce.RaySpinka

open GenuineExplorationLawM2 GenuineExplorationHistory Cor43GenuineProbability
open MaximalEvenDomain Proposition41StoppedApplicability

noncomputable section

private def splitSigns (l m k : ℕ) :
    (Fin (l + m + k) → Bool) ≃ (Fin l → Bool) × (Fin m → Bool) × (Fin k → Bool) :=
  (Fin.appendEquiv (l + m) k).symm.trans
    (((Fin.appendEquiv l m).symm.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

/-- The sign paths which avoid three-times integers for the `m` steps
following the first `l` steps. -/
def AvoidThreeZWindow (z : ℤ) (l m k : ℕ) : Set (Fin (l + m + k) → Bool) :=
  {w | let q := splitSigns l m k w
       q.2.1 ∈ AvoidThreeZEvent (z + walkEndpoint q.1) m}

noncomputable instance avoidThreeZWindowFintype (z : ℤ) (l m k : ℕ) :
    Fintype (AvoidThreeZWindow z l m k) := by
  classical
  exact Subtype.fintype _

private lemma card_avoidThreeZWindow_le (z : ℤ) (l m k : ℕ) :
    Fintype.card (AvoidThreeZWindow z l m k) ≤ 2 ^ l * (2 ^ k * 2) := by
  classical
  let e := splitSigns l m k
  let f (w : AvoidThreeZWindow z l m k) :
      Σ p : Fin l → Bool, (Fin k → Bool) × AvoidThreeZEvent (z + walkEndpoint p) m :=
    ⟨(e w.1).1, (e w.1).2.2, ⟨(e w.1).2.1, w.2⟩⟩
  let g (q : Σ p : Fin l → Bool, (Fin k → Bool) × AvoidThreeZEvent (z + walkEndpoint p) m) :=
    e.symm (q.1, q.2.2.1, q.2.1)
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact (e.symm_apply_apply x.1).symm.trans ((congrArg g h).trans (e.symm_apply_apply y.1))
  refine (Fintype.card_le_of_injective f hf).trans ?_
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _p : Fin l → Bool, 2 ^ k * 2 := by
      apply Finset.sum_le_sum
      intro p _
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      exact Nat.mul_le_mul_left _ (card_avoidThreeZEvent_le_two (z + walkEndpoint p) m)
    _ = _ := by simp [Fintype.card_fin, Fintype.card_bool]

/-- The probability bound for one specified block does not depend on the
lengths of the preceding and following parts of the walk. -/
theorem uniformWalkLaw_avoidThreeZWindow_le (z : ℤ) (l m k : ℕ) :
    ((uniformWalkLaw (l + m + k)).toOuterMeasure (AvoidThreeZWindow z l m k)).toReal ≤
      2 / (2 ^ m : ℝ) := by
  rw [uniformWalkLaw, PMF.toOuterMeasure_uniformOfFintype_apply]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  push_cast
  calc
    _ ≤ (2 ^ l * (2 ^ k * 2) : ℝ) / 2 ^ (l + m + k) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast card_avoidThreeZWindow_le z l m k
    _ = _ := by
      rw [pow_add, pow_add]
      field_simp


private lemma avoidsThreeZFrom_iff_positions (z : ℤ) (L : List Bool) :
    AvoidsThreeZFrom z L ↔
      ∀ j < L.length, essentialWalkPosition z (L.take (j + 1)) % 3 ≠ 0 := by
  induction L generalizing z with
  | nil => simp [AvoidsThreeZFrom]
  | cons b L ih =>
      rw [AvoidsThreeZFrom, ih]
      constructor
      · rintro ⟨h0, hs⟩ j hj
        cases j with
        | zero => simpa [essentialWalkPosition] using h0
        | succ j =>
            have hj' : j < L.length := by simpa using hj
            simpa [essentialWalkPosition, List.take_succ_cons, add_assoc] using hs j hj'
      · intro h
        refine ⟨?_, fun j hj => ?_⟩
        · simpa [essentialWalkPosition] using h 0 (by simp)
        · have hj' : j + 1 < (b :: L).length := by simpa using hj
          simpa [essentialWalkPosition, List.take_succ_cons, add_assoc] using h (j + 1) hj'

private lemma walkEndpoint_eq_ofFn_displacement {n : ℕ} (w : Fin n → Bool) :
    walkEndpoint w = Cor43.listWalkDisplacement (List.ofFn w) := by
  have hw : Cor43.essentialWalkChoices (List.ofFn w) n = w := by
    funext i
    simp [Cor43.essentialWalkChoices]
  have ht : (List.ofFn w).take n = List.ofFn w := List.take_of_length_le (by simp)
  simpa only [hw, ht] using Cor43.walkEndpoint_essentialWalkChoices (List.ofFn w) n (by simp)

private theorem avoidThreeZWindow_iff_positions (z : ℤ) (l m k : ℕ)
    (w : Fin (l + m + k) → Bool) :
    w ∈ AvoidThreeZWindow z l m k ↔
      ∀ j < m, essentialWalkPosition z ((List.ofFn w).take (l + j + 1)) % 3 ≠ 0 := by
  let t := splitSigns l m k w
  have ha : Fin.append (Fin.append t.1 t.2.1) t.2.2 = w :=
    (splitSigns l m k).symm_apply_apply w
  have hw : List.ofFn w = (List.ofFn t.1 ++ List.ofFn t.2.1) ++ List.ofFn t.2.2 := by
    rw [← ha, List.ofFn_fin_append, List.ofFn_fin_append]
  change AvoidsThreeZFrom (z + walkEndpoint t.1) (List.ofFn t.2.1) ↔ _
  rw [avoidsThreeZFrom_iff_positions, List.length_ofFn]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have htake : (List.ofFn w).take (l + j + 1) =
      List.ofFn t.1 ++ (List.ofFn t.2.1).take (j + 1) := by
    rw [hw, List.take_append_of_le_length (by simp; omega)]
    rw [show l + j + 1 = (List.ofFn t.1).length + (j + 1) by simp [Nat.add_assoc],
      List.take_length_add_append]
  rw [htake, walkEndpoint_eq_ofFn_displacement]
  simp [essentialWalkPosition, Cor43.listWalkDisplacement, add_assoc]

/-- On a genuine surviving trace, avoiding three-times integers in the
sign walk on a block is precisely avoiding multiples of six in the
heights of those essential loops. -/
theorem stageSignWindow_avoidThreeZ_iff {v : ℤ × ℤ} (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (l m k : ℕ)
    (h : SurvivingExtension γ a H hH (l + m + k)) :
    (fun i : Fin (l + m + k) => stageSignAt γ a H hH (l + m + k) h i.1) ∈
      AvoidThreeZWindow (H / 2) l m k ↔
    ∀ (j : ℕ) (hj : j < m),
      ((genuineEssentialTrace (l + m + k) (interiorRoot γ a H hH h.1)).get
        ⟨l + j, by rw [h.2]; omega⟩).height % 6 ≠ 0 := by
  let n := l + m + k
  let parent := interiorRoot γ a H hH h.1
  let L := genuineEssentialTrace n parent
  have hL : L.length = n := h.2
  let signs (i : Fin n) := stageSignAt γ a H hH n h i.1
  have hs : List.ofFn signs = stageSigns γ a H hH n h.1 := by
    apply List.ext_getElem
    · simp [n, h.2]
    · intro i _ hi
      simp [signs, stageSignAt, List.getElem?_eq_getElem hi]
  rw [avoidThreeZWindow_iff_positions]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have hi : l + j < L.length := by rw [hL]; dsimp [n]; omega
  have ht := Cor43.traceHeight_eq_parent_add_displacement
    (genuineEssentialTrace_isChain n parent) (l + j + 1) (by omega : l + j + 1 ≤ L.length)
  change ((parent :: L)[l + j + 1]?.map EssentialLoopDatum.height) =
    some (H + 2 * Cor43.listWalkDisplacement ((stageSigns γ a H hH n h.1).take (l + j + 1))) at ht
  rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at ht
  change essentialWalkPosition (H / 2) ((List.ofFn signs).take (l + j + 1)) % 3 ≠ 0 ↔
    (L.get ⟨l + j, hi⟩).height % 6 ≠ 0
  rw [hs, List.get_eq_getElem, ht]
  unfold essentialWalkPosition Cor43.listWalkDisplacement
  omega

/-- The same window bound holds after weighting by the retained geometry of
the actual surviving interior law. The history and the interval of signs can
therefore be handled in separate finite averages. -/
theorem survivingUniformLaw_history_mul_avoidThreeZWindow_le
    {v : ℤ × ℤ} (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (z : ℤ) (l m k : ℕ)
    (hgeom : StoppedHistoryGeometry γ a ha H hH (l + m + k))
    [Fintype (SurvivingExtension γ a H hH (l + m + k))]
    [Nonempty (SurvivingExtension γ a H hH (l + m + k))]
    (G : EssentialHistory B → ℝ) (hG : ∀ D, 0 ≤ G D) :
    Coupling.expect (survivingUniformLaw γ a H hH (l + m + k))
        (fun h => G (stageHistory B γ a H hH (l + m + k) h.1) *
          if (fun i : Fin (l + m + k) => stageSignAt γ a H hH (l + m + k) h i.1) ∈
            AvoidThreeZWindow z l m k then 1 else 0) ≤
      Coupling.expect (survivingUniformLaw γ a H hH (l + m + k))
        (fun h => G (stageHistory B γ a H hH (l + m + k) h.1)) * (2 / (2 ^ m : ℝ)) := by
  classical
  let n := l + m + k
  let μ := survivingUniformLaw γ a H hH n
  let weight (h : SurvivingExtension γ a H hH n) :=
    G (stageHistory B γ a H hH n h.1)
  let signs (h : SurvivingExtension γ a H hH n) (i : Fin n) :=
    stageSignAt γ a H hH n h i.1
  let T := Finset.univ.filter (fun t : Fin n → Bool => t ∈ AvoidThreeZWindow z l m k)
  have hmem (w : Fin n → Bool) : w ∈ T ↔ w ∈ AvoidThreeZWindow z l m k := by simp [T]
  have hcard : T.card = Fintype.card (AvoidThreeZWindow z l m k) :=
    (Fintype.card_ofFinset T hmem).symm.trans
      (@Fintype.card_congr _ _ (Fintype.ofFinset T hmem) _ (Equiv.refl _))
  have hmass : (T.card : ℝ) * (1 / 2 : ℝ) ^ n =
      ((uniformWalkLaw n).toOuterMeasure (AvoidThreeZWindow z l m k)).toReal := by
    rw [hcard, uniformWalkLaw, PMF.toOuterMeasure_uniformOfFintype_apply]
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, div_pow, one_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_eq_mul_inv, one_mul, div_eq_mul_inv]
    simp
  change Coupling.expect μ (fun h => weight h *
    if signs h ∈ AvoidThreeZWindow z l m k then 1 else 0) ≤
    Coupling.expect μ weight * (2 / (2 ^ m : ℝ))
  rw [expect_ite_eq_sum_signCylinder μ weight signs (fun t => t ∈ AvoidThreeZWindow z l m k)]
  change (∑ t ∈ T, Coupling.expect μ
    (fun h => weight h * if ∀ i : Fin n, signs h i = t i then 1 else 0)) ≤ _
  simp_rw [show ∀ t : Fin n → Bool, Coupling.expect μ
    (fun h => weight h * if ∀ i : Fin n, signs h i = t i then 1 else 0) =
      Coupling.expect μ weight * (1 / 2 : ℝ) ^ n from
    survivingUniformLaw_history_mul_signCylinder B γ a ha H hH n hgeom G]
  calc
    _ = Coupling.expect μ weight * ((T.card : ℝ) * (1 / 2 : ℝ) ^ n) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [hmass]
      exact mul_le_mul_of_nonneg_left (uniformWalkLaw_avoidThreeZWindow_le z l m k)
        (Finset.sum_nonneg fun h _ => mul_nonneg ENNReal.toReal_nonneg (hG _))


/-- The domain lies inside the observation cap and the protected vertices
belong to its strict interior. -/
def DomainProtects (inner outer D : Finset (ℤ × ℤ)) : Prop :=
  inner ⊆ D ∧ D ⊆ outer ∧ Disjoint inner (bd D)

private lemma domainProtects_of_between {inner outer D₁ D₂ D₃ : Finset (ℤ × ℤ)}
    (h₁ : DomainProtects inner outer D₁) (h₃ : DomainProtects inner outer D₃)
    (h₂₁ : D₂ ⊆ D₁) (h₃₂ : D₃ ⊆ D₂) : DomainProtects inner outer D₂ := by
  refine ⟨h₃.1.trans h₃₂, h₂₁.trans h₁.2.1, Finset.disjoint_left.mpr ?_⟩
  intro v hv hbd
  rcases query_preserves_interior h₃₂ hbd with hc | hc
  · exact hc (h₃.1 hv)
  · exact Finset.disjoint_left.mp h₃.2.2 hv hc

/-- The source count of essential loops contained in an annulus is bounded by
the count of their domains protecting the inner set inside the outer box. -/
theorem annulusContainedCount_le_domainProtectsCount {v : ℤ × ℤ} {h : ℤ × ℤ → ℤ}
    (inner outer : Finset (ℤ × ℤ)) (L : List (EssentialLoopDatum h v)) :
    annulusContainedCount inner outer L ≤ L.countP fun γ =>
      decide (DomainProtects inner outer γ.certificate.enclosed) := by
  unfold annulusContainedCount
  apply countP_le_countP_of_imp
  intro γ hγ
  refine ⟨hγ.1, hγ.2.1, Finset.disjoint_left.mpr ?_⟩
  intro z hz hzbd
  exact (hγ.2.2 z (bd_enclosed_subset_circuit γ.certificate hzbd)).2 hz

/-- Protected domains in a nested exploration occupy consecutive indices.
Consequently a count of at least `m` such domains supplies a block of
`m` consecutive signs to which the avoidance estimate applies. -/
theorem exists_domainProtects_window
    (inner outer : Finset (ℤ × ℤ)) (D : ℕ → Finset (ℤ × ℤ)) (n m : ℕ)
    (hchain : ∀ ⦃i j⦄, i ≤ j → j < n → D j ⊆ D i)
    (hcount : m ≤ ((Finset.range n).filter fun i => DomainProtects inner outer (D i)).card) :
    ∃ l : ℕ, l + m ≤ n ∧ ∀ j < m, DomainProtects inner outer (D (l + j)) := by
  classical
  by_cases hm : m = 0
  · subst m
    exact ⟨0, by omega, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  let T := (Finset.range n).filter fun i => DomainProtects inner outer (D i)
  have hne : T.Nonempty := Finset.card_pos.mp ((Nat.pos_of_ne_zero hm).trans_le hcount)
  let i := T.min' hne
  let k := T.max' hne
  have hi : i ∈ T := Finset.min'_mem _ _
  have hk : k ∈ T := Finset.max'_mem _ _
  have hkn : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  have hT : T ⊆ Finset.Icc i k := fun j hj =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le T j hj, Finset.le_max' T j hj⟩
  have hlen := hcount.trans (Finset.card_le_card hT)
  rw [Nat.card_Icc] at hlen
  have hpositive : 0 < m := Nat.pos_of_ne_zero hm
  refine ⟨i, by omega, fun j hj => ?_⟩
  apply domainProtects_of_between (D₁ := D i) (D₃ := D k)
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2
  · exact hchain (Nat.le_add_right _ _) (by omega)
  · exact hchain (by omega) hkn


private lemma nestedDomainChain_pairwise {V : Type*} {L : List (Finset V)}
    (h : NestedDomainChain L) : L.Pairwise (fun A B => B ⊆ A) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons _ _ ih => exact List.pairwise_cons.mpr ⟨h.1, ih h.2⟩

/-- The literal count of contained loops supplies a contiguous block of
protected domains in a nested essential trace. -/
theorem exists_domainProtects_window_of_annulusContainedCount
    {v : ℤ × ℤ} {h : ℤ × ℤ → ℤ} (L : List (EssentialLoopDatum h v))
    (hchain : NestedDomainChain (essentialDomains L))
    (inner outer : Finset (ℤ × ℤ)) (m : ℕ)
    (hcount : m ≤ annulusContainedCount inner outer L) :
    ∃ l : ℕ, ∃ hl : l + m ≤ L.length, ∀ (j : ℕ) (hj : j < m),
      DomainProtects inner outer (L.get ⟨l + j, by omega⟩).certificate.enclosed := by
  classical
  let D (i : ℕ) := (essentialDomains L)[i]?.getD ∅
  have hD {i : ℕ} (hi : i < L.length) : D i = L[i].certificate.enclosed := by
    simp [D, essentialDomains, List.getElem?_eq_getElem hi]
  have hDchain ⦃i j : ℕ⦄ (hij : i ≤ j) (hjn : j < L.length) : D j ⊆ D i := by
    rcases hij.eq_or_lt with rfl | hij'
    · exact Finset.Subset.rfl
    · have hp := List.pairwise_iff_getElem.mp (nestedDomainChain_pairwise hchain) i j
        (by simpa [essentialDomains] using (hij'.trans hjn))
        (by simpa [essentialDomains] using hjn) hij'
      simpa [hD hjn, hD (hij'.trans hjn), essentialDomains] using hp
  have hmap : (List.finRange L.length).map (fun i => L[i.1]) = L := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_getElem
  have hrange : (List.finRange L.length).map Fin.val = List.range L.length := by
    apply List.ext_getElem <;> simp
  have hlist :
      L.countP (fun γ => decide (DomainProtects inner outer γ.certificate.enclosed)) =
        (List.range L.length).countP (fun i => decide (DomainProtects inner outer (D i))) := by
    rw [← hrange, List.countP_map]
    calc
      _ = ((List.finRange L.length).map (fun i => L[i.1])).countP
          (fun γ => decide (DomainProtects inner outer γ.certificate.enclosed)) :=
        congrArg (fun T : List (EssentialLoopDatum h v) =>
          T.countP (fun γ => decide (DomainProtects inner outer γ.certificate.enclosed))) hmap.symm
      _ = _ := by
        rw [List.countP_map]
        apply List.countP_congr
        intro i _
        simp only [Function.comp_apply, hD i.2]
  have hfin : (List.range L.length).toFinset = Finset.range L.length := by
    ext i
    simp
  have hcard := (List.nodup_range (n := L.length)).card_eq_countP
    (P := fun i => DomainProtects inner outer (D i))
  rw [hfin] at hcard
  have hm := hcount.trans (annulusContainedCount_le_domainProtectsCount inner outer L)
  rw [hlist, ← hcard] at hm
  obtain ⟨l, hl, hw⟩ := exists_domainProtects_window inner outer D L.length m hDchain hm
  refine ⟨l, hl, fun j hj => ?_⟩
  have hi : l + j < L.length := by omega
  rw [List.get_eq_getElem, ← hD hi]
  exact hw j hj

private def protectedWindowStart (inner outer : Finset (ℤ × ℤ)) (n m : ℕ)
    (D : List (Finset (ℤ × ℤ))) : Option ℕ :=
  if h : ∃ l, l + m ≤ n ∧ ∀ j < m, DomainProtects inner outer (D[l + j]?.getD ∅)
  then some (Nat.find h) else none

private lemma protectedWindowStart_spec {inner outer : Finset (ℤ × ℤ)} {n m l : ℕ}
    {D : List (Finset (ℤ × ℤ))}
    (h : protectedWindowStart inner outer n m D = some l) :
    l + m ≤ n ∧ ∀ j < m, DomainProtects inner outer (D[l + j]?.getD ∅) := by
  unfold protectedWindowStart at h
  split at h
  · rename_i hw
    cases h
    exact Nat.find_spec hw
  · contradiction

/-- On a surviving history with at least `m` contained essential loops, the
probability of finding no protected loop whose height is a multiple of six
is at most `2 / 2^m`. The starting index of the block depends only on the
enclosed domains. -/
theorem survivingUniformLaw_probability_noProtectedMultipleOfSix_le
    {v : ℤ × ℤ} (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (ha : a.1 ∈ γ.circuit) (H : ℤ) (hH : H % 2 = 0) (n m : ℕ)
    (hgeom : StoppedHistoryGeometry γ a ha H hH n)
    [Fintype (SurvivingExtension γ a H hH n)]
    [Nonempty (SurvivingExtension γ a H hH n)]
    (inner outer : Finset (ℤ × ℤ)) :
    let L := fun h : SurvivingExtension γ a H hH n =>
      genuineEssentialTrace n (interiorRoot γ a H hH h.1)
    Coupling.probability (survivingUniformLaw γ a H hH n)
        {h | m ≤ annulusContainedCount inner outer (L h) ∧
          ∀ δ ∈ L h, DomainProtects inner outer δ.certificate.enclosed → δ.height % 6 ≠ 0} ≤
      2 / (2 ^ m : ℝ) := by
  classical
  dsimp only
  let L (h : SurvivingExtension γ a H hH n) :=
    genuineEssentialTrace n (interiorRoot γ a H hH h.1)
  let μ := survivingUniformLaw γ a H hH n
  let start (h : SurvivingExtension γ a H hH n) :=
    protectedWindowStart inner outer n m (essentialDomains (L h))
  let bad : Set (SurvivingExtension γ a H hH n) :=
    {h | ∀ δ ∈ L h, DomainProtects inner outer δ.certificate.enclosed → δ.height % 6 ≠ 0}
  let A (l : ℕ) : Set (SurvivingExtension γ a H hH n) := {h | start h = some l}
  let U : Set (SurvivingExtension γ a H hH n) := {h | (start h).isSome}
  have hsome (h : SurvivingExtension γ a H hH n) (hc : m ≤ annulusContainedCount inner outer (L h)) :
      h ∈ U := by
    obtain ⟨l, hl, hw⟩ := exists_domainProtects_window_of_annulusContainedCount (L h)
      (genuineDomainTrace_nested n _) inner outer m hc
    have hex : ∃ l, l + m ≤ n ∧ ∀ j < m,
        DomainProtects inner outer ((essentialDomains (L h))[l + j]?.getD ∅) := by
      refine ⟨l, h.2 ▸ hl, fun j hj => ?_⟩
      have hi : l + j < (L h).length := by omega
      simpa [essentialDomains, List.getElem?_eq_getElem hi] using hw j hj
    change (protectedWindowStart inner outer n m (essentialDomains (L h))).isSome
    simp [protectedWindowStart, hex]
  have hvalid (h : SurvivingExtension γ a H hH n) {l : ℕ} (hl : h ∈ A l) :
      l + m ≤ n ∧ ∀ j < m,
        DomainProtects inner outer ((essentialDomains (L h))[l + j]?.getD ∅) :=
    protectedWindowStart_spec hl
  have hpartition (h : SurvivingExtension γ a H hH n) : h ∈ U ↔ ∃ l ≤ n, h ∈ A l := by
    constructor
    · intro hu
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hu
      exact ⟨l, by have := (hvalid h hl).1; omega, hl⟩
    · rintro ⟨l, _, hl⟩
      change (start h).isSome
      exact Option.isSome_iff_exists.mpr ⟨l, hl⟩
  have hdisjoint (h : SurvivingExtension γ a H hH n) (i j : ℕ)
      (hne : i ≠ j) (hi : h ∈ A i) (hj : h ∈ A j) : False :=
    hne (Option.some.inj (hi.symm.trans hj))
  have hsplit := UnconditionedStoppedReturn.probability_eq_sum_of_bounded_partition μ A U n
    hpartition hdisjoint
  have hsplitBad :=
    UnconditionedStoppedReturn.probability_eq_sum_of_bounded_partition μ
      (fun l => A l ∩ bad) (U ∩ bad) n
      (fun h => by
        constructor
        · rintro ⟨hu, hb⟩
          obtain ⟨l, hl, ha⟩ := (hpartition h).mp hu
          exact ⟨l, hl, ha, hb⟩
        · rintro ⟨l, hl, ha, hb⟩
          exact ⟨(hpartition h).mpr ⟨l, hl, ha⟩, hb⟩)
      (fun h i j hn hi hj => hdisjoint h i j hn hi.1 hj.1)
  have hbound (l : ℕ) :
      Coupling.probability μ (A l ∩ bad) ≤ Coupling.probability μ (A l) * (2 / (2 ^ m : ℝ)) := by
    by_cases hl : l + m ≤ n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
      let G (D : EssentialHistory outer) : ℝ :=
        if protectedWindowStart inner outer (l + m + k) m D.domains = some l then 1 else 0
      let W (h : SurvivingExtension γ a H hH (l + m + k)) : Prop :=
        (fun i : Fin (l + m + k) => stageSignAt γ a H hH (l + m + k) h i.1) ∈
          AvoidThreeZWindow (H / 2) l m k
      have hW (h : SurvivingExtension γ a H hH (l + m + k)) (hh : h ∈ A l ∩ bad) : W h := by
        apply (stageSignWindow_avoidThreeZ_iff γ a H hH l m k h).mpr
        intro j hj
        have hi : l + j < (L h).length := by rw [h.2]; omega
        have hp := (hvalid h hh.1).2 j hj
        exact hh.2 ((L h).get ⟨l + j, hi⟩) (List.get_mem _ _)
          (by simpa [essentialDomains, List.getElem?_eq_getElem hi] using hp)
      have hG (h : SurvivingExtension γ a H hH (l + m + k)) :
          G (stageHistory outer γ a H hH (l + m + k) h.1) =
            if h ∈ A l then 1 else 0 := rfl
      calc
        _ ≤ Coupling.expect μ (fun h => G (stageHistory outer γ a H hH (l + m + k) h.1) *
            if W h then 1 else 0) := by
              apply Finset.sum_le_sum
              intro h _
              simp only [hG]
              by_cases hh : h ∈ A l ∩ bad
              · have ha := hh.1
                simp [Set.indicator_of_mem hh, ha, hW h hh]
              · simp only [Set.indicator_of_notMem hh]
                positivity
        _ ≤ Coupling.expect μ (fun h => G (stageHistory outer γ a H hH (l + m + k) h.1)) *
            (2 / (2 ^ m : ℝ)) :=
          survivingUniformLaw_history_mul_avoidThreeZWindow_le outer γ a ha H hH (H / 2)
            l m k hgeom G (fun _ => by dsimp [G]; positivity)
        _ = _ := by
          congr 1
          apply Finset.sum_congr rfl
          intro h _
          simp only [hG]
          by_cases hh : h ∈ A l <;> simp [hh]
    · have he : A l = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun h hh => hl (hvalid h hh).1)
      simp [he, Coupling.probability]
  calc
    _ ≤ Coupling.probability μ (U ∩ bad) :=
      Coupling.probability_mono (fun h hh => ⟨hsome h hh.1, hh.2⟩)
    _ ≤ Coupling.probability μ U * (2 / (2 ^ m : ℝ)) := by
      rw [hsplitBad, hsplit, Finset.sum_mul]
      exact Finset.sum_le_sum fun l _ => hbound l
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (Coupling.probability_le_one μ U)

end

end SquareIce.RaySpinka
