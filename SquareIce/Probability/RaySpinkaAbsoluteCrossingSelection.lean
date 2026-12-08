import SquareIce.Probability.RaySpinkaPlanarFKG
import SquareIce.Probability.RaySpinkaSymmetricQuadRSW

/-!
# FKG selection and gluing for absolute-height crossings

Formalizes two finite steps in DCHLRR's RSW Theorem 1.4 proof
(arXiv:1911.00092v2, Section 3.1, (3.1) and the square-root trick before
(3.4)). Events are genuine `Crossing` events on the normalized finite planar
absolute-height law. No Bernoulli law, independence, duality, or postulated
crossing bound is used.

For increasing events we prove `P(∩ A_i) ≥ ∏ P(A_i)` and
`P((∪ A_i)ᶜ) ≥ ∏ P(A_iᶜ)`. The latter gives finite square-root selection.
A path-level arc decomposition transports an actual crossing to a member of an
arbitrary cover of its starting arc.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka

namespace SquareIce.RaySpinka.AbsoluteCrossingSelection

open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW

noncomputable section

/-- The real indicator of an event, with classical decidability. -/
def eventIndicator {α : Type*} (A : Set α) : α → ℝ := by
  classical
  exact fun x => if x ∈ A then 1 else 0

@[simp] lemma eventIndicator_of_mem {α : Type*} {A : Set α} {x : α}
    (hx : x ∈ A) : eventIndicator A x = 1 := by
  simp [eventIndicator, hx]

@[simp] lemma eventIndicator_of_not_mem {α : Type*} {A : Set α} {x : α}
    (hx : x ∉ A) : eventIndicator A x = 0 := by
  simp [eventIndicator, hx]

@[simp] lemma eventIndicator_mul {α : Type*} (A B : Set α) (x : α) :
    eventIndicator A x * eventIndicator B x = eventIndicator (A ∩ B) x := by
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
    simp [eventIndicator, hxA, hxB]

@[simp] lemma eventIndicator_preimage {α β : Type*} (f : α → β)
    (A : Set β) (x : α) : eventIndicator (f ⁻¹' A) x = eventIndicator A (f x) := by
  by_cases hx : f x ∈ A <;> simp [eventIndicator, hx]

/-- Monotonicity of an event, on any ordered configuration space. -/
def IncreasingEvent {α : Type*} [Preorder α] (A : Set α) : Prop :=
  ∀ ⦃x y : α⦄, x ≤ y → x ∈ A → y ∈ A

lemma monotone_eventIndicator {α : Type*} [Preorder α] {A : Set α}
    (hA : IncreasingEvent A) : Monotone (eventIndicator A) := by
  classical
  intro x y hxy
  by_cases hx : x ∈ A
  · have hy : y ∈ A := hA hxy hx
    simp [hx, hy]
  · simp only [eventIndicator, hx, ↓reduceIte]
    split <;> norm_num

/-- Normalized weighted probability on a finite discrete configuration space. -/
noncomputable def weightedProbability {α : Type*} [Fintype α]
    (w : α → ℝ) (A : Set α) : ℝ :=
  (∑ x, w x * eventIndicator A x) / ∑ x, w x

lemma weightedProbability_nonneg {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hZ : 0 < ∑ x, w x) (A : Set α) :
    0 ≤ weightedProbability w A := by
  apply div_nonneg _ hZ.le
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (hw x) (by
    unfold eventIndicator
    split <;> norm_num)

lemma weightedProbability_le_one {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hZ : 0 < ∑ x, w x) (A : Set α) :
    weightedProbability w A ≤ 1 := by
  apply (div_le_one hZ).2
  apply Finset.sum_le_sum
  intro x _
  calc
    w x * eventIndicator A x ≤ w x * 1 := by
      apply mul_le_mul_of_nonneg_left _ (hw x)
      unfold eventIndicator
      split <;> norm_num
    _ = w x := mul_one _

lemma weightedProbability_univ {α : Type*} [Fintype α] (w : α → ℝ)
    (hZ : 0 < ∑ x, w x) : weightedProbability w Set.univ = 1 := by
  simp [weightedProbability, eventIndicator, ne_of_gt hZ]

@[simp] lemma weightedProbability_empty {α : Type*} [Fintype α] (w : α → ℝ) :
    weightedProbability w ∅ = 0 := by
  simp [weightedProbability, eventIndicator]

lemma weightedProbability_compl {α : Type*} [Fintype α] (w : α → ℝ)
    (hZ : 0 < ∑ x, w x) (A : Set α) :
    weightedProbability w Aᶜ = 1 - weightedProbability w A := by
  unfold weightedProbability
  have hsum : (∑ x, w x * eventIndicator Aᶜ x) =
      (∑ x, w x) - ∑ x, w x * eventIndicator A x := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hsum, sub_div, div_self (ne_of_gt hZ)]

lemma weightedProbability_union_add_inter {α : Type*} [Fintype α]
    (w : α → ℝ) (A B : Set α) :
    weightedProbability w (A ∪ B) + weightedProbability w (A ∩ B) =
      weightedProbability w A + weightedProbability w B := by
  have hsum : (∑ x, w x * eventIndicator (A ∪ B) x) +
      (∑ x, w x * eventIndicator (A ∩ B) x) =
      (∑ x, w x * eventIndicator A x) + ∑ x, w x * eventIndicator B x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
      simp [hxA, hxB]
  unfold weightedProbability
  rw [← add_div, ← add_div, hsum]

/-- Two-event complement form of FKG, with no independence assumption. -/
lemma weightedProbability_compl_mul_le_compl_inter {α : Type*} [Fintype α]
    (w : α → ℝ) (hZ : 0 < ∑ x, w x) (A B : Set α)
    (hfkg : weightedProbability w A * weightedProbability w B ≤
      weightedProbability w (A ∩ B)) :
    weightedProbability w Aᶜ * weightedProbability w Bᶜ ≤
      weightedProbability w (Aᶜ ∩ Bᶜ) := by
  have hA := weightedProbability_compl w hZ A
  have hB := weightedProbability_compl w hZ B
  have hU := weightedProbability_union_add_inter w A B
  have hcompl : Aᶜ ∩ Bᶜ = (A ∪ B)ᶜ := by ext x; simp
  rw [hcompl]
  simp only [weightedProbability_compl w hZ]
  nlinarith

/-- Union and intersection of a finite family. -/
def finiteUnion {ι α : Type*} (s : Finset ι) (A : ι → Set α) : Set α :=
  {x | ∃ i ∈ s, x ∈ A i}

def finiteInter {ι α : Type*} (s : Finset ι) (A : ι → Set α) : Set α :=
  {x | ∀ i ∈ s, x ∈ A i}

@[simp] lemma finiteUnion_empty {ι α : Type*} (A : ι → Set α) :
    finiteUnion ∅ A = ∅ := by ext x; simp [finiteUnion]

@[simp] lemma finiteInter_empty {ι α : Type*} (A : ι → Set α) :
    finiteInter ∅ A = Set.univ := by ext x; simp [finiteInter]

lemma finiteUnion_insert {ι α : Type*} [DecidableEq ι] {a : ι} {s : Finset ι}
    (A : ι → Set α) :
    finiteUnion (insert a s) A = A a ∪ finiteUnion s A := by
  ext x
  simp only [finiteUnion, Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_union]
  constructor
  · rintro ⟨i, hi | hi, hx⟩
    · subst i; exact Or.inl hx
    · exact Or.inr ⟨i, hi, hx⟩
  · rintro (hx | ⟨i, hi, hx⟩)
    · exact ⟨a, Or.inl rfl, hx⟩
    · exact ⟨i, Or.inr hi, hx⟩

lemma finiteInter_insert {ι α : Type*} [DecidableEq ι] {a : ι} {s : Finset ι}
    (A : ι → Set α) :
    finiteInter (insert a s) A = A a ∩ finiteInter s A := by
  ext x
  simp only [finiteInter, Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨h a (Or.inl rfl), fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨ha, hs⟩ i (rfl | hi)
    · exact ha
    · exact hs i hi

lemma increasing_finiteUnion {ι α : Type*} [Preorder α] (s : Finset ι)
    (A : ι → Set α) (hA : ∀ i ∈ s, IncreasingEvent (A i)) :
    IncreasingEvent (finiteUnion s A) := by
  intro x y hxy hx
  obtain ⟨i, hi, hxi⟩ := hx
  exact ⟨i, hi, hA i hi hxy hxi⟩

lemma increasing_finiteInter {ι α : Type*} [Preorder α] (s : Finset ι)
    (A : ι → Set α) (hA : ∀ i ∈ s, IncreasingEvent (A i)) :
    IncreasingEvent (finiteInter s A) := by
  intro x y hxy hx i hi
  exact hA i hi hxy (hx i hi)

/-- Iterated FKG for intersections of increasing events. -/
lemma weightedProbability_prod_le_inter {ι α : Type*} [Preorder α] [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hZ : 0 < ∑ x, w x)
    (hFKG : ∀ {A B : Set α}, IncreasingEvent A → IncreasingEvent B →
      weightedProbability w A * weightedProbability w B ≤
        weightedProbability w (A ∩ B))
    (s : Finset ι) (A : ι → Set α)
    (hA : ∀ i ∈ s, IncreasingEvent (A i)) :
    (∏ i ∈ s, weightedProbability w (A i)) ≤
      weightedProbability w (finiteInter s A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedProbability_univ w hZ]
  | @insert a s ha ih =>
      have hAs : ∀ i ∈ s, IncreasingEvent (A i) :=
        fun i hi => hA i (Finset.mem_insert_of_mem hi)
      have hprod := ih hAs
      have hstep := hFKG (hA a (Finset.mem_insert_self a s))
        (increasing_finiteInter s A hAs)
      rw [finiteInter_insert, Finset.prod_insert ha]
      calc
        weightedProbability w (A a) * ∏ i ∈ s, weightedProbability w (A i) ≤
            weightedProbability w (A a) * weightedProbability w (finiteInter s A) :=
          mul_le_mul_of_nonneg_left hprod (weightedProbability_nonneg w hw hZ _)
        _ ≤ weightedProbability w (A a ∩ finiteInter s A) := hstep

/-- Iterated FKG in the complement form used by the square-root trick. -/
lemma weightedProbability_prod_compl_le_compl_union {ι α : Type*}
    [Preorder α] [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hZ : 0 < ∑ x, w x)
    (hFKG : ∀ {A B : Set α}, IncreasingEvent A → IncreasingEvent B →
      weightedProbability w A * weightedProbability w B ≤
        weightedProbability w (A ∩ B))
    (s : Finset ι) (A : ι → Set α)
    (hA : ∀ i ∈ s, IncreasingEvent (A i)) :
    (∏ i ∈ s, weightedProbability w (A i)ᶜ) ≤
      weightedProbability w (finiteUnion s A)ᶜ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedProbability_univ w hZ]
  | @insert a s ha ih =>
      have hAs : ∀ i ∈ s, IncreasingEvent (A i) :=
        fun i hi => hA i (Finset.mem_insert_of_mem hi)
      have hprod := ih hAs
      have hstep := weightedProbability_compl_mul_le_compl_inter w hZ
        (A a) (finiteUnion s A)
        (hFKG (hA a (Finset.mem_insert_self a s))
          (increasing_finiteUnion s A hAs))
      rw [finiteUnion_insert, Finset.prod_insert ha]
      have hcompl : (A a ∪ finiteUnion s A)ᶜ = (A a)ᶜ ∩ (finiteUnion s A)ᶜ := by
        ext x; simp
      rw [hcompl]
      calc
        weightedProbability w (A a)ᶜ * ∏ i ∈ s, weightedProbability w (A i)ᶜ ≤
            weightedProbability w (A a)ᶜ * weightedProbability w (finiteUnion s A)ᶜ :=
          mul_le_mul_of_nonneg_left hprod (weightedProbability_nonneg w hw hZ _)
        _ ≤ weightedProbability w ((A a)ᶜ ∩ (finiteUnion s A)ᶜ) := hstep

/-- Exact powered form of DCHLRR's finite square-root selection bound. -/
lemma exists_one_sub_pow_le_one_sub_weightedProbability_iUnion {ι α : Type*}
    [Preorder α] [Fintype α] [Fintype ι] [Nonempty ι]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hZ : 0 < ∑ x, w x)
    (hFKG : ∀ {A B : Set α}, IncreasingEvent A → IncreasingEvent B →
      weightedProbability w A * weightedProbability w B ≤
        weightedProbability w (A ∩ B))
    (A : ι → Set α) (hA : ∀ i, IncreasingEvent (A i)) :
    ∃ i, (1 - weightedProbability w (A i)) ^ Fintype.card ι ≤
      1 - weightedProbability w (⋃ i, A i) := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => weightedProbability w (A j)) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  have hbase : 0 ≤ 1 - weightedProbability w (A i) :=
    sub_nonneg.mpr (weightedProbability_le_one w hw hZ _)
  have hfactor (j : ι) : 1 - weightedProbability w (A i) ≤
      weightedProbability w (A j)ᶜ := by
    rw [weightedProbability_compl w hZ]
    exact sub_le_sub_left (hi j (Finset.mem_univ j)) 1
  have hprod : (1 - weightedProbability w (A i)) ^ Fintype.card ι ≤
      ∏ j, weightedProbability w (A j)ᶜ := by
    simpa using (Finset.prod_le_prod (s := Finset.univ)
      (f := fun _ : ι => 1 - weightedProbability w (A i))
      (g := fun j => weightedProbability w (A j)ᶜ)
      (fun _ _ => hbase) (fun j _ => hfactor j))
  have hfamily := weightedProbability_prod_compl_le_compl_union w hw hZ hFKG
    Finset.univ A (fun j _ => hA j)
  have hU : finiteUnion Finset.univ A = ⋃ i, A i := by
    ext x
    simp [finiteUnion]
  calc
    (1 - weightedProbability w (A i)) ^ Fintype.card ι ≤
        ∏ j, weightedProbability w (A j)ᶜ := hprod
    _ ≤ weightedProbability w (finiteUnion Finset.univ A)ᶜ := hfamily
    _ = 1 - weightedProbability w (⋃ i, A i) := by
      rw [hU, weightedProbability_compl w hZ]

/-- The genuine real `1 / card ι` power form of the same bound. -/
lemma exists_one_sub_le_rpow_one_sub_weightedProbability_iUnion {ι α : Type*}
    [Preorder α] [Fintype α] [Fintype ι] [Nonempty ι]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hZ : 0 < ∑ x, w x)
    (hFKG : ∀ {A B : Set α}, IncreasingEvent A → IncreasingEvent B →
      weightedProbability w A * weightedProbability w B ≤
        weightedProbability w (A ∩ B))
    (A : ι → Set α) (hA : ∀ i, IncreasingEvent (A i)) :
    ∃ i, 1 - weightedProbability w (A i) ≤
      (1 - weightedProbability w (⋃ i, A i)) ^ ((Fintype.card ι : ℝ)⁻¹) := by
  obtain ⟨i, hi⟩ := exists_one_sub_pow_le_one_sub_weightedProbability_iUnion
    w hw hZ hFKG A hA
  refine ⟨i, ?_⟩
  have ha : 0 ≤ 1 - weightedProbability w (A i) :=
    sub_nonneg.mpr (weightedProbability_le_one w hw hZ _)
  have hb : 0 ≤ 1 - weightedProbability w (⋃ i, A i) :=
    sub_nonneg.mpr (weightedProbability_le_one w hw hZ _)
  have hn : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  apply (pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hb _) hn).mp
  rw [Real.rpow_inv_natCast_pow hb hn]
  exact hi

/-- The actual normalized DCHLRR absolute-profile probability. -/
noncomputable def absoluteProbability {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (A : Set (AbsoluteHom C)) : ℝ := by
  classical
  letI : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  exact weightedProbability (fun x : AbsoluteHom C => profileWeight C x) A

lemma absoluteProbability_fkg {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C]
    {A B : Set (AbsoluteHom C)} (hA : IncreasingEvent A) (hB : IncreasingEvent B) :
    absoluteProbability C A * absoluteProbability C B ≤
      absoluteProbability C (A ∩ B) := by
  classical
  let _ : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  change weightedProbability (fun x : AbsoluteHom C => profileWeight C x) A *
    weightedProbability (fun x : AbsoluteHom C => profileWeight C x) B ≤
      weightedProbability (fun x : AbsoluteHom C => profileWeight C x) (A ∩ B)
  have h := absoluteHom_fkg C (eventIndicator A) (eventIndicator B)
    (monotone_eventIndicator hA) (monotone_eventIndicator hB)
  simpa only [weightedProbability, eventIndicator_mul] using h

lemma absoluteProbability_nonneg {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (A : Set (AbsoluteHom C)) :
    0 ≤ absoluteProbability C A := by
  classical
  let _ : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  exact weightedProbability_nonneg _ (fun x => (profileWeight_pos C x).le)
    (profileWeight_sum_pos C) A

lemma absoluteProbability_le_one {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (A : Set (AbsoluteHom C)) :
    absoluteProbability C A ≤ 1 := by
  classical
  let _ : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  exact weightedProbability_le_one _ (fun x => (profileWeight_pos C x).le)
    (profileWeight_sum_pos C) A

/-- Probability of an absolute-profile event under the genuine uniform signed
law, written as its pushforward under `absoluteOfSignedHom`. -/
noncomputable def signedAbsoluteProbability {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (A : Set (AbsoluteHom C)) : ℝ := by
  classical
  letI : Fintype (SignedHom C) := Fintype.ofFinite _
  exact (∑ h : SignedHom C,
    eventIndicator ((absoluteOfSignedHom C) ⁻¹' A) h) /
      (Fintype.card (SignedHom C) : ℝ)

/-- The displayed weighted probability is exactly the pushforward of the
uniform signed `Hom` law.  This is the event-level form of DCHLRR (2.1), using
its actual multicluster fibre weights and the actual signed cardinality. -/
theorem signedAbsoluteProbability_eq_absoluteProbability {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] (A : Set (AbsoluteHom C)) :
    signedAbsoluteProbability C A = absoluteProbability C A := by
  classical
  let _ : Fintype (SignedHom C) := Fintype.ofFinite _
  let _ : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  let F : PlanarProfile D → ℝ := fun p => by
    classical
    exact if hp : AbsoluteCondition C p then eventIndicator A ⟨p, hp⟩ else 0
  have hmap := sum_signedHom_absolute C F
  have hnum : (∑ h : SignedHom C,
      eventIndicator ((absoluteOfSignedHom C) ⁻¹' A) h) =
      ∑ x : AbsoluteHom C, profileWeight C x * eventIndicator A x := by
    calc
      (∑ h : SignedHom C, eventIndicator ((absoluteOfSignedHom C) ⁻¹' A) h) =
          ∑ h : SignedHom C, F (absoluteOfSignedHom C h).1 := by
        apply Finset.sum_congr rfl
        intro h _
        change eventIndicator A (absoluteOfSignedHom C h) =
          F (absoluteOfSignedHom C h).1
        simp [F, (absoluteOfSignedHom C h).2]
      _ = ∑ x : AbsoluteHom C, profileWeight C x * F x.1 := hmap
      _ = ∑ x : AbsoluteHom C, profileWeight C x * eventIndicator A x := by
        apply Finset.sum_congr rfl
        intro x _
        simp [F, x.2]
  change (∑ h : SignedHom C,
      eventIndicator ((absoluteOfSignedHom C) ⁻¹' A) h) /
      (Fintype.card (SignedHom C) : ℝ) =
    (∑ x : AbsoluteHom C, profileWeight C x * eventIndicator A x) /
      ∑ x : AbsoluteHom C, profileWeight C x
  rw [card_signedHom_cast C, hnum]

/-- A level-`m` crossing on an arbitrary nonnegative planar profile, before
restriction to any boundary-conditioned law. -/
def rawProfileCrossingEvent {D : Set Lattice} [Fintype D]
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) : Set (PlanarProfile D) :=
  {x | Crossing S A B r (fun z => m ≤ x.1 z)}

lemma increasing_rawProfileCrossingEvent {D : Set Lattice} [Fintype D]
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) :
    IncreasingEvent (rawProfileCrossingEvent S A B r m) := by
  rintro x y hxy ⟨γ, hne, hhead, hlast, hmem, hchain⟩
  refine ⟨γ, hne, hhead, hlast, ?_, hchain⟩
  intro z hz
  obtain ⟨hzS, hzm⟩ := hmem z hz
  exact ⟨hzS, hzm.trans (hxy z)⟩

/-- The same level-`m` crossing, restricted to the actual compatible absolute
profiles for `C`. -/
def profileCrossingEvent {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C]
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) : Set (AbsoluteHom C) :=
  Subtype.val ⁻¹' rawProfileCrossingEvent S A B r m

lemma increasing_profileCrossingEvent {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C]
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) :
    IncreasingEvent (profileCrossingEvent C S A B r m) := by
  intro x y hxy hx
  exact increasing_rawProfileCrossingEvent S A B r m hxy hx

/-- **CBC for actual absolute crossing probabilities.**  Ordered adapted
boundary data increase the probability of every fixed genuine crossing.  The
paths, endpoints, relation and threshold are definitionally identical on both
sides.  This is the comparison step used behind DCHLRR (3.2), not a new
conditional or substituted law. -/
theorem absolute_crossing_probability_mono {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') (S A B : Set D) (r : D → D → Prop) (m : ℤ) :
    absoluteProbability C (profileCrossingEvent C S A B r m) ≤
      absoluteProbability C' (profileCrossingEvent C' S A B r m) := by
  classical
  let _ : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  let _ : Fintype (AbsoluteHom C') := Fintype.ofFinite _
  have hmono : Monotone (eventIndicator (rawProfileCrossingEvent (D := D) S A B r m)) :=
    monotone_eventIndicator (increasing_rawProfileCrossingEvent S A B r m)
  have h := absoluteHom_cbc C C' hCC'
    (eventIndicator (rawProfileCrossingEvent S A B r m)) hmono
  change weightedProbability (fun x : AbsoluteHom C => profileWeight C x)
      (profileCrossingEvent C S A B r m) ≤
    weightedProbability (fun x : AbsoluteHom C' => profileWeight C' x)
      (profileCrossingEvent C' S A B r m)
  simpa only [weightedProbability, profileCrossingEvent, eventIndicator_preimage] using h

/-- The same comparison for the genuine uniform signed `Hom` pushforward. -/
theorem signedAbsolute_crossing_probability_mono {D : Set Lattice} [Fintype D]
    (C C' : PlanarBoundaryData D) [Admissible C] [Admissible C']
    (hCC' : BoundaryOrder C C') (S A B : Set D) (r : D → D → Prop) (m : ℤ) :
    signedAbsoluteProbability C (profileCrossingEvent C S A B r m) ≤
      signedAbsoluteProbability C' (profileCrossingEvent C' S A B r m) := by
  rw [signedAbsoluteProbability_eq_absoluteProbability,
    signedAbsoluteProbability_eq_absoluteProbability]
  exact absolute_crossing_probability_mono C C' hCC' S A B r m

/-- Path-level decomposition over a cover of the starting arc. -/
theorem crossing_iff_exists_of_start_arc_cover {V ι : Type*}
    {S A B : Set V} {r : V → V → Prop} {P : V → Prop} {I : ι → Set V}
    (hcover : A = ⋃ i, I i) :
    Crossing S A B r P ↔ ∃ i, Crossing S (I i) B r P := by
  constructor
  · rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
    have hhead' : γ.head hne ∈ ⋃ i, I i := by rwa [← hcover]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hhead'
    exact ⟨i, γ, hne, hi, hlast, hmem, hchain⟩
  · rintro ⟨i, γ, hne, hhead, hlast, hmem, hchain⟩
    have hhead' : γ.head hne ∈ A := by
      rw [hcover]
      exact Set.mem_iUnion.mpr ⟨i, hhead⟩
    exact ⟨γ, hne, hhead', hlast, hmem, hchain⟩

lemma profileCrossingEvent_eq_iUnion {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] {ι : Type*}
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) (I : ι → Set D)
    (hcover : A = ⋃ i, I i) :
    profileCrossingEvent C S A B r m =
      ⋃ i, profileCrossingEvent C S (I i) B r m := by
  ext x
  simp only [profileCrossingEvent, Set.mem_iUnion]
  exact crossing_iff_exists_of_start_arc_cover hcover

/-- DCHLRR's square-root selection for actual absolute-height crossings from
any finite cover of the starting arc, with exponent `1 / card ι`. -/
theorem exists_absolute_crossing_one_sub_le_rpow {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] {ι : Type*} [Fintype ι] [Nonempty ι]
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) (I : ι → Set D)
    (hcover : A = ⋃ i, I i) :
    ∃ i, 1 - absoluteProbability C (profileCrossingEvent C S (I i) B r m) ≤
      (1 - absoluteProbability C (profileCrossingEvent C S A B r m)) ^
        ((Fintype.card ι : ℝ)⁻¹) := by
  classical
  let _ : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  have h := exists_one_sub_le_rpow_one_sub_weightedProbability_iUnion
    (fun x : AbsoluteHom C => profileWeight C x)
    (fun x => (profileWeight_pos C x).le) (profileWeight_sum_pos C)
    (fun hA hB => absoluteProbability_fkg C hA hB)
    (fun i => profileCrossingEvent C S (I i) B r m)
    (fun i => increasing_profileCrossingEvent C S (I i) B r m)
  rw [profileCrossingEvent_eq_iUnion C S A B r m I hcover]
  exact h

/-- Product lower bound for any finite family of actual absolute-height
crossings: all genuine paths coexist with probability at least the product. -/
theorem absolute_crossing_prod_le_inter {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] {ι : Type*}
    (s : Finset ι) (S A B : ι → Set D) (r : ι → D → D → Prop) (m : ι → ℤ) :
    (∏ i ∈ s, absoluteProbability C (profileCrossingEvent C (S i) (A i) (B i) (r i) (m i))) ≤
      absoluteProbability C {x | ∀ i ∈ s,
        x ∈ profileCrossingEvent C (S i) (A i) (B i) (r i) (m i)} := by
  classical
  let _ : Fintype (AbsoluteHom C) := Fintype.ofFinite _
  exact weightedProbability_prod_le_inter
    (fun x : AbsoluteHom C => profileWeight C x)
    (fun x => (profileWeight_pos C x).le) (profileWeight_sum_pos C)
    (fun hA hB => absoluteProbability_fkg C hA hB) s
    (fun i => profileCrossingEvent C (S i) (A i) (B i) (r i) (m i))
    (fun i _ => increasing_profileCrossingEvent C (S i) (A i) (B i) (r i) (m i))

/-! DCHLRR's strip-segment geometry in real coordinates, before it is cut
against the integer lattice. -/
namespace DCHLRR

/-- The closed horizontal real segment `[a,b] × {y}`. -/
def realHorizontalSegment (a b y : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.1 ∧ p.1 ≤ b ∧ p.2 = y}

/-- Horizontal translation in the ambient real plane. -/
def horizontalTranslate (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + t, p.2)

/-- The source segment indexed by an integer `k`, with center `2kεn`
and half-length `εn`. -/
def segment (ε n : ℝ) (k : ℤ) (y : ℝ) : Set (ℝ × ℝ) :=
  realHorizontalSegment ((2 * (k : ℝ) - 1) * ε * n)
    ((2 * (k : ℝ) + 1) * ε * n) y

/-- The four source arcs `I_k`, `J_k`, `K_k`, `L_k`, exactly at heights
`-3n,-n,n,3n` respectively. -/
def I (ε n : ℝ) (k : ℤ) : Set (ℝ × ℝ) := segment ε n k (-3 * n)
def J (ε n : ℝ) (k : ℤ) : Set (ℝ × ℝ) := segment ε n k (-n)
def K (ε n : ℝ) (k : ℤ) : Set (ℝ × ℝ) := segment ε n k n
def L (ε n : ℝ) (k : ℤ) : Set (ℝ × ℝ) := segment ε n k (3 * n)

/-- Exact translation of strip segments by `(2εn,0)`; no integrality condition
on `εn` is inserted. -/
theorem segment_shift (ε n y : ℝ) (k : ℤ) :
    segment ε n (k + 1) y =
      horizontalTranslate (2 * ε * n) '' segment ε n k y := by
  have hlo : (2 * ((k + 1 : ℤ) : ℝ) - 1) * ε * n =
      (2 * (k : ℝ) - 1) * ε * n + 2 * ε * n := by
    push_cast
    ring
  have hhi : (2 * ((k + 1 : ℤ) : ℝ) + 1) * ε * n =
      (2 * (k : ℝ) + 1) * ε * n + 2 * ε * n := by
    push_cast
    ring
  ext p
  constructor
  · intro hp
    refine ⟨(p.1 - 2 * ε * n, p.2), ?_, ?_⟩
    · rcases hp with ⟨hl, hu, hy⟩
      refine ⟨?_, ?_, hy⟩
      · change (2 * (k : ℝ) - 1) * ε * n ≤ p.1 - 2 * ε * n
        rw [hlo] at hl
        linarith
      · change p.1 - 2 * ε * n ≤ (2 * (k : ℝ) + 1) * ε * n
        rw [hhi] at hu
        linarith
    · apply Prod.ext
      · simp [horizontalTranslate]
      · rfl
  · rintro ⟨q, hq, rfl⟩
    rcases hq with ⟨hl, hu, hy⟩
    refine ⟨?_, ?_, hy⟩
    · change (2 * ((k + 1 : ℤ) : ℝ) - 1) * ε * n ≤ q.1 + 2 * ε * n
      rw [hlo]
      linarith
    · change q.1 + 2 * ε * n ≤ (2 * ((k + 1 : ℤ) : ℝ) + 1) * ε * n
      rw [hhi]
      linarith

/-- The source `I` arcs satisfy the same horizontal translation law. -/
theorem I_shift (ε n : ℝ) (k : ℤ) :
    I ε n (k + 1) = horizontalTranslate (2 * ε * n) '' I ε n k :=
  segment_shift ε n (-3 * n) k

/-- Cut a real-coordinate arc against a fixed lattice domain `D`.  This is a
set of domain vertices, so it can be used directly as a crossing endpoint. -/
def latticeArc (D : Set Lattice) (R : Set (ℝ × ℝ)) : Set D :=
  {v | (((v.1.1 : ℤ) : ℝ), ((v.1.2 : ℤ) : ℝ)) ∈ R}

/-- Specialization of square-root selection to an exact finite cover by the
source strip segments.  The original union event, all endpoint arcs and the
level threshold are unchanged. -/
theorem exists_segment_crossing_one_sub_le_rpow {D : Set Lattice} [Fintype D]
    (C : PlanarBoundaryData D) [Admissible C] {ι : Type*} [Fintype ι] [Nonempty ι]
    (S A B : Set D) (r : D → D → Prop) (m : ℤ) (κ : ι → ℤ) (ε n : ℝ)
    (hcover : A = ⋃ i, latticeArc D (segment ε n (κ i) (-3 * n))) :
    ∃ i, 1 - absoluteProbability C
        (profileCrossingEvent C S (latticeArc D (segment ε n (κ i) (-3 * n))) B r m) ≤
      (1 - absoluteProbability C (profileCrossingEvent C S A B r m)) ^
        ((Fintype.card ι : ℝ)⁻¹) :=
  exists_absolute_crossing_one_sub_le_rpow C S A B r m
    (fun i => latticeArc D (segment ε n (κ i) (-3 * n))) hcover

end DCHLRR

end
end SquareIce.RaySpinka.AbsoluteCrossingSelection
