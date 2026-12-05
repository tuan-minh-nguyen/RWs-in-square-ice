import SquareIce.Probability.RaySpinkaProtectedHistoryPhase

set_option warningAsError true
set_option autoImplicit false

/-!
# One-site conditional cylinders of the alternating-boundary limit

For a finite observation away from a site `v`, containing all neighbours of
`v`, every colour compatible with the observed neighbours has the same joint
cylinder probability.  The proof is a literal one-site replacement in the
actual uniform alternating-boundary finite source.  No maximality, independence
or equality with a second law is assumed.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.RaySpinka.OneSiteConditional

open SquareIce.RaySpinka SquareIce.TorusLimit SquareIce.TorusLimit.M7
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess

noncomputable section

local instance oneSiteConditionalPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

private lemma adjacent_symm {v w : ℤ × ℤ} (h : ColoringAdjacent v w) :
    ColoringAdjacent w v := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))

private lemma adjacent_ne {v w : ℤ × ℤ} (h : ColoringAdjacent v w) : v ≠ w := by
  intro hvw
  subst w
  have hp := evenVertex_iff_not_of_adjacent h
  by_cases he : EvenVertex v
  · exact hp.mp he he
  · exact he (hp.mpr he)

/-- A full colouring cylinder on a finite set of coordinates. -/
def finiteColoringCylinder (J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3) :
    Set ProperColoring := {c | ∀ w ∈ J, c.1 w = ξ w}

lemma isClopen_finiteColoringCylinder (J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3) :
    IsClopen (finiteColoringCylinder J ξ) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
      convert isClopen_univ
      ext c
      simp [finiteColoringCylinder]
  | @insert w J hw ih =>
      have hs : IsClopen ((fun c : ProperColoring => c.1 w) ⁻¹' {ξ w}) :=
        (isClopen_discrete _).preimage ((continuous_apply w).comp continuous_subtype_val)
      convert hs.inter ih using 1
      ext c
      simp [finiteColoringCylinder]

/-- Compatibility of a proposed colour with a prescribed neighbour pattern. -/
def OneSiteCompatible (v : ℤ × ℤ) (ξ : ℤ × ℤ → ZMod 3) (a : ZMod 3) : Prop :=
  ∀ w, ColoringAdjacent v w → a ≠ ξ w

/-- Replace one value in an actual finite alternating-boundary colouring. -/
def replaceSourceValue (D : Finset (ℤ × ℤ)) (v : D)
    (hv : v ∉ internalBoundary D) (b : ZMod 3)
    (c : Coloring (squareLatticeModel D 0 1))
    (hc : ∀ w, ColoringAdjacent v.1 w → b ≠ extendColor D c w) :
    Coloring (squareLatticeModel D 0 1) where
  val w := if w = v then b else c.1 w
  property := by
    constructor
    · intro z w hzw heq
      by_cases hz : z = v
      · subst z
        by_cases hw : w = v
        · exact adjacent_ne hzw (congrArg Subtype.val hw).symm
        · simp only [↓reduceIte, if_neg hw] at heq
          exact hc w.1 hzw (by simpa [extendColor, w.2] using heq)
      · by_cases hw : w = v
        · subst w
          simp only [if_neg hz, ↓reduceIte] at heq
          apply (hc z.1 (adjacent_symm hzw))
          simpa [extendColor, z.2] using heq.symm
        · simp only [if_neg hz, if_neg hw] at heq
          exact c.2.1 z w hzw heq
    · intro w hw
      by_cases hwv : w = v
      · exact False.elim (hv (hwv ▸ hw))
      · simp only [if_neg hwv]
        exact c.2.2 w hw

@[simp] lemma replaceSourceValue_at (D : Finset (ℤ × ℤ)) (v : D)
    (hv : v ∉ internalBoundary D) (b : ZMod 3)
    (c : Coloring (squareLatticeModel D 0 1))
    (hc : ∀ w, ColoringAdjacent v.1 w → b ≠ extendColor D c w) :
    (replaceSourceValue D v hv b c hc).1 v = b := by
  simp [replaceSourceValue]

@[simp] lemma replaceSourceValue_of_ne (D : Finset (ℤ × ℤ)) (v w : D)
    (hv : v ∉ internalBoundary D) (hwv : w ≠ v) (b : ZMod 3)
    (c : Coloring (squareLatticeModel D 0 1))
    (hc : ∀ w, ColoringAdjacent v.1 w → b ≠ extendColor D c w) :
    (replaceSourceValue D v hv b c hc).1 w = c.1 w := by
  simp [replaceSourceValue, hwv]

lemma extendColor_replaceSourceValue (D : Finset (ℤ × ℤ)) (v : D)
    (hv : v ∉ internalBoundary D) (b : ZMod 3)
    (c : Coloring (squareLatticeModel D 0 1))
    (hc : ∀ w, ColoringAdjacent v.1 w → b ≠ extendColor D c w) (w : ℤ × ℤ) :
    extendColor D (replaceSourceValue D v hv b c hc) w =
      if w = v.1 then b else extendColor D c w := by
  by_cases hw : w = v.1
  · subst w
    simp [extendColor, v.2, replaceSourceValue]
  · by_cases hwD : w ∈ D
    · simp only [extendColor, dif_pos hwD, replaceSourceValue]
      have hwv : (⟨w, hwD⟩ : D) ≠ v := fun h => hw (congrArg Subtype.val h)
      simp [if_neg hwv, hw]
    · simp [extendColor, hwD, hw]

/-- Finite-source cylinder masses at two compatible colours coincide. -/
theorem extendedColoringLaw_oneSite_joint_eq
    (D J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3)
    (v : D) (hv : v ∉ internalBoundary D)
    (hJv : ∀ w, ColoringAdjacent v.1 w → w ∈ J) (a b : ZMod 3)
    (ha : OneSiteCompatible v.1 ξ a) (hb : OneSiteCompatible v.1 ξ b) :
    (extendedColoringLaw D).toOuterMeasure
      (finiteColoringCylinder (insert v.1 J) (Function.update ξ v.1 a)) =
    (extendedColoringLaw D).toOuterMeasure
      (finiteColoringCylinder (insert v.1 J) (Function.update ξ v.1 b)) := by
  classical
  let _ : Nonempty (Coloring (squareLatticeModel D 0 1)) :=
    squareLatticeColoringNonempty D (by decide)
  let A := (extendedProperColoring D) ⁻¹'
      finiteColoringCylinder (insert v.1 J) (Function.update ξ v.1 a)
  let B := (extendedProperColoring D) ⁻¹'
      finiteColoringCylinder (insert v.1 J) (Function.update ξ v.1 b)
  have hcomp (c : Coloring (squareLatticeModel D 0 1))
      (hc : c ∈ A ∪ B) (d : ZMod 3) (hd : OneSiteCompatible v.1 ξ d) :
      ∀ w, ColoringAdjacent v.1 w → d ≠ extendColor D c w := by
    intro w hvw
    have hwmem := hJv w hvw
    have hwne : w ≠ v.1 := adjacent_ne hvw |>.symm
    have hout : extendColor D c w = ξ w := by
      rcases hc with hc | hc
      · simpa [extendedProperColoring, Function.update, hwne] using
          hc w (Finset.mem_insert_of_mem hwmem)
      · simpa [extendedProperColoring, Function.update, hwne] using
          hc w (Finset.mem_insert_of_mem hwmem)
    rw [hout]
    exact hd w hvw
  have hab : Fintype.card A = Fintype.card B := by
    apply Fintype.card_congr
    let f : A → B := fun c =>
      let hc : c.1 ∈ A ∪ B := Or.inl c.2
      let H := hcomp c.1 hc b hb
      ⟨replaceSourceValue D v hv b c.1 H, by
        intro w hw
        change extendColor D (replaceSourceValue D v hv b c.1 H) w = _
        rw [extendColor_replaceSourceValue]
        by_cases hwv : w = v.1
        · subst w
          simp
        · have hcyl := c.2 w hw
          simpa [extendedProperColoring, Function.update, hwv] using hcyl⟩
    let g : B → A := fun c =>
      let hc : c.1 ∈ A ∪ B := Or.inr c.2
      let H := hcomp c.1 hc a ha
      ⟨replaceSourceValue D v hv a c.1 H, by
        intro w hw
        change extendColor D (replaceSourceValue D v hv a c.1 H) w = _
        rw [extendColor_replaceSourceValue]
        by_cases hwv : w = v.1
        · subst w
          simp
        · have hcyl := c.2 w hw
          simpa [extendedProperColoring, Function.update, hwv] using hcyl⟩
    have hfg : ∀ c, f (g c) = c := by
      intro c
      apply Subtype.ext
      apply Subtype.ext
      funext w
      dsimp only [f, g]
      by_cases hwv : w = v
      · subst w
        simp only [replaceSourceValue_at]
        have hcv := c.2 v.1 (Finset.mem_insert_self _ _)
        change extendColor D c.1 v.1 = Function.update ξ v.1 b v.1 at hcv
        simpa [extendColor, v.2] using hcv.symm
      · change (if w = v then b else if w = v then a else c.1.1 w) = c.1.1 w
        simp [hwv]
    have hgf : ∀ c, g (f c) = c := by
      intro c
      apply Subtype.ext
      apply Subtype.ext
      funext w
      dsimp only [f, g]
      by_cases hwv : w = v
      · subst w
        simp only [replaceSourceValue_at]
        have hcv := c.2 v.1 (Finset.mem_insert_self _ _)
        change extendColor D c.1 v.1 = Function.update ξ v.1 a v.1 at hcv
        simpa [extendColor, v.2] using hcv.symm
      · change (if w = v then a else if w = v then b else c.1.1 w) = c.1.1 w
        simp [hwv]
    exact ⟨f, g, hgf, hfg⟩
  unfold extendedColoringLaw
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  unfold squareLatticeUniformLaw
  change (PMF.uniformOfFintype _).toOuterMeasure A = (PMF.uniformOfFintype _).toOuterMeasure B
  rw [PMF.toOuterMeasure_uniformOfFintype_apply,
    PMF.toOuterMeasure_uniformOfFintype_apply, hab]


/-- Fixed finite colouring cylinders converge in probability under weak limits. -/
theorem tendsto_real_finiteColoringCylinder
    {ν : ℕ → ProbabilityMeasure ProperColoring} {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto ν atTop (𝓝 μ)) (J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3) :
    Tendsto (fun n => (ν n : Measure ProperColoring).real (finiteColoringCylinder J ξ))
      atTop (𝓝 ((μ : Measure ProperColoring).real (finiteColoringCylinder J ξ))) := by
  have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ)
    (BoundedContinuousFunction.indicator (finiteColoringCylinder J ξ)
      (isClopen_finiteColoringCylinder J ξ))
  simpa only [Function.comp_def, BoundedContinuousFunction.indicator_apply,
    Pi.one_apply, integral_indicator_one
      (isClopen_finiteColoringCylinder J ξ).1.measurableSet] using hweak

/-- Probability-measure form of the finite one-site exchange identity. -/
theorem extendedColoringProbability_oneSite_joint_eq
    (D J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3)
    (v : D) (hv : v ∉ internalBoundary D)
    (hJv : ∀ w, ColoringAdjacent v.1 w → w ∈ J) (a b : ZMod 3)
    (ha : OneSiteCompatible v.1 ξ a) (hb : OneSiteCompatible v.1 ξ b) :
    (extendedColoringProbability D : Measure ProperColoring).real
      (finiteColoringCylinder (insert v.1 J) (Function.update ξ v.1 a)) =
    (extendedColoringProbability D : Measure ProperColoring).real
      (finiteColoringCylinder (insert v.1 J) (Function.update ξ v.1 b)) := by
  change ((extendedColoringLaw D).toMeasure
    (finiteColoringCylinder (insert v.1 J) (Function.update ξ v.1 a))).toReal =
    ((extendedColoringLaw D).toMeasure
    (finiteColoringCylinder (insert v.1 J) (Function.update ξ v.1 b))).toReal
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (isClopen_finiteColoringCylinder _ _).1.measurableSet,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (isClopen_finiteColoringCylinder _ _).1.measurableSet]
  exact congrArg ENNReal.toReal
    (extendedColoringLaw_oneSite_joint_eq D J ξ v hv hJv a b ha hb)

/-- **One-site exchange at the actual large-diamond weak limit.** -/
theorem largeDiamond_oneSite_joint_eq
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3) (v : ℤ × ℤ)
    (hJv : ∀ w, ColoringAdjacent v w → w ∈ J) (a b : ZMod 3)
    (ha : OneSiteCompatible v ξ a) (hb : OneSiteCompatible v ξ b) :
    (μ : Measure ProperColoring).real
      (finiteColoringCylinder (insert v J) (Function.update ξ v a)) =
    (μ : Measure ProperColoring).real
      (finiteColoringCylinder (insert v J) (Function.update ξ v b)) := by
  have hA := tendsto_real_finiteColoringCylinder hμ (insert v J)
    (Function.update ξ v a)
  have hB := tendsto_real_finiteColoringCylinder hμ (insert v J)
    (Function.update ξ v b)
  apply tendsto_nhds_unique hA
  apply hB.congr'
  have hcover : ∀ᶠ n in atTop, ∀ w ∈ insert v J,
      w ∈ (sourceLargeDiamond 0 n).enclosed := by
    exact (Finset.eventually_all (insert v J)).2 fun w _ =>
      sourceLargeDiamond_exhausts 0 w
  filter_upwards [hcover] with n hn
  have hvD : v ∈ (sourceLargeDiamond 0 n).enclosed :=
    hn v (Finset.mem_insert_self _ _)
  have hnb : ∀ w, ColoringAdjacent v w → w ∈ (sourceLargeDiamond 0 n).enclosed :=
    fun w hvw => hn w (Finset.mem_insert_of_mem (hJv w hvw))
  have hvnb : (⟨v, hvD⟩ : (sourceLargeDiamond 0 n).enclosed) ∉
      internalBoundary (sourceLargeDiamond 0 n).enclosed := by
    simp only [mem_internalBoundary, not_or, not_not]
    refine ⟨hnb _ (Or.inl rfl), hnb _ (Or.inr (Or.inr (Or.inl rfl))), ?_, ?_⟩
    · exact hnb _ (Or.inr (Or.inl (by cases v; simp [east, west])))
    · exact hnb _ (Or.inr (Or.inr (Or.inr (by cases v; simp [north, south]))))
  exact (extendedColoringProbability_oneSite_joint_eq
    (sourceLargeDiamond 0 n).enclosed J ξ ⟨v, hvD⟩ hvnb hJv a b ha hb).symm

/-- A colour incompatible with an observed neighbour is impossible at the site. -/
theorem oneSite_joint_eq_empty_of_not_compatible
    (J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3) (v : ℤ × ℤ)
    (hJv : ∀ w, ColoringAdjacent v w → w ∈ J) (a : ZMod 3)
    (ha : ¬ OneSiteCompatible v ξ a) :
    finiteColoringCylinder (insert v J) (Function.update ξ v a) = ∅ := by
  simp only [OneSiteCompatible, not_forall, not_not] at ha
  obtain ⟨w, hvw, hw⟩ := ha
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨c, hc⟩
  have hcv := hc v (Finset.mem_insert_self _ _)
  have hcw := hc w (Finset.mem_insert_of_mem (hJv w hvw))
  have hp := (isProperColoring_iff_adjacent c.1).mp c.2 v w hvw
  apply hp
  calc
    c.1 v = a := by simpa using hcv
    _ = ξ w := hw
    _ = c.1 w := by
      have hwne : w ≠ v := adjacent_ne hvw |>.symm
      simpa [Function.update, hwne] using hcw.symm


/-- The colours allowed by the four observed neighbours of a site. -/
noncomputable def oneSiteAllowed (v : ℤ × ℤ) (ξ : ℤ × ℤ → ZMod 3) :
    Finset (ZMod 3) := by
  classical
  exact Finset.univ.filter fun a => OneSiteCompatible v ξ a

@[simp] lemma mem_oneSiteAllowed {v : ℤ × ℤ} {ξ : ℤ × ℤ → ZMod 3} {a : ZMod 3} :
    a ∈ oneSiteAllowed v ξ ↔ OneSiteCompatible v ξ a := by
  classical
  simp [oneSiteAllowed]

lemma finiteColoringCylinder_eq_iUnion_oneSite
    (J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3) (v : ℤ × ℤ) (hvJ : v ∉ J) :
    finiteColoringCylinder J ξ =
      ⋃ a : ZMod 3, finiteColoringCylinder (insert v J) (Function.update ξ v a) := by
  classical
  ext c
  constructor
  · intro hc
    simp only [Set.mem_iUnion]
    refine ⟨c.1 v, ?_⟩
    intro w hw
    by_cases hwv : w = v
    · subst w
      simp
    · have hw' : w ∈ J := (Finset.mem_insert.mp hw).resolve_left hwv
      simpa [Function.update, hwv] using hc w hw'
  · intro hc
    simp only [Set.mem_iUnion] at hc
    obtain ⟨a, hc⟩ := hc
    intro w hw
    have hwv : w ≠ v := by
      intro h
      subst w
      exact hvJ hw
    have hcw := hc w (Finset.mem_insert_of_mem hw)
    simpa [Function.update, hwv] using hcw

private lemma pairwiseDisjoint_oneSiteCylinders
    (J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3) (v : ℤ × ℤ) :
    Pairwise (fun a b : ZMod 3 => Disjoint
      (finiteColoringCylinder (insert v J) (Function.update ξ v a))
      (finiteColoringCylinder (insert v J) (Function.update ξ v b))) := by
  intro a b hab
  simp only [Set.disjoint_left]
  intro c hca hcb
  apply hab
  have hva := hca v (Finset.mem_insert_self _ _)
  have hvb := hcb v (Finset.mem_insert_self _ _)
  have ha : c.1 v = a := by simpa using hva
  have hb : c.1 v = b := by simpa using hvb
  exact ha.symm.trans hb

lemma measureReal_outside_eq_sum_oneSite
    (μ : Measure ProperColoring) [IsFiniteMeasure μ]
    (J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3) (v : ℤ × ℤ) (hvJ : v ∉ J) :
    μ.real (finiteColoringCylinder J ξ) =
      ∑ a : ZMod 3, μ.real (finiteColoringCylinder (insert v J)
        (Function.update ξ v a)) := by
  rw [finiteColoringCylinder_eq_iUnion_oneSite J ξ v hvJ]
  exact measureReal_iUnion_fintype (pairwiseDisjoint_oneSiteCylinders J ξ v)
    (fun _ => (isClopen_finiteColoringCylinder _ _).1.measurableSet)

/-- Exact normalization of the one-site posterior at any proper-colouring law
satisfying the compatible-colour exchange identity. -/
theorem measureReal_oneSite_joint_mul_card_of_exchange
    (μ : Measure ProperColoring) [IsFiniteMeasure μ]
    (J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3) (v : ℤ × ℤ)
    (hvJ : v ∉ J) (hJv : ∀ w, ColoringAdjacent v w → w ∈ J) (a : ZMod 3)
    (_ha : OneSiteCompatible v ξ a)
    (hexchange : ∀ b : ZMod 3, OneSiteCompatible v ξ b →
      μ.real (finiteColoringCylinder (insert v J) (Function.update ξ v b)) =
      μ.real (finiteColoringCylinder (insert v J) (Function.update ξ v a))) :
    μ.real (finiteColoringCylinder J ξ) =
      (oneSiteAllowed v ξ).card *
        μ.real (finiteColoringCylinder (insert v J) (Function.update ξ v a)) := by
  classical
  rw [measureReal_outside_eq_sum_oneSite μ J ξ v hvJ]
  rw [← Finset.sum_subset (Finset.subset_univ (oneSiteAllowed v ξ))]
  · calc
      (∑ b ∈ oneSiteAllowed v ξ, μ.real
        (finiteColoringCylinder (insert v J) (Function.update ξ v b))) =
          ∑ _b ∈ oneSiteAllowed v ξ, μ.real
            (finiteColoringCylinder (insert v J) (Function.update ξ v a)) := by
              apply Finset.sum_congr rfl
              intro b hb
              exact hexchange b (mem_oneSiteAllowed.mp hb)
      _ = (oneSiteAllowed v ξ).card * μ.real
            (finiteColoringCylinder (insert v J) (Function.update ξ v a)) := by
              simp
  · intro b _hbuniv hb
    have hnb : ¬ OneSiteCompatible v ξ b := by
      simpa only [mem_oneSiteAllowed] using hb
    rw [oneSite_joint_eq_empty_of_not_compatible J ξ v hJv b hnb]
    simp

/-- **Actual uniform one-site conditional cylinder law of the large-diamond
limit.**  The outside event need only be finite and contain the four nearest
neighbours.  Its positive mass ensures that at least one colour is allowed. -/
theorem largeDiamond_oneSite_posterior
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3) (v : ℤ × ℤ)
    (hvJ : v ∉ J) (hJv : ∀ w, ColoringAdjacent v w → w ∈ J)
    (hpos : 0 < (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ))
    (a : ZMod 3) :
    (μ : Measure ProperColoring).real
        (finiteColoringCylinder (insert v J) (Function.update ξ v a)) =
      (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ) *
        if OneSiteCompatible v ξ a then ((oneSiteAllowed v ξ).card : ℝ)⁻¹ else 0 := by
  classical
  by_cases ha : OneSiteCompatible v ξ a
  · rw [if_pos ha]
    have hnorm := measureReal_oneSite_joint_mul_card_of_exchange
      (μ : Measure ProperColoring) J ξ v hvJ hJv a ha (fun b hb =>
        largeDiamond_oneSite_joint_eq hμ J ξ v hJv b a hb ha)
    have hk : ((oneSiteAllowed v ξ).card : ℝ) ≠ 0 := by
      intro hk
      rw [hk, zero_mul] at hnorm
      exact hpos.ne' (by simpa using hnorm)
    calc
      (μ : Measure ProperColoring).real
          (finiteColoringCylinder (insert v J) (Function.update ξ v a)) =
          (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ) /
            ((oneSiteAllowed v ξ).card : ℝ) := by
              apply (eq_div_iff hk).2
              simpa only [mul_comm] using hnorm.symm
      _ = _ := by rw [div_eq_mul_inv]
  · rw [if_neg ha, mul_zero,
      oneSite_joint_eq_empty_of_not_compatible J ξ v hJv a ha]
    simp


/-- Public one-site conditional-law interface on the actual proper-colouring
space.  It is a consequence for the alternating limit, not an assumption. -/
def HasUniformOneSitePosterior (μ : ProbabilityMeasure ProperColoring) : Prop :=
  ∀ (J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3) (v : ℤ × ℤ),
    v ∉ J → (∀ w, ColoringAdjacent v w → w ∈ J) →
    0 < (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ) →
    ∀ a : ZMod 3,
      (μ : Measure ProperColoring).real
          (finiteColoringCylinder (insert v J) (Function.update ξ v a)) =
        (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ) *
          if OneSiteCompatible v ξ a then ((oneSiteAllowed v ξ).card : ℝ)⁻¹ else 0

/-- The large-diamond limit realizes the public one-site conditional-law
interface, with no balanced-law or maximal-entropy hypothesis. -/
theorem largeDiamond_hasUniformOneSitePosterior
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    HasUniformOneSitePosterior μ := by
  intro J ξ v hvJ hJv hpos a
  exact largeDiamond_oneSite_posterior hμ J ξ v hvJ hJv hpos a



/-- The accepted coherent-phase constructor supplies the actual weak limit;
the new one-site conditional law is an additional proved property of that same
law. -/
theorem exists_largeDiamondLimit_oneSitePosterior
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      (Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) ∧
      HasUniformOneSitePosterior μ := by
  obtain ⟨μ, hμ, _hshift, _hdisintegration, _huniform⟩ :=
    ProtectedHistoryPhase.exists_largeDiamondLimit_coherentPhase S a₀
  exact ⟨μ, hμ, largeDiamond_hasUniformOneSitePosterior hμ⟩

end
end SquareIce.RaySpinka.OneSiteConditional
