/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaNativeCellCovariance
import SquareIce.TorusLimit.FullPlaneColoringIdentificationM7
import SquareIce.TorusLimit.CommonLimit.ColoringCompact

/-!
# Native square-ice exterior couplings from proper three-colourings

The arrow at `x` is determined by two colours: those at `x` and its southern
predecessor for the first component, and at `x` and its western predecessor
for the second component.  This file exposes that local dictionary and uses it
to map a full coupling of proper colourings to the existing native square-ice
exterior-coupling interface.  The common square-ice marginal is an explicit
compatibility condition, not a definition of a new model.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment InfiniteVolume
open SquareIce.TorusLimit.M7

namespace SquareIce.RaySpinka.NativeColoringCoupling

open SquareIce.RaySpinka.NativeCellCovariance

noncomputable section

/-- The colour predecessor used by an arrow: south for horizontal arrows and
west for vertical arrows. -/
def arrowPrevious : Axis → Lattice
  | 0 => (0, 1)
  | 1 => (1, 0)

/-- The two lattice colours determining an arrow at `x`. -/
def arrowColorSupport (q : Axis × Lattice) : Finset Lattice :=
  {q.2, q.2 - arrowPrevious q.1}

@[simp] lemma mem_arrowColorSupport_self (q : Axis × Lattice) :
    q.2 ∈ arrowColorSupport q := by
  simp [arrowColorSupport]

@[simp] lemma mem_arrowColorSupport_previous (q : Axis × Lattice) :
    q.2 - arrowPrevious q.1 ∈ arrowColorSupport q := by
  simp [arrowColorSupport]

/-- Equality in `ZMod 3` separates the two possible signs. -/
private lemma eq_of_zmod_three_eq_of_signs {a b : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : |b| = 1)
    (h : (a : ZMod 3) = (b : ZMod 3)) : a = b := by
  have hb' : b = 1 ∨ b = -1 := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hb
  rcases ha with rfl | rfl
  · rcases hb' with rfl | rfl
    · rfl
    · exfalso
      exact (by decide : (1 : ZMod 3) ≠ -1) h
  · rcases hb' with rfl | rfl
    · exfalso
      exact (by decide : (-1 : ZMod 3) ≠ 1) h
    · rfl

/-- The first arrow component is exactly the south-to-current colour
increment.  No global colour choice enters the formula. -/
theorem arrow_zero_environmentOfColoring (c : ProperColoring) (x : Lattice) :
    arrow 0 (environmentOfColoring c) x =
      colorIncrement (c.1 (x - (0, 1))) (c.1 x) := by
  apply eq_of_zmod_three_eq_of_signs (arrow_pm 0 _ x) (colorIncrement_abs _ _)
  have hp : c.1 (x - (0, 1)) ≠ c.1 x := by
    have h := (c.2 (x - (0, 1))).2
    have hn : north (x - (0, 1)) = x := by
      apply Prod.ext <;> simp [north]
    rw [hn] at h
    exact h.symm
  rw [show arrow 0 (environmentOfColoring c) x =
      normalizedHeight (environmentOfColoring c) x -
        normalizedHeight (environmentOfColoring c) (x - (0, 1)) from
    (normalizedHeight_rep (environmentOfColoring c) x).1]
  rw [Int.cast_sub, normalizedHeight_environmentOfColoring,
    normalizedHeight_environmentOfColoring, disintegratedHeight_cast,
    disintegratedHeight_cast, colorIncrement_cast _ _ hp]
  abel

/-- The second arrow component is exactly the current-to-west colour
increment, with the orientation used by `normalizedHeight_rep`. -/
theorem arrow_one_environmentOfColoring (c : ProperColoring) (x : Lattice) :
    arrow 1 (environmentOfColoring c) x =
      colorIncrement (c.1 x) (c.1 (x - (1, 0))) := by
  apply eq_of_zmod_three_eq_of_signs (arrow_pm 1 _ x) (colorIncrement_abs _ _)
  have hp : c.1 x ≠ c.1 (x - (1, 0)) := by
    have h := (c.2 (x - (1, 0))).1
    have he : east (x - (1, 0)) = x := by
      apply Prod.ext <;> simp [east]
    rw [he] at h
    exact h
  rw [show arrow 1 (environmentOfColoring c) x =
      normalizedHeight (environmentOfColoring c) (x - (1, 0)) -
        normalizedHeight (environmentOfColoring c) x from
    (normalizedHeight_rep (environmentOfColoring c) x).2]
  rw [Int.cast_sub, normalizedHeight_environmentOfColoring,
    normalizedHeight_environmentOfColoring, disintegratedHeight_cast,
    disintegratedHeight_cast, colorIncrement_cast _ _ hp]
  abel

/-- Agreement at the two supporting colours forces agreement of the native
arrow, uniformly in both orientations. -/
theorem arrow_environmentOfColoring_eq_of_eq_on_support
    (c d : ProperColoring) (q : Axis × Lattice)
    (h : ∀ x ∈ arrowColorSupport q, c.1 x = d.1 x) :
    arrow q.1 (environmentOfColoring c) q.2 =
      arrow q.1 (environmentOfColoring d) q.2 := by
  rcases q with ⟨i, x⟩
  have hx := h (i, x).2 (mem_arrowColorSupport_self (i, x))
  have hp := h ((i, x).2 - arrowPrevious (i, x).1)
    (mem_arrowColorSupport_previous (i, x))
  fin_cases i
  · change arrow 0 (environmentOfColoring c) x =
      arrow 0 (environmentOfColoring d) x
    rw [arrow_zero_environmentOfColoring, arrow_zero_environmentOfColoring]
    have hp' : c.1 (x - (0, 1)) = d.1 (x - (0, 1)) := by
      simpa only [arrowPrevious] using hp
    exact congrArg₂ colorIncrement hp' hx
  · change arrow 1 (environmentOfColoring c) x =
      arrow 1 (environmentOfColoring d) x
    rw [arrow_one_environmentOfColoring, arrow_one_environmentOfColoring]
    have hp' : c.1 (x - (1, 0)) = d.1 (x - (1, 0)) := by
      simpa only [arrowPrevious] using hp
    exact congrArg₂ colorIncrement hx hp'

/-- Disagreement of a proper-colouring pair at one lattice vertex. -/
def coloringDisagreementAt (x : Lattice) : Set (ProperColoring × ProperColoring) :=
  {z | z.1.1 x ≠ z.2.1 x}

lemma measurableSet_coloringDisagreementAt (x : Lattice) :
    MeasurableSet (coloringDisagreementAt x) := by
  exact (measurableSet_eq_fun
    (((measurable_pi_apply x).comp measurable_subtype_coe).comp measurable_fst)
    (((measurable_pi_apply x).comp measurable_subtype_coe).comp measurable_snd)).compl

/-- On the image of a proper-colouring coupling, arrow disagreement is contained
in disagreement at its two supporting colours. -/
lemma preimage_arrowDisagreementAt_subset (q : Axis × Lattice) :
    (Prod.map environmentOfColoring environmentOfColoring) ⁻¹'
        arrowDisagreementAt q ⊆
      coloringDisagreementAt q.2 ∪
        coloringDisagreementAt (q.2 - arrowPrevious q.1) := by
  intro z hz
  by_contra hnot
  apply hz
  apply arrow_environmentOfColoring_eq_of_eq_on_support
  intro x hx
  by_contra hne
  apply hnot
  have hx' : x = q.2 ∨ x = q.2 - arrowPrevious q.1 := by
    simpa only [arrowColorSupport, Finset.mem_insert, Finset.mem_singleton] using hx
  rcases hx' with rfl | rfl
  · exact Or.inl hne
  · exact Or.inr hne



/-- A full proper-colouring coupling with exact common marginal, independence
of the retained first colours from the whole second colouring, and
pointwise disagreement controls. -/
structure NativeColoringExteriorCoupling
    (μ : ProbabilityMeasure ProperColoring) (S : Set Lattice) (r : Lattice → ℝ) where
  law : ProbabilityMeasure (ProperColoring × ProperColoring)
  map_fst : (law : Measure (ProperColoring × ProperColoring)).map Prod.fst = μ
  map_snd : (law : Measure (ProperColoring × ProperColoring)).map Prod.snd = μ
  independent : IndepFun (fun (z : ProperColoring × ProperColoring) (x : S) =>
    z.1.1 x.1) Prod.snd (law : Measure (ProperColoring × ProperColoring))
  disagreement_le : ∀ x, (law : Measure (ProperColoring × ProperColoring)).real
    (coloringDisagreementAt x) ≤ r x

/-- Proper colourings form a measurable embedding into raw three-colour fields. -/
theorem properColoringEmbedding :
    MeasurableEmbedding (Subtype.val : ProperColoring → (Lattice → ZMod 3)) :=
  MeasurableEmbedding.subtype_coe isClosed_setOf_isProperColoring.measurableSet

lemma measurableSet_range_properColoring :
    MeasurableSet (Set.range (Subtype.val : ProperColoring → (Lattice → ZMod 3))) :=
  properColoringEmbedding.measurableSet_range

lemma val_properColoringEmbedding_invFun [Nonempty ProperColoring]
    (u : Lattice → ZMod 3) (hu : IsProperColoring u) :
    (properColoringEmbedding.invFun u).1 = u := by
  let c : ProperColoring := ⟨u, hu⟩
  exact congrArg Subtype.val (properColoringEmbedding.leftInverse_invFun c)

/-- Pull back a raw-field pair through the measurable proper-colouring inverse. -/
noncomputable def properColoringInvCouplingMap [Nonempty ProperColoring] :
    ((Lattice → ZMod 3) × (Lattice → ZMod 3)) →
      (ProperColoring × ProperColoring) :=
  Prod.map properColoringEmbedding.invFun properColoringEmbedding.invFun

lemma measurable_properColoringInvCouplingMap [Nonempty ProperColoring] :
    Measurable properColoringInvCouplingMap := by
  exact properColoringEmbedding.measurable_invFun.prodMap
    properColoringEmbedding.measurable_invFun

/-- Restrict a raw-field exterior coupling to proper colourings.  Both exact
marginals are supported on the proper subset.  All identities needed for
independence and disagreement are proved almost everywhere on that support. -/
noncomputable def nativeColoringExteriorCouplingOfRaw
    (μ : ProbabilityMeasure ProperColoring) (C : Set Lattice) (r : Lattice → ℝ)
    (c : LimitCoupling.ExteriorCoupling
      (μ.map measurable_subtype_coe.aemeasurable)
      (μ.map measurable_subtype_coe.aemeasurable) Set.univ C r) :
    NativeColoringExteriorCoupling μ (Set.univ \ C) r := by
  letI : Nonempty ProperColoring := μ.nonempty
  let T := properColoringInvCouplingMap
  have hT : Measurable T := measurable_properColoringInvCouplingMap
  have hrawfst : (c.law : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3))).map
      (Prod.fst : (Lattice → ZMod 3) × (Lattice → ZMod 3) → (Lattice → ZMod 3)) =
        Measure.map (Subtype.val : ProperColoring → (Lattice → ZMod 3))
          (μ : Measure ProperColoring) := by
    exact congrArg (fun q : ProbabilityMeasure ((Lattice → ZMod 3)) => (q : Measure (Lattice → ZMod 3)))
      c.map_fst
  have hrawsnd : (c.law : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3))).map
      (Prod.snd : (Lattice → ZMod 3) × (Lattice → ZMod 3) → (Lattice → ZMod 3)) =
        Measure.map (Subtype.val : ProperColoring → (Lattice → ZMod 3))
          (μ : Measure ProperColoring) := by
    exact congrArg (fun q : ProbabilityMeasure ((Lattice → ZMod 3)) => (q : Measure (Lattice → ZMod 3)))
      c.map_snd
  have hproperFst : ∀ᵐ z ∂(c.law : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3))),
      z.1 ∈ Set.range (Subtype.val : ProperColoring → (Lattice → ZMod 3)) := by
    apply (ae_map_iff measurable_fst.aemeasurable measurableSet_range_properColoring).mp
    rw [hrawfst]
    exact MeasureTheory.ae_map_mem_range _ measurableSet_range_properColoring _
  have hproperSnd : ∀ᵐ z ∂(c.law : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3))),
      z.2 ∈ Set.range (Subtype.val : ProperColoring → (Lattice → ZMod 3)) := by
    apply (ae_map_iff measurable_snd.aemeasurable measurableSet_range_properColoring).mp
    rw [hrawsnd]
    exact MeasureTheory.ae_map_mem_range _ measurableSet_range_properColoring _
  have hproper {u : Lattice → ZMod 3}
      (hu : u ∈ Set.range (Subtype.val : ProperColoring → (Lattice → ZMod 3))) :
      IsProperColoring u := by
    rcases hu with ⟨c, rfl⟩
    exact c.2
  refine
    { law := c.law.map hT.aemeasurable
      map_fst := ?_
      map_snd := ?_
      independent := ?_
      disagreement_le := ?_ }
  · change Measure.map (Prod.fst : ProperColoring × ProperColoring → ProperColoring)
      (Measure.map T (c.law : Measure _)) = (μ : Measure ProperColoring)
    calc
      Measure.map (Prod.fst : ProperColoring × ProperColoring → ProperColoring)
          (Measure.map T (c.law : Measure _)) =
          Measure.map ((Prod.fst : ProperColoring × ProperColoring → ProperColoring) ∘ T)
            (c.law : Measure _) :=
        Measure.map_map (μ := (c.law : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3))))
          measurable_fst hT
      _ = Measure.map (properColoringEmbedding.invFun ∘
          (Prod.fst : (Lattice → ZMod 3) × (Lattice → ZMod 3) → (Lattice → ZMod 3)))
            (c.law : Measure _) := rfl
      _ = Measure.map properColoringEmbedding.invFun
          (Measure.map (Prod.fst : (Lattice → ZMod 3) × (Lattice → ZMod 3) →
            (Lattice → ZMod 3)) (c.law : Measure _)) :=
        (Measure.map_map (μ := (c.law : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3))))
          properColoringEmbedding.measurable_invFun measurable_fst).symm
      _ = Measure.map properColoringEmbedding.invFun
          (Measure.map (Subtype.val : ProperColoring → (Lattice → ZMod 3))
            (μ : Measure ProperColoring)) := by rw [hrawfst]
      _ = Measure.map (properColoringEmbedding.invFun ∘
          (Subtype.val : ProperColoring → (Lattice → ZMod 3)))
            (μ : Measure ProperColoring) :=
        Measure.map_map properColoringEmbedding.measurable_invFun measurable_subtype_coe
      _ = (μ : Measure ProperColoring) := by
        rw [show properColoringEmbedding.invFun ∘
          (Subtype.val : ProperColoring → (Lattice → ZMod 3)) = id from
            funext properColoringEmbedding.leftInverse_invFun]
        exact Measure.map_id
  · change Measure.map (Prod.snd : ProperColoring × ProperColoring → ProperColoring)
      (Measure.map T (c.law : Measure _)) = (μ : Measure ProperColoring)
    calc
      Measure.map (Prod.snd : ProperColoring × ProperColoring → ProperColoring)
          (Measure.map T (c.law : Measure _)) =
          Measure.map ((Prod.snd : ProperColoring × ProperColoring → ProperColoring) ∘ T)
            (c.law : Measure _) :=
        Measure.map_map (μ := (c.law : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3))))
          measurable_snd hT
      _ = Measure.map (properColoringEmbedding.invFun ∘
          (Prod.snd : (Lattice → ZMod 3) × (Lattice → ZMod 3) → (Lattice → ZMod 3)))
            (c.law : Measure _) := rfl
      _ = Measure.map properColoringEmbedding.invFun
          (Measure.map (Prod.snd : (Lattice → ZMod 3) × (Lattice → ZMod 3) →
            (Lattice → ZMod 3)) (c.law : Measure _)) :=
        (Measure.map_map (μ := (c.law : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3))))
          properColoringEmbedding.measurable_invFun measurable_snd).symm
      _ = Measure.map properColoringEmbedding.invFun
          (Measure.map (Subtype.val : ProperColoring → (Lattice → ZMod 3))
            (μ : Measure ProperColoring)) := by rw [hrawsnd]
      _ = Measure.map (properColoringEmbedding.invFun ∘
          (Subtype.val : ProperColoring → (Lattice → ZMod 3)))
            (μ : Measure ProperColoring) :=
        Measure.map_map properColoringEmbedding.measurable_invFun measurable_subtype_coe
      _ = (μ : Measure ProperColoring) := by
        rw [show properColoringEmbedding.invFun ∘
          (Subtype.val : ProperColoring → (Lattice → ZMod 3)) = id from
            funext properColoringEmbedding.leftInverse_invFun]
        exact Measure.map_id
  · let X : ((Lattice → ZMod 3) × (Lattice → ZMod 3)) →
        (↥(Set.univ \ C) → ZMod 3) := fun z x => z.1 x.1
    let X' : (ProperColoring × ProperColoring) →
        (↥(Set.univ \ C) → ZMod 3) := fun z x => z.1.1 x.1
    have hX : X =ᵐ[(c.law : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3)))]
        X' ∘ T := by
      filter_upwards [hproperFst] with z hz
      funext x
      exact (congrFun (val_properColoringEmbedding_invFun z.1 (hproper hz)) x.1).symm
    have hind : IndepFun (X' ∘ T) Prod.snd (c.law : Measure _) :=
      c.independent.congr hX Filter.EventuallyEq.rfl
    exact LimitCoupling.indepFun_map_of_comp hT measurable_id
      properColoringEmbedding.measurable_invFun
      (measurable_pi_lambda _ (fun x =>
        (((measurable_pi_apply x.1).comp measurable_subtype_coe).comp measurable_fst)))
      measurable_snd rfl rfl hind
  · intro x
    change (Measure.map T (c.law : Measure _)).real (coloringDisagreementAt x) ≤ r x
    rw [map_measureReal_apply hT (measurableSet_coloringDisagreementAt x)]
    have hsets : T ⁻¹' coloringDisagreementAt x =ᵐ[(c.law : Measure _)]
        LimitCoupling.disagreementAt (A := ZMod 3) x := by
      filter_upwards [hproperFst, hproperSnd] with z hz₁ hz₂
      apply propext
      change ((properColoringEmbedding.invFun z.1).1 x ≠
        (properColoringEmbedding.invFun z.2).1 x) ↔ z.1 x ≠ z.2 x
      rw [val_properColoringEmbedding_invFun z.1 (hproper hz₁),
        val_properColoringEmbedding_invFun z.2 (hproper hz₂)]
    exact (measureReal_congr hsets).trans_le (c.disagreement_le x)

/-- Arrows for which both supporting colours lie outside the removed-region
complement `S`; these are the arrows not retained by the coupling. -/
def arrowUnsupportedBy (S : Set Lattice) : Set (Axis × Lattice) :=
  {q | q.2 ∉ S ∨ q.2 - arrowPrevious q.1 ∉ S}

lemma mem_retained_arrows_iff {S : Set Lattice}
    {q : ↥(Set.univ \ arrowUnsupportedBy S)} :
    q.1.2 ∈ S ∧ q.1.2 - arrowPrevious q.1.1 ∈ S := by
  have h := q.2.2
  change ¬(q.1.2 ∉ S ∨ q.1.2 - arrowPrevious q.1.1 ∉ S) at h
  simpa only [not_or, not_not] using h

/-- Colour increment for one arrow, with predecessor and current colour
arguments kept uniform across the two orientations. -/
def arrowIncrementFromColors (i : Axis) (previous current : ZMod 3) : ℤ :=
  match i with
  | 0 => colorIncrement previous current
  | 1 => colorIncrement current previous

/-- An arrow computed directly from the two retained colours. -/
def retainedArrowField (S : Set Lattice) (e : S → ZMod 3)
    (q : ↥(Set.univ \ arrowUnsupportedBy S)) : ℤ :=
  arrowIncrementFromColors q.1.1
    (e ⟨q.1.2 - arrowPrevious q.1.1, (mem_retained_arrows_iff (q := q)).2⟩)
    (e ⟨q.1.2, (mem_retained_arrows_iff (q := q)).1⟩)

lemma measurable_arrowIncrementFromColors (i : Axis) :
    Measurable (fun p : ZMod 3 × ZMod 3 => arrowIncrementFromColors i p.1 p.2) :=
  Measurable.of_discrete

lemma measurable_retainedArrowField (S : Set Lattice) :
    Measurable (retainedArrowField S) := by
  apply measurable_pi_lambda
  rintro ⟨⟨i, x⟩, hq⟩
  let xp : S := ⟨x - arrowPrevious i, (mem_retained_arrows_iff
    (q := (⟨⟨i, x⟩, hq⟩ : ↥(Set.univ \ arrowUnsupportedBy S)))).2⟩
  let xc : S := ⟨x, (mem_retained_arrows_iff
    (q := (⟨⟨i, x⟩, hq⟩ : ↥(Set.univ \ arrowUnsupportedBy S)))).1⟩
  change Measurable (fun e : S → ZMod 3 =>
    arrowIncrementFromColors i (e xp) (e xc))
  have hpair : Measurable (fun e : S → ZMod 3 => (e xp, e xc)) :=
    (measurable_pi_apply xp).prodMk (measurable_pi_apply xc)
  change Measurable ((fun p : ZMod 3 × ZMod 3 =>
    arrowIncrementFromColors i p.1 p.2) ∘ fun e : S → ZMod 3 => (e xp, e xc))
  exact (measurable_arrowIncrementFromColors i).comp hpair

/-- Push a pair of colourings forward to their native square-ice environments. -/
def environmentCouplingMap : ProperColoring × ProperColoring → Environment × Environment :=
  Prod.map environmentOfColoring environmentOfColoring

lemma measurable_environmentCouplingMap : Measurable environmentCouplingMap := by
  exact measurable_environmentOfColoring.prodMap measurable_environmentOfColoring

/-- The retained-colour calculation agrees with the actual native arrow field
after pushing forward the colouring coupling. -/
lemma retainedArrowField_comp (S : Set Lattice) :
    (fun e : S → ZMod 3 => retainedArrowField S e) ∘
        (fun (z : ProperColoring × ProperColoring) (x : S) => z.1.1 x.1) =
      (fun (z : Environment × Environment) (q : ↥(Set.univ \ arrowUnsupportedBy S)) =>
        arrow q.1.1 z.1 q.1.2) ∘ environmentCouplingMap := by
  funext z q
  rcases q with ⟨⟨i, x⟩, hq⟩
  fin_cases i
  · exact (arrow_zero_environmentOfColoring z.1 x).symm
  · exact (arrow_one_environmentOfColoring z.1 x).symm

/-- Transport a proper-colouring exterior coupling to the exact native
square-ice interface.  The retained arrow domain is all arrow coordinates,
and the removed set consists precisely of arrows needing a removed colour. -/
noncomputable def nativeExteriorCouplingOfColoring
    (D : StationaryModel) (μ : ProbabilityMeasure ProperColoring)
    (hμ : Measure.map environmentOfColoring (μ : Measure ProperColoring) = D.π)
    (S : Set Lattice) (r : Lattice → ℝ)
    (c : NativeColoringExteriorCoupling μ S r) :
    NativeExteriorCoupling D Set.univ (arrowUnsupportedBy S)
      (fun q => r q.2 + r (q.2 - arrowPrevious q.1)) where
  law := c.law.map measurable_environmentCouplingMap.aemeasurable
  map_fst := by
    change Measure.map (Prod.fst : Environment × Environment → Environment)
      (Measure.map environmentCouplingMap (c.law : Measure _)) = D.π
    calc
      Measure.map (Prod.fst : Environment × Environment → Environment) (Measure.map environmentCouplingMap (c.law : Measure _)) =
          Measure.map ((Prod.fst : Environment × Environment → Environment) ∘ environmentCouplingMap) (c.law : Measure _) :=
        Measure.map_map (μ := (c.law : Measure (ProperColoring × ProperColoring)))
          measurable_fst measurable_environmentCouplingMap
      _ = Measure.map (environmentOfColoring ∘ (Prod.fst : ProperColoring × ProperColoring → ProperColoring)) (c.law : Measure _) := rfl
      _ = Measure.map environmentOfColoring
          (Measure.map (Prod.fst : ProperColoring × ProperColoring → ProperColoring) (c.law : Measure _)) :=
        (Measure.map_map (μ := (c.law : Measure (ProperColoring × ProperColoring)))
          measurable_environmentOfColoring measurable_fst).symm
      _ = Measure.map environmentOfColoring (μ : Measure ProperColoring) := by rw [c.map_fst]
      _ = D.π := hμ
  map_snd := by
    change Measure.map (Prod.snd : Environment × Environment → Environment)
      (Measure.map environmentCouplingMap (c.law : Measure _)) = D.π
    calc
      Measure.map (Prod.snd : Environment × Environment → Environment) (Measure.map environmentCouplingMap (c.law : Measure _)) =
          Measure.map ((Prod.snd : Environment × Environment → Environment) ∘ environmentCouplingMap) (c.law : Measure _) :=
        Measure.map_map (μ := (c.law : Measure (ProperColoring × ProperColoring)))
          measurable_snd measurable_environmentCouplingMap
      _ = Measure.map (environmentOfColoring ∘ (Prod.snd : ProperColoring × ProperColoring → ProperColoring)) (c.law : Measure _) := rfl
      _ = Measure.map environmentOfColoring
          (Measure.map (Prod.snd : ProperColoring × ProperColoring → ProperColoring) (c.law : Measure _)) :=
        (Measure.map_map (μ := (c.law : Measure (ProperColoring × ProperColoring)))
          measurable_environmentOfColoring measurable_snd).symm
      _ = Measure.map environmentOfColoring (μ : Measure ProperColoring) := by rw [c.map_snd]
      _ = D.π := hμ
  independent := by
    apply LimitCoupling.indepFun_map_of_comp
      (T := environmentCouplingMap)
      (X := fun (z : ProperColoring × ProperColoring) (x : S) => z.1.1 x.1)
      (Y := Prod.snd)
      (X' := fun (z : Environment × Environment)
        (q : ↥(Set.univ \ arrowUnsupportedBy S)) => arrow q.1.1 z.1 q.1.2)
      (Y' := Prod.snd)
      (u := fun e : S → ZMod 3 => retainedArrowField S e)
      (v := environmentOfColoring)
      measurable_environmentCouplingMap
      (measurable_retainedArrowField S)
      measurable_environmentOfColoring
      (measurable_pi_lambda _ (fun q => (measurable_arrow q.1.1 q.1.2).comp measurable_fst))
      measurable_snd
      (retainedArrowField_comp S)
      rfl
      c.independent
  disagreement_le := by
    intro q
    change (Measure.map environmentCouplingMap (c.law : Measure _)).real
      (arrowDisagreementAt q) ≤ _
    rw [map_measureReal_apply measurable_environmentCouplingMap
      (measurableSet_arrowDisagreementAt q)]
    calc
      (c.law : Measure _).real
          (environmentCouplingMap ⁻¹' arrowDisagreementAt q) ≤
          (c.law : Measure _).real
            (coloringDisagreementAt q.2 ∪
              coloringDisagreementAt (q.2 - arrowPrevious q.1)) :=
        measureReal_mono (preimage_arrowDisagreementAt_subset q) (measure_ne_top _ _)
      _ ≤ (c.law : Measure _).real (coloringDisagreementAt q.2) +
          (c.law : Measure _).real
            (coloringDisagreementAt (q.2 - arrowPrevious q.1)) :=
        measureReal_union_le _ _
      _ ≤ r q.2 + r (q.2 - arrowPrevious q.1) :=
        add_le_add (c.disagreement_le q.2) (c.disagreement_le _)



/-- Direct native square-ice exterior coupling from the existing raw-field
`LimitCoupling.ExteriorCoupling` interface. -/
noncomputable def nativeExteriorCouplingOfRawColoring
    (D : StationaryModel) (μ : ProbabilityMeasure ProperColoring)
    (hμ : Measure.map environmentOfColoring (μ : Measure ProperColoring) = D.π)
    (C : Set Lattice) (r : Lattice → ℝ)
    (c : LimitCoupling.ExteriorCoupling
      (μ.map measurable_subtype_coe.aemeasurable)
      (μ.map measurable_subtype_coe.aemeasurable) Set.univ C r) :
    NativeExteriorCoupling D Set.univ (arrowUnsupportedBy (Set.univ \ C))
      (fun q => r q.2 + r (q.2 - arrowPrevious q.1)) :=
  nativeExteriorCouplingOfColoring D μ hμ (Set.univ \ C) r
    (nativeColoringExteriorCouplingOfRaw μ C r c)

/-- Vertices outside the finite lattice cube of radius `R`. -/
def outsideColorCube (a : Lattice) (R : ℕ) : Set Lattice :=
  {x | x ∉ colorCube a R}

/-- If `x` is outside the radius-`t` cube and `u` has coordinate absolute
values at most one, then `x-u` is outside the radius-`t-1` cube. -/

lemma outsideColorCube_eq_univ_diff (a : Lattice) (R : ℕ) :
    outsideColorCube a R = Set.univ \ (colorCube a R : Set Lattice) := by
  ext x
  simp [outsideColorCube]

lemma outside_sub_of_not_mem_colorCube {a x u : Lattice} {t : ℕ}
    (ht : 1 ≤ t) (hu₁ : |u.1| ≤ 1) (hu₂ : |u.2| ≤ 1)
    (hx : x ∉ colorCube a t) : x - u ∉ colorCube a (t - 1) := by
  intro hp
  apply hx
  apply mem_colorCube.mpr
  have hp' := mem_colorCube.mp hp
  have htsub : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by
    rw [Nat.cast_sub ht]
    norm_num
  rw [htsub] at hp'
  have hp₁ := abs_le.mp hp'.1
  have hp₂ := abs_le.mp hp'.2
  have hu₁' := abs_le.mp hu₁
  have hu₂' := abs_le.mp hu₂
  simp only [Prod.fst_sub, Prod.snd_sub] at hp₁ hp₂
  constructor <;> apply abs_le.mpr <;> omega

/-- Both colours supporting an arrow outside `Q_t` lie outside `Q_{t-1}`. -/
lemma arrow_support_outsideColorCube {a : Lattice} {t : ℕ} (ht : 1 ≤ t)
    (i : Axis) {x : Lattice} (hx : x ∉ colorCube a t) :
    x ∈ outsideColorCube a (t - 1) ∧
      x - arrowPrevious i ∈ outsideColorCube a (t - 1) := by
  have hu (u : Lattice) (hu₁ : |u.1| ≤ 1) (hu₂ : |u.2| ≤ 1) :
      x - u ∉ colorCube a (t - 1) :=
    outside_sub_of_not_mem_colorCube ht hu₁ hu₂ hx
  constructor
  · change x ∉ colorCube a (t - 1)
    simpa only [sub_zero] using hu 0 (by simp) (by simp)
  · change x - arrowPrevious i ∉ colorCube a (t - 1)
    apply hu
    · fin_cases i <;> simp [arrowPrevious]
    · fin_cases i <;> simp [arrowPrevious]

lemma mem_retained_arrows_of_support {S : Set Lattice} {q : Axis × Lattice}
    (hx : q.2 ∈ S) (hp : q.2 - arrowPrevious q.1 ∈ S) :
    q ∈ Set.univ \ arrowUnsupportedBy S := by
  exact ⟨Set.mem_univ _, by simp [arrowUnsupportedBy, hx, hp]⟩

/-- The exact retained domain of the transported coupling contains every
arrow whose base vertex is outside `Q_t`, when the retained colours are the
complement of `Q_{t-1}`. -/
lemma mem_retained_arrows_of_not_mem_colorCube {a : Lattice} {t : ℕ}
    (ht : 1 ≤ t) {q : Axis × Lattice} (hq : q.2 ∉ colorCube a t) :
    q ∈ Set.univ \ arrowUnsupportedBy (outsideColorCube a (t - 1)) := by
  obtain ⟨hx, hp⟩ := arrow_support_outsideColorCube ht q.1 hq
  exact mem_retained_arrows_of_support hx hp

end
end SquareIce.RaySpinka.NativeColoringCoupling
