import SquareIce.Probability.RaySpinkaOneSiteConditional

set_option warningAsError true
set_option autoImplicit false

/-!
# Finite-interior conditional cylinders of the alternating-boundary limit

The accepted one-site replacement is extended here to simultaneous replacement
of an arbitrary finite set.  The exterior observation separates that set from
the unobserved coordinates.  Finite-source uniform measure plus a literal
bijection gives equal masses for every two locally compatible interior
patterns.  These identities pass to every actual large-diamond weak limit.

No maximal-entropy, local-mixing, balanced-law, or infinite-exterior DLR
hypothesis is used.  The statement is a finite-observation conditional-cylinder
identity, not a balanced arrow identification or a full joint kernel.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.RaySpinka.FiniteInteriorConditional

open SquareIce.RaySpinka SquareIce.TorusLimit SquareIce.TorusLimit.M7
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.OneSiteConditional
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess

noncomputable section

local instance finiteInteriorPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

private lemma adjacent_symm {v w : ℤ × ℤ} (h : ColoringAdjacent v w) :
    ColoringAdjacent w v := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))

/-- Values assigned to a finite interior. -/
abbrev InteriorPattern (I : Finset (ℤ × ℤ)) := I → ZMod 3

/-- Extend an interior pattern by an arbitrary default; only values on `I`
matter below. -/
noncomputable def globalizePattern {I : Finset (ℤ × ℤ)}
    (α : InteriorPattern I) : ℤ × ℤ → ZMod 3 := by
  classical
  exact fun w => if hw : w ∈ I then α ⟨w, hw⟩ else 0

@[simp] lemma globalizePattern_of_mem {I : Finset (ℤ × ℤ)}
    (α : InteriorPattern I) {w : ℤ × ℤ} (hw : w ∈ I) :
    globalizePattern α w = α ⟨w, hw⟩ := by
  simp [globalizePattern, hw]

/-- A coloured exterior cylinder together with a complete prescribed pattern
on a finite interior. -/
def finiteInteriorCylinder (I J : Finset (ℤ × ℤ))
    (ξ : ℤ × ℤ → ZMod 3) (α : InteriorPattern I) : Set ProperColoring :=
  finiteColoringCylinder J ξ ∩ finiteColoringCylinder I (globalizePattern α)

lemma isClopen_finiteInteriorCylinder (I J : Finset (ℤ × ℤ))
    (ξ : ℤ × ℤ → ZMod 3) (α : InteriorPattern I) :
    IsClopen (finiteInteriorCylinder I J ξ α) :=
  (isClopen_finiteColoringCylinder J ξ).inter
    (isClopen_finiteColoringCylinder I (globalizePattern α))

@[simp] lemma globalizePattern_eq_of_mem_cylinder {I : Finset (ℤ × ℤ)}
    {α : InteriorPattern I} {c : ProperColoring}
    (hc : c ∈ finiteColoringCylinder I (globalizePattern α))
    (v : I) : c.1 v.1 = α v := by
  have h := hc v.1 v.2
  simpa only [globalizePattern_of_mem α v.2,
    show (⟨v.1, v.2⟩ : I) = v from rfl] using h

/-- The graph constraints involving `I` that a proposed pattern must satisfy
against the observed exterior. -/
def FiniteInteriorCompatible (I : Finset (ℤ × ℤ))
    (ξ : ℤ × ℤ → ZMod 3) (α : InteriorPattern I) : Prop :=
  (∀ v w : I, ColoringAdjacent v.1 w.1 → α v ≠ α w) ∧
    ∀ v : I, ∀ w : ℤ × ℤ, w ∉ I → ColoringAdjacent v.1 w → α v ≠ ξ w

/-- The finite set of compatible interior patterns; this is computed from the
actual adjacency and exterior colours, not postulated as a Gibbs input. -/
noncomputable def compatibleInteriorPatterns (I : Finset (ℤ × ℤ))
    (ξ : ℤ × ℤ → ZMod 3) : Finset (InteriorPattern I) := by
  classical
  exact Finset.univ.filter fun α => FiniteInteriorCompatible I ξ α

@[simp] lemma mem_compatibleInteriorPatterns {I : Finset (ℤ × ℤ)}
    {ξ : ℤ × ℤ → ZMod 3} {α : InteriorPattern I} :
    α ∈ compatibleInteriorPatterns I ξ ↔ FiniteInteriorCompatible I ξ α := by
  classical
  simp [compatibleInteriorPatterns]

/-- The observed boundary contains every neighbour of `I` not already in `I`. -/
def ObservedExteriorBoundary (I J : Finset (ℤ × ℤ)) : Prop :=
  ∀ v ∈ I, ∀ w : ℤ × ℤ, w ∉ I → ColoringAdjacent v w → w ∈ J

/-- Simultaneously replace the values on `I` in an actual finite alternating-
boundary colouring. -/
noncomputable def replaceInteriorValues (D I : Finset (ℤ × ℤ))
    (α : InteriorPattern I) (c : Coloring (squareLatticeModel D 0 1)) : D → ZMod 3 := by
  classical
  exact fun w => if hw : w.1 ∈ I then α ⟨w.1, hw⟩ else c.1 w

@[simp] lemma replaceInteriorValues_of_mem {D I : Finset (ℤ × ℤ)}
    {α : InteriorPattern I} {c : Coloring (squareLatticeModel D 0 1)}
    {w : D} (hw : w.1 ∈ I) :
    replaceInteriorValues D I α c w = α ⟨w.1, hw⟩ := by
  simp [replaceInteriorValues, hw]

@[simp] lemma replaceInteriorValues_of_not_mem {D I : Finset (ℤ × ℤ)}
    {α : InteriorPattern I} {c : Coloring (squareLatticeModel D 0 1)}
    {w : D} (hw : w.1 ∉ I) :
    replaceInteriorValues D I α c w = c.1 w := by
  simp [replaceInteriorValues, hw]

/-- Package a simultaneous replacement.  Only the observed exterior cylinder,
not agreement at every unobserved coordinate, is required. -/
noncomputable def replaceInterior (D I J : Finset (ℤ × ℤ))
    (hID : I ⊆ D) (hinternal : ∀ v : I,
      (⟨v.1, hID v.2⟩ : D) ∉ internalBoundary D)
    (_hIJ : Disjoint I J) (hboundary : ObservedExteriorBoundary I J)
    (ξ : ℤ × ℤ → ZMod 3) (α : InteriorPattern I)
    (hα : FiniteInteriorCompatible I ξ α)
    (c : Coloring (squareLatticeModel D 0 1))
    (hc : ∀ w ∈ J, extendColor D c w = ξ w) :
    Coloring (squareLatticeModel D 0 1) where
  val := replaceInteriorValues D I α c
  property := by
    constructor
    · intro z w hzw heq
      by_cases hzI : z.1 ∈ I
      · by_cases hwI : w.1 ∈ I
        · have hα' := hα.1 ⟨z.1, hzI⟩ ⟨w.1, hwI⟩ hzw
          apply hα'
          simpa only [replaceInteriorValues_of_mem hzI,
            replaceInteriorValues_of_mem hwI] using heq
        · have hwJ : w.1 ∈ J := hboundary z.1 hzI w.1 hwI hzw
          have hwext : extendColor D c w.1 = ξ w.1 := hc w.1 hwJ
          have hcomp := hα.2 ⟨z.1, hzI⟩ w.1 hwI hzw
          apply hcomp
          rw [← hwext]
          simpa only [extendColor, dif_pos w.2, replaceInteriorValues_of_mem hzI,
            replaceInteriorValues_of_not_mem hwI] using heq
      · by_cases hwI : w.1 ∈ I
        · have hzJ : z.1 ∈ J :=
            hboundary w.1 hwI z.1 hzI (adjacent_symm hzw)
          have hzext : extendColor D c z.1 = ξ z.1 := hc z.1 hzJ
          have hcomp := hα.2 ⟨w.1, hwI⟩ z.1 hzI (adjacent_symm hzw)
          apply hcomp
          rw [← hzext]
          simpa only [extendColor, dif_pos z.2, replaceInteriorValues_of_mem hwI,
            replaceInteriorValues_of_not_mem hzI] using heq.symm
        · apply c.2.1 z w hzw
          simpa only [replaceInteriorValues_of_not_mem hzI,
            replaceInteriorValues_of_not_mem hwI] using heq
    · intro w hw
      have hwI : w.1 ∉ I := by
        intro hwI
        exact hinternal ⟨w.1, hwI⟩ hw
      rw [replaceInteriorValues_of_not_mem hwI]
      exact c.2.2 w hw

lemma extendColor_replaceInterior (D I J : Finset (ℤ × ℤ))
    (hID : I ⊆ D) (hinternal : ∀ v : I,
      (⟨v.1, hID v.2⟩ : D) ∉ internalBoundary D)
    (hIJ : Disjoint I J) (hboundary : ObservedExteriorBoundary I J)
    (ξ : ℤ × ℤ → ZMod 3) (α : InteriorPattern I)
    (hα : FiniteInteriorCompatible I ξ α)
    (c : Coloring (squareLatticeModel D 0 1))
    (hc : ∀ w ∈ J, extendColor D c w = ξ w) (w : ℤ × ℤ) :
    extendColor D (replaceInterior D I J hID hinternal hIJ hboundary ξ α hα c hc) w =
      if hw : w ∈ I then α ⟨w, hw⟩ else extendColor D c w := by
  classical
  by_cases hwI : w ∈ I
  · have hwD : w ∈ D := hID hwI
    simp [extendColor, hwD, hwI, replaceInterior, replaceInteriorValues]
  · by_cases hwD : w ∈ D
    · simp [extendColor, hwD, hwI, replaceInterior, replaceInteriorValues]
    · simp [extendColor, hwD, hwI]

lemma replaceInterior_at (D I J : Finset (ℤ × ℤ))
    (hID : I ⊆ D) (hinternal : ∀ v : I,
      (⟨v.1, hID v.2⟩ : D) ∉ internalBoundary D)
    (hIJ : Disjoint I J) (hboundary : ObservedExteriorBoundary I J)
    (ξ : ℤ × ℤ → ZMod 3) (α : InteriorPattern I)
    (hα : FiniteInteriorCompatible I ξ α)
    (c : Coloring (squareLatticeModel D 0 1))
    (hc : ∀ w ∈ J, extendColor D c w = ξ w) (v : I) :
    extendColor D (replaceInterior D I J hID hinternal hIJ hboundary ξ α hα c hc) v.1 =
      α v := by
  rw [extendColor_replaceInterior]
  simp only [v.2, dif_pos, show (⟨v.1, v.2⟩ : I) = v from rfl]

lemma replaceInterior_exterior (D I J : Finset (ℤ × ℤ))
    (hID : I ⊆ D) (hinternal : ∀ v : I,
      (⟨v.1, hID v.2⟩ : D) ∉ internalBoundary D)
    (hIJ : Disjoint I J) (hboundary : ObservedExteriorBoundary I J)
    (ξ : ℤ × ℤ → ZMod 3) (α : InteriorPattern I)
    (hα : FiniteInteriorCompatible I ξ α)
    (c : Coloring (squareLatticeModel D 0 1))
    (hc : ∀ w ∈ J, extendColor D c w = ξ w) {w : ℤ × ℤ} (hw : w ∉ I) :
    extendColor D (replaceInterior D I J hID hinternal hIJ hboundary ξ α hα c hc) w =
      extendColor D c w := by
  rw [extendColor_replaceInterior]
  simp [hw]

/-- The replacement lies in the cylinder determined by the target pattern. -/
lemma extendedProperColoring_replaceInterior_mem (D I J : Finset (ℤ × ℤ))
    (hID : I ⊆ D) (hinternal : ∀ v : I,
      (⟨v.1, hID v.2⟩ : D) ∉ internalBoundary D)
    (hIJ : Disjoint I J) (hboundary : ObservedExteriorBoundary I J)
    (ξ : ℤ × ℤ → ZMod 3) (α : InteriorPattern I)
    (hα : FiniteInteriorCompatible I ξ α)
    (c : Coloring (squareLatticeModel D 0 1))
    (hc : ∀ w ∈ J, extendColor D c w = ξ w) :
    extendedProperColoring D
      (replaceInterior D I J hID hinternal hIJ hboundary ξ α hα c hc) ∈
        finiteInteriorCylinder I J ξ α := by
  constructor
  · intro w hwJ
    change extendColor D
      (replaceInterior D I J hID hinternal hIJ hboundary ξ α hα c hc) w = ξ w
    have hwI : w ∉ I := by
      intro hwI
      exact Finset.disjoint_left.mp hIJ hwI hwJ
    rw [replaceInterior_exterior D I J hID hinternal hIJ hboundary ξ α hα c hc hwI]
    exact hc w hwJ
  · intro w hwI
    change extendColor D
      (replaceInterior D I J hID hinternal hIJ hboundary ξ α hα c hc) w =
        globalizePattern α w
    rw [replaceInterior_at D I J hID hinternal hIJ hboundary ξ α hα c hc ⟨w, hwI⟩]
    exact (globalizePattern_of_mem α hwI).symm

/-- Finite-source masses of any two compatible finite-interior joint cylinders
coincide.  The proof is a two-sided simultaneous-replacement bijection. -/
theorem extendedColoringLaw_finiteInterior_joint_eq
    (D I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3)
    (hID : I ⊆ D) (hinternal : ∀ v : I,
      (⟨v.1, hID v.2⟩ : D) ∉ internalBoundary D)
    (hIJ : Disjoint I J) (hboundary : ObservedExteriorBoundary I J)
    (α β : InteriorPattern I)
    (hα : FiniteInteriorCompatible I ξ α)
    (hβ : FiniteInteriorCompatible I ξ β) :
    (extendedColoringLaw D).toOuterMeasure (finiteInteriorCylinder I J ξ α) =
    (extendedColoringLaw D).toOuterMeasure (finiteInteriorCylinder I J ξ β) := by
  classical
  let _ : Nonempty (Coloring (squareLatticeModel D 0 1)) :=
    squareLatticeColoringNonempty D (by decide)
  let A := (extendedProperColoring D) ⁻¹' finiteInteriorCylinder I J ξ α
  let B := (extendedProperColoring D) ⁻¹' finiteInteriorCylinder I J ξ β
  have hobs (c : Coloring (squareLatticeModel D 0 1))
      (hc : c ∈ A ∪ B) : ∀ w ∈ J, extendColor D c w = ξ w := by
    intro w hwJ
    rcases hc with hc | hc
    · exact hc.1 w hwJ
    · exact hc.1 w hwJ
  have hcard : Fintype.card A = Fintype.card B := by
    apply Fintype.card_congr
    let f : A → B := fun c =>
      let hcJ := hobs c.1 (Or.inl c.2)
      ⟨replaceInterior D I J hID hinternal hIJ hboundary ξ β hβ c.1 hcJ,
        extendedProperColoring_replaceInterior_mem D I J hID hinternal hIJ hboundary
          ξ β hβ c.1 hcJ⟩
    let g : B → A := fun c =>
      let hcJ := hobs c.1 (Or.inr c.2)
      ⟨replaceInterior D I J hID hinternal hIJ hboundary ξ α hα c.1 hcJ,
        extendedProperColoring_replaceInterior_mem D I J hID hinternal hIJ hboundary
          ξ α hα c.1 hcJ⟩
    have hfg : ∀ c, f (g c) = c := by
      intro c
      apply Subtype.ext
      apply Subtype.ext
      funext w
      by_cases hwI : w.1 ∈ I
      · change replaceInteriorValues D I β
          (replaceInterior D I J hID hinternal hIJ hboundary ξ α hα c.1 (hobs c.1 (Or.inr c.2))) w = c.1.1 w
        rw [replaceInteriorValues_of_mem hwI]
        have hcβ : c.1.1 w = β ⟨w.1, hwI⟩ :=
          by simpa only [extendedProperColoring, extendColor, dif_pos w.2] using
            globalizePattern_eq_of_mem_cylinder c.2.2 ⟨w.1, hwI⟩
        exact hcβ.symm
      · change replaceInteriorValues D I β
          (replaceInterior D I J hID hinternal hIJ hboundary ξ α hα c.1 (hobs c.1 (Or.inr c.2))) w = c.1.1 w
        rw [replaceInteriorValues_of_not_mem hwI]
        exact replaceInteriorValues_of_not_mem hwI
    have hgf : ∀ c, g (f c) = c := by
      intro c
      apply Subtype.ext
      apply Subtype.ext
      funext w
      by_cases hwI : w.1 ∈ I
      · change replaceInteriorValues D I α
          (replaceInterior D I J hID hinternal hIJ hboundary ξ β hβ c.1 (hobs c.1 (Or.inl c.2))) w = c.1.1 w
        rw [replaceInteriorValues_of_mem hwI]
        have hcα : c.1.1 w = α ⟨w.1, hwI⟩ :=
          by simpa only [extendedProperColoring, extendColor, dif_pos w.2] using
            globalizePattern_eq_of_mem_cylinder c.2.2 ⟨w.1, hwI⟩
        exact hcα.symm
      · change replaceInteriorValues D I α
          (replaceInterior D I J hID hinternal hIJ hboundary ξ β hβ c.1 (hobs c.1 (Or.inl c.2))) w = c.1.1 w
        rw [replaceInteriorValues_of_not_mem hwI]
        exact replaceInteriorValues_of_not_mem hwI
    exact ⟨f, g, hgf, hfg⟩
  unfold extendedColoringLaw
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  unfold squareLatticeUniformLaw
  change (PMF.uniformOfFintype _).toOuterMeasure A = (PMF.uniformOfFintype _).toOuterMeasure B
  rw [PMF.toOuterMeasure_uniformOfFintype_apply,
    PMF.toOuterMeasure_uniformOfFintype_apply, hcard]

/-- Probability-measure form of the finite simultaneous exchange identity. -/
theorem extendedColoringProbability_finiteInterior_joint_eq
    (D I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3)
    (hID : I ⊆ D) (hinternal : ∀ v : I,
      (⟨v.1, hID v.2⟩ : D) ∉ internalBoundary D)
    (hIJ : Disjoint I J) (hboundary : ObservedExteriorBoundary I J)
    (α β : InteriorPattern I)
    (hα : FiniteInteriorCompatible I ξ α)
    (hβ : FiniteInteriorCompatible I ξ β) :
    (extendedColoringProbability D : Measure ProperColoring).real
      (finiteInteriorCylinder I J ξ α) =
    (extendedColoringProbability D : Measure ProperColoring).real
      (finiteInteriorCylinder I J ξ β) := by
  change ((extendedColoringLaw D).toMeasure (finiteInteriorCylinder I J ξ α)).toReal =
    ((extendedColoringLaw D).toMeasure (finiteInteriorCylinder I J ξ β)).toReal
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (isClopen_finiteInteriorCylinder _ _ _ _).1.measurableSet,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _
      (isClopen_finiteInteriorCylinder _ _ _ _).1.measurableSet]
  exact congrArg ENNReal.toReal
    (extendedColoringLaw_finiteInterior_joint_eq D I J ξ hID hinternal hIJ hboundary
      α β hα hβ)

/-- Every clopen cylinder has convergent real mass under a weak limit. -/
theorem tendsto_real_of_isClopen_finiteInterior
    {ν : ℕ → ProbabilityMeasure ProperColoring} {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto ν atTop (𝓝 μ)) {C : Set ProperColoring} (hC : IsClopen C) :
    Tendsto (fun n => (ν n : Measure ProperColoring).real C) atTop
      (𝓝 ((μ : Measure ProperColoring).real C)) := by
  have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ)
    (BoundedContinuousFunction.indicator C hC)
  simpa only [Function.comp_def, BoundedContinuousFunction.indicator_apply,
    Pi.one_apply, integral_indicator_one hC.1.measurableSet] using hweak

/-- Simultaneous finite-interior exchange at every actual large-diamond weak
limit. -/
theorem largeDiamond_finiteInterior_joint_eq
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3)
    (hIJ : Disjoint I J) (hboundary : ObservedExteriorBoundary I J)
    (α β : InteriorPattern I)
    (hα : FiniteInteriorCompatible I ξ α)
    (hβ : FiniteInteriorCompatible I ξ β) :
    (μ : Measure ProperColoring).real (finiteInteriorCylinder I J ξ α) =
    (μ : Measure ProperColoring).real (finiteInteriorCylinder I J ξ β) := by
  have hA := tendsto_real_of_isClopen_finiteInterior hμ
    (isClopen_finiteInteriorCylinder I J ξ α)
  have hB := tendsto_real_of_isClopen_finiteInterior hμ
    (isClopen_finiteInteriorCylinder I J ξ β)
  apply tendsto_nhds_unique hA
  apply hB.congr'
  have hcover : ∀ᶠ n in atTop, ∀ w ∈ I ∪ J,
      w ∈ (sourceLargeDiamond 0 n).enclosed := by
    exact (Finset.eventually_all (I ∪ J)).2 fun w _ => sourceLargeDiamond_exhausts 0 w
  filter_upwards [hcover] with n hn
  have hID : I ⊆ (sourceLargeDiamond 0 n).enclosed := fun w hw =>
    hn w (Finset.mem_union_left J hw)
  have hnb : ∀ v ∈ I, ∀ w, ColoringAdjacent v w →
      w ∈ (sourceLargeDiamond 0 n).enclosed := by
    intro v hv w hvw
    by_cases hwI : w ∈ I
    · exact hID hwI
    · exact hn w (Finset.mem_union_right I (hboundary v hv w hwI hvw))
  have hinternal : ∀ v : I,
      (⟨v.1, hID v.2⟩ : (sourceLargeDiamond 0 n).enclosed) ∉
        internalBoundary (sourceLargeDiamond 0 n).enclosed := by
    intro v
    simp only [mem_internalBoundary, not_or, not_not]
    refine ⟨hnb v.1 v.2 _ (Or.inl rfl), hnb v.1 v.2 _ (Or.inr (Or.inr (Or.inl rfl))), ?_, ?_⟩
    · exact hnb v.1 v.2 _ (Or.inr (Or.inl (by cases v; simp [east, west])))
    · exact hnb v.1 v.2 _ (Or.inr (Or.inr (Or.inr (by cases v; simp [north, south]))))
  exact (extendedColoringProbability_finiteInterior_joint_eq
    (sourceLargeDiamond 0 n).enclosed I J ξ hID hinternal hIJ hboundary α β hα hβ).symm

/-- Decompose a charged exterior cylinder by its complete restriction to `I`. -/
lemma finiteColoringCylinder_eq_iUnion_finiteInterior
    (I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3) :
    finiteColoringCylinder J ξ =
      ⋃ α : InteriorPattern I, finiteInteriorCylinder I J ξ α := by
  classical
  ext c
  constructor
  · intro hc
    simp only [Set.mem_iUnion]
    let α : InteriorPattern I := fun v => c.1 v.1
    refine ⟨α, hc, ?_⟩
    intro w hwI
    rw [globalizePattern_of_mem α hwI]
  · intro hc
    simp only [Set.mem_iUnion] at hc
    obtain ⟨α, hc⟩ := hc
    exact hc.1

lemma pairwiseDisjoint_finiteInteriorCylinders
    (I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3) :
    Pairwise (fun α β : InteriorPattern I => Disjoint
      (finiteInteriorCylinder I J ξ α) (finiteInteriorCylinder I J ξ β)) := by
  intro α β hαβ
  simp only [Set.disjoint_left]
  intro c hca hcb
  apply hαβ
  funext v
  have ha := globalizePattern_eq_of_mem_cylinder hca.2 v
  have hb := globalizePattern_eq_of_mem_cylinder hcb.2 v
  exact ha.symm.trans hb

lemma measureReal_exterior_eq_sum_finiteInterior
    (μ : Measure ProperColoring) [IsFiniteMeasure μ]
    (I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3) :
    μ.real (finiteColoringCylinder J ξ) =
      ∑ α : InteriorPattern I, μ.real (finiteInteriorCylinder I J ξ α) := by
  rw [finiteColoringCylinder_eq_iUnion_finiteInterior]
  exact measureReal_iUnion_fintype (pairwiseDisjoint_finiteInteriorCylinders I J ξ)
    (fun _ => (isClopen_finiteInteriorCylinder _ _ _ _).1.measurableSet)

/-- A pattern violating one adjacency constraint has an empty joint cylinder. -/
theorem finiteInteriorCylinder_eq_empty_of_not_compatible
    (I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3)
    (hboundary : ObservedExteriorBoundary I J) (α : InteriorPattern I)
    (hα : ¬ FiniteInteriorCompatible I ξ α) :
    finiteInteriorCylinder I J ξ α = ∅ := by
  classical
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨c, hc⟩
  have hp := (isProperColoring_iff_adjacent c.1).mp c.2
  by_cases hint : ∀ v w : I, ColoringAdjacent v.1 w.1 → α v ≠ α w
  · have hext : ¬ ∀ v : I, ∀ w : ℤ × ℤ, w ∉ I →
        ColoringAdjacent v.1 w → α v ≠ ξ w := by
      intro hext
      exact hα ⟨hint, hext⟩
    push Not at hext
    obtain ⟨v, w, hwI, hvw, hval⟩ := hext
    have hwJ : w ∈ J := hboundary v.1 v.2 w hwI hvw
    apply hp v.1 w hvw
    calc
      c.1 v.1 = α v := globalizePattern_eq_of_mem_cylinder hc.2 v
      _ = ξ w := hval
      _ = c.1 w := (hc.1 w hwJ).symm
  · push Not at hint
    obtain ⟨v, w, hvw, hval⟩ := hint
    apply hp v.1 w.1 hvw
    calc
      c.1 v.1 = α v := globalizePattern_eq_of_mem_cylinder hc.2 v
      _ = α w := hval
      _ = c.1 w.1 := (globalizePattern_eq_of_mem_cylinder hc.2 w).symm

/-- Exact normalization over all compatible finite-interior patterns. -/
theorem measureReal_exterior_eq_card_mul_finiteInterior_of_exchange
    (μ : Measure ProperColoring) [IsFiniteMeasure μ]
    (I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3)
    (hboundary : ObservedExteriorBoundary I J) (α : InteriorPattern I)
    (_hα : FiniteInteriorCompatible I ξ α)
    (hexchange : ∀ β : InteriorPattern I, FiniteInteriorCompatible I ξ β →
      μ.real (finiteInteriorCylinder I J ξ β) = μ.real (finiteInteriorCylinder I J ξ α)) :
    μ.real (finiteColoringCylinder J ξ) =
      (compatibleInteriorPatterns I ξ).card * μ.real (finiteInteriorCylinder I J ξ α) := by
  classical
  rw [measureReal_exterior_eq_sum_finiteInterior]
  rw [← Finset.sum_subset (Finset.subset_univ (compatibleInteriorPatterns I ξ))]
  · calc
      (∑ β ∈ compatibleInteriorPatterns I ξ, μ.real (finiteInteriorCylinder I J ξ β)) =
          ∑ _β ∈ compatibleInteriorPatterns I ξ, μ.real (finiteInteriorCylinder I J ξ α) := by
        apply Finset.sum_congr rfl
        intro β hβ
        exact hexchange β (mem_compatibleInteriorPatterns.mp hβ)
      _ = (compatibleInteriorPatterns I ξ).card * μ.real (finiteInteriorCylinder I J ξ α) := by
        simp
  · intro β _hβuniv hβ
    have hnβ : ¬ FiniteInteriorCompatible I ξ β := by
      simpa only [mem_compatibleInteriorPatterns] using hβ
    rw [finiteInteriorCylinder_eq_empty_of_not_compatible I J ξ hboundary β hnβ]
    simp

/-- **Actual uniform finite-interior posterior of the large-diamond limit.**
The exterior observation is finite, separates `I`, and has positive mass. -/
theorem largeDiamond_finiteInterior_posterior
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3)
    (hIJ : Disjoint I J) (hboundary : ObservedExteriorBoundary I J)
    (α : InteriorPattern I) :
    (μ : Measure ProperColoring).real (finiteInteriorCylinder I J ξ α) =
      (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ) *
        if FiniteInteriorCompatible I ξ α then
          (((compatibleInteriorPatterns I ξ).card : ℝ)⁻¹) else 0 := by
  classical
  by_cases hα : FiniteInteriorCompatible I ξ α
  · rw [if_pos hα]
    have hnorm := measureReal_exterior_eq_card_mul_finiteInterior_of_exchange
      (μ : Measure ProperColoring) I J ξ hboundary α hα (fun β hβ =>
        largeDiamond_finiteInterior_joint_eq hμ I J ξ hIJ hboundary β α hβ hα)
    have hcardNat : 0 < (compatibleInteriorPatterns I ξ).card :=
      Finset.card_pos.mpr ⟨α, mem_compatibleInteriorPatterns.mpr hα⟩
    have hcard : ((compatibleInteriorPatterns I ξ).card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hcardNat)
    calc
      (μ : Measure ProperColoring).real (finiteInteriorCylinder I J ξ α) =
          (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ) /
            ((compatibleInteriorPatterns I ξ).card : ℝ) := by
        apply (eq_div_iff hcard).2
        simpa only [mul_comm] using hnorm.symm
      _ = _ := by rw [div_eq_mul_inv]
  · rw [if_neg hα, mul_zero,
      finiteInteriorCylinder_eq_empty_of_not_compatible I J ξ hboundary α hα]
    simp

/-- Public finite-interior conditional-cylinder interface on the actual proper-
colouring space. -/
def HasUniformFiniteInteriorPosterior (μ : ProbabilityMeasure ProperColoring) : Prop :=
  ∀ (I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3),
    Disjoint I J → ObservedExteriorBoundary I J →
    ∀ α : InteriorPattern I,
      (μ : Measure ProperColoring).real (finiteInteriorCylinder I J ξ α) =
        (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ) *
          if FiniteInteriorCompatible I ξ α then
            (((compatibleInteriorPatterns I ξ).card : ℝ)⁻¹) else 0

theorem largeDiamond_hasUniformFiniteInteriorPosterior
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    HasUniformFiniteInteriorPosterior μ := by
  intro I J ξ hIJ hboundary α
  exact largeDiamond_finiteInterior_posterior hμ I J ξ hIJ hboundary α

end
end SquareIce.RaySpinka.FiniteInteriorConditional
