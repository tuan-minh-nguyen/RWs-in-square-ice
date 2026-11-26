import SquareIce.TorusLimit.ConditionalCylinderMixing

/-!
# Native rectangular square-ice tori and diagonal reduction

The finite carrier is literally `ZMod M × ZMod L`. Its arrows and ice rule use
`Environment.Torus` orientation: axis zero is `(1,0)`, axis one is `(0,1)`,
and the ice rule compares arrows at `x` and `x-e_i`.

`rectProbability m l` has side lengths `m+1` and `l+1`, exactly as
`torusProbability n` has side length `n+1`. Square specialization is proved
against the existing native configuration, periodic lift, and uniform law.
The arbitrary-product-filter limit is an explicitly named mathematical input,
not an axiom. No balanced-sector or high-probability comparison is asserted.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Vertices of the native rectangular torus `ZMod M × ZMod L`. -/
abbrev RectVertex (M L : ℕ) := ZMod M × ZMod L

/-- An arrow field on the rectangular torus, with native axis ordering. -/
@[ext] structure RectConfiguration (M L : ℕ) where
  arrow : RectVertex M L → Fin 2 → Arrow

/-- The two positively oriented rectangular coordinate steps. -/
def rectStep (M L : ℕ) (i : Fin 2) : RectVertex M L :=
  if i = 0 then (1, 0) else (0, 1)

/-- Translation follows `(τ_z ω)(x) = ω(x+z)`, as on the native square torus. -/
def rectTranslate {M L : ℕ} (z : RectVertex M L)
    (ω : RectConfiguration M L) : RectConfiguration M L :=
  ⟨fun x i => ω.arrow (x + z) i⟩

/-- Rectangular translations form an additive action. -/
instance rectConfigurationAddAction (M L : ℕ) :
    AddAction (RectVertex M L) (RectConfiguration M L) where
  vadd := rectTranslate
  zero_vadd ω := by
    apply RectConfiguration.ext
    funext x i
    change ω.arrow (x + 0) i = ω.arrow x i
    rw [add_zero]
  add_vadd z₁ z₂ ω := by
    apply RectConfiguration.ext
    funext x i
    change (rectTranslate (z₁ + z₂) ω).arrow x i =
      (rectTranslate z₁ (rectTranslate z₂ ω)).arrow x i
    simp only [rectTranslate]
    congr 1
    abel

@[simp] lemma rectConfiguration_vadd_arrow {M L : ℕ} (z : RectVertex M L)
    (ω : RectConfiguration M L) (x : RectVertex M L) (i : Fin 2) :
    (z +ᵥ ω).arrow x i = ω.arrow (x + z) i := rfl

/-- The ice rule at a rectangular vertex, with incoming arrows at `x-e_i`. -/
def RectIceAt {M L : ℕ} (ω : RectConfiguration M L)
    (x : RectVertex M L) : Prop :=
  ∑ i, ((ω.arrow x i).value - (ω.arrow (x - rectStep M L i) i).value) = 0

/-- The ice rule at every vertex of the rectangular torus. -/
def RectIceConfiguration {M L : ℕ} (ω : RectConfiguration M L) : Prop :=
  ∀ x, RectIceAt ω x

/-- Translation preserves the rectangular ice rule. -/
lemma rectIce_translate {M L : ℕ} (z : RectVertex M L)
    (ω : RectConfiguration M L) (hω : RectIceConfiguration ω) :
    RectIceConfiguration (z +ᵥ ω) := by
  intro x
  simpa [RectIceAt, sub_add_eq_add_sub] using hω (x + z)

/-- The actual finite six-vertex state space on a rectangular torus. -/
def RectIceEnvironment (M L : ℕ) :=
  {ω : RectConfiguration M L // RectIceConfiguration ω}

/-- The induced translation action on actual rectangular ice environments. -/
instance rectIceEnvironmentAddAction (M L : ℕ) :
    AddAction (RectVertex M L) (RectIceEnvironment M L) where
  vadd z ω := ⟨z +ᵥ ω.1, rectIce_translate z ω.1 ω.2⟩
  zero_vadd ω := by
    apply Subtype.ext
    exact zero_vadd (RectVertex M L) ω.1
  add_vadd z₁ z₂ ω := by
    apply Subtype.ext
    exact add_vadd z₁ z₂ ω.1

@[simp] lemma rectIceEnvironment_vadd_arrow {M L : ℕ} (z : RectVertex M L)
    (ω : RectIceEnvironment M L) (x : RectVertex M L) (i : Fin 2) :
    (z +ᵥ ω).1.arrow x i = ω.1.arrow (x + z) i := rfl

/-- The constant-forward rectangular configuration. -/
def rectAllForwardConfiguration (M L : ℕ) : RectConfiguration M L :=
  ⟨fun _ _ => .forward⟩

/-- The constant-forward field satisfies the rectangular ice rule. -/
lemma rectIce_allForwardConfiguration (M L : ℕ) :
    RectIceConfiguration (rectAllForwardConfiguration M L) := by
  intro x
  simp [RectIceAt, rectAllForwardConfiguration, Arrow.value]

/-- An explicit actual rectangular ice environment. -/
def rectAllForwardEnvironment (M L : ℕ) : RectIceEnvironment M L :=
  ⟨rectAllForwardConfiguration M L, rectIce_allForwardConfiguration M L⟩

/-- Every rectangular state space is nonempty, including modulus one. -/
instance rectIceEnvironmentNonempty (M L : ℕ) :
    Nonempty (RectIceEnvironment M L) :=
  ⟨rectAllForwardEnvironment M L⟩

/-- Rectangular configurations are equivalent to their bare arrow fields. -/
def rectConfigurationEquiv (M L : ℕ) :
    RectConfiguration M L ≃ (RectVertex M L → Fin 2 → Arrow) where
  toFun := RectConfiguration.arrow
  invFun f := ⟨f⟩
  left_inv ω := by cases ω; rfl
  right_inv f := rfl

/-- Positive rectangular moduli give a finite configuration space. -/
noncomputable instance rectConfigurationFintype (M L : ℕ)
    [NeZero M] [NeZero L] : Fintype (RectConfiguration M L) := by
  classical
  exact Fintype.ofEquiv _ (rectConfigurationEquiv M L).symm

/-- The actual rectangular ice state space is finite for positive moduli. -/
noncomputable instance rectIceEnvironmentFintype (M L : ℕ)
    [NeZero M] [NeZero L] : Fintype (RectIceEnvironment M L) := by
  classical
  exact Subtype.fintype _

/-- Discrete measurable structure on the finite rectangular state space. -/
instance rectIceEnvironmentMeasurableSpace (M L : ℕ) :
    MeasurableSpace (RectIceEnvironment M L) := ⊤

/-- Every singleton is measurable in the rectangular state space. -/
instance rectIceEnvironmentMeasurableSingletonClass (M L : ℕ) :
    MeasurableSingletonClass (RectIceEnvironment M L) := ⟨fun _ => trivial⟩

/-- Reduction of a full-plane vertex modulo `M` and `L` on its two axes. -/
def rectVertexMod (M L : ℕ) (x : ℤ × ℤ) : RectVertex M L :=
  ((x.1 : ZMod M), (x.2 : ZMod L))

@[simp] lemma rectVertexMod_add (M L : ℕ) (x z : ℤ × ℤ) :
    rectVertexMod M L (x + z) = rectVertexMod M L x + rectVertexMod M L z := by
  rcases x with ⟨x₁, x₂⟩
  rcases z with ⟨z₁, z₂⟩
  simp [rectVertexMod, Int.cast_add]

@[simp] lemma rectVertexMod_sub (M L : ℕ) (x z : ℤ × ℤ) :
    rectVertexMod M L (x - z) = rectVertexMod M L x - rectVertexMod M L z := by
  rcases x with ⟨x₁, x₂⟩
  rcases z with ⟨z₁, z₂⟩
  simp [rectVertexMod, Int.cast_sub]

@[simp] lemma rectVertexMod_step (M L : ℕ) (i : Fin 2) :
    rectVertexMod M L (InfiniteVolume.step i) = rectStep M L i := by
  fin_cases i <;> simp [rectVertexMod, rectStep, InfiniteVolume.step]

/-- The `(M,L)`-periodic full-plane lift of an actual rectangular ice state. -/
def rectPeriodicLift {M L : ℕ} (ω : RectIceEnvironment M L) : Environment where
  omega1 x := arrowIntValue (ω.1.arrow (rectVertexMod M L x) 0)
  omega2 x := arrowIntValue (ω.1.arrow (rectVertexMod M L x) 1)
  omega1_pm x := by
    cases ω.1.arrow (rectVertexMod M L x) 0 <;> simp [arrowIntValue]
  omega2_pm x := by
    cases ω.1.arrow (rectVertexMod M L x) 1 <;> simp [arrowIntValue]
  ice x := by
    have h := ω.2 (rectVertexMod M L x)
    simp only [RectIceAt, Fin.sum_univ_two] at h
    have hmod (i : Fin 2) :
        rectVertexMod M L x - rectStep M L i =
          rectVertexMod M L (x - InfiniteVolume.step i) := by
      fin_cases i <;> simp [rectVertexMod, rectStep, InfiniteVolume.step]
    rw [hmod 0, hmod 1] at h
    simp only [InfiniteVolume.step_zero, InfiniteVolume.step_one] at h
    simp only [← coe_arrowIntValue] at h
    exact_mod_cast h

@[simp] lemma rectPeriodicLift_arrow (M L : ℕ) (ω : RectIceEnvironment M L)
    (i : Axis) (x : Lattice) :
    arrow i (rectPeriodicLift ω) x =
      arrowIntValue (ω.1.arrow (rectVertexMod M L x) i) := by
  fin_cases i <;> rfl

/-- Periodic lifting intertwines full-plane and rectangular translations. -/
theorem rectPeriodicLift_translate (M L : ℕ) (ω : RectIceEnvironment M L)
    (z : Lattice) :
    rectPeriodicLift (rectVertexMod M L z +ᵥ ω) =
      translate z (rectPeriodicLift ω) := by
  apply Environment.ext
  · funext x
    change arrowIntValue (ω.1.arrow (rectVertexMod M L x + rectVertexMod M L z) 0) = _
    rw [← rectVertexMod_add]
    rfl
  · funext x
    change arrowIntValue (ω.1.arrow (rectVertexMod M L x + rectVertexMod M L z) 1) = _
    rw [← rectVertexMod_add]
    rfl

/-- The horizontal rectangular period is exact on reduced vertices. -/
@[simp] lemma rectVertexMod_horizontalPeriod (M L : ℕ) (x : Lattice) :
    rectVertexMod M L (x + ((M : ℤ), 0)) = rectVertexMod M L x := by
  simp [rectVertexMod]

/-- The vertical rectangular period is exact on reduced vertices. -/
@[simp] lemma rectVertexMod_verticalPeriod (M L : ℕ) (x : Lattice) :
    rectVertexMod M L (x + (0, (L : ℤ))) = rectVertexMod M L x := by
  simp [rectVertexMod]

@[simp] lemma rectPeriodicLift_horizontalPeriod (M L : ℕ)
    (ω : RectIceEnvironment M L) (i : Axis) (x : Lattice) :
    arrow i (rectPeriodicLift ω) (x + ((M : ℤ), 0)) =
      arrow i (rectPeriodicLift ω) x := by
  simp only [rectPeriodicLift_arrow, rectVertexMod_horizontalPeriod]

@[simp] lemma rectPeriodicLift_verticalPeriod (M L : ℕ)
    (ω : RectIceEnvironment M L) (i : Axis) (x : Lattice) :
    arrow i (rectPeriodicLift ω) (x + (0, (L : ℤ))) =
      arrow i (rectPeriodicLift ω) x := by
  simp only [rectPeriodicLift_arrow, rectVertexMod_verticalPeriod]

/-- Global arrow reversal on a rectangular configuration. -/
def rectReverseConfiguration {M L : ℕ} (ω : RectConfiguration M L) :
    RectConfiguration M L :=
  ⟨fun x i => arrowFlip (ω.arrow x i)⟩

/-- Reversal preserves the rectangular ice rule. -/
lemma rectIce_reverseConfiguration {M L : ℕ} (ω : RectConfiguration M L)
    (hω : RectIceConfiguration ω) :
    RectIceConfiguration (rectReverseConfiguration ω) := by
  intro x
  have h := hω x
  simp only [RectIceAt]
  have hs :
      (∑ i, (((rectReverseConfiguration ω).arrow x i).value -
        ((rectReverseConfiguration ω).arrow (x - rectStep M L i) i).value)) =
        -(∑ i, ((ω.arrow x i).value -
          (ω.arrow (x - rectStep M L i) i).value)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp [rectReverseConfiguration]
    ring
  rw [hs, h, neg_zero]

/-- Global arrow reversal as an involution on rectangular ice states. -/
def rectReverse {M L : ℕ} (ω : RectIceEnvironment M L) :
    RectIceEnvironment M L :=
  ⟨rectReverseConfiguration ω.1, rectIce_reverseConfiguration ω.1 ω.2⟩

@[simp] lemma rectReverse_rectReverse {M L : ℕ} (ω : RectIceEnvironment M L) :
    rectReverse (rectReverse ω) = ω := by
  apply Subtype.ext
  apply RectConfiguration.ext
  funext x i
  exact arrowFlip_flip _

@[simp] lemma rectReverse_arrow {M L : ℕ} (ω : RectIceEnvironment M L)
    (x : RectVertex M L) (i : Fin 2) :
    (rectReverse ω).1.arrow x i = arrowFlip (ω.1.arrow x i) := rfl

@[simp] lemma rectPeriodicLift_reverse {M L : ℕ} (ω : RectIceEnvironment M L) :
    rectPeriodicLift (rectReverse ω) = SquareIce.reverse (rectPeriodicLift ω) := by
  apply Environment.ext <;> funext x <;> simp [rectPeriodicLift, SquareIce.reverse]

/-- The normalized unconditioned uniform rectangular finite-volume law. -/
noncomputable def rectUniformMeasure (M L : ℕ) [NeZero M] [NeZero L] :
    Measure (RectIceEnvironment M L) :=
  (PMF.uniformOfFintype _).toMeasure

/-- The rectangular finite law is a probability measure. -/
instance rectUniformMeasure_isProbability (M L : ℕ) [NeZero M] [NeZero L] :
    IsProbabilityMeasure (rectUniformMeasure M L) := by
  unfold rectUniformMeasure
  infer_instance

lemma rectUniformMeasure_apply (M L : ℕ) [NeZero M] [NeZero L]
    (s : Set (RectIceEnvironment M L)) [Fintype s] :
    rectUniformMeasure M L s =
      (Fintype.card s : ℝ≥0∞) / Fintype.card (RectIceEnvironment M L) := by
  classical
  exact PMF.toMeasure_uniformOfFintype_apply s trivial

@[simp] lemma rectUniformMeasure_singleton (M L : ℕ) [NeZero M] [NeZero L]
    (ω : RectIceEnvironment M L) :
    rectUniformMeasure M L {ω} =
      1 / Fintype.card (RectIceEnvironment M L) := by
  simpa using rectUniformMeasure_apply M L ({ω} : Set (RectIceEnvironment M L))

/-- Every actual rectangular ice configuration has positive uniform mass. -/
theorem rectUniformMeasure_singleton_pos (M L : ℕ) [NeZero M] [NeZero L]
    (ω : RectIceEnvironment M L) :
    0 < rectUniformMeasure M L {ω} := by
  rw [rectUniformMeasure_singleton]
  exact ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top _)

/-- The actual rectangular law pushed forward to full-plane cylinder space. -/
noncomputable def rectFiniteVolumeMeasure (M L : ℕ) [NeZero M] [NeZero L] :
    Measure Environment :=
  Measure.map rectPeriodicLift (rectUniformMeasure M L)

lemma measurable_rectPeriodicLift (M L : ℕ) :
    Measurable (rectPeriodicLift : RectIceEnvironment M L → Environment) := by
  apply InfiniteVolume.measurable_toEnvironment
  intro i x
  exact Measurable.of_discrete

instance rectFiniteVolumeMeasure_isProbability (M L : ℕ) [NeZero M] [NeZero L] :
    IsProbabilityMeasure (rectFiniteVolumeMeasure M L) :=
  Measure.isProbabilityMeasure_map (measurable_rectPeriodicLift M L).aemeasurable

/-- Uniform finite counting is invariant under every state-space equivalence. -/
lemma rectUniformMeasure_map_equiv (M L : ℕ) [NeZero M] [NeZero L]
    (e : RectIceEnvironment M L ≃ RectIceEnvironment M L) :
    Measure.map e (rectUniformMeasure M L) = rectUniformMeasure M L := by
  classical
  ext s hs
  letI := Fintype.ofFinite s
  rw [Measure.map_apply Measurable.of_discrete hs]
  simp only [rectUniformMeasure_apply]
  have he : (e ⁻¹' s : Set (RectIceEnvironment M L)) ≃ s :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr he]

/-- Translation as an automorphism of the rectangular ice state space. -/
def rectTranslateEquiv (M L : ℕ) (z : RectVertex M L) :
    RectIceEnvironment M L ≃ RectIceEnvironment M L :=
  AddAction.toPerm z

lemma rectUniformMeasure_translate (M L : ℕ) [NeZero M] [NeZero L]
    (z : RectVertex M L) :
    Measure.map (rectTranslateEquiv M L z) (rectUniformMeasure M L) =
      rectUniformMeasure M L :=
  rectUniformMeasure_map_equiv M L (rectTranslateEquiv M L z)

/-- Reversal as an involutive equivalence of rectangular ice states. -/
def rectReverseEquiv (M L : ℕ) :
    RectIceEnvironment M L ≃ RectIceEnvironment M L where
  toFun := rectReverse
  invFun := rectReverse
  left_inv := rectReverse_rectReverse
  right_inv := rectReverse_rectReverse

lemma rectUniformMeasure_reverse (M L : ℕ) [NeZero M] [NeZero L] :
    Measure.map (rectReverseEquiv M L) (rectUniformMeasure M L) =
      rectUniformMeasure M L :=
  rectUniformMeasure_map_equiv M L (rectReverseEquiv M L)

/-- Exact translation invariance of the rectangular full-plane finite law. -/
theorem rectFiniteVolumeMeasure_translate (M L : ℕ) [NeZero M] [NeZero L]
    (z : Lattice) :
    Measure.map (translate z) (rectFiniteVolumeMeasure M L) =
      rectFiniteVolumeMeasure M L := by
  unfold rectFiniteVolumeMeasure
  rw [Measure.map_map (InfiniteVolume.measurable_translate z)
    (measurable_rectPeriodicLift M L)]
  simp only [Function.comp_def]
  simp_rw [← rectPeriodicLift_translate]
  calc
    Measure.map (fun x => rectPeriodicLift (rectVertexMod M L z +ᵥ x))
        (rectUniformMeasure M L) =
      Measure.map rectPeriodicLift
        (Measure.map (rectTranslateEquiv M L (rectVertexMod M L z))
          (rectUniformMeasure M L)) := by
      rw [Measure.map_map (measurable_rectPeriodicLift M L) Measurable.of_discrete]
      rfl
    _ = _ := by rw [rectUniformMeasure_translate]

/-- Exact global-reversal invariance of the rectangular full-plane finite law. -/
theorem rectFiniteVolumeMeasure_reverse (M L : ℕ) [NeZero M] [NeZero L] :
    Measure.map SquareIce.reverse (rectFiniteVolumeMeasure M L) =
      rectFiniteVolumeMeasure M L := by
  unfold rectFiniteVolumeMeasure
  rw [Measure.map_map InfiniteVolume.measurable_reverse
    (measurable_rectPeriodicLift M L)]
  simp only [Function.comp_def]
  simp_rw [← rectPeriodicLift_reverse]
  calc
    Measure.map (fun x => rectPeriodicLift (rectReverse x))
        (rectUniformMeasure M L) =
      Measure.map rectPeriodicLift
        (Measure.map (rectReverseEquiv M L) (rectUniformMeasure M L)) := by
      rw [Measure.map_map (measurable_rectPeriodicLift M L) Measurable.of_discrete]
      rfl
    _ = _ := by rw [rectUniformMeasure_reverse]

/-- On equal moduli, rectangular configurations identify with native square ones. -/
def squareConfigurationEquiv (n : ℕ) : RectConfiguration n n ≃ Configuration n where
  toFun ω := ⟨fun x i => ω.arrow x i⟩
  invFun ω := ⟨fun x i => ω.arrow x i⟩
  left_inv ω := by cases ω; rfl
  right_inv ω := by cases ω; rfl

/-- On equal moduli, actual rectangular ice states identify with native square states. -/
def squareIceEnvironmentEquiv (n : ℕ) : RectIceEnvironment n n ≃ IceEnvironment n where
  toFun ω := ⟨squareConfigurationEquiv n ω.1, ω.2⟩
  invFun ω := ⟨(squareConfigurationEquiv n).symm ω.1, ω.2⟩
  left_inv ω := by apply Subtype.ext; rfl
  right_inv ω := by apply Subtype.ext; rfl

@[simp] lemma squareIceEnvironmentEquiv_arrow (n : ℕ)
    (ω : RectIceEnvironment n n) (x : Vertex n) (i : Fin 2) :
    (squareIceEnvironmentEquiv n ω).1.arrow x i = ω.1.arrow x i := rfl

@[simp] lemma squareIceEnvironmentEquiv_vadd (n : ℕ) (z : Vertex n)
    (ω : RectIceEnvironment n n) :
    squareIceEnvironmentEquiv n (z +ᵥ ω) = z +ᵥ squareIceEnvironmentEquiv n ω := by
  apply Subtype.ext
  rfl

@[simp] lemma squareIceEnvironmentEquiv_reverse (n : ℕ)
    (ω : RectIceEnvironment n n) :
    squareIceEnvironmentEquiv n (rectReverse ω) = reverse (squareIceEnvironmentEquiv n ω) := by
  apply Subtype.ext
  apply Configuration.ext
  funext x i
  rfl

/-- The rectangular and existing native square periodic lifts agree exactly. -/
@[simp] lemma periodicLift_squareIceEnvironmentEquiv (n : ℕ)
    (ω : RectIceEnvironment n n) :
    periodicLift (squareIceEnvironmentEquiv n ω) = rectPeriodicLift ω := by
  apply Environment.ext <;> funext x <;> rfl

/-- Square specialization identifies the unconditioned finite uniform laws. -/
theorem rectUniformMeasure_square (n : ℕ) [NeZero n] :
    Measure.map (squareIceEnvironmentEquiv n) (rectUniformMeasure n n) =
      uniformMeasure n := by
  classical
  ext s hs
  letI := Fintype.ofFinite s
  rw [Measure.map_apply Measurable.of_discrete hs]
  simp only [rectUniformMeasure_apply, uniformMeasure_apply]
  have he : ((squareIceEnvironmentEquiv n) ⁻¹' s : Set (RectIceEnvironment n n)) ≃ s :=
    (squareIceEnvironmentEquiv n).subtypeEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr he, Fintype.card_congr (squareIceEnvironmentEquiv n)]

/-- Square specialization identifies the actual full-plane finite-volume laws. -/
theorem rectFiniteVolumeMeasure_square (n : ℕ) [NeZero n] :
    rectFiniteVolumeMeasure n n = finiteVolumeMeasure n := by
  unfold rectFiniteVolumeMeasure finiteVolumeMeasure
  rw [← rectUniformMeasure_square n]
  rw [Measure.map_map (measurable_periodicLift n) Measurable.of_discrete]
  simp only [Function.comp_def, periodicLift_squareIceEnvironmentEquiv]

/-- The raw rectangular family on side lengths `m+1` and `l+1`. -/
noncomputable def rectProbability (m l : ℕ) : ProbabilityMeasure Environment :=
  ⟨rectFiniteVolumeMeasure (m + 1) (l + 1), inferInstance⟩

@[simp] lemma rectProbability_toMeasure (m l : ℕ) :
    (rectProbability m l : Measure Environment) =
      rectFiniteVolumeMeasure (m + 1) (l + 1) := rfl

/-- On the diagonal, the shifted rectangular family is the existing raw square family. -/
@[simp] theorem rectProbability_square (n : ℕ) :
    rectProbability n n = torusProbability n := by
  apply ProbabilityMeasure.toMeasure_injective
  exact rectFiniteVolumeMeasure_square (n + 1)

/-- The positive-even square specialization is exactly the pre-existing
`evenTorusProbability`, whose actual side at index `k` is `2*(k+1)`. -/
@[simp] theorem rectProbability_evenSquare (k : ℕ) :
    rectProbability (2 * k + 1) (2 * k + 1) = evenTorusProbability k := by
  rw [rectProbability_square, evenTorusProbability_eq_torusProbability]

/-- Mathematical input: the full unconditioned rectangular family has this weak
limit as both shifted side indices tend independently to infinity. -/
structure RectangularTorusLimitInput where
  law : ProbabilityMeasure Environment
  limit : Tendsto (fun z : ℕ × ℕ => rectProbability z.1 z.2)
    (atTop ×ˢ atTop) (𝓝 law)

/-- Fixed-finite-cylinder convergence supplies the arbitrary-product-filter input
through the existing native cylinder uniqueness theorem. -/
def rectangularTorusLimitInputOfCylinders (π : ProbabilityMeasure Environment)
    (h : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun z : ℕ × ℕ => (rectProbability z.1 z.2 : Measure Environment).real C)
        (atTop ×ˢ atTop) (𝓝 ((π : Measure Environment).real C))) :
    RectangularTorusLimitInput :=
  ⟨π, tendsto_atTop_prod_of_finiteArrowCylinder_tendsto
    (fun z : ℕ × ℕ => rectProbability z.1 z.2) π h⟩

namespace RectangularTorusLimitInput

/-- An arbitrary rectangular limit restricts along every pair of side-index maps
whose two coordinates tend to infinity; no monotonicity or aspect ratio is needed. -/
theorem tendsto_along (H : RectangularTorusLimitInput) {m l : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (hl : Tendsto l atTop atTop) :
    Tendsto (fun k => rectProbability (m k) (l k)) atTop (𝓝 H.law) := by
  simpa only [Function.comp_def] using H.limit.comp (hm.prodMk hl)

/-- The arbitrary rectangular limit implies the full raw square-diagonal limit. -/
theorem torus_tendsto (H : RectangularTorusLimitInput) :
    Tendsto torusProbability atTop (𝓝 H.law) := by
  have h := H.tendsto_along (m := id) (l := id) tendsto_id tendsto_id
  simpa only [id_eq, rectProbability_square] using h

/-- The side-index map selecting actual side length `2*(k+1)` tends to infinity. -/
theorem tendsto_evenSquareIndex : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop := by
  exact tendsto_atTop_mono (fun k => by change k ≤ 2 * k + 1; omega) tendsto_id

/-- Exact diagonal reduction to the existing positive-even square sequence used
as the unconditioned input to balanced/high-probability comparisons. -/
theorem evenTorus_tendsto (H : RectangularTorusLimitInput) :
    Tendsto evenTorusProbability atTop (𝓝 H.law) := by
  have h := H.tendsto_along tendsto_evenSquareIndex tendsto_evenSquareIndex
  simpa only [rectProbability_evenSquare] using h

/-- The same diagonal reduction written in the pre-existing raw square indexing. -/
theorem torus_evenSquare_tendsto (H : RectangularTorusLimitInput) :
    Tendsto (fun k => torusProbability (2 * k + 1)) atTop (𝓝 H.law) :=
  Filter.Tendsto.congr (fun k => evenTorusProbability_eq_torusProbability k)
    H.evenTorus_tendsto

end RectangularTorusLimitInput

end
end SquareIce.TorusLimit
