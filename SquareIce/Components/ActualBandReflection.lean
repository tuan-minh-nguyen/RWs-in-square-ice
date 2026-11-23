import SquareIce.Components.ActualCelisoSymmetry
import SquareIce.Components.ComponentTranslation

/-!
# Oriented one-axis reflection of actual square-ice bands

The reflection in this file is not transpose/sign averaging.  On faces it is
`R(x,y)=(-x,y)` with no height negation.  Consequently even and odd spins are
preserved.  On arrows it reverses the orientation of horizontal bonds, with
the edge translation required by `HeightRep`.

The first part proves the exact full-plane and periodic-torus formulas and
invariance of the actual uniform finite-volume law.  Later sections transport
actual component bands.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.CelisoReflection

open InfiniteVolume ComponentBandBridge ComponentTranslation Components EnvironmentCompact

/-- Reflection in the vertical coordinate axis, without height reversal. -/
def reflectPoint (x : Lattice) : Lattice := (-x.1, x.2)

@[simp] lemma reflectPoint_involutive (x : Lattice) :
    reflectPoint (reflectPoint x) = x := by
  apply Prod.ext <;> simp [reflectPoint]

@[simp] lemma reflectPoint_zero : reflectPoint (0 : Lattice) = 0 := rfl

@[simp] lemma reflectPoint_sub_e0 (x : Lattice) :
    reflectPoint (x - (1, 0)) = reflectPoint x + (1, 0) := by
  apply Prod.ext <;> simp [reflectPoint, InfiniteVolume.step] <;> abel

@[simp] lemma reflectPoint_sub_e1 (x : Lattice) :
    reflectPoint (x - (0, 1)) = reflectPoint x - (0, 1) := by
  apply Prod.ext <;> simp [reflectPoint, InfiniteVolume.step]

@[simp] lemma reflectPoint_sub_e1_add_e0 (x : Lattice) :
    reflectPoint (x - (0, 1)) + (1, 0) = reflectPoint x + (1, 0) - (0, 1) := by
  apply Prod.ext <;> simp [reflectPoint, InfiniteVolume.step]

/-- The oriented full-plane reflection.  The `+e₀` on the second arrow family
is the actual edge displacement, not a transpose-only symmetry. -/
def reflectEnvironment (ω : Environment) : Environment where
  omega1 x := ω.omega1 (reflectPoint x)
  omega2 x := -ω.omega2 (reflectPoint x + (1, 0))
  omega1_pm x := ω.omega1_pm (reflectPoint x)
  omega2_pm x := by
    rcases ω.omega2_pm (reflectPoint x + (1, 0)) with h | h
    · exact Or.inr (by simp [h])
    · exact Or.inl (by simp [h])
  ice x := by
    have h := ω.ice (reflectPoint x + (1, 0))
    rw [reflectPoint_sub_e0, reflectPoint_sub_e1_add_e0]
    have hy0 : reflectPoint x + (1, 0) - (1, 0) = reflectPoint x := by abel
    rw [hy0] at h
    linarith

@[simp] lemma arrow_reflectEnvironment_zero (ω : Environment) (x : Lattice) :
    arrow 0 (reflectEnvironment ω) x = arrow 0 ω (reflectPoint x) := rfl

@[simp] lemma arrow_reflectEnvironment_one (ω : Environment) (x : Lattice) :
    arrow 1 (reflectEnvironment ω) x = -arrow 1 ω (reflectPoint x + (1, 0)) := rfl

/-- The exact normalized-height covariance, with no parity/sign change. -/
theorem normalizedHeight_reflectEnvironment (ω : Environment) (x : Lattice) :
    normalizedHeight (reflectEnvironment ω) x = normalizedHeight ω (reflectPoint x) := by
  let h : Lattice → ℤ := fun y => normalizedHeight ω (reflectPoint y)
  have hh : h = normalizedHeight (reflectEnvironment ω) := by
    apply normalizedHeight_unique
    · simp [h]
    · intro y
      constructor
      · change ω.omega1 (reflectPoint y) = h y - h (y - (0, 1))
        dsimp only [h]
        rw [reflectPoint_sub_e1]
        exact (normalizedHeight_rep ω (reflectPoint y)).1
      · change -ω.omega2 (reflectPoint y + (1, 0)) = h (y - (1, 0)) - h y
        dsimp only [h]
        rw [reflectPoint_sub_e0]
        have hr := (normalizedHeight_rep ω (reflectPoint y + (1, 0))).2
        have hy : reflectPoint y + (1, 0) - (1, 0) = reflectPoint y := by abel
        rw [hy] at hr
        linarith
  exact congrFun hh x |>.symm

@[simp] lemma reflectEnvironment_involutive (ω : Environment) :
    reflectEnvironment (reflectEnvironment ω) = ω := by
  apply Environment.ext
  · funext x
    simp [reflectEnvironment]
  · funext x
    have hx : reflectPoint (reflectPoint x + (1, 0)) + (1, 0) = x := by
      apply Prod.ext <;> simp [reflectPoint, InfiniteVolume.step] <;> abel
    dsimp only [reflectEnvironment]
    rw [hx]
    simp

/-- The full-plane reflection is measurable. -/
lemma measurable_reflectEnvironment : Measurable reflectEnvironment := by
  apply InfiniteVolume.measurable_toEnvironment
  intro i x
  fin_cases i
  · exact measurable_arrow 0 (reflectPoint x)
  · exact (measurable_arrow 1 (reflectPoint x + (1, 0))).neg

/-- The reflection as a measurable involution. -/
def reflectMeasurableEquiv : Environment ≃ᵐ Environment where
  toFun := reflectEnvironment
  invFun := reflectEnvironment
  left_inv := reflectEnvironment_involutive
  right_inv := reflectEnvironment_involutive
  measurable_toFun := measurable_reflectEnvironment
  measurable_invFun := measurable_reflectEnvironment

@[continuity, fun_prop]
lemma continuous_reflectEnvironment : Continuous reflectEnvironment := by
  refine isInducing_bitField.continuous_iff.mpr ?_
  apply continuous_pi
  intro q
  rcases q with ⟨i, x⟩
  fin_cases i
  · change Continuous (fun ω : Environment => bitOfInt (arrow 0 ω (reflectPoint x)))
    exact (show Continuous (bitOfInt : ℤ → Bool) from continuous_of_discreteTopology).comp
      (continuous_arrow 0 (reflectPoint x))
  · change Continuous (fun ω : Environment =>
      bitOfInt (-arrow 1 ω (reflectPoint x + (1, 0))))
    exact (show Continuous (bitOfInt : ℤ → Bool) from continuous_of_discreteTopology).comp
      ((continuous_arrow 1 (reflectPoint x + (1, 0))).neg)

/-- Every reflection-invariant law gives a literal change of variables for the
actual normalized height, rather than merely for arrows. -/
lemma integral_normalizedHeight_reflect {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ) (x : Lattice) :
    ∫ ω, (normalizedHeight ω x : ℝ) ∂μ =
      ∫ ω, (normalizedHeight ω (reflectPoint x) : ℝ) ∂μ := by
  have hcomp := MeasurePreserving.integral_comp'
    (f := reflectMeasurableEquiv) hreflect
    (fun ω : Environment => (normalizedHeight ω x : ℝ))
  change (∫ ω, (normalizedHeight (reflectEnvironment ω) x : ℝ) ∂μ) =
    ∫ ω, (normalizedHeight ω x : ℝ) ∂μ at hcomp
  simp_rw [normalizedHeight_reflectEnvironment] at hcomp
  exact hcomp.symm

/-! ## The literal uniform torus law -/

open TorusLimit

/-- Reflection on torus vertices. -/
def reflectVertex (n : ℕ) (x : Vertex n) : Vertex n := (-x.1, x.2)

@[simp] lemma reflectVertex_involutive (n : ℕ) (x : Vertex n) :
    reflectVertex n (reflectVertex n x) = x := by
  apply Prod.ext <;> simp [reflectVertex]

@[simp] lemma vertexMod_reflectPoint (n : ℕ) (x : Lattice) :
    vertexMod n (reflectPoint x) = reflectVertex n (vertexMod n x) := by
  simp [vertexMod, reflectPoint, reflectVertex]

@[simp] lemma reflectVertex_sub_e0 (n : ℕ) (x : Vertex n) :
    reflectVertex n (x - Torus.step n 0) = reflectVertex n x + Torus.step n 0 := by
  apply Prod.ext <;> simp [reflectVertex, Torus.step] <;> abel

@[simp] lemma reflectVertex_sub_e1 (n : ℕ) (x : Vertex n) :
    reflectVertex n (x - Torus.step n 1) = reflectVertex n x - Torus.step n 1 := by
  apply Prod.ext <;> simp [reflectVertex, Torus.step]

/-- The oriented one-axis reflection on finite torus configurations. -/
def reflectConfiguration {n : ℕ} (ω : Configuration n) : Configuration n where
  arrow x i := if i = 0 then ω.arrow (reflectVertex n x) 0
    else arrowFlip (ω.arrow (reflectVertex n x + Torus.step n 0) 1)

lemma ice_reflectConfiguration {n : ℕ} (ω : Configuration n)
    (hω : IceConfiguration ω) : IceConfiguration (reflectConfiguration ω) := by
  intro x
  have h := hω (reflectVertex n x + Torus.step n 0)
  simp only [IceAt, Fin.sum_univ_two] at h ⊢
  change
    (ω.arrow (reflectVertex n x) 0).value -
        (ω.arrow (reflectVertex n (x - Torus.step n 0)) 0).value +
      ((arrowFlip (ω.arrow (reflectVertex n x + Torus.step n 0) 1)).value -
        (arrowFlip (ω.arrow (reflectVertex n (x - Torus.step n 1) +
          Torus.step n 0) 1)).value) = 0
  rw [reflectVertex_sub_e0, reflectVertex_sub_e1, arrowValue_flip, arrowValue_flip]
  have hy0 : reflectVertex n x + Torus.step n 0 - Torus.step n 0 = reflectVertex n x := by
    abel
  have hy1 : reflectVertex n x - Torus.step n 1 + Torus.step n 0 =
      reflectVertex n x + Torus.step n 0 - Torus.step n 1 := by abel
  rw [hy0] at h
  rw [hy1]
  linarith

/-- The finite reflection as a square-ice configuration. -/
def reflect {n : ℕ} (ω : IceEnvironment n) : IceEnvironment n :=
  ⟨reflectConfiguration ω.1, ice_reflectConfiguration ω.1 ω.2⟩

@[simp] lemma reflect_arrow_zero {n : ℕ} (ω : IceEnvironment n) (x : Vertex n) :
    (reflect ω).1.arrow x 0 = ω.1.arrow (reflectVertex n x) 0 := rfl

@[simp] lemma reflect_arrow_one {n : ℕ} (ω : IceEnvironment n) (x : Vertex n) :
    (reflect ω).1.arrow x 1 =
      arrowFlip (ω.1.arrow (reflectVertex n x + Torus.step n 0) 1) := by
  simp [reflect, reflectConfiguration]

@[simp] lemma reflect_involutive {n : ℕ} (ω : IceEnvironment n) :
    reflect (reflect ω) = ω := by
  apply Subtype.ext
  apply Configuration.ext
  funext x i
  fin_cases i
  · simp [reflect, reflectConfiguration]
  · have hx : reflectVertex n (reflectVertex n x + Torus.step n 0) +
        Torus.step n 0 = x := by
      apply Prod.ext <;> simp [reflectVertex, Torus.step] <;> abel
    simp [reflect, reflectConfiguration, hx]

/-- Reflection is an involutive equivalence of the actual finite state space. -/
def reflectEquiv (n : ℕ) : IceEnvironment n ≃ IceEnvironment n where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_involutive
  right_inv := reflect_involutive

/-- The uniform torus counting measure is reflection invariant. -/
theorem uniformMeasure_reflect (n : ℕ) [NeZero n] :
    Measure.map (reflectEquiv n) (uniformMeasure n) = uniformMeasure n :=
  uniformMeasure_map_equiv n (reflectEquiv n)

/-- Periodic lifting commutes exactly with the full-plane oriented reflection. -/
theorem periodicLift_reflect {n : ℕ} (ω : IceEnvironment n) :
    periodicLift (reflect ω) = reflectEnvironment (periodicLift ω) := by
  apply Environment.ext
  · funext x
    change arrowIntValue ((reflect ω).1.arrow (vertexMod n x) 0) =
      arrowIntValue (ω.1.arrow (vertexMod n (reflectPoint x)) 0)
    rw [reflect_arrow_zero, vertexMod_reflectPoint]
  · funext x
    change arrowIntValue ((reflect ω).1.arrow (vertexMod n x) 1) =
      -arrowIntValue (ω.1.arrow
        (vertexMod n (reflectPoint x + (1, 0))) 1)
    rw [reflect_arrow_one, arrowIntValue_flip, ← vertexMod_reflectPoint]
    have hx : vertexMod n (reflectPoint x) + Torus.step n 0 =
        vertexMod n (reflectPoint x + (1, 0)) := by
      rw [← vertexMod_step n 0]
      exact (vertexMod_add n (reflectPoint x) (InfiniteVolume.step 0)).symm
    rw [hx]

/-- The actual full-plane cylinder law obtained from the uniform square-ice
torus is invariant under the oriented one-axis reflection. -/
theorem finiteVolumeMeasure_reflect (n : ℕ) [NeZero n] :
    Measure.map reflectEnvironment (finiteVolumeMeasure n) = finiteVolumeMeasure n := by
  unfold finiteVolumeMeasure
  rw [Measure.map_map measurable_reflectEnvironment (measurable_periodicLift n)]
  simp only [Function.comp_def]
  simp_rw [← periodicLift_reflect]
  calc
    Measure.map (fun ω => periodicLift (reflect ω)) (uniformMeasure n) =
        Measure.map periodicLift (Measure.map (reflectEquiv n) (uniformMeasure n)) := by
      rw [Measure.map_map (measurable_periodicLift n) Measurable.of_discrete]
      rfl
    _ = _ := by rw [uniformMeasure_reflect]

lemma measurePreserving_reflect_finiteVolume (n : ℕ) [NeZero n] :
    MeasurePreserving reflectEnvironment (finiteVolumeMeasure n) (finiteVolumeMeasure n) :=
  ⟨measurable_reflectEnvironment, finiteVolumeMeasure_reflect n⟩

/-- Reflection symmetry passes to every weak cluster point of the actual
uniform torus sequence. -/
theorem measurePreserving_reflect_of_torus_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (TorusLimit.torusProbability ∘ φ) Filter.atTop (nhds π)) :
    MeasurePreserving reflectEnvironment (π : Measure Environment) (π : Measure Environment) := by
  refine ⟨measurable_reflectEnvironment, ?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (TorusLimit.torusProbability ∘ φ) π hlim continuous_reflectEnvironment
  have heach (k : ℕ) :
      ((TorusLimit.torusProbability (φ k)).map
        continuous_reflectEnvironment.measurable.aemeasurable) =
        TorusLimit.torusProbability (φ k) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact finiteVolumeMeasure_reflect (φ k + 1)
  have hm' : Filter.Tendsto (TorusLimit.torusProbability ∘ φ) Filter.atTop
      (nhds (π.map continuous_reflectEnvironment.measurable.aemeasurable)) := by
    simpa only [Function.comp_def, heach] using hm
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hm' hlim)

/-! ## Transport of the actual component geometry -/

/-- Reflection as an ordinary equivalence, used for finite images. -/
def reflectPointEquiv : Lattice ≃ Lattice where
  toFun := reflectPoint
  invFun := reflectPoint
  left_inv := reflectPoint_involutive
  right_inv := reflectPoint_involutive

lemma evenFace_reflectPoint (x : Lattice) : EvenFace (reflectPoint x) ↔ EvenFace x := by
  simp only [EvenFace, Int.even_iff, reflectPoint]
  omega

lemma oddFace_reflectPoint (x : Lattice) : OddFace (reflectPoint x) ↔ OddFace x := by
  simp only [OddFace, Int.odd_iff, reflectPoint]
  omega

lemma adjacent_reflectPoint_map {u v : Lattice} (h : Adjacent u v) :
    Adjacent (reflectPoint u) (reflectPoint v) := by
  rcases h with h | h | h | h
  · subst v
    exact Or.inr (Or.inl (by apply Prod.ext <;> simp [reflectPoint] <;> ring))
  · subst u
    exact Or.inl (by apply Prod.ext <;> simp [reflectPoint] <;> ring)
  · subst v
    exact Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> simp [reflectPoint])))
  · subst u
    exact Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [reflectPoint])))

lemma adjacent_reflectPoint (u v : Lattice) :
    Adjacent u v ↔ Adjacent (reflectPoint u) (reflectPoint v) := by
  constructor
  · exact adjacent_reflectPoint_map
  · intro h
    have h' := adjacent_reflectPoint_map (u := reflectPoint u) (v := reflectPoint v) h
    simpa only [reflectPoint_involutive] using h'

lemma diagonalAdjacent_reflectPoint_map {u v : Lattice} (h : DiagonalAdjacent u v) :
    DiagonalAdjacent (reflectPoint u) (reflectPoint v) := by
  rcases h with h | h | h | h
  · subst v
    exact Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [reflectPoint] <;> ring)))
  · subst v
    exact Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> simp [reflectPoint] <;> ring)))
  · subst v
    exact Or.inr (Or.inl (by apply Prod.ext <;> simp [reflectPoint] <;> ring))
  · subst v
    exact Or.inl (by apply Prod.ext <;> simp [reflectPoint] <;> ring)

lemma diagonalAdjacent_reflectPoint (u v : Lattice) :
    DiagonalAdjacent u v ↔ DiagonalAdjacent (reflectPoint u) (reflectPoint v) := by
  constructor
  · exact diagonalAdjacent_reflectPoint_map
  · intro h
    have h' := diagonalAdjacent_reflectPoint_map (u := reflectPoint u) (v := reflectPoint v) h
    simpa only [reflectPoint_involutive] using h'

@[simp] lemma evenSpin_reflectEnvironment (ω : Environment) (x : Lattice) :
    evenSpin (normalizedHeight (reflectEnvironment ω)) x =
      evenSpin (normalizedHeight ω) (reflectPoint x) := by
  simp only [evenSpin, normalizedHeight_reflectEnvironment]

@[simp] lemma oddSpin_reflectEnvironment (ω : Environment) (x : Lattice) :
    oddSpin (normalizedHeight (reflectEnvironment ω)) x =
      oddSpin (normalizedHeight ω) (reflectPoint x) := by
  simp only [oddSpin, normalizedHeight_reflectEnvironment]

lemma oddOpenStep_reflectEnvironment_iff (ω : Environment) (v w : Lattice) :
    OddOpenStep (normalizedHeight (reflectEnvironment ω)) v w ↔
      OddOpenStep (normalizedHeight ω) (reflectPoint v) (reflectPoint w) := by
  constructor
  · rintro ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
    refine ⟨(diagonalAdjacent_reflectPoint v w).mp hd, (oddFace_reflectPoint v).mpr hv,
      reflectPoint u, reflectPoint z, (evenFace_reflectPoint u).mpr hu,
      (evenFace_reflectPoint z).mpr hz, (adjacent_reflectPoint u v).mp huv,
      (adjacent_reflectPoint u w).mp huw, (adjacent_reflectPoint z v).mp hzv,
      (adjacent_reflectPoint z w).mp hzw, ?_⟩
    simpa only [evenSpin_reflectEnvironment] using hs
  · rintro ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
    have hd' : DiagonalAdjacent v w := (diagonalAdjacent_reflectPoint v w).mpr hd
    have hv' : OddFace v := (oddFace_reflectPoint v).mp hv
    refine ⟨hd', hv', reflectPoint u, reflectPoint z,
      (evenFace_reflectPoint u).mpr hu, (evenFace_reflectPoint z).mpr hz, ?_, ?_, ?_, ?_, ?_⟩
    · have := (adjacent_reflectPoint u (reflectPoint v)).mp huv
      simpa only [reflectPoint_involutive] using this
    · have := (adjacent_reflectPoint u (reflectPoint w)).mp huw
      simpa only [reflectPoint_involutive] using this
    · have := (adjacent_reflectPoint z (reflectPoint v)).mp hzv
      simpa only [reflectPoint_involutive] using this
    · have := (adjacent_reflectPoint z (reflectPoint w)).mp hzw
      simpa only [reflectPoint_involutive] using this
    · simpa only [evenSpin_reflectEnvironment, reflectPoint_involutive] using hs

lemma reflect_eqvGen (ω : Environment) {v w : Lattice}
    (hvw : Relation.EqvGen (OddOpenStep (normalizedHeight (reflectEnvironment ω))) v w) :
    Relation.EqvGen (OddOpenStep (normalizedHeight ω))
      (reflectPoint v) (reflectPoint w) := by
  induction hvw with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ ((oddOpenStep_reflectEnvironment_iff ω x y).mp hxy)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y q _ _ ihxy iyq => exact Relation.EqvGen.trans _ _ _ ihxy iyq

lemma unreflect_eqvGen (ω : Environment) {v w : Lattice}
    (hvw : Relation.EqvGen (OddOpenStep (normalizedHeight ω)) v w) :
    Relation.EqvGen (OddOpenStep (normalizedHeight (reflectEnvironment ω)))
      (reflectPoint v) (reflectPoint w) := by
  induction hvw with
  | rel x y hxy =>
      have hs := (oddOpenStep_reflectEnvironment_iff ω (reflectPoint x) (reflectPoint y)).mpr
        (by simpa only [reflectPoint_involutive] using hxy)
      exact Relation.EqvGen.rel _ _ hs
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y q _ _ ihxy iyq => exact Relation.EqvGen.trans _ _ _ ihxy iyq

lemma mem_complementComponent_reflectEnvironment (ω : Environment) (seed z : Lattice) :
    z ∈ complementComponent (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed) ↔
      reflectPoint z ∈ complementComponent (normalizedHeight ω) seed := by
  constructor
  · intro hz
    change Relation.EqvGen (OddOpenStep (normalizedHeight (reflectEnvironment ω)))
      (reflectPoint seed) z at hz
    change Relation.EqvGen (OddOpenStep (normalizedHeight ω)) seed (reflectPoint z)
    have h := reflect_eqvGen ω hz
    simpa only [reflectPoint_involutive] using h
  · intro hz
    change Relation.EqvGen (OddOpenStep (normalizedHeight ω)) seed (reflectPoint z) at hz
    change Relation.EqvGen (OddOpenStep (normalizedHeight (reflectEnvironment ω)))
      (reflectPoint seed) z
    have h := unreflect_eqvGen ω hz
    simpa only [reflectPoint_involutive] using h

lemma complementComponent_reflectEnvironment (ω : Environment) (seed : Lattice) :
    complementComponent (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed) =
      reflectPoint '' complementComponent (normalizedHeight ω) seed := by
  ext z
  constructor
  · intro hz
    exact ⟨reflectPoint z, (mem_complementComponent_reflectEnvironment ω seed z).mp hz,
      reflectPoint_involutive z⟩
  · rintro ⟨w, hw, rfl⟩
    apply (mem_complementComponent_reflectEnvironment ω seed _).mpr
    simpa only [reflectPoint_involutive] using hw

lemma finite_complementComponent_reflectEnvironment (ω : Environment) (seed : Lattice) :
    (complementComponent (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed)).Finite ↔
      (complementComponent (normalizedHeight ω) seed).Finite := by
  rw [complementComponent_reflectEnvironment]
  constructor
  · intro hfin
    have h := hfin.image reflectPoint
    simpa only [Set.image_image, Function.comp_def, reflectPoint_involutive,
      Set.image_id'] using h
  · intro hfin
    exact hfin.image reflectPoint

lemma componentForm_reflectEnvironment (ω : Environment) (seed u v : Lattice) :
    componentForm 1 (evenSpin (normalizedHeight (reflectEnvironment ω)))
        (complementComponent (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed)) u v =
      componentForm 1 (evenSpin (normalizedHeight ω))
        (complementComponent (normalizedHeight ω) seed) (reflectPoint u) (reflectPoint v) := by
  have hm (z : Lattice) :
      z ∈ complementComponent (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed) ↔
        reflectPoint z ∈ complementComponent (normalizedHeight ω) seed :=
    mem_complementComponent_reflectEnvironment ω seed z
  unfold componentForm
  rw [hm u, hm v]
  by_cases hu : EvenFace u
  · have huR : EvenFace (reflectPoint u) := (evenFace_reflectPoint u).mpr hu
    simp [hu, huR]
  · have huR : ¬ EvenFace (reflectPoint u) := fun h => hu ((evenFace_reflectPoint u).mp h)
    by_cases hv : EvenFace v
    · have hvR : EvenFace (reflectPoint v) := (evenFace_reflectPoint v).mpr hv
      simp [hu, huR, hv, hvR]
    · have hvR : ¬ EvenFace (reflectPoint v) := fun h => hv ((evenFace_reflectPoint v).mp h)
      simp [hu, huR, hv, hvR]

lemma componentPotential_reflectEnvironment (ω : Environment) (seed x : Lattice)
    (hCr : (complementComponent (normalizedHeight (reflectEnvironment ω))
      (reflectPoint seed)).Finite)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) :
    componentPotential (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed) hCr x =
      componentPotential (normalizedHeight ω) seed hC (reflectPoint x) := by
  have hgrad : HasGradient (fun y => componentPotential (normalizedHeight ω) seed hC
      (reflectPoint y))
      (componentForm 1 (evenSpin (normalizedHeight (reflectEnvironment ω)))
        (complementComponent (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed))) := by
    intro u v huv
    rw [componentForm_reflectEnvironment]
    exact componentPotential_gradient (normalizedHeight ω) seed hC
      ((adjacent_reflectPoint u v).mp huv)
  have hfin : (Function.support (fun y =>
      componentPotential (normalizedHeight ω) seed hC (reflectPoint y))).Finite := by
    have h := (componentPotential_finite (normalizedHeight ω) seed hC).image reflectPoint
    apply h.subset
    intro z hz
    exact ⟨reflectPoint z, hz, reflectPoint_involutive z⟩
  have heq := finiteSupported_primitive_unique
    (componentPotential_gradient (normalizedHeight (reflectEnvironment ω))
      (reflectPoint seed) hCr) hgrad
    (componentPotential_finite (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed) hCr)
    hfin
  exact congrFun heq x

lemma zeroStep_reflectEnvironment_iff (ω : Environment) (seed u v : Lattice) :
    ZeroStep (componentForm 1 (evenSpin (normalizedHeight (reflectEnvironment ω)))
        (complementComponent (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed))) u v ↔
      ZeroStep (componentForm 1 (evenSpin (normalizedHeight ω))
        (complementComponent (normalizedHeight ω) seed)) (reflectPoint u) (reflectPoint v) := by
  constructor
  · rintro ⟨huv, hz⟩
    exact ⟨(adjacent_reflectPoint u v).mp huv, by
      rw [← componentForm_reflectEnvironment]
      exact hz⟩
  · rintro ⟨huv, hz⟩
    exact ⟨(adjacent_reflectPoint u v).mpr huv, by
      rw [componentForm_reflectEnvironment]
      exact hz⟩

lemma zeroConnected_reflectEnvironment_map (ω : Environment) {seed u v : Lattice}
    (hpath : ZeroConnected (componentForm 1
      (evenSpin (normalizedHeight (reflectEnvironment ω)))
      (complementComponent (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed))) u v) :
    ZeroConnected (componentForm 1 (evenSpin (normalizedHeight ω))
      (complementComponent (normalizedHeight ω) seed)) (reflectPoint u) (reflectPoint v) := by
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | @tail w q hwq hstep ih =>
      exact ih.tail ((zeroStep_reflectEnvironment_iff ω seed _ _).mp hstep)

lemma zeroConnected_unreflectEnvironment_map (ω : Environment) {seed u v : Lattice}
    (hpath : ZeroConnected (componentForm 1 (evenSpin (normalizedHeight ω))
      (complementComponent (normalizedHeight ω) seed)) u v) :
    ZeroConnected (componentForm 1
      (evenSpin (normalizedHeight (reflectEnvironment ω)))
      (complementComponent (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed)))
      (reflectPoint u) (reflectPoint v) := by
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | @tail w q hwq hstep ih =>
      apply ih.tail
      apply (zeroStep_reflectEnvironment_iff ω seed (reflectPoint w) (reflectPoint q)).mpr
      simpa only [reflectPoint_involutive] using hstep

/-- A finite exterior certificate transported through the oriented reflection.
Its anchor need not be the canonical north-east anchor. -/
noncomputable def reflectedExteriorGeometry (ω : Environment) (seed : Lattice)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) :
    ExteriorGeometry (componentForm 1
      (evenSpin (normalizedHeight (reflectEnvironment ω)))
      (complementComponent (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed))) where
  excluded := (exteriorGeometryOfFinite (s := 1)
    (sigma := evenSpin (normalizedHeight ω)) hC).excluded.map reflectPointEquiv.toEmbedding
  anchor := reflectPoint (exteriorGeometryOfFinite (s := 1)
    (sigma := evenSpin (normalizedHeight ω)) hC).anchor
  path y hy := by
    have hx : reflectPoint y ∉ (exteriorGeometryOfFinite (s := 1)
        (sigma := evenSpin (normalizedHeight ω)) hC).excluded := by
      intro hc
      apply hy
      rw [Finset.mem_map]
      exact ⟨reflectPoint y, hc, by simp [reflectPointEquiv]⟩
    have hp := (exteriorGeometryOfFinite (s := 1)
      (sigma := evenSpin (normalizedHeight ω)) hC).path (reflectPoint y) hx
    have hp' := zeroConnected_unreflectEnvironment_map ω hp
    simpa only [reflectPoint_involutive] using hp'

/-- The exact dual fill, including its non-anchor normalization, is preserved. -/
lemma dualFill_reflectEnvironment (ω : Environment) (seed z : Lattice)
    (hCr : (complementComponent (normalizedHeight (reflectEnvironment ω))
      (reflectPoint seed)).Finite)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) :
    z ∈ dualFill (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed) hCr ↔
      reflectPoint z ∈ dualFill (normalizedHeight ω) seed hC := by
  let Gr := reflectedExteriorGeometry ω seed hC
  let G := exteriorGeometryOfFinite (s := 1) (sigma := evenSpin (normalizedHeight ω)) hC
  let H := exteriorGeometryOfFinite (s := 1)
    (sigma := evenSpin (normalizedHeight (reflectEnvironment ω))) hCr
  have hskew : EdgeSkew (componentForm 1
      (evenSpin (normalizedHeight (reflectEnvironment ω)))
      (complementComponent (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed))) :=
    componentForm_skew _ _ _
  have ha : ZeroConnected (componentForm 1
      (evenSpin (normalizedHeight (reflectEnvironment ω)))
      (complementComponent (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed)))
      H.anchor Gr.anchor := zeroConnected_exterior_anchors hskew H Gr
  change (¬ ZeroConnected (componentForm 1
      (evenSpin (normalizedHeight (reflectEnvironment ω)))
      (complementComponent (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed)))
      z H.anchor) ↔
    (¬ ZeroConnected (componentForm 1 (evenSpin (normalizedHeight ω))
      (complementComponent (normalizedHeight ω) seed)) (reflectPoint z) G.anchor)
  constructor
  · intro hz hp
    apply hz
    have hp' := zeroConnected_unreflectEnvironment_map ω hp
    simpa only [ZeroConnected, reflectPoint_involutive] using hp'.trans (zeroConnected_symm hskew ha)
  · intro hz hp
    apply hz
    have hp' := hp.trans ha
    have hp'' := zeroConnected_reflectEnvironment_map ω hp'
    simpa only [Gr, G, reflectedExteriorGeometry, reflectPoint_involutive] using hp''

/-- Reflection as an isometry of the product metric space. -/
def reflectPlane (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, p.2)

lemma isometry_reflectPlane : Isometry reflectPlane := by
  apply Isometry.of_dist_eq
  intro p q
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  simp [reflectPlane, Prod.dist_eq, Real.dist_eq]

lemma reflectPlane_integerToPlane (z : Lattice) :
    reflectPlane (integerToPlane z) = integerToPlane (reflectPoint z) := by
  apply Prod.ext <;> simp [reflectPlane, integerToPlane, reflectPoint]

lemma planeFill_reflectEnvironment (ω : Environment) (seed : Lattice)
    (hCr : (complementComponent (normalizedHeight (reflectEnvironment ω))
      (reflectPoint seed)).Finite)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) :
    planeFill (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed) hCr =
      reflectPlane '' planeFill (normalizedHeight ω) seed hC := by
  have hd : dualFill (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed) hCr =
      reflectPoint '' dualFill (normalizedHeight ω) seed hC := by
    ext z
    constructor
    · intro hz
      exact ⟨reflectPoint z, (dualFill_reflectEnvironment ω seed z hCr hC).mp hz,
        reflectPoint_involutive z⟩
    · rintro ⟨w, hw, rfl⟩
      apply (dualFill_reflectEnvironment ω seed _ hCr hC).mpr
      simpa only [reflectPoint_involutive] using hw
  simp only [planeFill, hd, Set.image_image, Function.comp_def]
  congr 1
  funext z
  exact (reflectPlane_integerToPlane z).symm

/-- The literal `1 + diam` component radius is unchanged by reflection. -/
lemma dualRadius_reflectEnvironment (ω : Environment) (seed : Lattice)
    (hCr : (complementComponent (normalizedHeight (reflectEnvironment ω))
      (reflectPoint seed)).Finite)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) :
    dualRadius (normalizedHeight (reflectEnvironment ω)) (reflectPoint seed) hCr =
      dualRadius (normalizedHeight ω) seed hC := by
  unfold dualRadius
  rw [planeFill_reflectEnvironment, isometry_reflectPlane.diam_image]

lemma dualRadius_reflectEnvironment_twice (ω : Environment) (seed : Lattice)
    (hCr : (complementComponent (normalizedHeight ω) (reflectPoint seed)).Finite)
    (hC : (complementComponent (normalizedHeight (reflectEnvironment ω)) seed).Finite) :
    dualRadius (normalizedHeight ω) (reflectPoint seed) hCr =
      dualRadius (normalizedHeight (reflectEnvironment ω)) seed hC := by
  have hCr' : (complementComponent (normalizedHeight
      (reflectEnvironment (reflectEnvironment ω))) (reflectPoint seed)).Finite := by
    simpa only [reflectEnvironment_involutive] using hCr
  have h := dualRadius_reflectEnvironment (reflectEnvironment ω) seed hCr' hC
  simpa only [reflectEnvironment_involutive] using h

/-- Rewriting the primitive in an arbitrary environment uses the reflection
involution twice, once for the height and once for the seed. -/
lemma componentPotential_reflectEnvironment_twice (ω : Environment) (seed x : Lattice)
    (hCr : (complementComponent (normalizedHeight ω) (reflectPoint seed)).Finite)
    (hC : (complementComponent (normalizedHeight (reflectEnvironment ω)) seed).Finite) :
    componentPotential (normalizedHeight ω) (reflectPoint seed) hCr x =
      componentPotential (normalizedHeight (reflectEnvironment ω)) seed hC (reflectPoint x) := by
  have hCr' : (complementComponent (normalizedHeight
      (reflectEnvironment (reflectEnvironment ω))) (reflectPoint seed)).Finite := by
    simpa only [reflectEnvironment_involutive] using hCr
  have h := componentPotential_reflectEnvironment (reflectEnvironment ω) seed x hCr' hC
  simpa only [reflectEnvironment_involutive] using h

lemma oddSpin_reflectEnvironment_twice (ω : Environment) (seed : Lattice) :
    oddSpin (normalizedHeight ω) (reflectPoint seed) =
      oddSpin (normalizedHeight (reflectEnvironment ω)) seed := by
  have h := oddSpin_reflectEnvironment (reflectEnvironment ω) (reflectPoint seed)
  simpa only [reflectEnvironment_involutive, reflectPoint_involutive] using h

/-! ## The actual signed same-scale band and its expectation -/

namespace ComponentBandBridge.ActualBandData

variable {ι : Type*} (B : ActualBandData ι)

/-- Reflect the marked seeds, scale and finite-component witnesses of an actual
band.  No finite orbit or realizability assumption is added. -/
def reflect : ActualBandData ι where
  seed i := reflectPoint (B.seed i)
  oddSeed i := (oddFace_reflectPoint _).mpr (B.oddSeed i)
  seed_injective := by
    intro i j hij
    exact B.seed_injective (reflectPointEquiv.injective hij)
  finiteComponent ω i := by
    have h := (finite_complementComponent_reflectEnvironment (reflectEnvironment ω)
      (B.seed i)).mpr (B.finiteComponent (reflectEnvironment ω) i)
    simpa only [reflectEnvironment_involutive] using h
  scale := B.scale

@[simp] lemma reflect_scale : (reflect B).scale = B.scale := rfl

/-- The actual active fibre at a reflected face is the original fibre. -/
lemma components_reflect (x : Lattice) (ω : Environment) :
    (reflect B).components x ω = B.components (reflectPoint x) (reflectEnvironment ω) := by
  ext i
  rw [B.mem_components, (reflect B).mem_components]
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  simp only [reflect]
  rw [componentPotential_reflectEnvironment_twice, dualRadius_reflectEnvironment_twice]

/-- Pointwise covariance of the literal signed same-scale band. -/
theorem value_reflect (x : Lattice) (ω : Environment) :
    (reflect B).value x ω = B.value (reflectPoint x) (reflectEnvironment ω) := by
  rw [(reflect B).value_eq_sum, B.value_eq_sum, components_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [reflect]
  rw [oddSpin_reflectEnvironment_twice, componentPotential_reflectEnvironment_twice]

/-- Expectation-level reflection covariance for an actual band under any
reflection-invariant full-plane law. -/
theorem integral_value_reflect {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ) (x : Lattice) :
    ∫ ω, (reflect B).value x ω ∂μ = ∫ ω, B.value (reflectPoint x) ω ∂μ := by
  have hcomp := MeasurePreserving.integral_comp'
    (f := reflectMeasurableEquiv) hreflect (fun ω : Environment => (reflect B).value x ω)
  change (∫ ω, (reflect B).value x (reflectEnvironment ω) ∂μ) =
    ∫ ω, (reflect B).value x ω ∂μ at hcomp
  have heq (ω : Environment) : (reflect B).value x (reflectEnvironment ω) =
      B.value (reflectPoint x) ω := by
    rw [value_reflect, reflectEnvironment_involutive]
  have heqint : (∫ ω, (reflect B).value x (reflectEnvironment ω) ∂μ) =
      ∫ ω, B.value (reflectPoint x) ω ∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ heq
  exact hcomp.symm.trans heqint

/-- The same expectation identity on the actual uniform square-ice torus. -/
theorem integral_value_reflect_finiteVolume (n : ℕ) [NeZero n] (x : Lattice) :
    ∫ ω, (reflect B).value x ω ∂finiteVolumeMeasure n =
      ∫ ω, B.value (reflectPoint x) ω ∂finiteVolumeMeasure n :=
  integral_value_reflect B (measurePreserving_reflect_finiteVolume n) x

/-- Weak-cluster specialization of the actual band expectation covariance. -/
theorem integral_value_reflect_of_torus_cluster {π : ProbabilityMeasure Environment}
    {φ : ℕ → ℕ} (hlim : Filter.Tendsto (TorusLimit.torusProbability ∘ φ)
      Filter.atTop (nhds π)) (x : Lattice) :
    ∫ ω, (reflect B).value x ω ∂(π : Measure Environment) =
      ∫ ω, B.value (reflectPoint x) ω ∂(π : Measure Environment) :=
  integral_value_reflect B (measurePreserving_reflect_of_torus_cluster hlim) x

end ComponentBandBridge.ActualBandData

/-! ## The zero-winding sector -/

/-- Horizontal winding is reflected, while vertical winding is reversed and
reindexed.  Both zero-winding conditions are therefore preserved. -/
lemma zeroWinding_reflect {n : ℕ} [NeZero n] (ω : IceEnvironment n)
    (hω : ZeroWinding ω) : ZeroWinding (reflect ω) := by
  constructor
  · intro a
    have hz := hω.1 (-a)
    simpa only [reflect_arrow_zero, reflectVertex] using hz
  · intro b
    let e : ZMod n ≃ ZMod n := {
      toFun := fun a => -a + 1
      invFun := fun a => -a + 1
      left_inv := by intro a; change -(-a + 1) + 1 = a; abel
      right_inv := by intro a; change -(-a + 1) + 1 = a; abel }
    calc
      (∑ a : ZMod n, arrowIntValue ((reflect ω).1.arrow (a, b) 1)) =
          -∑ a : ZMod n, arrowIntValue (ω.1.arrow (-a + 1, b) 1) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro a ha
        simp only [reflect_arrow_one, arrowIntValue_flip, reflectVertex]
        have hp : ((-a, b) : Vertex n) + Torus.step n 0 = (-a + 1, b) := by
          apply Prod.ext <;> simp [Torus.step]
        rw [hp]
      _ = -∑ a : ZMod n, arrowIntValue (ω.1.arrow (a, b) 1) := by
        exact congrArg Neg.neg (Equiv.sum_comp e
          (fun a : ZMod n => arrowIntValue (ω.1.arrow (a, b) 1)))
      _ = 0 := by rw [hω.2 b, neg_zero]

/-- Reflection equivalence restricted to the literal zero-winding sector. -/
def zeroWindingReflectEquiv (n : ℕ) [NeZero n] :
    ZeroWindingEnvironment n ≃ ZeroWindingEnvironment n where
  toFun ω := ⟨reflect ω.1, zeroWinding_reflect ω.1 ω.2⟩
  invFun ω := ⟨reflect ω.1, zeroWinding_reflect ω.1 ω.2⟩
  left_inv ω := Subtype.ext (reflect_involutive ω.1)
  right_inv ω := Subtype.ext (reflect_involutive ω.1)

theorem zeroWindingMeasure_reflect (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    Measure.map (zeroWindingReflectEquiv n) (zeroWindingMeasure n) =
      zeroWindingMeasure n :=
  uniformPmfMeasure_map_equiv (zeroWindingReflectEquiv n)

/-- The actual zero-winding finite-volume law is reflection invariant. -/
theorem zeroWindingFiniteVolumeMeasure_reflect (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    Measure.map reflectEnvironment (zeroWindingFiniteVolumeMeasure n) =
      zeroWindingFiniteVolumeMeasure n := by
  unfold zeroWindingFiniteVolumeMeasure
  rw [Measure.map_map measurable_reflectEnvironment (measurable_zeroWindingLift n)]
  simp only [Function.comp_def]
  simp_rw [← periodicLift_reflect]
  calc
    Measure.map (fun x => periodicLift (reflect x.1)) (zeroWindingMeasure n) =
        Measure.map (fun ω : ZeroWindingEnvironment n => periodicLift ω.1)
          (Measure.map (zeroWindingReflectEquiv n) (zeroWindingMeasure n)) := by
      rw [Measure.map_map (measurable_zeroWindingLift n) Measurable.of_discrete]
      rfl
    _ = _ := by rw [zeroWindingMeasure_reflect]

lemma measurePreserving_reflect_zeroWindingFiniteVolume (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    MeasurePreserving reflectEnvironment (zeroWindingFiniteVolumeMeasure n)
      (zeroWindingFiniteVolumeMeasure n) :=
  ⟨measurable_reflectEnvironment, zeroWindingFiniteVolumeMeasure_reflect n⟩

namespace ComponentBandBridge.ActualBandData

variable {ι : Type*} (B : ActualBandData ι)

/-- Actual-band expectation covariance in the zero-winding finite law. -/
theorem integral_value_reflect_zeroWindingFiniteVolume (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (x : Lattice) :
    ∫ ω, (reflect B).value x ω ∂zeroWindingFiniteVolumeMeasure n =
      ∫ ω, B.value (reflectPoint x) ω ∂zeroWindingFiniteVolumeMeasure n :=
  integral_value_reflect B (measurePreserving_reflect_zeroWindingFiniteVolume n) x

end ComponentBandBridge.ActualBandData

end SquareIce.CelisoReflection
