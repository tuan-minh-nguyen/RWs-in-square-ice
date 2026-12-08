import SquareIce.Probability.RaySpinkaActualInitialDomains
import SquareIce.Probability.RaySpinkaProperLimitIdentification

set_option warningAsError true
set_option autoImplicit false

/-!
# Translation consistency of the protected-history limit

This module realizes the finite-domain transport needed by Ray--Spinka's
automorphism argument.  No convergence, entropy, stationarity, or common-law
identity is assumed.
-/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace SquareIce.RaySpinka.ProtectedHistoryTranslation

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7

noncomputable section

/-- One named discrete measurable structure for every finite colouring in this
module.  Keeping it local avoids collisions with other production modules. -/
local instance (priority := 1000) protectedHistoryTranslationFiniteColoringMeasurableSpace
    {V : Type*} [Fintype V] (M : FiniteColoringModel V) :
    MeasurableSpace (Coloring M) := Subtype.instMeasurableSpace

/-- The two alternating colours after translating the coordinates by `z`. -/
def translatedEvenColor (z : Lattice) (i j : ZMod 3) : ZMod 3 :=
  alternatingColor i j z

/-- The second alternating colour after translating the coordinates by `z`. -/
def translatedOddColor (z : Lattice) (i j : ZMod 3) : ZMod 3 :=
  alternatingColor i j (east z)

lemma translatedEvenColor_ne_translatedOddColor {i j : ZMod 3}
    (hij : i ≠ j) (z : Lattice) :
    translatedEvenColor z i j ≠ translatedOddColor z i j := by
  exact alternatingColor_ne_of_adjacent hij (Or.inl rfl)

lemma evenVertex_east_iff (z : Lattice) :
    EvenVertex (east z) ↔ ¬ EvenVertex z := by
  simp only [EvenVertex, Int.even_iff, east]
  omega

lemma alternatingColor_add (i j : ZMod 3) (z v : Lattice) :
    alternatingColor i j (v + z) =
      alternatingColor (translatedEvenColor z i j) (translatedOddColor z i j) v := by
  by_cases hv : EvenVertex v <;> by_cases hz : EvenVertex z
  · have hvz : EvenVertex (v + z) := by
      simp only [EvenVertex, Int.even_iff, Prod.fst_add, Prod.snd_add] at *
      omega
    simp [alternatingColor, translatedEvenColor, hv, hz, hvz]
  · have hvz : ¬ EvenVertex (v + z) := by
      simp only [EvenVertex, Int.even_iff, Prod.fst_add, Prod.snd_add] at *
      omega
    simp [alternatingColor, translatedEvenColor, hv, hz, hvz]
  · have hvz : ¬ EvenVertex (v + z) := by
      simp only [EvenVertex, Int.even_iff, Prod.fst_add, Prod.snd_add] at *
      omega
    have hez : ¬ EvenVertex (east z) := by
      intro h
      exact (evenVertex_east_iff z).mp h hz
    simp [alternatingColor, translatedOddColor, hv, hvz, hez]
  · have hvz : EvenVertex (v + z) := by
      simp only [EvenVertex, Int.even_iff, Prod.fst_add, Prod.snd_add] at *
      omega
    have hez : EvenVertex (east z) := (evenVertex_east_iff z).mpr hz
    simp [alternatingColor, translatedOddColor, hv, hvz, hez]


/-- Coordinates used by `nativeColorTranslate z` when the old domain is `D`. -/
def translateDomain (z : Lattice) (D : Finset Lattice) : Finset Lattice :=
  D.image (fun x => x - z)

@[simp] lemma mem_translateDomain (z : Lattice) (D : Finset Lattice) (x : Lattice) :
    x ∈ translateDomain z D ↔ x + z ∈ D := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    simpa using ha
  · intro hx
    apply Finset.mem_image.mpr
    exact ⟨x + z, hx, by simp⟩

/-- The translated visible vertices, canonically reindexed by the old ones. -/
def translateDomainEquiv (z : Lattice) (D : Finset Lattice) :
    translateDomain z D ≃ D where
  toFun x := ⟨x.1 + z, (mem_translateDomain z D x.1).mp x.2⟩
  invFun x := ⟨x.1 - z, (mem_translateDomain z D (x.1 - z)).mpr (by rw [sub_add_cancel]; exact x.2)⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

lemma coloringAdjacent_add_left (z v w : Lattice) :
    ColoringAdjacent (v + z) (w + z) ↔ ColoringAdjacent v w :=
  coloringAdjacent_add z v w

lemma coloringAdjacent_sub_left (z v w : Lattice) :
    ColoringAdjacent (v - z) (w - z) ↔ ColoringAdjacent v w := by
  have h := coloringAdjacent_add (-z) v w
  simpa only [sub_eq_add_neg] using h

lemma mem_internalBoundary_translateDomain (z : Lattice) (D : Finset Lattice)
    {x : Lattice} (hx : x ∈ translateDomain z D) :
    (⟨x + z, (mem_translateDomain z D x).mp hx⟩ : D) ∈ internalBoundary D ↔
      (⟨x, hx⟩ : translateDomain z D) ∈ internalBoundary (translateDomain z D) := by
  have he : east x + z = east (x + z) := by
    apply Prod.ext <;> dsimp [east]
    all_goals omega
  have hn : north x + z = north (x + z) := by
    apply Prod.ext <;> dsimp [north]
    all_goals omega
  have hw : west x + z = west (x + z) := by
    apply Prod.ext <;> dsimp [west]
    all_goals omega
  have hs : south x + z = south (x + z) := by
    apply Prod.ext <;> dsimp [south]
    all_goals omega
  simp only [mem_internalBoundary]
  change (east (x + z) ∉ D ∨ north (x + z) ∉ D ∨ west (x + z) ∉ D ∨
      south (x + z) ∉ D) ↔
    (east x ∉ translateDomain z D ∨ north x ∉ translateDomain z D ∨
      west x ∉ translateDomain z D ∨ south x ∉ translateDomain z D)
  rw [← he, ← hn, ← hw, ← hs]
  simp only [mem_translateDomain]

/-- Transport a finite alternating-boundary colouring along lattice translation. -/
def translatedColoring (z : Lattice) (D : Finset Lattice) (i j : ZMod 3)
    (c : Coloring (squareLatticeModel D i j)) :
    Coloring (squareLatticeModel (translateDomain z D)
      (translatedEvenColor z i j) (translatedOddColor z i j)) where
  val x := c.1 (translateDomainEquiv z D x)
  property := by
    constructor
    · intro v w hvw
      apply c.2.1
      exact (coloringAdjacent_add_left z v.1 w.1).mpr hvw
    · intro v hv
      have hb := (mem_internalBoundary_translateDomain z D v.2).mpr hv
      exact (c.2.2 _ hb).trans (alternatingColor_add i j z v.1)


/-- The inverse finite transport, again on the actual finite model carrier. -/
def translatedColoringInv (z : Lattice) (D : Finset Lattice) (i j : ZMod 3)
    (c : Coloring (squareLatticeModel (translateDomain z D)
      (translatedEvenColor z i j) (translatedOddColor z i j))) :
    Coloring (squareLatticeModel D i j) where
  val x := c.1 ((translateDomainEquiv z D).symm x)
  property := by
    constructor
    · intro v w hvw
      apply c.2.1
      exact (coloringAdjacent_sub_left z v.1 w.1).mpr hvw
    · intro v hv
      change v ∈ internalBoundary D at hv
      have hb : (⟨v.1 - z, (mem_translateDomain z D (v.1 - z)).mpr
          (by rw [sub_add_cancel]; exact v.2)⟩ : translateDomain z D) ∈
          internalBoundary (translateDomain z D) := by
        apply (mem_internalBoundary_translateDomain z D _).mp
        simpa only [sub_add_cancel] using hv
      have ha := (alternatingColor_add i j z (v.1 - z)).symm
      rw [sub_add_cancel] at ha
      exact (c.2.2 _ hb).trans ha

/-- The alternating-boundary finite configuration spaces are equivalent under
translation, including the correct boundary colours in both directions. -/
def translatedColoringEquiv (z : Lattice) (D : Finset Lattice) (i j : ZMod 3) :
    Coloring (squareLatticeModel D i j) ≃
      Coloring (squareLatticeModel (translateDomain z D)
        (translatedEvenColor z i j) (translatedOddColor z i j)) where
  toFun := translatedColoring z D i j
  invFun := translatedColoringInv z D i j
  left_inv c := by
    apply Subtype.ext
    funext x
    simp [translatedColoring, translatedColoringInv, translateDomainEquiv]
  right_inv c := by
    apply Subtype.ext
    funext x
    simp [translatedColoring, translatedColoringInv, translateDomainEquiv]

/-- Uniform finite laws push forward along every equivalence. -/
private lemma uniformOfFintype_map_equiv {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply]
  conv_lhs => rw [← e.apply_symm_apply b]
  simp only [Equiv.apply_eq_iff_eq, PMF.uniformOfFintype_apply]
  rw [tsum_ite_eq' (e.symm b)]
  rw [Fintype.card_congr e]

/-- Literal finite-volume covariance: the alternating-boundary uniform law
translates to the uniform law on the translated domain, with the odd-step
colour swap supplied by `translatedEvenColor` and `translatedOddColor`. -/
theorem squareLatticeUniformLaw_map_translatedColoringEquiv
    (z : Lattice) (D : Finset Lattice) {i j : ZMod 3} (hij : i ≠ j) :
    (squareLatticeUniformLaw D hij).map (translatedColoringEquiv z D i j) =
      squareLatticeUniformLaw (translateDomain z D)
        (translatedEvenColor_ne_translatedOddColor hij z) := by
  unfold squareLatticeUniformLaw
  exact @uniformOfFintype_map_equiv _ _ _
    (squareLatticeColoringNonempty D hij) _
    (squareLatticeColoringNonempty (translateDomain z D)
      (translatedEvenColor_ne_translatedOddColor hij z))
    (translatedColoringEquiv z D i j)


/-- Extend a finite colouring by arbitrary distinct alternating colours. -/
def extendAlternatingColor (D : Finset Lattice) {i j : ZMod 3}
    (c : Coloring (squareLatticeModel D i j)) (z : Lattice) : ZMod 3 :=
  if hz : z ∈ D then c.1 ⟨z, hz⟩ else alternatingColor i j z

lemma extendAlternatingColor_proper (D : Finset Lattice) {i j : ZMod 3}
    (hij : i ≠ j) (c : Coloring (squareLatticeModel D i j)) :
    IsProperColoring (extendAlternatingColor D c) := by
  rw [isProperColoring_iff_adjacent]
  intro z w hzw
  by_cases hz : z ∈ D
  · by_cases hw : w ∈ D
    · simpa [extendAlternatingColor, hz, hw] using c.2.1 ⟨z, hz⟩ ⟨w, hw⟩ hzw
    · have hb := c.2.2 ⟨z, hz⟩ (boundary_of_adjacent_outside hz hw hzw)
      simp only [extendAlternatingColor, dif_pos hz, dif_neg hw]
      rw [hb]
      exact alternatingColor_ne_of_adjacent hij hzw
  · by_cases hw : w ∈ D
    · have hb := c.2.2 ⟨w, hw⟩ (boundary_of_adjacent_outside hw hz (coloringAdjacent_symm hzw))
      simp only [extendAlternatingColor, dif_neg hz, dif_pos hw]
      rw [hb]
      exact alternatingColor_ne_of_adjacent hij hzw
    · simpa [extendAlternatingColor, hz, hw] using
        alternatingColor_ne_of_adjacent hij hzw

/-- The full proper colouring extending one finite `i,j` boundary law. -/
noncomputable def extendedAlternatingProperColoring (D : Finset Lattice)
    {i j : ZMod 3} (hij : i ≠ j) (c : Coloring (squareLatticeModel D i j)) :
    ProperColoring :=
  ⟨extendAlternatingColor D c, extendAlternatingColor_proper D hij c⟩

lemma measurable_extendedAlternatingProperColoring (D : Finset Lattice)
    {i j : ZMod 3} (hij : i ≠ j)
    [protectedHistoryTranslationMeasurableColoring :
      MeasurableSpace (Coloring (squareLatticeModel D i j))]
    [protectedHistoryTranslationDiscreteColoring :
      DiscreteMeasurableSpace (Coloring (squareLatticeModel D i j))] :
    Measurable (extendedAlternatingProperColoring D hij) := by
  exact Measurable.of_discrete

/-- Full-plane law of a finite alternating-boundary model with arbitrary
boundary colours `i ≠ j`. -/
noncomputable def extendedAlternatingColoringLaw (D : Finset Lattice)
    {i j : ZMod 3} (hij : i ≠ j) : PMF ProperColoring :=
  (squareLatticeUniformLaw D hij).map (extendedAlternatingProperColoring D hij)

/-- Probability-measure packaging of the generalized alternating extension. -/
noncomputable def extendedAlternatingColoringProbability (D : Finset Lattice)
    {i j : ZMod 3} (hij : i ≠ j) : ProbabilityMeasure ProperColoring :=
  ⟨(extendedAlternatingColoringLaw D hij).toMeasure, inferInstance⟩

/-- Pointwise translation of the actual frozen alternating extension. -/
lemma nativeColorTranslate_extendedProperColoring (z : Lattice) (D : Finset Lattice)
    (c : Coloring (squareLatticeModel D 0 1)) :
    nativeColorTranslate z (extendedProperColoring D c) =
      extendedAlternatingProperColoring (translateDomain z D)
        (translatedEvenColor_ne_translatedOddColor (by decide : (0 : ZMod 3) ≠ 1) z)
        (translatedColoringEquiv z D 0 1 c) := by
  apply Subtype.ext
  funext v
  change extendColor D c (v + z) =
    extendAlternatingColor (translateDomain z D) (translatedColoringEquiv z D 0 1 c) v
  simp only [extendColor, extendAlternatingColor]
  by_cases hv : v ∈ translateDomain z D
  · have hvD : v + z ∈ D := (mem_translateDomain z D v).mp hv
    rw [dif_pos hvD, dif_pos hv]
    rfl
  · have hvD : v + z ∉ D := by
      simpa only [mem_translateDomain] using hv
    rw [dif_neg hvD, dif_neg hv]
    exact alternatingColor_add 0 1 z v

/-- The full finite Ray--Spinka law is covariant under every lattice
translation, including the correct boundary colours after an odd translation. -/
theorem extendedColoringLaw_map_nativeColorTranslate (z : Lattice) (D : Finset Lattice) :
    (extendedColoringLaw D).map (nativeColorTranslate z) =
      extendedAlternatingColoringLaw (translateDomain z D)
        (translatedEvenColor_ne_translatedOddColor (by decide : (0 : ZMod 3) ≠ 1) z) := by
  rw [extendedColoringLaw, extendedAlternatingColoringLaw, PMF.map_comp]
  change (squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1)).map
      (fun c => nativeColorTranslate z (extendedProperColoring D c)) = _
  simp_rw [nativeColorTranslate_extendedProperColoring]
  change (squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1)).map
      (extendedAlternatingProperColoring (translateDomain z D)
        (translatedEvenColor_ne_translatedOddColor (by decide : (0 : ZMod 3) ≠ 1) z) ∘
        translatedColoringEquiv z D 0 1) = _
  rw [← PMF.map_comp, squareLatticeUniformLaw_map_translatedColoringEquiv]

/-- Probability-measure form of full finite-volume translation covariance. -/
theorem extendedColoringProbability_map_nativeColorTranslate
    (z : Lattice) (D : Finset Lattice) :
    (extendedColoringProbability D).map (measurable_nativeColorTranslate z).aemeasurable =
      extendedAlternatingColoringProbability (translateDomain z D)
        (translatedEvenColor_ne_translatedOddColor (by decide : (0 : ZMod 3) ≠ 1) z) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (nativeColorTranslate z) (extendedColoringLaw D).toMeasure =
    (extendedAlternatingColoringLaw (translateDomain z D)
      (translatedEvenColor_ne_translatedOddColor (by decide : (0 : ZMod 3) ≠ 1) z)).toMeasure
  rw [PMF.toMeasure_map _ _ (measurable_nativeColorTranslate z)]
  exact congrArg PMF.toMeasure (extendedColoringLaw_map_nativeColorTranslate z D)


namespace LocalMixingLimit

open SquareIce.RaySpinka.ProperLimitIdentification

/-- A finite visible set is eventually contained in an exhausting family of
visible domains. -/
private lemma eventually_subset_domain {V A : Type*} [MeasurableSpace A]
    {μ : ℕ → M7.FieldLaw V A}
    (hD : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain) (B : Finset V) :
    ∀ᶠ i in atTop, (B : Set V) ⊆ (μ i).domain := by
  filter_upwards [(Finset.eventually_all B).2 (fun v _hv => hD v)] with i hi
  exact fun _v hv => hi _ hv

/-- Finite sets are covered by one stage of a covering box system. -/
private lemma exists_box_cover_local {V : Type*} {box : ℕ → Finset V}
    (hbox : Monotone box) (hcover : ∀ v : V, ∃ k, v ∈ box k) (I : Finset V) :
    ∃ k, (I : Set V) ⊆ box k := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert v I hv ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨m, hm⟩ := hcover v
    refine ⟨max m k, ?_⟩
    intro x hx
    have hx' : x = v ∨ x ∈ I := by simpa using hx
    rcases hx' with rfl | hxI
    · exact hbox (le_max_left _ _) hm
    · exact hbox (le_max_right _ _) (hk hxI)

/-- Two exhausting sequences in one local-mixing family have the same padded
weak limit.  The proof compares their actual finite visible marginals and
passes to the two supplied limits only after the finite estimate. -/
theorem eq_of_tendsto_paddedLaw {V A : Type*} [Countable V] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {box : ℕ → Finset V} {hbox : Monotone box} {M : Set (M7.FieldLaw V A)} {ρ : ℕ → ℝ}
    (hρ : M7.RateFunction ρ) (hcover : ∀ v : V, ∃ k, v ∈ box k)
    (μ ν : ℕ → M7.FieldLaw V A) (hLM : M7.LocallyMixing box hbox M ρ)
    (hμM : ∀ i, μ i ∈ M) (hνM : ∀ i, ν i ∈ M)
    (hDμ : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain)
    (hDν : ∀ v : V, ∀ᶠ i in atTop, v ∈ (ν i).domain)
    (a₀ : A) {π τ : ProbabilityMeasure (V → A)}
    (hπ : Tendsto (fun i => (μ i).paddedLaw a₀) atTop (𝓝 π))
    (hτ : Tendsto (fun i => (ν i).paddedLaw a₀) atTop (𝓝 τ)) :
    π = τ := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  refine MeasureTheory.ext_of_generate_finite (measurableCylinders (fun _ : V => A))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro C hC
    obtain ⟨I, E, hE, rfl⟩ := (mem_measurableCylinders _).mp hC
    apply (measureReal_eq_measureReal_iff).mp
    apply eq_of_forall_dist_le
    intro ε hε
    let δ : ℝ := ε / ((I.card : ℝ) + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hρ.tendsto_zero δ hδ
    obtain ⟨k, hIk⟩ := exists_box_cover_local hbox hcover I
    let r : ℕ := max N 1
    let n : ℕ := k + r
    have hn : 1 ≤ n := by dsimp [n, r]; omega
    have hkn : k ≤ n := by dsimp [n]; omega
    have hrN : N ≤ n - k := by dsimp [n, r]; omega
    have hρsmall : ρ (n - k) < δ := by
      have hdist := hN (n - k) hrN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hρ.nonneg _)] at hdist
      exact hdist
    have hdist := (tendsto_real_cylinder_of_tendsto hπ E).dist
      (tendsto_real_cylinder_of_tendsto hτ E)
    have hbound : ∀ᶠ i in atTop,
        dist (((μ i).paddedLaw a₀ : Measure (V → A)).real (cylinder I E))
          (((ν i).paddedLaw a₀ : Measure (V → A)).real (cylinder I E)) ≤
            (I.card : ℝ) * δ := by
      filter_upwards [eventually_subset_domain hDμ (box n),
        eventually_subset_domain hDν (box n)] with i hpi hqi
      have hpiI : (I : Set V) ⊆ (μ i).domain :=
        fun _ hv => hpi (hbox hkn (hIk hv))
      have hqiI : (I : Set V) ⊆ (ν i).domain :=
        fun _ hv => hqi (hbox hkn (hIk hv))
      have h := M7.locallyMixing_dist_marginal_real hLM hn hkn I hIk
        (μ i) (ν i) (hμM i) (hνM i) hpi hqi E MeasurableSet.of_discrete
      rw [← M7.FieldLaw.paddedLaw_cylinder_real a₀ hpiI E MeasurableSet.of_discrete,
        ← M7.FieldLaw.paddedLaw_cylinder_real a₀ hqiI E MeasurableSet.of_discrete] at h
      exact h.trans (mul_le_mul_of_nonneg_left hρsmall.le (Nat.cast_nonneg _))
    have hlim : dist ((π : Measure (V → A)).real (cylinder I E))
        ((τ : Measure (V → A)).real (cylinder I E)) ≤ (I.card : ℝ) * δ := by
      apply le_of_tendsto hdist
      exact hbound
    apply le_of_lt
    calc
      dist ((π : Measure (V → A)).real (cylinder I E))
          ((τ : Measure (V → A)).real (cylinder I E)) ≤ (I.card : ℝ) * δ := hlim
      _ < ((I.card : ℝ) + 1) * δ := by nlinarith
      _ = ε := by dsimp [δ]; field_simp
  · simp

end LocalMixingLimit


namespace FiniteGeometry

/-- Translation preserves nearest-neighbour connectedness of a set. -/
lemma vertexConnected_translate (z : Lattice) (S : Set Lattice)
    (hS : VertexConnected S) : VertexConnected ((fun x => x - z) '' S) := by
  rcases hS with ⟨⟨v, hv⟩, hpath⟩
  refine ⟨⟨v - z, ⟨v, hv, rfl⟩⟩, ?_⟩
  intro a ha b hb
  rcases ha with ⟨a₀, ha₀, rfl⟩
  rcases hb with ⟨b₀, hb₀, rfl⟩
  have p := hpath a₀ ha₀ b₀ hb₀
  induction p with
  | refl => exact .refl
  | tail hab hbc ih =>
      apply (ih hbc.2.1).tail
      exact ⟨(coloringAdjacent_sub_left z _ _).mpr hbc.1,
        ⟨_, hbc.2.1, rfl⟩, ⟨_, hbc.2.2, rfl⟩⟩

lemma coe_translateDomain (z : Lattice) (D : Finset Lattice) :
    ((translateDomain z D : Finset Lattice) : Set Lattice) =
      (fun x => x - z) '' (D : Set Lattice) := by
  ext x
  constructor
  · intro hx
    exact ⟨x + z, (mem_translateDomain z D x).mp hx, by simp⟩
  · rintro ⟨a, ha, rfl⟩
    exact (mem_translateDomain z D (a - z)).mpr (by simpa using ha)

lemma compl_translateDomain (z : Lattice) (D : Finset Lattice) :
    (((translateDomain z D : Finset Lattice) : Set Lattice)ᶜ) =
      (fun x => x - z) '' ((D : Set Lattice)ᶜ) := by
  ext x
  constructor
  · intro hx
    have hxD : x + z ∉ D := by
      intro hxmem
      exact hx ((mem_translateDomain z D x).mpr hxmem)
    exact ⟨x + z, hxD, by simp⟩
  · rintro ⟨a, ha, rfl⟩
    have haD : a - z + z ∉ D := by simpa using ha
    simpa only [Set.mem_compl_iff, Finset.mem_coe, mem_translateDomain] using haD

/-- Simply connected finite source domains remain simply connected after
translation; both path connectivities are transported, not assumed. -/
lemma finiteSimplyConnected_translateDomain (z : Lattice) (D : Finset Lattice)
    (hD : FiniteSimplyConnected D) : FiniteSimplyConnected (translateDomain z D) where
  domain := by
    rw [coe_translateDomain]
    exact vertexConnected_translate z _ hD.domain
  complement := by
    rw [compl_translateDomain]
    exact vertexConnected_translate z _ hD.complement

end FiniteGeometry

/-- The visible finite law on `D → ZMod 3`, before choosing any padding. -/
noncomputable def finiteVisibleLaw (D : Finset Lattice) {i j : ZMod 3}
    (hij : i ≠ j) : ProbabilityMeasure (D → ZMod 3) :=
  ((extendedAlternatingColoringProbability D hij).map
    measurable_subtype_coe.aemeasurable).map (Finset.measurable_restrict D).aemeasurable

/-- The source finite model in the exact `M7.FieldLaw` carrier. -/
noncomputable def finiteFieldLaw (D : Finset Lattice) {i j : ZMod 3}
    (hij : i ≠ j) : M7.FieldLaw Lattice (ZMod 3) where
  domain := D
  law := finiteVisibleLaw D hij

/-- Ray--Spinka Theorem 3.1's family: finite simply connected domains and
all distinct alternating boundary colour pairs. -/
def raySpinkaFiniteFamily : Set (M7.FieldLaw Lattice (ZMod 3)) :=
  {p | ∃ (D : Finset Lattice) (i j : ZMod 3) (hij : i ≠ j),
    FiniteSimplyConnected D ∧ p = finiteFieldLaw D hij}

/-- The finite local-mixing statement supplied by Ray--Spinka Theorem 3.1.
No limit, stationarity, entropy, or protected-history event occurs here. -/
lemma vertexBox_zero_mono : Monotone (vertexBox 0) := by
  intro m n hmn
  exact vertexBox_subset_vertexBox 0 hmn

structure FiniteLocalMixingSourceInput (ρ : ℕ → ℝ) : Prop where
  rate : M7.RateFunction ρ
  locallyMixing : M7.LocallyMixing (vertexBox 0) vertexBox_zero_mono
    raySpinkaFiniteFamily ρ

/-- The actual large-diamond visible finite laws. -/
noncomputable def largeDiamondField (n : ℕ) : M7.FieldLaw Lattice (ZMod 3) :=
  finiteFieldLaw (sourceLargeDiamond 0 n).enclosed (by decide : (0 : ZMod 3) ≠ 1)

/-- The translated large-diamond visible laws, with parity-correct colours. -/
noncomputable def translatedLargeDiamondField (z : Lattice) (n : ℕ) :
    M7.FieldLaw Lattice (ZMod 3) :=
  finiteFieldLaw (translateDomain z (sourceLargeDiamond 0 n).enclosed)
    (translatedEvenColor_ne_translatedOddColor (by decide : (0 : ZMod 3) ≠ 1) z)

lemma largeDiamondField_mem (n : ℕ) :
    largeDiamondField n ∈ raySpinkaFiniteFamily := by
  refine ⟨(sourceLargeDiamond 0 n).enclosed, 0, 1, (by decide), ?_, rfl⟩
  exact (sourceLargeDiamond_admissible 0 n).2.2.1

lemma translatedLargeDiamondField_mem (z : Lattice) (n : ℕ) :
    translatedLargeDiamondField z n ∈ raySpinkaFiniteFamily := by
  refine ⟨translateDomain z (sourceLargeDiamond 0 n).enclosed,
    translatedEvenColor z 0 1, translatedOddColor z 0 1,
    translatedEvenColor_ne_translatedOddColor (by decide) z, ?_, rfl⟩
  exact FiniteGeometry.finiteSimplyConnected_translateDomain z _
    ((sourceLargeDiamond_admissible 0 n).2.2.1)

lemma largeDiamondField_exhausts (v : Lattice) :
    ∀ᶠ n in atTop, v ∈ (largeDiamondField n).domain := by
  exact sourceLargeDiamond_exhausts 0 v

lemma translatedLargeDiamondField_exhausts (z v : Lattice) :
    ∀ᶠ n in atTop, v ∈ (translatedLargeDiamondField z n).domain := by
  change ∀ᶠ n in atTop, v ∈ translateDomain z (sourceLargeDiamond 0 n).enclosed
  rw [show (fun n => v ∈ translateDomain z (sourceLargeDiamond 0 n).enclosed) =
      (fun n => v + z ∈ (sourceLargeDiamond 0 n).enclosed) by
    funext n
    exact propext (mem_translateDomain z _ v)]
  exact sourceLargeDiamond_exhausts 0 (v + z)

lemma exists_vertexBox_cover_zero (v : Lattice) : ∃ k, v ∈ vertexBox 0 k := by
  let k := v.1.natAbs + v.2.natAbs + 1
  refine ⟨k, ?_⟩
  have hx : |v.1| ≤ (k : ℤ) := by
    rw [← Int.natCast_natAbs]
    dsimp [k]
    omega
  have hy : |v.2| ≤ (k : ℤ) := by
    rw [← Int.natCast_natAbs]
    dsimp [k]
    omega
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
    Prod.snd_zero, zero_sub, zero_add]
  refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩


/-- The raw finite-dimensional marginal of the full alternating extension is
exactly the visible marginal of the source `FieldLaw`. -/
lemma ambientMarginal_extendedAlternatingColoringProbability
    (D : Finset Lattice) {i j : ZMod 3} (hij : i ≠ j)
    {I : Finset Lattice} (hID : (I : Set Lattice) ⊆ (D : Set Lattice)) :
    M7.FieldLaw.ambientMarginal
        ((extendedAlternatingColoringProbability D hij).map
          measurable_subtype_coe.aemeasurable) I =
      (finiteFieldLaw D hij).marginal hID := by
  apply ProbabilityMeasure.toMeasure_injective
  have hID' : (I : Set Lattice) ⊆ (finiteFieldLaw D hij).domain := hID
  unfold finiteFieldLaw at hID' ⊢
  change Measure.map I.restrict
      (Measure.map (Subtype.val : ProperColoring → Lattice → ZMod 3)
        (extendedAlternatingColoringLaw D hij).toMeasure) =
    Measure.map (M7.FieldLaw.restriction hID')
      (Measure.map D.restrict
        (Measure.map (Subtype.val : ProperColoring → Lattice → ZMod 3)
          (extendedAlternatingColoringLaw D hij).toMeasure))
  rw [Measure.map_map (Finset.measurable_restrict I) measurable_subtype_coe,
    Measure.map_map (M7.FieldLaw.measurable_restriction hID') (Finset.measurable_restrict D),
    Measure.map_map ((M7.FieldLaw.measurable_restriction hID').comp (Finset.measurable_restrict D))
      measurable_subtype_coe]
  apply congrArg (fun F : ProperColoring → (I → ZMod 3) => Measure.map F
    (extendedAlternatingColoringLaw D hij).toMeasure)
  funext c x
  rfl


/-- In the original `0,1` case the generalized full extension is literally the
pre-existing Ray--Spinka full finite law. -/
lemma extendedAlternatingColoringProbability_zero_one (D : Finset Lattice) :
    extendedAlternatingColoringProbability D (by decide : (0 : ZMod 3) ≠ 1) =
      extendedColoringProbability D := by
  apply ProbabilityMeasure.toMeasure_injective
  unfold extendedAlternatingColoringProbability extendedAlternatingColoringLaw
    extendedColoringProbability extendedColoringLaw
  rfl


lemma locallyMixing_range_largeDiamondField {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) :
    M7.LocallyMixing (vertexBox 0) vertexBox_zero_mono
      (Set.range largeDiamondField) ρ := by
  intro n hn p q hp hq hpN hqN
  rcases hp with ⟨i, rfl⟩
  rcases hq with ⟨j, rfl⟩
  exact S.locallyMixing n hn (largeDiamondField i) (largeDiamondField j)
    (largeDiamondField_mem i) (largeDiamondField_mem j) hpN hqN

lemma locallyMixing_range_translatedLargeDiamondField {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (z : Lattice) :
    M7.LocallyMixing (vertexBox 0) vertexBox_zero_mono
      (Set.range (translatedLargeDiamondField z)) ρ := by
  intro n hn p q hp hq hpN hqN
  rcases hp with ⟨i, rfl⟩
  rcases hq with ⟨j, rfl⟩
  exact S.locallyMixing n hn (translatedLargeDiamondField z i)
    (translatedLargeDiamondField z j) (translatedLargeDiamondField_mem z i)
    (translatedLargeDiamondField_mem z j) hpN hqN

/-- Proposition 2.2 supplies the original padded weak limit from the finite
source record. -/
lemma exists_largeDiamond_paddedLimit {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3) :
    ∃ π : ProbabilityMeasure (Lattice → ZMod 3),
      Tendsto (fun n => (largeDiamondField n).paddedLaw a₀) atTop (𝓝 π) := by
  exact M7.exists_probabilityMeasure_tendsto_paddedLaw S.rate
    exists_vertexBox_cover_zero largeDiamondField
    (locallyMixing_range_largeDiamondField S) largeDiamondField_exhausts a₀

/-- Proposition 2.2 also supplies the translated padded weak limit. -/
lemma exists_translatedLargeDiamond_paddedLimit {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (z : Lattice) (a₀ : ZMod 3) :
    ∃ τ : ProbabilityMeasure (Lattice → ZMod 3),
      Tendsto (fun n => (translatedLargeDiamondField z n).paddedLaw a₀) atTop (𝓝 τ) := by
  exact M7.exists_probabilityMeasure_tendsto_paddedLaw S.rate
    exists_vertexBox_cover_zero (translatedLargeDiamondField z)
    (locallyMixing_range_translatedLargeDiamondField S z)
    (translatedLargeDiamondField_exhausts z) a₀

/-- The original and any translated large-diamond padded limits coincide. -/
lemma paddedLimit_eq_translatedLargeDiamond {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (z : Lattice) (a₀ : ZMod 3)
    {π τ : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun n => (largeDiamondField n).paddedLaw a₀) atTop (𝓝 π))
    (hτ : Tendsto (fun n => (translatedLargeDiamondField z n).paddedLaw a₀)
      atTop (𝓝 τ)) : π = τ := by
  exact LocalMixingLimit.eq_of_tendsto_paddedLaw S.rate exists_vertexBox_cover_zero
    largeDiamondField (translatedLargeDiamondField z) S.locallyMixing
    largeDiamondField_mem (translatedLargeDiamondField_mem z)
    largeDiamondField_exhausts (translatedLargeDiamondField_exhausts z) a₀ hπ hτ

/-- Transfer the original padded limit to the actual raw full alternating
extensions, using their exact finite visible marginals. -/
lemma rawLargeDiamond_tendsto_of_paddedLimit
    (a₀ : ZMod 3) {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun n => (largeDiamondField n).paddedLaw a₀) atTop (𝓝 π)) :
    Tendsto (fun n => (extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed).map measurable_subtype_coe.aemeasurable)
      atTop (𝓝 π) := by
  apply ProperLimitIdentification.tendsto_of_tendsto_paddedLaw_of_marginal_compat
    largeDiamondField
    (fun n => (extendedColoringProbability (sourceLargeDiamond 0 n).enclosed).map
      measurable_subtype_coe.aemeasurable)
  · intro n I hID
    change M7.FieldLaw.ambientMarginal
        ((extendedColoringProbability (sourceLargeDiamond 0 n).enclosed).map
          measurable_subtype_coe.aemeasurable) I =
      (finiteFieldLaw (sourceLargeDiamond 0 n).enclosed
        (by decide : (0 : ZMod 3) ≠ 1)).marginal hID
    rw [← extendedAlternatingColoringProbability_zero_one]
    exact ambientMarginal_extendedAlternatingColoringProbability _ _ hID
  · exact largeDiamondField_exhausts
  · exact hπ

/-- Transfer the translated padded limit to the actual generalized raw full
alternating extensions. -/
lemma rawTranslatedLargeDiamond_tendsto_of_paddedLimit
    (z : Lattice) (a₀ : ZMod 3) {τ : ProbabilityMeasure (Lattice → ZMod 3)}
    (hτ : Tendsto (fun n => (translatedLargeDiamondField z n).paddedLaw a₀)
      atTop (𝓝 τ)) :
    Tendsto (fun n => (extendedAlternatingColoringProbability
      (translateDomain z (sourceLargeDiamond 0 n).enclosed)
      (translatedEvenColor_ne_translatedOddColor (by decide : (0 : ZMod 3) ≠ 1) z)).map
      measurable_subtype_coe.aemeasurable) atTop (𝓝 τ) := by
  apply ProperLimitIdentification.tendsto_of_tendsto_paddedLaw_of_marginal_compat
    (translatedLargeDiamondField z)
    (fun n => (extendedAlternatingColoringProbability
      (translateDomain z (sourceLargeDiamond 0 n).enclosed)
      (translatedEvenColor_ne_translatedOddColor (by decide : (0 : ZMod 3) ≠ 1) z)).map
      measurable_subtype_coe.aemeasurable)
  · intro n I hID
    exact ambientMarginal_extendedAlternatingColoringProbability _ _ hID
  · exact translatedLargeDiamondField_exhausts z
  · exact hτ


/-- Raw covariance of the translated full finite probability measures. -/
lemma rawTranslatedLargeDiamond_eq_map_nativeColorTranslate (z : Lattice) (n : ℕ) :
    (extendedAlternatingColoringProbability
      (translateDomain z (sourceLargeDiamond 0 n).enclosed)
      (translatedEvenColor_ne_translatedOddColor (by decide : (0 : ZMod 3) ≠ 1) z)).map
      measurable_subtype_coe.aemeasurable =
    (((extendedColoringProbability (sourceLargeDiamond 0 n).enclosed).map
      (measurable_nativeColorTranslate z).aemeasurable).map
      measurable_subtype_coe.aemeasurable) := by
  rw [← extendedColoringProbability_map_nativeColorTranslate]

/-- **All-translations stationarity of the actual large-diamond limit.**

The only external probabilistic input is the finite local-mixing statement of
Ray--Spinka Theorem 3.1.  The proper limit and its convergence are supplied by
an existing construction (in the intended application, the protected-history
limit); no stationarity, entropy, balanced-law identity, or new limiting law is
assumed. -/
theorem measurePreserving_nativeColorTranslate_of_largeDiamondLimit
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ)
    (z : Lattice) (a₀ : ZMod 3) {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    MeasurePreserving (nativeColorTranslate z) (μ : Measure ProperColoring) μ := by
  obtain ⟨π, hπ⟩ := exists_largeDiamond_paddedLimit S a₀
  obtain ⟨τ, hτ⟩ := exists_translatedLargeDiamond_paddedLimit S z a₀
  have hπτ : π = τ := paddedLimit_eq_translatedLargeDiamond S z a₀ hπ hτ
  have horig := rawLargeDiamond_tendsto_of_paddedLimit a₀ hπ
  have hμraw : Tendsto (fun n => (extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed).map measurable_subtype_coe.aemeasurable)
      atTop (𝓝 (μ.map measurable_subtype_coe.aemeasurable)) := by
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
      continuous_subtype_val
  have hπμ : π = μ.map measurable_subtype_coe.aemeasurable :=
    tendsto_nhds_unique horig hμraw
  have htrans := rawTranslatedLargeDiamond_tendsto_of_paddedLimit z a₀ hτ
  have htransProper : Tendsto (fun n => (extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed).map
      (measurable_nativeColorTranslate z).aemeasurable) atTop
      (𝓝 (μ.map (measurable_nativeColorTranslate z).aemeasurable)) := by
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
      (continuous_nativeColorTranslate z)
  have htransRaw : Tendsto (fun n =>
      (((extendedColoringProbability (sourceLargeDiamond 0 n).enclosed).map
        (measurable_nativeColorTranslate z).aemeasurable).map
        measurable_subtype_coe.aemeasurable)) atTop
      (𝓝 ((μ.map (measurable_nativeColorTranslate z).aemeasurable).map
        measurable_subtype_coe.aemeasurable)) := by
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ htransProper
      continuous_subtype_val
  have htransτ : Tendsto (fun n =>
      (((extendedColoringProbability (sourceLargeDiamond 0 n).enclosed).map
        (measurable_nativeColorTranslate z).aemeasurable).map
        measurable_subtype_coe.aemeasurable)) atTop (𝓝 τ) := by
    apply htrans.congr'
    filter_upwards [] with n
    exact rawTranslatedLargeDiamond_eq_map_nativeColorTranslate z n
  have hτμ : τ = (μ.map (measurable_nativeColorTranslate z).aemeasurable).map
      measurable_subtype_coe.aemeasurable :=
    tendsto_nhds_unique htransτ htransRaw
  have heq : μ.map measurable_subtype_coe.aemeasurable =
      (μ.map (measurable_nativeColorTranslate z).aemeasurable).map
        measurable_subtype_coe.aemeasurable :=
    hπμ.symm.trans (hπτ.trans hτμ)
  refine ⟨measurable_nativeColorTranslate z, ?_⟩
  apply properColoringEmbedding.map_injective
  change (((μ.map (measurable_nativeColorTranslate z).aemeasurable).map
      measurable_subtype_coe.aemeasurable : ProbabilityMeasure (Lattice → ZMod 3)) :
      Measure (Lattice → ZMod 3)) =
    ((μ.map measurable_subtype_coe.aemeasurable : ProbabilityMeasure (Lattice → ZMod 3)) :
      Measure (Lattice → ZMod 3))
  exact congrArg ProbabilityMeasure.toMeasure heq.symm

end

end SquareIce.RaySpinka.ProtectedHistoryTranslation
