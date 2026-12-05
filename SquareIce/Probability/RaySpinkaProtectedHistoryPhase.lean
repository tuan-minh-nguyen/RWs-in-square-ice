import SquareIce.Probability.RaySpinkaProtectedHistoryTranslation
import SquareIce.Probability.RaySpinkaBalancedColoringExteriorFloor

set_option warningAsError true
set_option autoImplicit false

/-!
# Coherent colour phase of the protected-history limit

Local-mixing uniqueness is applied to the actual large-diamond laws and to
those same laws after a global cyclic colour translation.  This proves exact
cyclic phase invariance without assuming maximal entropy or identifying the
protected and balanced laws.  The standard disintegration theorem then gives
an independent uniform colour phase; only the anchored arrow law remains to
be compared with the balanced full-plane law.
-/

open scoped BigOperators ENNReal Topology ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace SquareIce.RaySpinka.ProtectedHistoryPhase

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.ProperLimitIdentification
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7

noncomputable section

/-- Adding one colour preserves the alternating boundary with the shifted
boundary colours. -/
lemma alternatingColor_add_color (i j t : ZMod 3) (v : Lattice) :
    alternatingColor i j v + t = alternatingColor (i + t) (j + t) v := by
  by_cases hv : EvenVertex v <;> simp [alternatingColor, hv]

/-- The two shifted alternating boundary colours remain distinct. -/
lemma zero_one_add_ne (t : ZMod 3) :
    (0 : ZMod 3) + t ≠ (1 : ZMod 3) + t := by
  intro h
  exact (by decide : (0 : ZMod 3) ≠ 1) (add_right_cancel h)

/-- Global colour translation on the actual finite alternating-boundary
configuration carrier. -/
def finiteColorTranslation (D : Finset Lattice) (i j t : ZMod 3)
    (c : Coloring (squareLatticeModel D i j)) :
    Coloring (squareLatticeModel D (i + t) (j + t)) where
  val v := c.1 v + t
  property := by
    constructor
    · intro v w hvw heq
      exact c.2.1 v w hvw (add_right_cancel heq)
    · intro v hv
      have hb := c.2.2 v hv
      change c.1 v = alternatingColor i j v.1 at hb
      exact (congrArg (fun a : ZMod 3 => a + t) hb).trans
        (alternatingColor_add_color i j t v.1)

/-- Inverse finite colour translation on the actual shifted carrier. -/
def finiteColorTranslationInv (D : Finset Lattice) (i j t : ZMod 3)
    (c : Coloring (squareLatticeModel D (i + t) (j + t))) :
    Coloring (squareLatticeModel D i j) where
  val v := c.1 v - t
  property := by
    constructor
    · intro v w hvw heq
      apply c.2.1 v w hvw
      have h := congrArg (fun a : ZMod 3 => a + t) heq
      simpa only [sub_add_cancel] using h
    · intro v hv
      have hb := c.2.2 v hv
      change c.1 v = alternatingColor (i + t) (j + t) v.1 at hb
      change c.1 v - t = alternatingColor i j v.1
      calc
        c.1 v - t = alternatingColor (i + t) (j + t) v.1 - t :=
          congrArg (fun a : ZMod 3 => a - t) hb
        _ = alternatingColor i j v.1 := by
          by_cases hev : EvenVertex v.1 <;> simp [alternatingColor, hev]

/-- The finite configuration spaces for the original and shifted boundary
colours are equivalent, with no change of domain or frozen boundary. -/
def finiteColorTranslationEquiv (D : Finset Lattice) (i j t : ZMod 3) :
    Coloring (squareLatticeModel D i j) ≃
      Coloring (squareLatticeModel D (i + t) (j + t)) where
  toFun := finiteColorTranslation D i j t
  invFun := finiteColorTranslationInv D i j t
  left_inv c := by
    apply Subtype.ext
    funext v
    simp [finiteColorTranslation, finiteColorTranslationInv]
  right_inv c := by
    apply Subtype.ext
    funext v
    simp [finiteColorTranslation, finiteColorTranslationInv]

/-- Uniform finite laws push forward along every equivalence. -/
private lemma uniformOfFintype_map_equiv_phase {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply]
  conv_lhs => rw [← e.apply_symm_apply b]
  simp only [Equiv.apply_eq_iff_eq, PMF.uniformOfFintype_apply]
  rw [tsum_ite_eq' (e.symm b)]
  rw [Fintype.card_congr e]

/-- Exact covariance of the normalized finite uniform source law. -/
theorem squareLatticeUniformLaw_map_finiteColorTranslationEquiv
    (D : Finset Lattice) {i j : ZMod 3} (hij : i ≠ j) (t : ZMod 3) :
    (squareLatticeUniformLaw D hij).map (finiteColorTranslationEquiv D i j t) =
      squareLatticeUniformLaw D (fun h => hij (add_right_cancel h)) := by
  unfold squareLatticeUniformLaw
  exact @uniformOfFintype_map_equiv_phase _ _ _
    (squareLatticeColoringNonempty D hij) _
    (squareLatticeColoringNonempty D (fun h => hij (add_right_cancel h)))
    (finiteColorTranslationEquiv D i j t)

/-- Global colour translation intertwines the alternating full extension. -/
lemma colorTranslation_extendedProperColoring (D : Finset Lattice) (t : ZMod 3)
    (c : Coloring (squareLatticeModel D 0 1)) :
    colorTranslation t (extendedProperColoring D c) =
      extendedAlternatingProperColoring D (zero_one_add_ne t)
        (finiteColorTranslationEquiv D 0 1 t c) := by
  apply Subtype.ext
  funext v
  change extendColor D c v + t =
    extendAlternatingColor D (finiteColorTranslationEquiv D 0 1 t c) v
  simp only [extendColor, extendAlternatingColor]
  by_cases hv : v ∈ D
  · rw [dif_pos hv, dif_pos hv]
    rfl
  · rw [dif_neg hv, dif_neg hv]
    exact alternatingColor_add_color 0 1 t v

/-- Finite-volume covariance of the full proper-colouring source law. -/
theorem extendedColoringLaw_map_colorTranslation (D : Finset Lattice) (t : ZMod 3) :
    (extendedColoringLaw D).map (colorTranslation t) =
      extendedAlternatingColoringLaw D (zero_one_add_ne t) := by
  rw [extendedColoringLaw, extendedAlternatingColoringLaw, PMF.map_comp]
  change (squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1)).map
      (fun c => colorTranslation t (extendedProperColoring D c)) = _
  simp_rw [colorTranslation_extendedProperColoring]
  change (squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1)).map
      (extendedAlternatingProperColoring D (zero_one_add_ne t) ∘
        finiteColorTranslationEquiv D 0 1 t) = _
  rw [← PMF.map_comp, squareLatticeUniformLaw_map_finiteColorTranslationEquiv]

/-- Probability-measure form of full finite-source colour covariance. -/
theorem extendedColoringProbability_map_colorTranslation
    (D : Finset Lattice) (t : ZMod 3) :
    (extendedColoringProbability D).map (measurable_colorTranslation t).aemeasurable =
      extendedAlternatingColoringProbability D (zero_one_add_ne t) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (colorTranslation t) (extendedColoringLaw D).toMeasure =
    (extendedAlternatingColoringLaw D (zero_one_add_ne t)).toMeasure
  rw [PMF.toMeasure_map _ _ (measurable_colorTranslation t)]
  exact congrArg PMF.toMeasure (extendedColoringLaw_map_colorTranslation D t)

/-- The large-diamond finite source with every colour translated by `t`. -/
noncomputable def colorShiftedLargeDiamondField (t : ZMod 3) (n : ℕ) :
    M7.FieldLaw Lattice (ZMod 3) :=
  finiteFieldLaw (sourceLargeDiamond 0 n).enclosed (zero_one_add_ne t)

lemma colorShiftedLargeDiamondField_mem (t : ZMod 3) (n : ℕ) :
    colorShiftedLargeDiamondField t n ∈ raySpinkaFiniteFamily := by
  refine ⟨(sourceLargeDiamond 0 n).enclosed, 0 + t, 1 + t, zero_one_add_ne t, ?_, rfl⟩
  exact (sourceLargeDiamond_admissible 0 n).2.2.1

lemma colorShiftedLargeDiamondField_exhausts (t : ZMod 3) (v : Lattice) :
    ∀ᶠ n in atTop, v ∈ (colorShiftedLargeDiamondField t n).domain := by
  exact largeDiamondField_exhausts v

lemma locallyMixing_range_colorShiftedLargeDiamondField {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (t : ZMod 3) :
    M7.LocallyMixing (vertexBox 0) vertexBox_zero_mono
      (Set.range (colorShiftedLargeDiamondField t)) ρ := by
  intro n hn p q hp hq hpN hqN
  rcases hp with ⟨i, rfl⟩
  rcases hq with ⟨j, rfl⟩
  exact S.locallyMixing n hn (colorShiftedLargeDiamondField t i)
    (colorShiftedLargeDiamondField t j) (colorShiftedLargeDiamondField_mem t i)
    (colorShiftedLargeDiamondField_mem t j) hpN hqN

lemma exists_colorShiftedLargeDiamond_paddedLimit {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (t a₀ : ZMod 3) :
    ∃ τ : ProbabilityMeasure (Lattice → ZMod 3),
      Tendsto (fun n => (colorShiftedLargeDiamondField t n).paddedLaw a₀)
        atTop (𝓝 τ) := by
  exact M7.exists_probabilityMeasure_tendsto_paddedLaw S.rate
    exists_vertexBox_cover_zero (colorShiftedLargeDiamondField t)
    (locallyMixing_range_colorShiftedLargeDiamondField S t)
    (colorShiftedLargeDiamondField_exhausts t) a₀

/-- The original and colour-shifted large-diamond sequences have the same
padded weak limit, by comparison inside the genuine finite source family. -/
lemma paddedLimit_eq_colorShiftedLargeDiamond {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (t a₀ : ZMod 3)
    {π τ : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun n => (largeDiamondField n).paddedLaw a₀) atTop (𝓝 π))
    (hτ : Tendsto (fun n => (colorShiftedLargeDiamondField t n).paddedLaw a₀)
      atTop (𝓝 τ)) : π = τ := by
  exact LocalMixingLimit.eq_of_tendsto_paddedLaw S.rate exists_vertexBox_cover_zero
    largeDiamondField (colorShiftedLargeDiamondField t) S.locallyMixing
    largeDiamondField_mem (colorShiftedLargeDiamondField_mem t)
    largeDiamondField_exhausts (colorShiftedLargeDiamondField_exhausts t) a₀ hπ hτ

/-- Transfer the shifted padded limit to the actual full alternating
extensions, retaining every finite visible marginal. -/
lemma rawColorShiftedLargeDiamond_tendsto_of_paddedLimit
    (t a₀ : ZMod 3) {τ : ProbabilityMeasure (Lattice → ZMod 3)}
    (hτ : Tendsto (fun n => (colorShiftedLargeDiamondField t n).paddedLaw a₀)
      atTop (𝓝 τ)) :
    Tendsto (fun n => (extendedAlternatingColoringProbability
      (sourceLargeDiamond 0 n).enclosed (zero_one_add_ne t)).map
        measurable_subtype_coe.aemeasurable) atTop (𝓝 τ) := by
  apply ProperLimitIdentification.tendsto_of_tendsto_paddedLaw_of_marginal_compat
    (colorShiftedLargeDiamondField t)
    (fun n => (extendedAlternatingColoringProbability
      (sourceLargeDiamond 0 n).enclosed (zero_one_add_ne t)).map
        measurable_subtype_coe.aemeasurable)
  · intro n I hID
    exact ambientMarginal_extendedAlternatingColoringProbability _ _ hID
  · exact colorShiftedLargeDiamondField_exhausts t
  · exact hτ

/-- The shifted raw full finite law is the raw image of the colour-translated
original finite law. -/
lemma rawColorShiftedLargeDiamond_eq_map_colorTranslation
    (t : ZMod 3) (n : ℕ) :
    (extendedAlternatingColoringProbability (sourceLargeDiamond 0 n).enclosed
      (zero_one_add_ne t)).map measurable_subtype_coe.aemeasurable =
    (((extendedColoringProbability (sourceLargeDiamond 0 n).enclosed).map
      (measurable_colorTranslation t).aemeasurable).map
        measurable_subtype_coe.aemeasurable) := by
  rw [extendedColoringProbability_map_colorTranslation]

/-- **Exact cyclic colour-phase invariance of the protected large-diamond
limit.**  The proof uses only finite colour covariance and Ray--Spinka local
mixing; maximal entropy and the balanced-law identity are not inputs. -/
theorem measurePreserving_colorTranslation_of_largeDiamondLimit
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ)
    (t a₀ : ZMod 3) {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    MeasurePreserving (colorTranslation t) (μ : Measure ProperColoring) μ := by
  obtain ⟨π, hπ⟩ := exists_largeDiamond_paddedLimit S a₀
  obtain ⟨τ, hτ⟩ := exists_colorShiftedLargeDiamond_paddedLimit S t a₀
  have hπτ : π = τ := paddedLimit_eq_colorShiftedLargeDiamond S t a₀ hπ hτ
  have horig := rawLargeDiamond_tendsto_of_paddedLimit a₀ hπ
  have htrans := rawColorShiftedLargeDiamond_tendsto_of_paddedLimit t a₀ hτ
  have hμraw : Tendsto (fun n => (extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed).map measurable_subtype_coe.aemeasurable)
      atTop (𝓝 (μ.map measurable_subtype_coe.aemeasurable)) := by
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
      continuous_subtype_val
  have hπμ : π = μ.map measurable_subtype_coe.aemeasurable :=
    tendsto_nhds_unique horig hμraw
  have htransProper : Tendsto (fun n => (extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed).map
      (measurable_colorTranslation t).aemeasurable) atTop
      (𝓝 (μ.map (measurable_colorTranslation t).aemeasurable)) := by
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
      (continuous_colorTranslation t)
  have htransRaw : Tendsto (fun n =>
      (((extendedColoringProbability (sourceLargeDiamond 0 n).enclosed).map
        (measurable_colorTranslation t).aemeasurable).map
        measurable_subtype_coe.aemeasurable)) atTop
      (𝓝 ((μ.map (measurable_colorTranslation t).aemeasurable).map
        measurable_subtype_coe.aemeasurable)) := by
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ htransProper
      continuous_subtype_val
  have htransτ : Tendsto (fun n =>
      (((extendedColoringProbability (sourceLargeDiamond 0 n).enclosed).map
        (measurable_colorTranslation t).aemeasurable).map
        measurable_subtype_coe.aemeasurable)) atTop (𝓝 τ) := by
    apply htrans.congr'
    filter_upwards [] with n
    exact rawColorShiftedLargeDiamond_eq_map_colorTranslation t n
  have hτμ : τ = (μ.map (measurable_colorTranslation t).aemeasurable).map
      measurable_subtype_coe.aemeasurable :=
    tendsto_nhds_unique htransτ htransRaw
  have heq : μ.map measurable_subtype_coe.aemeasurable =
      (μ.map (measurable_colorTranslation t).aemeasurable).map
        measurable_subtype_coe.aemeasurable :=
    hπμ.symm.trans (hπτ.trans hτμ)
  refine ⟨measurable_colorTranslation t, ?_⟩
  apply properColoringEmbedding.map_injective
  change (((μ.map (measurable_colorTranslation t).aemeasurable).map
      measurable_subtype_coe.aemeasurable : ProbabilityMeasure (Lattice → ZMod 3)) :
      Measure (Lattice → ZMod 3)) =
    ((μ.map measurable_subtype_coe.aemeasurable :
      ProbabilityMeasure (Lattice → ZMod 3)) : Measure (Lattice → ZMod 3))
  exact congrArg ProbabilityMeasure.toMeasure heq.symm

/-- The protected proper-colouring law is exactly its anchored arrow law with
an independent uniform colour phase. -/
theorem coloringLaw_eq_shifted_anchored_of_largeDiamondLimit
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ)
    (a₀ : ZMod 3) {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    μ = shiftedColoringLaw (anchoredEnvironmentLaw μ) := by
  symm
  apply shiftedColoringLaw_anchoredEnvironmentLaw μ
  intro t
  exact (measurePreserving_colorTranslation_of_largeDiamondLimit S t a₀ hμ).map_eq

/-- The complete disintegration has an actual product form. -/
theorem disintegratedColoringLaw_largeDiamondLimit
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ)
    (a₀ : ZMod 3) {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    disintegratedColoringLaw μ =
      (anchoredEnvironmentLaw μ).prod uniformShiftProbability := by
  calc
    disintegratedColoringLaw μ =
        disintegratedColoringLaw (shiftedColoringLaw (anchoredEnvironmentLaw μ)) :=
      congrArg disintegratedColoringLaw
        (coloringLaw_eq_shifted_anchored_of_largeDiamondLimit S a₀ hμ)
    _ = (anchoredEnvironmentLaw μ).prod uniformShiftProbability :=
      disintegratedColoringLaw_shiftedColoringLaw (anchoredEnvironmentLaw μ)

/-- The origin colour is uniform, independently of the anchored arrow law. -/
theorem originColorLaw_eq_uniform_of_largeDiamondLimit
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ)
    (a₀ : ZMod 3) {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    originColorLaw μ = uniformShiftProbability := by
  apply originColorLaw_eq_uniform μ
  intro t
  exact (measurePreserving_colorTranslation_of_largeDiamondLimit S t a₀ hμ).map_eq

/-- Every vertex has the same uniform colour law under the protected limit. -/
theorem colorLaw_largeDiamondLimit_uniform
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ)
    (z : Lattice) (a₀ : ZMod 3) {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    Measure.map (fun c : ProperColoring => c.1 z) (μ : Measure ProperColoring) =
      uniformShiftMeasure := by
  have hstat := measurePreserving_nativeColorTranslate_of_largeDiamondLimit S z a₀ hμ
  calc
    Measure.map (fun c : ProperColoring => c.1 z) (μ : Measure ProperColoring) =
        Measure.map ((fun c : ProperColoring => c.1 0) ∘ nativeColorTranslate z)
          (μ : Measure ProperColoring) := by
      congr 1
      funext c
      simp [nativeColorTranslate]
    _ = Measure.map (fun c : ProperColoring => c.1 0)
        (Measure.map (nativeColorTranslate z) (μ : Measure ProperColoring)) :=
      (Measure.map_map ((measurable_pi_apply 0).comp measurable_subtype_coe)
        (measurable_nativeColorTranslate z)).symm
    _ = Measure.map (fun c : ProperColoring => c.1 0) (μ : Measure ProperColoring) := by
      rw [hstat.map_eq]
    _ = uniformShiftMeasure := by
      exact congrArg ProbabilityMeasure.toMeasure
        (originColorLaw_eq_uniform_of_largeDiamondLimit S a₀ hμ)

/-- Genuine coherent-phase comparison with the balanced full-plane law: every
vertex has the same uniform marginal on the two actual models. -/
theorem colorLaw_largeDiamondLimit_eq_balanced
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ)
    (z : Lattice) (a₀ : ZMod 3) {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (E : E1.BalancedPlaneLimit) :
    Measure.map (fun c : ProperColoring => c.1 z) (μ : Measure ProperColoring) =
      Measure.map (fun c : ProperColoring => c.1 z)
        (BalancedColoringExterior.balancedColoringLaw E : Measure ProperColoring) := by
  rw [colorLaw_largeDiamondLimit_uniform S z a₀ hμ,
    BalancedColoringExterior.map_color_balancedColoringLaw]

/-- **Source realization of the coherent phase.**  Ray--Spinka local mixing
constructs the padded limit, compactness lifts its raw full finite laws to one
proper-colouring limit, and the finite colour covariance supplies the exact
independent uniform phase.  No protected-process convergence, maximal-entropy,
balanced-law, or common-arrow-law premise occurs here. -/
theorem exists_largeDiamondLimit_coherentPhase
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      (Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) ∧
      μ = shiftedColoringLaw (anchoredEnvironmentLaw μ) ∧
      disintegratedColoringLaw μ =
        (anchoredEnvironmentLaw μ).prod uniformShiftProbability ∧
      ∀ z : Lattice,
        Measure.map (fun c : ProperColoring => c.1 z) (μ : Measure ProperColoring) =
          uniformShiftMeasure := by
  obtain ⟨π, hπ⟩ := exists_largeDiamond_paddedLimit S a₀
  have hraw := rawLargeDiamond_tendsto_of_paddedLimit a₀ hπ
  obtain ⟨μ, hμ, _hμπ⟩ :=
    exists_properColoringLimit_of_tendsto_map_val
      (fun n => extendedColoringProbability (sourceLargeDiamond 0 n).enclosed) hraw
  refine ⟨μ, hμ,
    coloringLaw_eq_shifted_anchored_of_largeDiamondLimit S a₀ hμ,
    disintegratedColoringLaw_largeDiamondLimit S a₀ hμ, ?_⟩
  intro z
  exact colorLaw_largeDiamondLimit_uniform S z a₀ hμ

/-- The constructed protected limit and any supplied balanced full-plane law
have exactly the same uniform colour law at every vertex.  This is deliberately
only a coherent-phase comparison, not equality of their anchored arrow laws. -/
theorem exists_largeDiamondLimit_balanced_vertexColorLaw
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    (E : E1.BalancedPlaneLimit) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      (Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) ∧
      ∀ z : Lattice,
        Measure.map (fun c : ProperColoring => c.1 z) (μ : Measure ProperColoring) =
          Measure.map (fun c : ProperColoring => c.1 z)
            (BalancedColoringExterior.balancedColoringLaw E : Measure ProperColoring) := by
  obtain ⟨μ, hμ, _hshift, _hdisintegration, _huniform⟩ :=
    exists_largeDiamondLimit_coherentPhase S a₀
  exact ⟨μ, hμ, fun z => colorLaw_largeDiamondLimit_eq_balanced S z a₀ hμ E⟩

end
end SquareIce.RaySpinka.ProtectedHistoryPhase
