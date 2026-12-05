import SquareIce.Probability.RaySpinkaProtectedHistoryTranslation
import SquareIce.TorusLimit.CommonLimit.MaximalColoringEntropy

set_option warningAsError true
set_option autoImplicit false

/-!
# Colour symmetry and finite-box entropy of the Ray--Spinka limit

The finite local-mixing family contains every ordered pair of distinct
alternating boundary colours.  Proposition 2.2 therefore identifies the padded
limits after an arbitrary permutation of the three colours.  We lift that
argument to the actual proper-colouring limit and compute its one-colour
marginals.  The resulting `log 3` finite-box entropy bound is genuine, but is
not the maximal-entropy density bound required by `IsMaxEntropyColoringLaw`.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.RaySpinka.AlternatingColorEntropy

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.ProperLimitIdentification
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- A colour permutation sends the two distinguished alternating colours to
their images. -/
theorem permutedBoundaryNe (e : ZMod 3 ≃ ZMod 3) : e 0 ≠ e 1 :=
  fun h => (by decide : (0 : ZMod 3) ≠ 1) (e.injective h)

@[simp] lemma map_alternatingColor (e : ZMod 3 ≃ ZMod 3) (z : Lattice) :
    e (alternatingColor 0 1 z) = alternatingColor (e 0) (e 1) z := by
  by_cases hz : EvenVertex z <;> simp [alternatingColor, hz]

/-- Transport a finite `0,1`-boundary colouring by a colour permutation. -/
def permutedColoring (D : Finset Lattice) (e : ZMod 3 ≃ ZMod 3)
    (c : Coloring (squareLatticeModel D 0 1)) :
    Coloring (squareLatticeModel D (e 0) (e 1)) where
  val v := e (c.1 v)
  property := by
    constructor
    · intro v w hvw heq
      exact c.2.1 v w hvw (e.injective heq)
    · intro v hv
      change e (c.1 v) = alternatingColor (e 0) (e 1) v.1
      rw [c.2.2 v hv]
      exact map_alternatingColor e v.1

/-- The inverse finite colour transport. -/
def permutedColoringInv (D : Finset Lattice) (e : ZMod 3 ≃ ZMod 3)
    (c : Coloring (squareLatticeModel D (e 0) (e 1))) :
    Coloring (squareLatticeModel D 0 1) where
  val v := e.symm (c.1 v)
  property := by
    constructor
    · intro v w hvw heq
      exact c.2.1 v w hvw (e.symm.injective heq)
    · intro v hv
      change e.symm (c.1 v) = alternatingColor 0 1 v.1
      rw [c.2.2 v hv]
      change e.symm (alternatingColor (e 0) (e 1) v.1) =
        alternatingColor 0 1 v.1
      rw [← map_alternatingColor]
      exact e.symm_apply_apply _

/-- The exact finite configuration-space equivalence induced by a colour
permutation, including its alternating boundary condition. -/
def permutedColoringEquiv (D : Finset Lattice) (e : ZMod 3 ≃ ZMod 3) :
    Coloring (squareLatticeModel D 0 1) ≃
      Coloring (squareLatticeModel D (e 0) (e 1)) where
  toFun := permutedColoring D e
  invFun := permutedColoringInv D e
  left_inv c := by
    apply Subtype.ext
    funext v
    exact e.symm_apply_apply (c.1 v)
  right_inv c := by
    apply Subtype.ext
    funext v
    exact e.apply_symm_apply (c.1 v)

/-- Uniform finite laws push forward along a finite equivalence. -/
private lemma alternatingEntropy_uniformOfFintype_map_equiv {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply]
  conv_lhs => rw [← e.apply_symm_apply b]
  simp only [Equiv.apply_eq_iff_eq, PMF.uniformOfFintype_apply]
  rw [tsum_ite_eq' (e.symm b)]
  rw [Fintype.card_congr e]

/-- Finite-volume covariance of Ray--Spinka's uniform law under every colour
permutation. -/
theorem squareLatticeUniformLaw_map_permutedColoringEquiv
    (D : Finset Lattice) (e : ZMod 3 ≃ ZMod 3) :
    (squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1)).map
        (permutedColoringEquiv D e) =
      squareLatticeUniformLaw D (permutedBoundaryNe e) := by
  unfold squareLatticeUniformLaw
  exact @alternatingEntropy_uniformOfFintype_map_equiv _ _ _
    (squareLatticeColoringNonempty D (by decide)) _
    (squareLatticeColoringNonempty D (permutedBoundaryNe e))
    (permutedColoringEquiv D e)

/-- Colour permutation commutes with the actual alternating full-plane
extension at each finite configuration. -/
lemma coloringPermutation_extendedProperColoring
    (D : Finset Lattice) (e : ZMod 3 ≃ ZMod 3)
    (c : Coloring (squareLatticeModel D 0 1)) :
    coloringPermutation e (extendedProperColoring D c) =
      extendedAlternatingProperColoring D (permutedBoundaryNe e)
        (permutedColoringEquiv D e c) := by
  apply Subtype.ext
  funext z
  change e (extendColor D c z) =
    extendAlternatingColor D (permutedColoringEquiv D e c) z
  by_cases hz : z ∈ D
  · simp only [extendColor, extendAlternatingColor, dif_pos hz]
    rfl
  · simp only [extendColor, extendAlternatingColor, dif_neg hz]
    exact map_alternatingColor e z

/-- Literal covariance of the finite full-plane Ray--Spinka PMF. -/
theorem extendedColoringLaw_map_coloringPermutation
    (D : Finset Lattice) (e : ZMod 3 ≃ ZMod 3) :
    (extendedColoringLaw D).map (coloringPermutation e) =
      extendedAlternatingColoringLaw D (permutedBoundaryNe e) := by
  rw [extendedColoringLaw, extendedAlternatingColoringLaw, PMF.map_comp]
  change (squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1)).map
      (fun c => coloringPermutation e (extendedProperColoring D c)) = _
  simp_rw [coloringPermutation_extendedProperColoring]
  change (squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1)).map
      (extendedAlternatingProperColoring D (permutedBoundaryNe e) ∘
        permutedColoringEquiv D e) = _
  rw [← PMF.map_comp, squareLatticeUniformLaw_map_permutedColoringEquiv]

/-- Probability-measure form of finite full-plane colour covariance. -/
theorem extendedColoringProbability_map_coloringPermutation
    (D : Finset Lattice) (e : ZMod 3 ≃ ZMod 3) :
    (extendedColoringProbability D).map
        (measurable_coloringPermutation e).aemeasurable =
      extendedAlternatingColoringProbability D (permutedBoundaryNe e) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (coloringPermutation e) (extendedColoringLaw D).toMeasure =
    (extendedAlternatingColoringLaw D (permutedBoundaryNe e)).toMeasure
  rw [PMF.toMeasure_map _ _ (measurable_coloringPermutation e)]
  exact congrArg PMF.toMeasure (extendedColoringLaw_map_coloringPermutation D e)

/-- The same large diamonds with boundary colours transported by `e`. -/
noncomputable def permutedLargeDiamondField (e : ZMod 3 ≃ ZMod 3) (n : ℕ) :
    M7.FieldLaw Lattice (ZMod 3) :=
  finiteFieldLaw (sourceLargeDiamond 0 n).enclosed (permutedBoundaryNe e)

lemma permutedLargeDiamondField_mem (e : ZMod 3 ≃ ZMod 3) (n : ℕ) :
    permutedLargeDiamondField e n ∈ raySpinkaFiniteFamily := by
  refine ⟨(sourceLargeDiamond 0 n).enclosed, e 0, e 1, permutedBoundaryNe e,
    (sourceLargeDiamond_admissible 0 n).2.2.1, rfl⟩

lemma permutedLargeDiamondField_exhausts (e : ZMod 3 ≃ ZMod 3) (v : Lattice) :
    ∀ᶠ n in atTop, v ∈ (permutedLargeDiamondField e n).domain := by
  exact sourceLargeDiamond_exhausts 0 v

lemma locallyMixing_range_permutedLargeDiamondField {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (e : ZMod 3 ≃ ZMod 3) :
    M7.LocallyMixing (vertexBox 0) vertexBox_zero_mono
      (Set.range (permutedLargeDiamondField e)) ρ := by
  intro n hn p q hp hq hpN hqN
  rcases hp with ⟨i, rfl⟩
  rcases hq with ⟨j, rfl⟩
  exact S.locallyMixing n hn (permutedLargeDiamondField e i)
    (permutedLargeDiamondField e j) (permutedLargeDiamondField_mem e i)
    (permutedLargeDiamondField_mem e j) hpN hqN

/-- Proposition 2.2 for the colour-permuted large-diamond family. -/
lemma exists_permutedLargeDiamond_paddedLimit {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (e : ZMod 3 ≃ ZMod 3) (a₀ : ZMod 3) :
    ∃ τ : ProbabilityMeasure (Lattice → ZMod 3),
      Tendsto (fun n => (permutedLargeDiamondField e n).paddedLaw a₀)
        atTop (𝓝 τ) := by
  exact M7.exists_probabilityMeasure_tendsto_paddedLaw S.rate
    exists_vertexBox_cover_zero (permutedLargeDiamondField e)
    (locallyMixing_range_permutedLargeDiamondField S e)
    (permutedLargeDiamondField_exhausts e) a₀

/-- Transfer a padded limit to the actual full proper extensions of the
colour-permuted finite laws. -/
lemma rawPermutedLargeDiamond_tendsto_of_paddedLimit
    (e : ZMod 3 ≃ ZMod 3) (a₀ : ZMod 3)
    {τ : ProbabilityMeasure (Lattice → ZMod 3)}
    (hτ : Tendsto (fun n => (permutedLargeDiamondField e n).paddedLaw a₀)
      atTop (𝓝 τ)) :
    Tendsto (fun n => (extendedAlternatingColoringProbability
      (sourceLargeDiamond 0 n).enclosed (permutedBoundaryNe e)).map
        measurable_subtype_coe.aemeasurable) atTop (𝓝 τ) := by
  apply ProperLimitIdentification.tendsto_of_tendsto_paddedLaw_of_marginal_compat
    (permutedLargeDiamondField e)
    (fun n => (extendedAlternatingColoringProbability
      (sourceLargeDiamond 0 n).enclosed (permutedBoundaryNe e)).map
        measurable_subtype_coe.aemeasurable)
  · intro n I hID
    exact ambientMarginal_extendedAlternatingColoringProbability _ _ hID
  · exact permutedLargeDiamondField_exhausts e
  · exact hτ

/-- **Colour-permutation invariance of the actual large-diamond limit.**

This uses only Ray--Spinka Theorem 3.1's full finite local-mixing family and
Proposition 2.2, together with convergence of the original proper laws.  No
maximal-entropy or balanced-law assertion is an input. -/
theorem coloringPermutationLaw_eq_of_largeDiamondLimit {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (e : ZMod 3 ≃ ZMod 3)
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    coloringPermutationLaw μ e = μ := by
  obtain ⟨π, hπ⟩ := exists_largeDiamond_paddedLimit S 0
  obtain ⟨τ, hτ⟩ := exists_permutedLargeDiamond_paddedLimit S e 0
  have hπτ : π = τ :=
    LocalMixingLimit.eq_of_tendsto_paddedLaw S.rate exists_vertexBox_cover_zero
      largeDiamondField (permutedLargeDiamondField e) S.locallyMixing
      largeDiamondField_mem (permutedLargeDiamondField_mem e)
      largeDiamondField_exhausts (permutedLargeDiamondField_exhausts e) 0 hπ hτ
  have horig := rawLargeDiamond_tendsto_of_paddedLimit 0 hπ
  have hμraw : Tendsto (fun n => (extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed).map measurable_subtype_coe.aemeasurable)
      atTop (𝓝 (μ.map measurable_subtype_coe.aemeasurable)) := by
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
      continuous_subtype_val
  have hπμ : π = μ.map measurable_subtype_coe.aemeasurable :=
    tendsto_nhds_unique horig hμraw
  have hμe : Tendsto (fun n => (extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed).map
        (measurable_coloringPermutation e).aemeasurable) atTop
      (𝓝 (coloringPermutationLaw μ e)) := by
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
      (continuous_coloringPermutation e)
  have hμeRaw : Tendsto (fun n =>
      (((extendedColoringProbability (sourceLargeDiamond 0 n).enclosed).map
        (measurable_coloringPermutation e).aemeasurable).map
          measurable_subtype_coe.aemeasurable)) atTop
      (𝓝 ((coloringPermutationLaw μ e).map measurable_subtype_coe.aemeasurable)) := by
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμe
      continuous_subtype_val
  have hμeAlt : Tendsto (fun n => (extendedAlternatingColoringProbability
      (sourceLargeDiamond 0 n).enclosed (permutedBoundaryNe e)).map
        measurable_subtype_coe.aemeasurable) atTop
      (𝓝 ((coloringPermutationLaw μ e).map measurable_subtype_coe.aemeasurable)) := by
    apply hμeRaw.congr'
    filter_upwards [] with n
    rw [extendedColoringProbability_map_coloringPermutation]
  have hpermutedRaw := rawPermutedLargeDiamond_tendsto_of_paddedLimit e 0 hτ
  have hτe : τ = (coloringPermutationLaw μ e).map measurable_subtype_coe.aemeasurable :=
    tendsto_nhds_unique hpermutedRaw hμeAlt
  have hraw : (coloringPermutationLaw μ e).map measurable_subtype_coe.aemeasurable =
      μ.map measurable_subtype_coe.aemeasurable :=
    hτe.symm.trans (hπτ.symm.trans hπμ)
  apply ProbabilityMeasure.toMeasure_injective
  apply properColoringEmbedding.map_injective
  exact congrArg ProbabilityMeasure.toMeasure hraw

/-- Every finite-box law is invariant under the induced colour permutation. -/
theorem boxLaw_marginal_colorPermutation_eq_of_largeDiamondLimit {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (e : ZMod 3 ≃ ZMod 3)
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) (m : ℕ) :
    marginal (boxLaw μ m) (boxColoringPermutation m e) = boxLaw μ m := by
  rw [← boxLaw_coloringPermutationLaw,
    coloringPermutationLaw_eq_of_largeDiamondLimit S e hμ]

end
end SquareIce.RaySpinka.AlternatingColorEntropy
