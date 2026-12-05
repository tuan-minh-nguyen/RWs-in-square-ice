import SquareIce.Probability.RaySpinkaAlternatingColorEntropy

set_option warningAsError true
set_option autoImplicit false

/-!
# One-site cylinder masses and finite-box entropy of the Ray--Spinka limit

This module evaluates the colour marginal at the origin of every `M7` finite
box.  Colour-permutation invariance makes this law exactly uniform, hence its
entropy is `log 3`; data processing gives the same lower bound on the whole
box entropy.  No volume-scale lower bound is asserted.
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
open SquareIce.RaySpinkaFiniteRectangles
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- The colour at the origin in the `m`-box marginal. -/
noncomputable def boxOriginColorLaw (μ : ProbabilityMeasure ProperColoring) (m : ℕ) :
    ProbabilityMeasure (ZMod 3) :=
  marginal (boxLaw μ m) (fun c => c.1 (boxOrigin m))

/-- Colour permutations preserve the one-site marginal of the actual
large-diamond limit. -/
theorem boxOriginColorLaw_marginal_colorPermutation {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (e : ZMod 3 ≃ ZMod 3)
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) (m : ℕ) :
    marginal (boxOriginColorLaw μ m) e = boxOriginColorLaw μ m := by
  apply ProbabilityMeasure.toMeasure_injective
  let f : BoxColoring m → ZMod 3 := fun c => c.1 (boxOrigin m)
  let B : BoxColoring m → BoxColoring m := boxColoringPermutation m e
  change Measure.map e (Measure.map f (boxLaw μ m : Measure (BoxColoring m))) =
    Measure.map f (boxLaw μ m : Measure (BoxColoring m))
  calc
    Measure.map e (Measure.map f (boxLaw μ m : Measure (BoxColoring m))) =
        Measure.map (e ∘ f) (boxLaw μ m : Measure (BoxColoring m)) :=
      Measure.map_map Measurable.of_discrete Measurable.of_discrete
    _ = Measure.map (f ∘ B) (boxLaw μ m : Measure (BoxColoring m)) := rfl
    _ = Measure.map f (Measure.map B (boxLaw μ m : Measure (BoxColoring m))) :=
      (Measure.map_map Measurable.of_discrete Measurable.of_discrete).symm
    _ = Measure.map f (boxLaw μ m : Measure (BoxColoring m)) := by
      have hb := boxLaw_marginal_colorPermutation_eq_of_largeDiamondLimit S e hμ m
      have hbM := congrArg ProbabilityMeasure.toMeasure hb
      change Measure.map B (boxLaw μ m : Measure (BoxColoring m)) =
        (boxLaw μ m : Measure (BoxColoring m)) at hbM
      rw [hbM]

/-- Atoms of a finite pushforward by an equivalence are atoms at the inverse
image, without a sum calculation. -/
lemma measureMass_marginal_equiv_atom {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (ν : ProbabilityMeasure α) (e : α ≃ β) (b : β) :
    measureMass (marginal ν e) b = measureMass ν (e.symm b) := by
  classical
  unfold measureMass marginal
  rw [ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply Measurable.of_discrete (measurableSet_singleton b)]
  congr 1
  ext a
  change e a = b ↔ a = e.symm b
  constructor
  · intro h
    rw [← h]
    exact (e.symm_apply_apply a).symm
  · intro h
    rw [h, e.apply_symm_apply]

/-- A law on three colours invariant under every permutation has equal masses
at any two colours. -/
lemma measureMass_eq_of_colorPermutationInvariant
    (ν : ProbabilityMeasure (ZMod 3))
    (hν : ∀ e : ZMod 3 ≃ ZMod 3, marginal ν e = ν) (a b : ZMod 3) :
    measureMass ν a = measureMass ν b := by
  have h := congrArg (fun τ : ProbabilityMeasure (ZMod 3) => measureMass τ b)
    (hν (Equiv.swap a b))
  rw [measureMass_marginal_equiv_atom] at h
  simpa using h

/-- Every atom of a permutation-invariant three-colour law has mass `1/3`. -/
theorem measureMass_eq_one_third_of_colorPermutationInvariant
    (ν : ProbabilityMeasure (ZMod 3))
    (hν : ∀ e : ZMod 3 ≃ ZMod 3, marginal ν e = ν) (a : ZMod 3) :
    measureMass ν a = 1 / 3 := by
  have hc : ∀ t : ZMod 3, measureMass ν t = measureMass ν 0 :=
    fun t => measureMass_eq_of_colorPermutationInvariant ν hν t 0
  have hs := sum_measureMass ν
  simp_rw [hc] at hs
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  have hzero : measureMass ν 0 = 1 / 3 := by
    norm_num at hs ⊢
    linarith
  exact (hc a).trans hzero

/-- Shannon entropy of a permutation-invariant three-colour law is exactly
`log 3`. -/
theorem probabilityEntropy_eq_log_three_of_colorPermutationInvariant
    (ν : ProbabilityMeasure (ZMod 3))
    (hν : ∀ e : ZMod 3 ≃ ZMod 3, marginal ν e = ν) :
    probabilityEntropy ν = Real.log 3 := by
  have hm := measureMass_eq_one_third_of_colorPermutationInvariant ν hν
  unfold probabilityEntropy entropy
  simp_rw [hm]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_ofNat, Real.negMulLog]
  rw [one_div, Real.log_inv]
  norm_num
  ring

/-- Exact one-site cylinder masses in every finite-box law of the actual
large-diamond limit. -/
theorem measureMass_boxOriginColorLaw {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ)
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) (m : ℕ) (a : ZMod 3) :
    measureMass (boxOriginColorLaw μ m) a = 1 / 3 := by
  apply measureMass_eq_one_third_of_colorPermutationInvariant
  intro e
  exact boxOriginColorLaw_marginal_colorPermutation S e hμ m

/-- Exact entropy of the one-site cylinder in every finite box. -/
theorem probabilityEntropy_boxOriginColorLaw {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ)
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) (m : ℕ) :
    probabilityEntropy (boxOriginColorLaw μ m) = Real.log 3 := by
  apply probabilityEntropy_eq_log_three_of_colorPermutationInvariant
  intro e
  exact boxOriginColorLaw_marginal_colorPermutation S e hμ m

/-- **Actual finite-box lower bound.**  Every finite-box marginal of the
proper large-diamond limit has entropy at least `log 3`.

This is deliberately not called maximal entropy: it has no factor
`((m+1)^2)` and does not discharge the second conjunct of
`IsMaxEntropyColoringLaw boxTopologicalEntropy μ`. -/
theorem log_three_le_probabilityEntropy_boxLaw {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ)
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) (m : ℕ) :
    Real.log 3 ≤ probabilityEntropy (boxLaw μ m) := by
  have h := probabilityEntropy_marginal_le (boxLaw μ m)
    (fun c : BoxColoring m => c.1 (boxOrigin m))
  rw [← probabilityEntropy_boxOriginColorLaw S hμ m]
  exact h

/-- Every point of the zero box is the origin. -/
lemma eq_boxOrigin_zero (v : Rectangle (0 : ℤ) (0 : ℤ)) : v = boxOrigin 0 := by
  apply Subtype.ext
  apply le_antisymm
  · exact v.2.2
  · exact v.2.1

/-- A constant proper colouring on the one-point zero box. -/
def constantZeroBoxColoring (a : ZMod 3) : BoxColoring 0 :=
  ⟨fun _ => a, by
    intro v w hvw
    have h : v = w := (eq_boxOrigin_zero v).trans (eq_boxOrigin_zero w).symm
    subst w
    exfalso
    simp only [ColoringAdjacent, east, north] at hvw
    rcases hvw with h | h | h | h
    · have hc := congrArg Prod.fst h
      dsimp at hc
      omega
    · have hc := congrArg Prod.fst h
      dsimp at hc
      omega
    · have hc := congrArg Prod.snd h
      dsimp at hc
      omega
    · have hc := congrArg Prod.snd h
      dsimp at hc
      omega⟩

/-- The zero box is canonically equivalent to its one colour coordinate. -/
def zeroBoxColorEquiv : BoxColoring 0 ≃ ZMod 3 where
  toFun c := c.1 (boxOrigin 0)
  invFun := constantZeroBoxColoring
  left_inv c := by
    apply Subtype.ext
    funext v
    rw [eq_boxOrigin_zero v]
    change c.1 (boxOrigin 0) = c.1 (boxOrigin 0)
    rfl
  right_inv _ := rfl

/-- Exact zero-box entropy, not merely a lower bound. -/
theorem probabilityEntropy_boxLaw_zero {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ)
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    probabilityEntropy (boxLaw μ 0) = Real.log 3 := by
  have he := probabilityEntropy_marginal_equiv (boxLaw μ 0) zeroBoxColorEquiv
  change probabilityEntropy (boxOriginColorLaw μ 0) =
    probabilityEntropy (boxLaw μ 0) at he
  rw [← he]
  exact probabilityEntropy_boxOriginColorLaw S hμ 0

/-- Exact atoms of the zero-box law on its three possible proper colourings. -/
theorem measureMass_boxLaw_zero {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ)
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) (c : BoxColoring 0) :
    measureMass (boxLaw μ 0) c = 1 / 3 := by
  have h := measureMass_boxOriginColorLaw S hμ 0 (c.1 (boxOrigin 0))
  change measureMass (marginal (boxLaw μ 0) zeroBoxColorEquiv)
    (c.1 (boxOrigin 0)) = 1 / 3 at h
  rw [measureMass_marginal_equiv_atom] at h
  have hc : zeroBoxColorEquiv.symm (c.1 (boxOrigin 0)) = c :=
    zeroBoxColorEquiv.symm_apply_apply c
  rw [hc] at h
  exact h

end
end SquareIce.RaySpinka.AlternatingColorEntropy
