import SquareIce.TorusLimit.ConditionalFiber
import SquareIce.TorusLimit.ConditionedEquivariance
import SquareIce.TorusLimit.CommonLimit.RawColoringRecovery
import SquareIce.TorusLimit.BalancedPlaneHighProbability
import SquareIce.TorusLimit.DCHLRRLogConversion
import SquareIce.TorusLimit.Bridge.RectangularLimitEntropy
import SquareIce.TorusLimit.Entropy.TorusEntropy
import SquareIce.TorusLimit.Entropy.LocalFibers

/-!
# Conditional torus fibres and the common limit

The finite-box laws below are maps of the actual uniform source laws on the
balanced and both-zero-winding subtypes, with one independent uniform colour.
-/

open scoped BigOperators ENNReal ProbabilityTheory Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimitConstruction

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.ConditionalFiber
open SquareIce.TorusLimit.ConditionedEquivariance
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaFiniteRectangles

noncomputable section

-- Keep the actual sector instances ahead of the generic subtype instances.
attribute [local instance 10000]
  balancedFintype balancedMeasurableSpace balancedMeasurableSingletonClass
  balancedPositiveEvenNonempty zeroWindingFintype zeroWindingMeasurableSpace
  zeroWindingMeasurableSingletonClass zeroWindingPositiveEvenNonempty

/-- The shifted finite-box observation on an arbitrary finite source subtype. -/
def sectorShiftedBoxMap (N n : ℕ) [NeZero N]
    (p : IceEnvironment N → Prop) (x : Subtype p × ZMod 3) : BoxColoring n :=
  shiftedBoxColoring n (periodicLift x.1.1, x.2)

/-- Box restriction of a shifted proper colouring is the reviewed shifted-box
observation, including its independent colour coordinate. -/
lemma sectorShiftedBoxMap_eq_boxRestriction (N n : ℕ) [NeZero N]
    (p : IceEnvironment N → Prop) (x : Subtype p × ZMod 3) :
    sectorShiftedBoxMap N n p x =
      boxRestriction n (shiftedIceColoring (periodicLift x.1.1, x.2)) := rfl

/-- A finite source subtype has at most the raw fixed-colour fibre cardinality
for every separately fixed colour shift. -/
lemma card_sectorShiftedBoxMap_fiber_le (N n : ℕ) [NeZero N]
    (hN : N = n + 1) (p : IceEnvironment N → Prop) [Fintype (Subtype p)]
    (c : BoxColoring n) (t : ZMod 3) :
    (Fintype.card {a : Subtype p // sectorShiftedBoxMap N n p (a, t) = c} : ℝ) ≤
      (2 : ℝ) ^ (2 * (n + 1)) := by
  classical
  subst N
  let F : {a : Subtype p // sectorShiftedBoxMap (n + 1) n p (a, t) = c} →
      ShiftedBoxFiber n c := fun a => ⟨⟨a.1.1, t⟩, a.2⟩
  have hF : Function.Injective F := by
    intro a a' h
    apply Subtype.ext
    apply Subtype.ext
    simpa only [F] using congrArg (fun z : ShiftedBoxFiber n c => z.1.1) h
  have hcard := Fintype.card_le_of_injective F hF
  have hraw := (hcard.trans (card_shiftedBoxFiber_le n c))
  exact_mod_cast hraw

/-- The finite-box marginal of any independently shifted pushforward of a
finite uniform source is itself a map of the uniform source-colour product. -/
lemma boxLaw_shifted_eq_map_uniform_of_source
    {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (π : ProbabilityMeasure Environment) (l : α → Environment) (hl : Measurable l)
    (hπ : (π : Measure Environment) =
      Measure.map l (PMF.uniformOfFintype α).toMeasure) (n : ℕ) :
    (boxLaw (shiftedColoringLaw π) n : Measure (BoxColoring n)) =
      Measure.map (fun x : α × ZMod 3 =>
        boxRestriction n (shiftedIceColoring (l x.1, x.2)))
        ((PMF.uniformOfFintype α).toMeasure.prod
          (PMF.uniformOfFintype (ZMod 3)).toMeasure) := by
  change Measure.map (boxRestriction n)
    (Measure.map shiftedIceColoring
      ((π : Measure Environment).prod uniformShiftMeasure)) = _
  rw [Measure.map_map (measurable_boxRestriction n) measurable_shiftedIceColoring]
  exact map_prod_uniform_of_eq_map (π : Measure Environment) l hl hπ
    (boxRestriction n ∘ shiftedIceColoring)
    ((measurable_boxRestriction n).comp measurable_shiftedIceColoring)

/-- Exact shifted-box law of the actual balanced positive-even torus source. -/
lemma boxLaw_shifted_balancedProbability (k : ℕ) :
    (boxLaw (shiftedColoringLaw (balancedProbability k)) (2 * k + 1) :
      Measure (BoxColoring (2 * k + 1))) =
    Measure.map (fun x : BalancedEnvironment (2 * (k + 1)) × ZMod 3 =>
      sectorShiftedBoxMap (2 * (k + 1)) (2 * k + 1) Balanced x)
      ((balancedMeasure (2 * (k + 1))).prod uniformShiftMeasure) := by
  change _ = Measure.map (fun x : BalancedEnvironment (2 * (k + 1)) × ZMod 3 =>
    boxRestriction (2 * k + 1) (shiftedIceColoring (periodicLift x.1.1, x.2))) _
  have hπ : (balancedProbability k : Measure Environment) =
      Measure.map (fun ω : BalancedEnvironment (2 * (k + 1)) => periodicLift ω.1)
        (PMF.uniformOfFintype _).toMeasure := rfl
  simpa only [balancedMeasure,
    uniformShiftMeasure] using
    (@boxLaw_shifted_eq_map_uniform_of_source
      (BalancedEnvironment (2 * (k + 1))) (balancedFintype _)
      (balancedPositiveEvenNonempty k) (balancedMeasurableSpace _)
      (balancedMeasurableSingletonClass _) (balancedProbability k)
      (fun ω : BalancedEnvironment (2 * (k + 1)) => periodicLift ω.1)
      (measurable_balancedLift (2 * (k + 1))) hπ (2 * k + 1))

/-- Exact shifted-box law of the actual both-zero-winding positive-even source. -/
lemma boxLaw_shifted_zeroWindingProbability (k : ℕ) :
    (boxLaw (shiftedColoringLaw (zeroWindingProbability k)) (2 * k + 1) :
      Measure (BoxColoring (2 * k + 1))) =
    Measure.map (fun x : ZeroWindingEnvironment (2 * (k + 1)) × ZMod 3 =>
      sectorShiftedBoxMap (2 * (k + 1)) (2 * k + 1) ZeroWinding x)
      ((zeroWindingMeasure (2 * (k + 1))).prod uniformShiftMeasure) := by
  change _ = Measure.map (fun x : ZeroWindingEnvironment (2 * (k + 1)) × ZMod 3 =>
    boxRestriction (2 * k + 1) (shiftedIceColoring (periodicLift x.1.1, x.2))) _
  have hπ : (zeroWindingProbability k : Measure Environment) =
      Measure.map (fun ω : ZeroWindingEnvironment (2 * (k + 1)) => periodicLift ω.1)
        (PMF.uniformOfFintype _).toMeasure := rfl
  simpa only [zeroWindingMeasure,
    uniformShiftMeasure] using
    (@boxLaw_shifted_eq_map_uniform_of_source
      (ZeroWindingEnvironment (2 * (k + 1))) (zeroWindingFintype _)
      (zeroWindingPositiveEvenNonempty k) (zeroWindingMeasurableSpace _)
      (zeroWindingMeasurableSingletonClass _) (zeroWindingProbability k)
      (fun ω : ZeroWindingEnvironment (2 * (k + 1)) => periodicLift ω.1)
      (measurable_zeroWindingLift (2 * (k + 1))) hπ (2 * k + 1))

/-- Every separate atom of the balanced shifted-box law has the reviewed
fixed-colour fibre mass bound. -/
lemma measureMass_boxLaw_shifted_balancedProbability_le (k : ℕ) (c : BoxColoring (2 * k + 1)) :
    measureMass (boxLaw (shiftedColoringLaw (balancedProbability k)) (2 * k + 1)) c ≤
      (2 : ℝ) ^ (2 * (2 * k + 1 + 1)) /
        Fintype.card (BalancedEnvironment (2 * (k + 1))) := by
  classical
  apply measureMass_le_of_uniform_prod_map (α := BalancedEnvironment (2 * (k + 1))) _
    (sectorShiftedBoxMap (2 * (k + 1)) (2 * k + 1) Balanced) Measurable.of_discrete
    (boxLaw_shifted_balancedProbability k)
  intro b t
  exact card_sectorShiftedBoxMap_fiber_le (2 * (k + 1)) (2 * k + 1) (by omega) Balanced b t

/-- Every separate atom of the both-zero shifted-box law has the same bound. -/
lemma measureMass_boxLaw_shifted_zeroWindingProbability_le (k : ℕ)
    (c : BoxColoring (2 * k + 1)) :
    measureMass (boxLaw (shiftedColoringLaw (zeroWindingProbability k)) (2 * k + 1)) c ≤
      (2 : ℝ) ^ (2 * (2 * k + 1 + 1)) /
        Fintype.card (ZeroWindingEnvironment (2 * (k + 1))) := by
  classical
  apply measureMass_le_of_uniform_prod_map (α := ZeroWindingEnvironment (2 * (k + 1))) _
    (sectorShiftedBoxMap (2 * (k + 1)) (2 * k + 1) ZeroWinding) Measurable.of_discrete
    (boxLaw_shifted_zeroWindingProbability k)
  intro b t
  exact card_sectorShiftedBoxMap_fiber_le (2 * (k + 1)) (2 * k + 1) (by omega) ZeroWinding b t

/-- Log-cardinality minus the local boundary cost lower-bounds balanced
finite-box Shannon entropy. -/
lemma log_card_sub_boundary_le_balancedBoxEntropy (k : ℕ) :
    Real.log (Fintype.card (BalancedEnvironment (2 * (k + 1)))) -
        2 * ((2 * k + 1 + 1 : ℕ) : ℝ) * Real.log 2 ≤
      probabilityEntropy
        (boxLaw (shiftedColoringLaw (balancedProbability k)) (2 * k + 1)) := by
  classical
  apply log_card_sub_two_mul_log_two_le_probabilityEntropy_of_uniform_prod_map (α := BalancedEnvironment (2 * (k + 1))) _
    (sectorShiftedBoxMap (2 * (k + 1)) (2 * k + 1) Balanced) Measurable.of_discrete
    (boxLaw_shifted_balancedProbability k)
  intro b t
  exact card_sectorShiftedBoxMap_fiber_le (2 * (k + 1)) (2 * k + 1) (by omega) Balanced b t

/-- Log-cardinality minus the local boundary cost lower-bounds both-zero
finite-box Shannon entropy. -/
lemma log_card_sub_boundary_le_zeroWindingBoxEntropy (k : ℕ) :
    Real.log (Fintype.card (ZeroWindingEnvironment (2 * (k + 1)))) -
        2 * ((2 * k + 1 + 1 : ℕ) : ℝ) * Real.log 2 ≤
      probabilityEntropy
        (boxLaw (shiftedColoringLaw (zeroWindingProbability k)) (2 * k + 1)) := by
  classical
  apply log_card_sub_two_mul_log_two_le_probabilityEntropy_of_uniform_prod_map (α := ZeroWindingEnvironment (2 * (k + 1))) _
    (sectorShiftedBoxMap (2 * (k + 1)) (2 * k + 1) ZeroWinding) Measurable.of_discrete
    (boxLaw_shifted_zeroWindingProbability k)
  intro b t
  exact card_sectorShiftedBoxMap_fiber_le (2 * (k + 1)) (2 * k + 1) (by omega) ZeroWinding b t

private theorem tendsto_normalizedEntropyLower {a : ℕ → ℝ}
    (ha : Tendsto (fun k => a k / (evenTorusSide k : ℝ) ^ 2)
      atTop (𝓝 boxTopologicalEntropy)) :
    Tendsto (fun k => (a k - 2 * ((2 * k + 1 + 1 : ℕ) : ℝ) * Real.log 2) /
      ((2 * k + 1 + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 boxTopologicalEntropy) := by
  simpa only [evenBoxIndex_add_one] using
    tendsto_sub_two_mul_log_two_div_sq ha tendsto_evenTorusSide_atTop evenTorusSide_pos

/-- The finite-box criterion supplies the usual maximal entropy density for
the translation-invariant proper colouring law in the cited uniqueness theorem. -/
theorem tendsto_boxEntropy_of_isMaxEntropyColoringLaw {μ : ProbabilityMeasure ProperColoring}
    (h : IsMaxEntropyColoringLaw boxTopologicalEntropy μ) :
    Tendsto (fun m => probabilityEntropy (boxLaw μ m) / ((m + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 boxTopologicalEntropy) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_boxEntropyRatio h.2
  intro m
  simpa only [boxEntropyRatio, boxLogCount, Nat.cast_add, Nat.cast_one] using
    div_le_div_of_nonneg_right (probabilityEntropy_boxLaw_le_log_card μ m)
      (sq_nonneg ((m : ℝ) + 1))

/-- The actual unconditioned, balanced and both-zero-winding even-square
sequences have the same weak limit, conditional on the cited uniqueness of
the stationary maximal-entropy proper three-colouring law. -/
theorem exists_commonEvenSquareLimit (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    ∃ π : ProbabilityMeasure Environment,
      Tendsto evenTorusProbability atTop (𝓝 π) ∧
      Tendsto balancedProbability atTop (𝓝 π) ∧
      Tendsto zeroWindingProbability atTop (𝓝 π) := by
  have hindex := RectangularTorusLimitInput.tendsto_evenSquareIndex
  obtain ⟨μ, hμ, -, -, hraw⟩ := exists_maximalColoring_and_native_limit
    (πs := fun k => torusProbability (2 * k + 1)) U hindex
    (fun k z => measurePreserving_translate_torusProbability (2 * k + 1) z)
    iceEntropyLower_le_probabilityEntropy tendsto_iceEntropyLower_div
  obtain ⟨ν, hν, -, -, hbal⟩ := exists_maximalColoring_and_native_limit
    (πs := balancedProbability) U hindex
    (fun k z => show MeasurePreserving (translate z)
        (balancedProbability k : Measure Environment) (balancedProbability k) from
      ⟨InfiniteVolume.measurable_translate z,
        balancedFiniteVolumeMeasure_translate (2 * (k + 1)) z⟩)
    log_card_sub_boundary_le_balancedBoxEntropy
    (tendsto_normalizedEntropyLower tendsto_balancedLogRatio)
  obtain ⟨ρ, hρ, -, -, hzero⟩ := exists_maximalColoring_and_native_limit
    (πs := zeroWindingProbability) U hindex
    (fun k z => show MeasurePreserving (translate z)
        (zeroWindingProbability k : Measure Environment) (zeroWindingProbability k) from
      ⟨InfiniteVolume.measurable_translate z,
        zeroWindingFiniteVolumeMeasure_translate (2 * (k + 1)) z⟩)
    log_card_sub_boundary_le_zeroWindingBoxEntropy
    (tendsto_normalizedEntropyLower tendsto_zeroWindingLogRatio)
  rw [U.eq_of_isMaxEntropyColoringLaw hν hμ] at hbal
  rw [U.eq_of_isMaxEntropyColoringLaw hρ hμ] at hzero
  exact ⟨anchoredEnvironmentLaw μ,
    hraw.congr (fun k => (evenTorusProbability_eq_torusProbability k).symm), hbal, hzero⟩

/-- The conditioned even-square sequences converge to the law of any weak
limit of the actual unrestricted even-square sequence. -/
theorem balanced_zeroWinding_tendsto_of_evenTorus {π : ProbabilityMeasure Environment}
    (hπ : Tendsto evenTorusProbability atTop (𝓝 π))
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    Tendsto balancedProbability atTop (𝓝 π) ∧
    Tendsto zeroWindingProbability atTop (𝓝 π) := by
  obtain ⟨ρ, hraw, hbal, hzero⟩ := exists_commonEvenSquareLimit U
  rw [← tendsto_nhds_unique hraw hπ]
  exact ⟨hbal, hzero⟩

/-- Construct E1 and transfer the DCHLRR height bounds to exactly its law.
The unrestricted even-square limit supplies transposition and the both-zero
limit supplies the height estimates. -/
theorem exists_balancedPlaneLimit_log_heightVariance
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (H : PositiveLogTorusDCHLRRInput) :
    ∃ E : E1.BalancedPlaneLimit,
      Tendsto evenTorusProbability atTop (𝓝 E.law) ∧
      Tendsto zeroWindingProbability atTop (𝓝 E.law) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ x y : Lattice,
        K⁻¹ * logL1Distance x y ≤ heightSecondMoment E.model.π x y ∧
        heightSecondMoment E.model.π x y ≤ K * logL1Distance x y := by
  obtain ⟨π, hraw, hbal, hzero⟩ := exists_commonEvenSquareLimit U
  have ht := measurePreserving_transpose_of_torus_cluster
    (φ := fun k : ℕ => 2 * k + 1) (π := π)
    (hraw.congr evenTorusProbability_eq_torusProbability)
  have hvar := zeroWinding_log_height_variance_of_dchlrr_of_cluster (π := π)
    strictMono_id (by simpa only [Function.comp_id] using hzero) H
  exact ⟨E1.BalancedPlaneLimit.of_balancedLimit_and_transpose π hbal ht, hraw, hzero, hvar⟩

/-- The regularized logarithm of Euclidean face distance in
`prop:height.variance`. -/
def logEuclideanFaceDistance (x y : Lattice) : ℝ :=
  Real.log (1 + Real.sqrt (((x.1 : ℝ) - y.1) ^ 2 + ((x.2 : ℝ) - y.2) ^ 2))

private theorem logEuclideanFaceDistance_bounds (x y : Lattice) :
    logEuclideanFaceDistance x y ≤ logL1Distance x y ∧
      logL1Distance x y ≤ 2 * logEuclideanFaceDistance x y := by
  let a : ℝ := (x.1 : ℝ) - y.1
  let b : ℝ := (x.2 : ℝ) - y.2
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrSq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hd : (l1Distance x y : ℝ) = |a| + |b| := by
    simp [l1Distance, a, b, Nat.cast_natAbs, Int.cast_abs]
  have ha : |a| ^ 2 = a ^ 2 := sq_abs a
  have hb : |b| ^ 2 = b ^ 2 := sq_abs b
  have h₁ : r ≤ (l1Distance x y : ℝ) := by
    rw [hd]
    apply (sq_le_sq₀ hr (by positivity)).1
    rw [hrSq]
    nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  have h₂ : (l1Distance x y : ℝ) ≤ 2 * r := by
    have har : |a| ≤ r := (sq_le_sq₀ (abs_nonneg a) hr).1 (by linarith [sq_nonneg b])
    have hbr : |b| ≤ r := (sq_le_sq₀ (abs_nonneg b) hr).1 (by linarith [sq_nonneg a])
    rw [hd]
    linarith
  change Real.log (1 + r) ≤ Real.log (1 + (l1Distance x y : ℝ)) ∧
    Real.log (1 + (l1Distance x y : ℝ)) ≤ 2 * Real.log (1 + r)
  constructor
  · exact Real.log_le_log (by positivity) (by linarith)
  · have hh := Real.log_le_log
      (show 0 < 1 + (l1Distance x y : ℝ) by positivity)
      (show 1 + (l1Distance x y : ℝ) ≤ (1 + r) ^ 2 by nlinarith [sq_nonneg r])
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh

/-- The manuscript's logarithmic height variance on the unrestricted
rectangular limit. We use the positive-even side lengths from the discussion
following (6) in DKKLM. The other inputs are the maximal-colouring-entropy
uniqueness cited by Ray and Spinka and the DCHLRR torus bound at distances at
least two. -/
theorem paperHeightVariance {π : ProbabilityMeasure Environment}
    (hπ : Tendsto (fun z : ℕ × ℕ => rectProbability (2 * z.1 + 1) (2 * z.2 + 1))
      (atTop ×ˢ atTop) (𝓝 π))
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hvar : PositiveLogTorusDCHLRRInput) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : Lattice,
      C⁻¹ * logEuclideanFaceDistance x y ≤ heightSecondMoment (π : Measure Environment) x y ∧
      heightSecondMoment (π : Measure Environment) x y ≤ C * logEuclideanFaceDistance x y := by
  have heven : Tendsto evenTorusProbability atTop (𝓝 π) := by
    have hdiag : Tendsto (fun k : ℕ => (k, k)) atTop (atTop ×ˢ atTop) :=
      tendsto_id.prodMk tendsto_id
    simpa only [Function.comp_def, rectProbability_evenSquare] using hπ.comp hdiag
  have hzero := (balanced_zeroWinding_tendsto_of_evenTorus heven U).2
  obtain ⟨K, hK, h⟩ :=
    zeroWinding_log_height_variance_of_dchlrr_of_cluster strictMono_id
      (by simpa only [Function.comp_id] using hzero) hvar
  let C := max 1 (2 * K)
  have hC : 1 ≤ C := le_max_left _ _
  have hKC : K ≤ C := (by linarith : K ≤ 2 * K).trans (le_max_right _ _)
  refine ⟨C, hC, fun x y => ?_⟩
  obtain ⟨hl, hu⟩ := logEuclideanFaceDistance_bounds x y
  have hlog : 0 ≤ logEuclideanFaceDistance x y := by
    unfold logEuclideanFaceDistance
    exact Real.log_nonneg (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  constructor
  · calc
      C⁻¹ * logEuclideanFaceDistance x y ≤ K⁻¹ * logEuclideanFaceDistance x y :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hK hKC) hlog
      _ ≤ K⁻¹ * logL1Distance x y := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hK.le)
      _ ≤ heightSecondMoment (π : Measure Environment) x y := (h x y).1
  · calc
      heightSecondMoment (π : Measure Environment) x y ≤ K * logL1Distance x y := (h x y).2
      _ ≤ K * (2 * logEuclideanFaceDistance x y) := mul_le_mul_of_nonneg_left hu hK.le
      _ = (2 * K) * logEuclideanFaceDistance x y := by ring
      _ ≤ C * logEuclideanFaceDistance x y := mul_le_mul_of_nonneg_right (le_max_right _ _) hlog

end
end SquareIce.TorusLimit.CommonLimitConstruction
