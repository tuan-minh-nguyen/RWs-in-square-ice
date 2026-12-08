import SquareIce.Probability.DeepCellFullCellPhaseMixtureClient
import SquareIce.TorusLimit.EvenTorusFiniteBoxEntropyObstruction
import SquareIce.TorusLimit.O1EvenTorusLawAdapter

/-!
# The finite marginal gate between large diamonds and even tori

The predicate below is deliberately finite. It does not mention a limiting
law, maximal entropy, or the equality to be proved. It is the exact extension
of the alternating-family local-mixing estimate needed on the independently
colour-shifted positive-even torus laws. No instance of this predicate is
asserted here.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment InfiniteVolume
open SquareIce.TorusLimit SquareIce.TorusLimit.M7

namespace SquareIce.RaySpinka.EvenTorusLawGate

open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.ProperLimitIdentification
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.QuadMaxEntropy
open SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.FullCell.Client
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimitConstruction
open SquareIce.TorusLimit.CommonLimit.RawConvergence

noncomputable section
set_option warningAsError true
set_option autoImplicit false

/-- The actual raw three-colour field of an independently colour-shifted
native-arrow law. -/
noncomputable def rawShiftedColoringLaw (π : ProbabilityMeasure Environment) :
    ProbabilityMeasure (Lattice → ZMod 3) :=
  (shiftedColoringLaw π).map measurable_subtype_coe.aemeasurable

/-- The actual raw three-colour field of the independently colour-shifted
positive-even square torus law. -/
noncomputable def rawShiftedEvenTorusLaw (k : ℕ) :
    ProbabilityMeasure (Lattice → ZMod 3) :=
  rawShiftedColoringLaw (evenTorusProbability k)

/-- The missing finite comparison. For each fixed observation scale `k` and
mixing scale `n`, eventually along the common diamond/torus index the two
actual finite laws differ by at most the usual local-mixing union bound.
There is no infinite-volume law or maximality assertion in this definition. -/
def LargeDiamondEvenTorusFiniteCylinderComparison (ρ : ℕ → ℝ) (a₀ : ZMod 3) : Prop :=
  ∀ {n k : ℕ}, 1 ≤ n → k ≤ n →
    ∀ (I : Finset Lattice), I ⊆ vertexBox 0 k →
      ∀ (E : Set (I → ZMod 3)),
        ∀ᶠ i in atTop,
          dist (((largeDiamondField i).paddedLaw a₀ : Measure (Lattice → ZMod 3)).real
              (cylinder I E))
            ((rawShiftedEvenTorusLaw i : Measure (Lattice → ZMod 3)).real
              (cylinder I E)) ≤
            (I.card : ℝ) * ρ (n - k)

private lemma exists_vertexBox_cover_finite (I : Finset Lattice) :
    ∃ k : ℕ, I ⊆ vertexBox 0 k := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert v s hv ih =>
      obtain ⟨m, hm⟩ := exists_vertexBox_cover_zero v
      obtain ⟨k, hk⟩ := ih
      refine ⟨max m k, ?_⟩
      intro x hx
      have hx' : x = v ∨ x ∈ s := by simpa using hx
      rcases hx' with rfl | hxs
      · exact vertexBox_zero_mono (le_max_left _ _) hm
      · exact vertexBox_zero_mono (le_max_right _ _) (hk hxs)

/-- A finite local-mixing comparison to the actual shifted torus laws identifies
the supplied large-diamond raw limit with the raw colouring field of the
supplied even-torus limit. This proves the limiting equality; it is not an
assumption of the comparison predicate. -/
theorem largeDiamondLaw_eq_rawShiftedEvenTorusLimit_of_comparison
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    {τ : ProbabilityMeasure Environment}
    (hπ : Tendsto (fun i => (largeDiamondField i).paddedLaw a₀) atTop (𝓝 π))
    (hτ : Tendsto evenTorusProbability atTop (𝓝 τ))
    (C : LargeDiamondEvenTorusFiniteCylinderComparison ρ a₀) :
    π = rawShiftedColoringLaw τ := by
  classical
  have hshift : Tendsto (fun k => shiftedColoringLaw (evenTorusProbability k))
      atTop (𝓝 (shiftedColoringLaw τ)) :=
    tendsto_shiftedColoringLaw evenTorusProbability τ hτ
  have hraw : Tendsto rawShiftedEvenTorusLaw atTop
      (𝓝 (rawShiftedColoringLaw τ)) := by
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hshift
      continuous_subtype_val
  apply ProbabilityMeasure.toMeasure_injective
  refine MeasureTheory.ext_of_generate_finite
    (measurableCylinders (fun _ : Lattice => ZMod 3))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro A hA
    obtain ⟨I, E, hE, rfl⟩ := (mem_measurableCylinders _).mp hA
    apply (measureReal_eq_measureReal_iff).mp
    apply eq_of_forall_dist_le
    intro ε hε
    let δ : ℝ := ε / ((I.card : ℝ) + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 S.rate.tendsto_zero δ hδ
    obtain ⟨k, hIk⟩ := exists_vertexBox_cover_finite I
    let r : ℕ := max R 1
    let n : ℕ := k + r
    have hn : 1 ≤ n := by dsimp [n, r]; omega
    have hkn : k ≤ n := by dsimp [n]; omega
    have hrR : R ≤ n - k := by dsimp [n, r]; omega
    have hρsmall : ρ (n - k) < δ := by
      have hdist := hR (n - k) hrR
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (S.rate.nonneg _)] at hdist
      exact hdist
    have hdist := (tendsto_real_cylinder_of_tendsto hπ E).dist
      (tendsto_real_cylinder_of_tendsto hraw E)
    have hbound : ∀ᶠ i in atTop,
        dist (((largeDiamondField i).paddedLaw a₀ : Measure (Lattice → ZMod 3)).real
            (cylinder I E))
          ((rawShiftedEvenTorusLaw i : Measure (Lattice → ZMod 3)).real
            (cylinder I E)) ≤ (I.card : ℝ) * δ := by
      filter_upwards [C hn hkn I hIk E] with i hi
      exact hi.trans (mul_le_mul_of_nonneg_left hρsmall.le (Nat.cast_nonneg _))
    have hlim : dist ((π : Measure (Lattice → ZMod 3)).real (cylinder I E))
        ((rawShiftedColoringLaw τ : Measure (Lattice → ZMod 3)).real
          (cylinder I E)) ≤ (I.card : ℝ) * δ := by
      apply le_of_tendsto hdist
      exact hbound
    apply le_of_lt
    calc
      dist ((π : Measure (Lattice → ZMod 3)).real (cylinder I E))
          ((rawShiftedColoringLaw τ : Measure (Lattice → ZMod 3)).real
            (cylinder I E)) ≤ (I.card : ℝ) * δ := hlim
      _ < ((I.card : ℝ) + 1) * δ := by nlinarith
      _ = ε := by dsimp [δ]; field_simp
  · simp

/-- The comparison discharges the large-diamond maximal-entropy gate through
an actual even-torus limit. Proper-subtype injectivity identifies the proper
laws before the existing even-torus entropy theorem is applied. -/
theorem exists_largeDiamondProperLaw_eq_shiftedEvenTorusLimit_of_comparison
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    {τ : ProbabilityMeasure Environment}
    (hπ : Tendsto (fun i => (largeDiamondField i).paddedLaw a₀) atTop (𝓝 π))
    (hτ : Tendsto evenTorusProbability atTop (𝓝 τ))
    (C : LargeDiamondEvenTorusFiniteCylinderComparison ρ a₀) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ) ∧
      μ.map measurable_subtype_coe.aemeasurable = π ∧
      μ = shiftedColoringLaw τ ∧
      IsMaxEntropyColoringLaw boxTopologicalEntropy μ := by
  have hrawLarge := rawLargeDiamond_tendsto_of_paddedLimit a₀ hπ
  obtain ⟨μ, hμ, hμπ⟩ := exists_properColoringLimit_of_tendsto_map_val
    (fun n => extendedColoringProbability (sourceLargeDiamond 0 n).enclosed)
    hrawLarge
  have hπτ := largeDiamondLaw_eq_rawShiftedEvenTorusLimit_of_comparison
    S a₀ hπ hτ C
  have hμeq : μ = shiftedColoringLaw τ := by
    apply ProbabilityMeasure.toMeasure_injective
    apply properColoringEmbedding.map_injective
    change ((μ.map measurable_subtype_coe.aemeasurable :
        ProbabilityMeasure (Lattice → ZMod 3)) : Measure (Lattice → ZMod 3)) =
      (((shiftedColoringLaw τ).map measurable_subtype_coe.aemeasurable :
        ProbabilityMeasure (Lattice → ZMod 3)) : Measure (Lattice → ZMod 3))
    exact congrArg ProbabilityMeasure.toMeasure (hμπ.trans hπτ)
  refine ⟨μ, hμ, hμπ, hμeq, ?_⟩
  rw [hμeq]
  apply isMaxEntropyColoringLaw_shifted_evenTorus_cluster
    (φ := fun k => k) strictMono_id
  simpa only [Function.comp_def] using hτ

/-- Full-cell fixed-signed-event convergence to the raw colouring field of the
actual even-torus limit. This changes only the identified target of the
already-verified full-cell theorem, not its phase-mixture sequence. -/
theorem tendsto_scaledFullCellPhaseMixture_to_shiftedEvenTorusLimit
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    {τ : ProbabilityMeasure Environment}
    (hπ : Tendsto (fun i => (largeDiamondField i).paddedLaw a₀) atTop (𝓝 π))
    (hτ : Tendsto evenTorusProbability atTop (𝓝 τ))
    (C : LargeDiamondEvenTorusFiniteCylinderComparison ρ a₀)
    (N : ℕ) (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    Tendsto (fun k => (scaledFullCellPhaseMixture N k i j :
        Measure (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E)
      atTop (𝓝 ((rawShiftedColoringLaw τ : Measure (Lattice → ZMod 3)).real
        (cylinder (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ))) E))) := by
  have h := tendsto_scaledFullCellPhaseMixture_real S N a₀ hπ i j E hE
  have hπτ := largeDiamondLaw_eq_rawShiftedEvenTorusLimit_of_comparison
    S a₀ hπ hτ C
  rw [hπτ] at h
  exact h

/-- With the cited maximal-entropy uniqueness input, the same finite bridge
identifies the actual large-diamond proper predecessor with the shifted law of
an `E1.BalancedPlaneLimit` whose native law is simultaneously the raw
positive-even, balanced, and both-zero-winding limit. No rectangular-limit or
DCHLRR input is used. -/
theorem exists_balancedPlaneIdentification_of_comparison
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    {τ : ProbabilityMeasure Environment}
    (hπ : Tendsto (fun i => (largeDiamondField i).paddedLaw a₀) atTop (𝓝 π))
    (hτ : Tendsto evenTorusProbability atTop (𝓝 τ))
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (C : LargeDiamondEvenTorusFiniteCylinderComparison ρ a₀) :
    ∃ (μ : ProbabilityMeasure ProperColoring) (E : E1.BalancedPlaneLimit),
      Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ) ∧
      μ.map measurable_subtype_coe.aemeasurable = π ∧
      μ = shiftedColoringLaw E.law ∧
      IsMaxEntropyColoringLaw boxTopologicalEntropy μ ∧
      Tendsto evenTorusProbability atTop (𝓝 E.law) ∧
      Tendsto balancedProbability atTop (𝓝 E.law) ∧
      Tendsto zeroWindingProbability atTop (𝓝 E.law) := by
  obtain ⟨μ, hμ, hμπ, hμeq, hmax⟩ :=
    exists_largeDiamondProperLaw_eq_shiftedEvenTorusLimit_of_comparison
      S a₀ hπ hτ C
  let E : E1.BalancedPlaneLimit := E1.BalancedPlaneLimit.of_evenTorusLimit τ hτ U
  have hμE : μ = shiftedColoringLaw E.law := by
    change μ = shiftedColoringLaw τ
    exact hμeq
  have hrawE : Tendsto evenTorusProbability atTop (𝓝 E.law) := by
    change Tendsto evenTorusProbability atTop (𝓝 τ)
    exact hτ
  have hbalE : Tendsto balancedProbability atTop (𝓝 E.law) := by
    change Tendsto balancedProbability atTop (𝓝 τ)
    exact (balanced_zeroWinding_tendsto_of_evenTorus hτ U).1
  have hzeroE : Tendsto zeroWindingProbability atTop (𝓝 E.law) := by
    exact E1.BalancedPlaneLimit.of_evenTorusLimit_zeroWinding τ hτ U
  exact ⟨μ, E, hμ, hμπ, hμE, hmax, hrawE, hbalE, hzeroE⟩

/-- The complete conditional package from the actual local-mixing and
maximal-entropy-uniqueness inputs. The only additional residual is the finite
cylinder comparison. Large-diamond convergence and raw even-torus convergence
are constructed from existing theorems rather than added as hypotheses. -/
theorem exists_balancedPlaneIdentification
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (C : LargeDiamondEvenTorusFiniteCylinderComparison ρ a₀) :
    ∃ (π : ProbabilityMeasure (Lattice → ZMod 3))
      (μ : ProbabilityMeasure ProperColoring) (E : E1.BalancedPlaneLimit),
      Tendsto (fun i => (largeDiamondField i).paddedLaw a₀) atTop (𝓝 π) ∧
      Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ) ∧
      μ.map measurable_subtype_coe.aemeasurable = π ∧
      μ = shiftedColoringLaw E.law ∧
      IsMaxEntropyColoringLaw boxTopologicalEntropy μ ∧
      Tendsto evenTorusProbability atTop (𝓝 E.law) ∧
      Tendsto balancedProbability atTop (𝓝 E.law) ∧
      Tendsto zeroWindingProbability atTop (𝓝 E.law) := by
  obtain ⟨π, hπ⟩ := exists_largeDiamond_paddedLimit S a₀
  obtain ⟨τ, hτ, -, -⟩ := exists_commonEvenSquareLimit U
  obtain ⟨μ, E, hμ, hμπ, hμE, hmax, hrawE, hbalE, hzeroE⟩ :=
    exists_balancedPlaneIdentification_of_comparison S a₀ hπ hτ U C
  exact ⟨π, μ, E, hπ, hμ, hμπ, hμE, hmax, hrawE, hbalE, hzeroE⟩

end

end SquareIce.RaySpinka.EvenTorusLawGate
