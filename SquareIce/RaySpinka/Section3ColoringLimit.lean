import SquareIce.RaySpinka.Coupling.DiamondSearch
import SquareIce.RaySpinka.Estimates.Proposition41
import SquareIce.RaySpinka.Estimates.FourCircuits
import SquareIce.RaySpinka.Estimates.AnnulusLower
import SquareIce.RaySpinka.Section3LocalMixing
import SquareIce.RaySpinka.Limit.DiamondTranslation
import SquareIce.RaySpinka.Limit.DiamondMass

/-! # Identification of the limit in Proposition 3.12

From the conditional arm estimate in DKKLM, Theorem 19.7, we derive the
loop bound in a single annulus and construct the Ray–Spinka exploration.
We prove weak convergence on diamonds and translation invariance of the
limit. We prove the entropy bound by counting colourings and use the
uniqueness of the stationary law of maximal entropy cited by Ray–Spinka.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped Topology
open Filter MeasureTheory

namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

open InfiniteVolume TorusLimit TorusLimit.M7 TorusLimit.Entropy TorusLimit.CommonLimit.Bridge
open FiniteNativeLawBridge

/-- Ray–Spinka, p. 5, after Theorem 3.1. Translation invariance of a weak
limit of the centred diamond laws. -/
def DiamondLimitStationary : Prop :=
  ∀ μ : ProbabilityMeasure ProperColoring,
    Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop (𝓝 μ) →
    ∀ z, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring)

/-- We identify the diamond limit with the colouring law of the rectangular
torus limit by maximal entropy. -/
theorem tendsto_largeSourceDomain_shifted_rectangularLaw
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hstat : DiamondLimitStationary)
    {C₀ : ℕ} {C c b : ℝ} (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hc : 0 < c)
    (hb : 0 < b) (hb₁ : b < 1)
    (hexplore : ∀ t n, 16 ≤ t → ∃ N, Nonempty (RaySpinkaExploration (largeSourceDomain t n) t N C₀ C c b)) :
    Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop
      (𝓝 (shiftedColoringLaw H.law)) := by
  obtain ⟨μ, hlim⟩ := exists_diamond_limit hC₀ hC hc hb hb₁ hexplore
  have hμ := isMaxEntropyColoringLaw_diamond_limit hlim (hstat μ hlim)
  have heq := U.eq_of_isMaxEntropyColoringLaw hμ
    (isMaxEntropyColoringLaw_shifted_rectangularLimit H)
  rwa [heq] at hlim

/-- Proposition 3.12 for the unrestricted rectangular arrow limit. -/
theorem conditionalLocalMixing_rectangularLimit
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hstat : DiamondLimitStationary)
    {C₀ : ℕ} {C c b : ℝ} (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hc : 0 < c)
    (hb : 0 < b) (hb₁ : b < 1)
    (hexplore : ∀ t n, 16 ≤ t → ∃ N, Nonempty (RaySpinkaExploration (largeSourceDomain t n) t N C₀ C c b)) :
    let D := stationaryModelOfCluster H.law id (by simpa only [Function.comp_id] using H.torus_tendsto)
    ConditionalLocalMixing D := by
  dsimp only
  apply exists_conditional_covariance_of_RaySpinka _ _ hC₀ hC hc hb hb₁ hexplore
  exact tendsto_largeSourceDomain_shifted_rectangularLaw H U hstat hC₀ hC hc hb hb₁ hexplore

open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight EvenDomainPadding Coupling SelectedZero.DiagonalLoop

/- In Ray–Spinka, Proposition 4.1, we count essential loops intersecting
the annulus in (4.1) and those entirely inside it in (4.2). We start
after the initial boundary. In (4.2) the outer box lies in the domain,
so the entire boundary cannot lie in the annulus. -/
section Annulus

variable {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (htail : ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
      FiniteSimplyConnected D → EvenBoundary D →
      ∀ k a n : ℕ, 200 ≤ k → 1 ≤ a → C * a ≤ (n : ℝ) →
      vertexBox 0 (k + 1) ⊆ D → ¬ vertexBox 0 (2 ^ a * k) ⊆ D →
      probability (PMF.uniformOfFintype (Height01 D))
        {y | CountAtLeast (Intersects k (2 ^ a * k)) y n D 0} ≤
        Real.exp (-c * n * Real.log (min ((n : ℝ) / a) (k : ℝ))))
    (hlower : ∀ (D : Finset Lattice) [Fintype (Height01 D)] [Nonempty (Height01 D)],
      FiniteSimplyConnected D → EvenBoundary D → ∀ q u : ℕ, 200 ≤ 2 ^ q → 1 ≤ u →
      vertexBox 0 (2 ^ (q + u)) ⊆ D →
      probability (PMF.uniformOfFintype (Height01 D))
        {y | ¬ CountAtLeast (Contained (2 ^ q) (2 ^ (q + u))) y
          (⌊c * (u : ℝ)⌋₊ + 1) D 0} ≤ C * Real.exp (-c * u))

include hC hc htail hlower

/-- We construct the same exploration for the loss bound (4.7) and
the two-iteration argument around (4.8), with uniform constants. -/
theorem exists_exploration_of_annulus_estimates :
    ∃ (C₀ : ℕ) (B d b : ℝ), 1 ≤ C₀ ∧ 1 ≤ B ∧ 0 < d ∧ 0 < b ∧ b < 1 ∧
      ∀ (t : ℕ) (D : Finset Lattice), FiniteSimplyConnected D → EvenBoundary D →
        smallSourceDomain t ⊆ D → ∃ N, Nonempty (RaySpinkaExploration D t N C₀ B d b) := by
  obtain ⟨B, d, hB, hd, hmiss⟩ := SelectedZero.exists_miss_bound hC hc hlower
  obtain ⟨C₀, b, hC₀, hb, hb₁, hexplore⟩ :=
    TwoSearchCoupling.exists_exploration_of_height_estimates hB hd hmiss
      (SelectedZero.exists_quarter hc htail)
  exact ⟨C₀, 2 * B, d, b, hC₀, by linarith only [hB], hd, hb, hb₁, hexplore⟩

/-- Proposition 3.12 from the two annulus estimates for a single height. -/
theorem conditionalLocalMixing_of_annulus_estimates
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hstat : DiamondLimitStationary) :
    let D := stationaryModelOfCluster H.law id (by simpa only [Function.comp_id] using H.torus_tendsto)
    ConditionalLocalMixing D := by
  obtain ⟨_, _, _, _, hC₀, hB, hd, hb, hb₁, hexplore⟩ :=
    exists_exploration_of_annulus_estimates hC hc htail hlower
  apply conditionalLocalMixing_rectangularLimit H U hstat hC₀ hB hd hb hb₁
  intro t n _
  exact hexplore t _ (TwoSearchCoupling.diamond_simplyConnected _)
    (TwoSearchCoupling.diamond_even _) (smallSourceDomain_strictly_inside t n).1

end Annulus

open SelectedZero

/-- From one estimate for an annulus we prove both conditional bounds for
the same finite coupling via Ray–Spinka, Proposition 4.1. -/
theorem exists_exploration_of_level_loops (hs : OneAnnulusEstimate) :
    ∃ (C₀ : ℕ) (B d b : ℝ), 1 ≤ C₀ ∧ 1 ≤ B ∧ 0 < d ∧ 0 < b ∧ b < 1 ∧
      ∀ (t : ℕ) (D : Finset Lattice), FiniteSimplyConnected D → EvenBoundary D →
        smallSourceDomain t ⊆ D → ∃ N, Nonempty (RaySpinkaExploration D t N C₀ B d b) := by
  obtain ⟨C, c, hC, hc, h⟩ := proposition41 hs
  refine exists_exploration_of_annulus_estimates hC hc ?_ ?_
  · intro D _ _ hD he k a n hk ha hn _ _
    refine le_trans (probability_mono ?_) ((h D hD he k a hk ha).1 n hn)
    exact fun _ t => CountAtLeast.mono t (Nat.sub_le _ _) (fun _ g => g)
  · intro D _ _ hD he q u hq hu
    rw [pow_add, mul_comm ((2 : ℕ) ^ q)]
    exact (h D hD he _ _ hq hu).2

/-- We obtain translation invariance of the diamond limit from the finite
level-loop estimates. -/
theorem diamondLimitStationary_of_level_loops (hs : OneAnnulusEstimate) :
    DiamondLimitStationary := by
  obtain ⟨_, _, _, _, hC₀, hB, hd, hb, hb₁, hexplore⟩ := exists_exploration_of_level_loops hs
  intro μ hμ z
  by_cases hz : EvenVertex z
  · exact measurePreserving_evenTranslate_diamond_limit hμ hC₀ hB hd hb hb₁ hexplore z hz
  · exact measurePreserving_oddTranslate_diamond_limit hs hμ hC₀ hB hd hb hb₁ hexplore z hz

open TorusLimit.DKKLMAuxiliary.PlaneExterior TorusLimit.DKKLMAuxiliary.PlaneExterior.Client

/-- Proposition 3.12 for the rectangular limit. We derive the finite
height estimate from the conditional arm bound of DKKLM, (342). -/
theorem conditionalLocalMixing_of_arm_bound
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    {β : ℝ}
    (hβ : 0 < β)
    (harm : ∀ (x : ℝ × ℝ) (r R : ℝ), 4 ≤ r → 2 * r ≤ R →
      ∀ (hshift : r + 1 ≤ R - 1) (m : ℕ) (E : Set PlaneSpinState),
        MeasurableSet[annulusExteriorSigma (annulusEvenFaces x 0 R)] E →
        (planeSpinLaw H.law : Measure PlaneSpinState)
          (E ∩ {s | m ≤ continuousSignedK (planeHeight s) x r R hshift 1 (-1)}) ≤
        ENNReal.ofReal ((r / R) ^ (β * (m : ℝ) ^ 2)) *
          (planeSpinLaw H.law : Measure PlaneSpinState) E) :
    let D := stationaryModelOfCluster H.law id (by simpa only [Function.comp_id] using H.torus_tendsto)
    ConditionalLocalMixing D := by
  have hs := oneAnnulusEstimate_of_arm_bound H U hβ harm
  obtain ⟨_, _, _, _, hC₀, hB, hd, hb, hb₁, hexplore⟩ := exists_exploration_of_level_loops hs
  apply conditionalLocalMixing_rectangularLimit H U (diamondLimitStationary_of_level_loops hs)
    hC₀ hB hd hb hb₁
  intro t n _
  exact hexplore t _ (TwoSearchCoupling.diamond_simplyConnected _)
    (TwoSearchCoupling.diamond_even _) (smallSourceDomain_strictly_inside t n).1

end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
