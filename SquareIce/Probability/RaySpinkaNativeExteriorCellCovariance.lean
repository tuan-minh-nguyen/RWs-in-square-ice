import SquareIce.Probability.RaySpinkaNativeExteriorCell

/-!
# Conditional covariance on a covered native exterior fibre

On a realized adaptive exterior summary, write conditional covariance using the
literal clipped expectations and the exact extension-fibre mass. If a first
observable is constant on that fibre, its product with a second-law observable
has conditional covariance against another second-law observable equal to the
representative value times the second-law covariance. The latter covariance is
not assumed to vanish.

For the literal cumulative native cell, colour-box locality supplies the fibre
constancy. We also retain the finite cell envelope in an absolute covariance
estimate. Disjoint observables of the explicit finite sign action are a final
corollary. This is a finite conditional calculation, not whole-law independence
of two regions of one colouring, spatial mixing, or an infinite-volume coupling.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.NativeExteriorCell.Covariance

open SquareIce Environment FiniteHeight FiniteColoringModel FiniteNativeLawBridge
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3LocalDependence
open SquareIce.ComponentBandBridge.O3ActualCellMixingAverage
open SquareIce.ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.CellGrid FiniteCell FiniteCell.Grid
open SquareIce.FiniteSignAction SquareIce.ComponentSigns
open SquareIce.RaySpinka NativeColoringLocalDetermination
open SquareIce.RaySpinka.NativeExteriorCell

noncomputable section

local instance nativeExteriorCovariancePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {V W H K : Type*} [Fintype V] [Fintype W] [Fintype K]

/-- Conditional covariance on one realized adaptive exterior summary. Every
expectation is clipped by the summary indicator, and every mean is divided by
the exact same extension-fibre mass. No zero-mass convention is introduced:
the realized fibre mass is strictly positive by the existing theorem. -/
noncomputable def conditionalCovarianceOnSummary
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : H → K → V) (τ : Coloring M → H) [Nonempty (Coloring M)]
    (ν : PMF (Coloring N)) (c₀ : Coloring M)
    (X Y : Coloring M × Coloring N → ℝ) : ℝ :=
  (Coupling.expect (adaptiveExteriorIndependentCoupling M N ι τ ν)
      (fun q => if adaptiveExteriorSummary ι τ q.1 =
        adaptiveExteriorSummary ι τ c₀ then X q * Y q else 0)) /
      ((Fintype.card (Extension M (ι (τ c₀)) (restrict (ι (τ c₀)) c₀.1)) : ℝ) /
        (Fintype.card (Coloring M) : ℝ)) -
    ((Coupling.expect (adaptiveExteriorIndependentCoupling M N ι τ ν)
        (fun q => if adaptiveExteriorSummary ι τ q.1 =
          adaptiveExteriorSummary ι τ c₀ then X q else 0)) /
      ((Fintype.card (Extension M (ι (τ c₀)) (restrict (ι (τ c₀)) c₀.1)) : ℝ) /
        (Fintype.card (Coloring M) : ℝ))) *
      ((Coupling.expect (adaptiveExteriorIndependentCoupling M N ι τ ν)
          (fun q => if adaptiveExteriorSummary ι τ q.1 =
            adaptiveExteriorSummary ι τ c₀ then Y q else 0)) /
        ((Fintype.card (Extension M (ι (τ c₀)) (restrict (ι (τ c₀)) c₀.1)) : ℝ) /
          (Fintype.card (Coloring M) : ℝ)))

/-- **Conditional covariance reduction on an exterior fibre.** Only fibre
constancy of `F` is assumed. In particular, the covariance between `G` and `J`
under the second native law remains on the right-hand side. -/
theorem conditionalCovarianceOnSummary_of_fibre_constant
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : H → K → V) (τ : Coloring M → H) [Nonempty (Coloring M)]
    (hτ : AdaptiveObservationRule ι τ) (ν : PMF (Coloring N))
    (c₀ : Coloring M) (F : Coloring M → ℝ) (G J : Coloring N → ℝ)
    (hF : ∀ c : Coloring M,
      observedPattern M (ι (τ c₀)) c = observedPattern M (ι (τ c₀)) c₀ →
        F c = F c₀) :
    conditionalCovarianceOnSummary M N ι τ ν c₀
        (fun q => F q.1 * G q.2) (fun q => J q.2) =
      F c₀ * (Coupling.expect ν (fun d => G d * J d) -
        Coupling.expect ν G * Coupling.expect ν J) := by
  classical
  unfold conditionalCovarianceOnSummary
  have hfun :
      (fun q : Coloring M × Coloring N =>
        if adaptiveExteriorSummary ι τ q.1 = adaptiveExteriorSummary ι τ c₀ then
          (F q.1 * G q.2) * J q.2 else 0) =
      (fun q : Coloring M × Coloring N =>
        if adaptiveExteriorSummary ι τ q.1 = adaptiveExteriorSummary ι τ c₀ then
          F q.1 * (G q.2 * J q.2) else 0) := by
    funext q
    by_cases hq : adaptiveExteriorSummary ι τ q.1 = adaptiveExteriorSummary ι τ c₀ <;>
      simp [hq, mul_assoc]
  rw [hfun]
  rw [adaptiveExteriorIndependentCoupling_normalized_conditional_expect
      M N ι τ hτ ν c₀ F (fun d => G d * J d),
    adaptiveExteriorIndependentCoupling_normalized_conditional_expect
      M N ι τ hτ ν c₀ F G,
    adaptiveExteriorIndependentCoupling_normalized_conditional_second_expect
      M N ι τ hτ ν c₀ J,
    expect_fiberResamplingLaw_eq_of_observed_eq (ι (τ c₀)) c₀ F hF]
  ring

/-- **Native-cell conditional covariance and finite-envelope estimate.**
The enlarged colour-box covering hypothesis is retained for each representative
`c₀`; outside it no cell/locality conclusion is made. -/
theorem nativeCumulativeCell_conditionalCovariance_eq_and_abs_le
    (S : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂S.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x : Lattice)
    (D E : Finset Lattice) (hD : ExteriorConnected D) (a : Lattice) (ha : a ∉ D)
    [Nonempty (Coloring (squareLatticeModel D 0 1))]
    {H K : Type*} [Fintype K] (ι : H → K → D)
    (τ : Coloring (squareLatticeModel D 0 1) → H)
    (hτ : AdaptiveObservationRule ι τ) :
    ∃ z : Lattice,
      |(cellAnchor U θ x - z).1| ≤ 1 ∧ |(cellAnchor U θ x - z).2| ≤ 1 ∧
      ∀ (c₀ : Coloring (squareLatticeModel D 0 1))
        (g h : Coloring (squareLatticeModel E 0 1) → ℝ),
        (∀ y : Lattice,
          |y.1 - z.1| ≤ (((max U.m U.n + 1 + 2 ^ N + 1) + 1 : ℕ) : ℤ) →
          |y.2 - z.2| ≤ (((max U.m U.n + 1 + 2 ^ N + 1) + 1 : ℕ) : ℤ) →
          ∃ k : K, (ι (τ c₀) k : Lattice) = y) →
        conditionalCovarianceOnSummary
            (squareLatticeModel D 0 1) (squareLatticeModel E 0 1) ι τ
            (squareLatticeUniformLaw E (by decide : (0 : ZMod 3) ≠ 1)) c₀
            (fun q => cumulativeCellObservable S hfinite N σ U θ F x
                (nativeEnvironmentOfColoring D hD a ha q.1) * g q.2)
            (fun q => h q.2) =
          cumulativeCellObservable S hfinite N σ U θ F x
              (nativeEnvironmentOfColoring D hD a ha c₀) *
            (Coupling.expect (squareLatticeUniformLaw E
                (by decide : (0 : ZMod 3) ≠ 1)) (fun d => g d * h d) -
              Coupling.expect (squareLatticeUniformLaw E
                (by decide : (0 : ZMod 3) ≠ 1)) g *
                Coupling.expect (squareLatticeUniformLaw E
                  (by decide : (0 : ZMod 3) ≠ 1)) h) ∧
        |conditionalCovarianceOnSummary
            (squareLatticeModel D 0 1) (squareLatticeModel E 0 1) ι τ
            (squareLatticeUniformLaw E (by decide : (0 : ZMod 3) ≠ 1)) c₀
            (fun q => cumulativeCellObservable S hfinite N σ U θ F x
                (nativeEnvironmentOfColoring D hD a ha q.1) * g q.2)
            (fun q => h q.2)| ≤
          (∑ d : Coloring (squareLatticeModel D 0 1),
            |cumulativeCellObservable S hfinite N σ U θ F x
              (nativeEnvironmentOfColoring D hD a ha d)|) *
            |Coupling.expect (squareLatticeUniformLaw E
                (by decide : (0 : ZMod 3) ≠ 1)) (fun d => g d * h d) -
              Coupling.expect (squareLatticeUniformLaw E
                (by decide : (0 : ZMod 3) ≠ 1)) g *
                Coupling.expect (squareLatticeUniformLaw E
                  (by decide : (0 : ZMod 3) ≠ 1)) h| := by
  classical
  let _ : Nonempty (Coloring (squareLatticeModel E 0 1)) :=
    squareLatticeColoringNonempty E (by decide : (0 : ZMod 3) ≠ 1)
  obtain ⟨z, hz₁, hz₂, hlocal⟩ := exists_cumulativeCellObservable_nativeColorBox
    S hfinite N σ U θ F x D hD a ha
  refine ⟨z, hz₁, hz₂, ?_⟩
  intro c₀ g h hcover
  have hcell : ∀ c : Coloring (squareLatticeModel D 0 1),
      observedPattern (squareLatticeModel D 0 1) (ι (τ c₀)) c =
        observedPattern (squareLatticeModel D 0 1) (ι (τ c₀)) c₀ →
      cumulativeCellObservable S hfinite N σ U θ F x
          (nativeEnvironmentOfColoring D hD a ha c) =
        cumulativeCellObservable S hfinite N σ U θ F x
          (nativeEnvironmentOfColoring D hD a ha c₀) := by
    intro c hp
    exact hlocal (ι (τ c₀)) c c₀ hcover (congrArg Subtype.val hp)
  have hcov := conditionalCovarianceOnSummary_of_fibre_constant
    (squareLatticeModel D 0 1) (squareLatticeModel E 0 1) ι τ hτ
    (squareLatticeUniformLaw E (by decide : (0 : ZMod 3) ≠ 1)) c₀
    (fun c => cumulativeCellObservable S hfinite N σ U θ F x
      (nativeEnvironmentOfColoring D hD a ha c)) g h hcell
  refine ⟨hcov, ?_⟩
  rw [hcov, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (nativeCumulativeCell_abs_le_sum_abs S hfinite N σ U θ F x D hD a ha c₀)
    (abs_nonneg _)

/-- **Separated finite-sign covariance corollary.** The sign action and the two
cylinders remain explicit. Disjointness is used only to evaluate the second-law
covariance; it is not an independence assertion about two regions of one cell. -/
theorem nativeCumulativeCell_conditionalCovariance_disjoint_signCylinders
    (S : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂S.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x : Lattice)
    (D E : Finset Lattice) (hD : ExteriorConnected D) (a : Lattice) (ha : a ∉ D)
    [Nonempty (Coloring (squareLatticeModel D 0 1))]
    {H K J : Type*} [Fintype K] [Fintype J] [DecidableEq J]
    (signData : FiniteSignAction.Data J (Coloring (squareLatticeModel E 0 1)))
    (ι : H → K → D) (τ : Coloring (squareLatticeModel D 0 1) → H)
    (hτ : AdaptiveObservationRule ι τ) {s t : Finset J} (hst : Disjoint s t)
    (g : (s → Bool) → ℝ) (h : (t → Bool) → ℝ) :
    ∃ z : Lattice,
      |(cellAnchor U θ x - z).1| ≤ 1 ∧ |(cellAnchor U θ x - z).2| ≤ 1 ∧
      ∀ c₀ : Coloring (squareLatticeModel D 0 1),
        (∀ y : Lattice,
          |y.1 - z.1| ≤ (((max U.m U.n + 1 + 2 ^ N + 1) + 1 : ℕ) : ℤ) →
          |y.2 - z.2| ≤ (((max U.m U.n + 1 + 2 ^ N + 1) + 1 : ℕ) : ℤ) →
          ∃ k : K, (ι (τ c₀) k : Lattice) = y) →
        conditionalCovarianceOnSummary
            (squareLatticeModel D 0 1) (squareLatticeModel E 0 1) ι τ
            (squareLatticeUniformLaw E (by decide : (0 : ZMod 3) ≠ 1)) c₀
            (fun q => cumulativeCellObservable S hfinite N σ U θ F x
                (nativeEnvironmentOfColoring D hD a ha q.1) *
              g (restrictSigns s (signData.sign q.2)))
            (fun q => h (restrictSigns t (signData.sign q.2))) = 0 := by
  classical
  let _ : Nonempty (Coloring (squareLatticeModel E 0 1)) :=
    squareLatticeColoringNonempty E (by decide : (0 : ZMod 3) ≠ 1)
  obtain ⟨z, hz₁, hz₂, hcov⟩ :=
    nativeCumulativeCell_conditionalCovariance_eq_and_abs_le
      S hfinite N σ U θ F x D E hD a ha ι τ hτ
  refine ⟨z, hz₁, hz₂, ?_⟩
  intro c₀ hcover
  rw [(hcov c₀
    (fun d => g (restrictSigns s (signData.sign d)))
    (fun d => h (restrictSigns t (signData.sign d))) hcover).1]
  have hfac : Coupling.expect (squareLatticeUniformLaw E
        (by decide : (0 : ZMod 3) ≠ 1))
        (fun d => g (restrictSigns s (signData.sign d)) *
          h (restrictSigns t (signData.sign d))) =
      Coupling.expect (squareLatticeUniformLaw E
        (by decide : (0 : ZMod 3) ≠ 1))
        (fun d => g (restrictSigns s (signData.sign d))) *
      Coupling.expect (squareLatticeUniformLaw E
        (by decide : (0 : ZMod 3) ≠ 1))
        (fun d => h (restrictSigns t (signData.sign d))) := by
    rw [show squareLatticeUniformLaw E (by decide : (0 : ZMod 3) ≠ 1) =
      PMF.uniformOfFintype (Coloring (squareLatticeModel E 0 1)) from rfl]
    simp_rw [expect_uniformOfFintype]
    calc
      (𝔼 d : Coloring (squareLatticeModel E 0 1),
          g (restrictSigns s (signData.sign d)) *
            h (restrictSigns t (signData.sign d))) =
        (𝔼 d : Coloring (squareLatticeModel E 0 1),
          g (restrictSigns s (signData.sign d))) *
        (𝔼 d : Coloring (squareLatticeModel E 0 1),
          h (restrictSigns t (signData.sign d))) :=
        FiniteSignAction.expect_disjoint_sign_observable_mul signData hst g h
      _ = (𝔼 ε : J → Bool, g (restrictSigns s ε)) *
          (𝔼 ε : J → Bool, h (restrictSigns t ε)) := congrArg₂ (· * ·)
        (expect_comp_sign signData (fun ε : J → Bool => g (restrictSigns s ε)))
        (expect_comp_sign signData (fun ε : J → Bool => h (restrictSigns t ε)))
      _ = (𝔼 d : Coloring (squareLatticeModel E 0 1),
          g (restrictSigns s (signData.sign d))) *
        (𝔼 d : Coloring (squareLatticeModel E 0 1),
          h (restrictSigns t (signData.sign d))) := by
        rw [expect_comp_sign signData
            (fun ε : J → Bool => g (restrictSigns s ε)),
          expect_comp_sign signData (fun ε : J → Bool => h (restrictSigns t ε))]
  rw [hfac]
  ring

end

end SquareIce.RaySpinka.NativeExteriorCell.Covariance
