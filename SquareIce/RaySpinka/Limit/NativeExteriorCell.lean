import SquareIce.RaySpinka.Limit.NativeColoringLocalDetermination
import SquareIce.RaySpinka.Coupling.AdaptiveExteriorConditional
import SquareIce.Components.Moments.ActualSeparatedSignMoments

/-!
# Conditional exterior factorization of a native cumulative cell

The enlarged colour box makes a literal cumulative-cell observable constant on
an adaptively revealed extension fibre. Consequently the normalized product law
on one realized exterior summary evaluates the cell at the representative of
that summary and retains the second law exactly. A second client makes the
second observable a product on two disjoint cylinders of an explicitly supplied
finite sign action, and applies the uniform finite-sign factorization.

These are finite conditional identities on the actual square-lattice exterior
coupling. The sign action is an explicit premise, not a construction of the
full-plane square-ice sign law. No independence of regions of one colouring,
far-covariance estimate, common-interior success probability, or infinite-volume
coupling is asserted.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.NativeExteriorCell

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

noncomputable section

local instance nativeExteriorCellPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {V H K : Type*} [Fintype V] [Fintype K]

/-- If an observable is constant on the fibre of one observed pattern, its
expectation under that fibre's resampling law is its value at the representing
colouring. The fibre is nonempty by its `FeasiblePattern` witness. -/
theorem expect_fiberResamplingLaw_eq_of_observed_eq
    {M : FiniteColoringModel V} (ι : K → V) (c₀ : Coloring M)
    (F : Coloring M → ℝ)
    (hF : ∀ c : Coloring M,
      observedPattern M ι c = observedPattern M ι c₀ → F c = F c₀) :
    Coupling.expect (fiberResamplingLaw M ι (observedPattern M ι c₀)) F = F c₀ := by
  classical
  let f := observedPattern M ι c₀
  let _ : Nonempty (Extension M ι f.1) := f.2
  calc
    Coupling.expect (fiberResamplingLaw M ι (observedPattern M ι c₀)) F =
        Coupling.expect (PMF.uniformOfFintype (Extension M ι f.1))
          (fun e => F e.1) := by
      apply (Coupling.expect_comp_of_map
        (PMF.uniformOfFintype (Extension M ι f.1))
        (fiberResamplingLaw M ι f) (fun e : Extension M ι f.1 => (e.1 : Coloring M))
        (by rfl) F).symm
    _ = 𝔼 e : Extension M ι f.1, F e.1 := expect_uniformOfFintype _
    _ = 𝔼 _e : Extension M ι f.1, F c₀ := by
      apply Finset.expect_congr rfl
      intro e _he
      apply hF
      exact Subtype.ext e.2
    _ = F c₀ := Fintype.expect_const _

/-- On one finite square-lattice colouring law the literal native cell has an
explicit global absolute bound. This is finite-range boundedness only; it is
not a uniform estimate over domains or cutoffs. -/
theorem nativeCumulativeCell_abs_le_sum_abs
    (S : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂S.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x : Lattice)
    (D : Finset Lattice) (hD : ExteriorConnected D) (a : Lattice) (ha : a ∉ D)
    [Nonempty (Coloring (squareLatticeModel D 0 1))]
    (c : Coloring (squareLatticeModel D 0 1)) :
    |cumulativeCellObservable S hfinite N σ U θ F x
        (nativeEnvironmentOfColoring D hD a ha c)| ≤
      ∑ d : Coloring (squareLatticeModel D 0 1),
        |cumulativeCellObservable S hfinite N σ U θ F x
          (nativeEnvironmentOfColoring D hD a ha d)| := by
  classical
  exact Finset.single_le_sum
    (fun d _hd => abs_nonneg (cumulativeCellObservable S hfinite N σ U θ F x
      (nativeEnvironmentOfColoring D hD a ha d))) (Finset.mem_univ c)

/-- **Conditional native-cell exterior factorization.** There is an observation
centre within distance one of the cell anchor such that, whenever the realized
adaptive exterior covers its enlarged colour box, the normalized conditional
product with any observable of the second actual square-lattice law is the
representative cell value times the second expectation. The exact fibre mass
and adaptive stopping hypothesis are retained. -/
theorem nativeCumulativeCell_normalized_conditional_exterior_mul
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
        (G : Coloring (squareLatticeModel E 0 1) → ℝ),
        (∀ y : Lattice,
          |y.1 - z.1| ≤ (((max U.m U.n + 1 + 2 ^ N + 1) + 1 : ℕ) : ℤ) →
          |y.2 - z.2| ≤ (((max U.m U.n + 1 + 2 ^ N + 1) + 1 : ℕ) : ℤ) →
          ∃ k : K, (ι (τ c₀) k : Lattice) = y) →
        (Coupling.expect
          (adaptiveExteriorIndependentCoupling
            (squareLatticeModel D 0 1) (squareLatticeModel E 0 1) ι τ
            (squareLatticeUniformLaw E (by decide : (0 : ZMod 3) ≠ 1)))
          (fun q => if adaptiveExteriorSummary ι τ q.1 =
              adaptiveExteriorSummary ι τ c₀ then
            cumulativeCellObservable S hfinite N σ U θ F x
                (nativeEnvironmentOfColoring D hD a ha q.1) * G q.2 else 0)) /
          ((Fintype.card (Extension (squareLatticeModel D 0 1) (ι (τ c₀))
              (restrict (ι (τ c₀)) c₀.1)) : ℝ) /
            (Fintype.card (Coloring (squareLatticeModel D 0 1)) : ℝ)) =
          cumulativeCellObservable S hfinite N σ U θ F x
              (nativeEnvironmentOfColoring D hD a ha c₀) *
            Coupling.expect (squareLatticeUniformLaw E
              (by decide : (0 : ZMod 3) ≠ 1)) G := by
  classical
  let _ : Nonempty (Coloring (squareLatticeModel E 0 1)) :=
    squareLatticeColoringNonempty E (by decide : (0 : ZMod 3) ≠ 1)
  obtain ⟨z, hz₁, hz₂, hlocal⟩ := exists_cumulativeCellObservable_nativeColorBox
    S hfinite N σ U θ F x D hD a ha
  refine ⟨z, hz₁, hz₂, ?_⟩
  intro c₀ G hcover
  have hF : ∀ c : Coloring (squareLatticeModel D 0 1),
      observedPattern (squareLatticeModel D 0 1) (ι (τ c₀)) c =
        observedPattern (squareLatticeModel D 0 1) (ι (τ c₀)) c₀ →
      cumulativeCellObservable S hfinite N σ U θ F x
          (nativeEnvironmentOfColoring D hD a ha c) =
        cumulativeCellObservable S hfinite N σ U θ F x
          (nativeEnvironmentOfColoring D hD a ha c₀) := by
    intro c hp
    have hr : restrict (ι (τ c₀)) c.1 = restrict (ι (τ c₀)) c₀.1 :=
      congrArg Subtype.val hp
    exact hlocal (ι (τ c₀)) c c₀ hcover hr
  have hm := adaptiveExteriorIndependentCoupling_normalized_conditional_expect
    (squareLatticeModel D 0 1) (squareLatticeModel E 0 1) ι τ hτ
    (squareLatticeUniformLaw E (by decide : (0 : ZMod 3) ≠ 1)) c₀
    (fun c => cumulativeCellObservable S hfinite N σ U θ F x
      (nativeEnvironmentOfColoring D hD a ha c)) G
  rw [expect_fiberResamplingLaw_eq_of_observed_eq (ι (τ c₀)) c₀ _ hF] at hm
  exact hm

/-- The same conditional native-cell identity with two disjoint finite sign
cylinders on the second colouring law. The sign action is explicit; disjointness
is used only for its two second-law sign factors, never to claim independence
between a cell and a region of one colouring. -/
theorem nativeCumulativeCell_normalized_conditional_exterior_mul_signCylinders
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
        (Coupling.expect
          (adaptiveExteriorIndependentCoupling
            (squareLatticeModel D 0 1) (squareLatticeModel E 0 1) ι τ
            (squareLatticeUniformLaw E (by decide : (0 : ZMod 3) ≠ 1)))
          (fun q => if adaptiveExteriorSummary ι τ q.1 =
              adaptiveExteriorSummary ι τ c₀ then
            cumulativeCellObservable S hfinite N σ U θ F x
                (nativeEnvironmentOfColoring D hD a ha q.1) *
              (g (restrictSigns s (signData.sign q.2)) *
                h (restrictSigns t (signData.sign q.2))) else 0)) /
          ((Fintype.card (Extension (squareLatticeModel D 0 1) (ι (τ c₀))
              (restrict (ι (τ c₀)) c₀.1)) : ℝ) /
            (Fintype.card (Coloring (squareLatticeModel D 0 1)) : ℝ)) =
          cumulativeCellObservable S hfinite N σ U θ F x
              (nativeEnvironmentOfColoring D hD a ha c₀) *
            ((𝔼 ε : J → Bool, g (restrictSigns s ε)) *
              (𝔼 ε : J → Bool, h (restrictSigns t ε))) := by
  classical
  let _ : Nonempty (Coloring (squareLatticeModel E 0 1)) :=
    squareLatticeColoringNonempty E (by decide : (0 : ZMod 3) ≠ 1)
  obtain ⟨z, hz₁, hz₂, hfactor⟩ :=
    nativeCumulativeCell_normalized_conditional_exterior_mul
      S hfinite N σ U θ F x D E hD a ha ι τ hτ
  refine ⟨z, hz₁, hz₂, ?_⟩
  intro c₀ hcover
  let G : Coloring (squareLatticeModel E 0 1) → ℝ := fun d =>
    g (restrictSigns s (signData.sign d)) * h (restrictSigns t (signData.sign d))
  have hsecond : Coupling.expect (squareLatticeUniformLaw E
      (by decide : (0 : ZMod 3) ≠ 1)) G =
      (𝔼 ε : J → Bool, g (restrictSigns s ε)) *
        (𝔼 ε : J → Bool, h (restrictSigns t ε)) := by
    rw [show squareLatticeUniformLaw E (by decide : (0 : ZMod 3) ≠ 1) =
      PMF.uniformOfFintype (Coloring (squareLatticeModel E 0 1)) from rfl,
      expect_uniformOfFintype]
    dsimp only [G]
    calc
      (𝔼 d : Coloring (squareLatticeModel E 0 1),
          g (restrictSigns s (signData.sign d)) * h (restrictSigns t (signData.sign d))) =
        (𝔼 d : Coloring (squareLatticeModel E 0 1), g (restrictSigns s (signData.sign d))) *
          (𝔼 d : Coloring (squareLatticeModel E 0 1), h (restrictSigns t (signData.sign d))) :=
        FiniteSignAction.expect_disjoint_sign_observable_mul signData hst g h
      _ = _ := congrArg₂ (· * ·)
        (expect_comp_sign signData (fun ε : J → Bool => g (restrictSigns s ε)))
        (expect_comp_sign signData (fun ε : J → Bool => h (restrictSigns t ε)))
  have hm := hfactor c₀ G hcover
  dsimp only [G] at hm hsecond
  rw [hsecond] at hm
  simpa only [mul_assoc] using hm

end

end SquareIce.RaySpinka.NativeExteriorCell
