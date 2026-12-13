import SquareIce.RaySpinka.Exploration.AdaptiveDomainMarkov

/-!
# Adaptive exterior independence for finite Ray--Spinka explorations

The fixed-region exterior coupling in `RaySpinkaFiniteExploration` does not
allow the revealed region itself to be random. This module uses the stopping
compatibility in `AdaptiveObservationRule` to make that region adaptive. An
initial colouring is sampled uniformly, its stopped exterior is revealed, its
extension fibre is resampled uniformly, and a second finite colouring is
sampled independently throughout.

The resulting pair has exactly the product of the original two laws. Its
adaptively selected exterior and stopping branch consequently factor against
every observable of the second colouring. A charged output also has a genuine
revealed predecessor on the same stopping branch and in the same extension
fibre. This is the initial exterior-independence step of Ray--Spinka Section
4.2, not the nested-loop construction, the radius estimates (4.7)--(4.8), an
all-region successful coupling, or a power-law mixing theorem.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

variable {V W H K : Type*} [Fintype V] [Fintype W] [Fintype K]

/-- The exterior information revealed by an adaptive observation rule. The
dependent pair records both the selected branch and the feasible pattern on
that branch; no unobserved interior information is included. -/
def adaptiveExteriorSummary {M : FiniteColoringModel V}
    (ι : H → K → V) (τ : Coloring M → H) (c : Coloring M) :
    Σ h : H, FeasiblePattern M (ι h) :=
  ⟨τ c, observedPattern M (ι (τ c)) c⟩

/-- Reveal an adaptively selected exterior, resample its extension fibre and
independently sample a second finite colouring. The hidden initial colouring
is integrated out with its exact uniform law. -/
noncomputable def adaptiveExteriorIndependentCoupling
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : H → K → V) (τ : Coloring M → H) [Nonempty (Coloring M)]
    (ν : PMF (Coloring N)) : PMF (Coloring M × Coloring N) :=
  (PMF.uniformOfFintype (Coloring M)).bind fun c₀ =>
    independentColoringCoupling
      (fiberResamplingLaw M (ι (τ c₀)) (observedPattern M (ι (τ c₀)) c₀)) ν

/-- Point masses of adaptive exterior exploration are exactly product masses.
Adaptive domain--Markov disintegration is what cancels the varying extension
fibre cardinalities. -/
theorem adaptiveExteriorIndependentCoupling_apply
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : H → K → V) (τ : Coloring M → H) [Nonempty (Coloring M)]
    (hτ : AdaptiveObservationRule ι τ) (ν : PMF (Coloring N))
    (c : Coloring M) (d : Coloring N) :
    adaptiveExteriorIndependentCoupling M N ι τ ν (c, d) =
      PMF.uniformOfFintype (Coloring M) c * ν d := by
  classical
  rw [adaptiveExteriorIndependentCoupling, PMF.bind_apply]
  calc
    (∑' c₀, PMF.uniformOfFintype (Coloring M) c₀ *
        independentColoringCoupling
          (fiberResamplingLaw M (ι (τ c₀)) (observedPattern M (ι (τ c₀)) c₀))
          ν (c, d)) =
        ∑' c₀, (PMF.uniformOfFintype (Coloring M) c₀ *
          fiberResamplingLaw M (ι (τ c₀)) (observedPattern M (ι (τ c₀)) c₀) c) *
            ν d := by
      apply tsum_congr
      intro c₀
      rw [independentColoringCoupling_apply, mul_assoc]
    _ = (∑' c₀, PMF.uniformOfFintype (Coloring M) c₀ *
          fiberResamplingLaw M (ι (τ c₀)) (observedPattern M (ι (τ c₀)) c₀) c) *
            ν d := ENNReal.tsum_mul_right
    _ = adaptiveExplorationResamplingLaw M ι τ c * ν d := rfl
    _ = PMF.uniformOfFintype (Coloring M) c * ν d := by
      rw [adaptiveExplorationResamplingLaw_eq_uniform M ι τ hτ]

/-- The adaptive reveal-and-resample pair is exactly independent with its two
original marginals. This is stronger than, and implies, independence of the
revealed exterior from the second colouring. -/
theorem adaptiveExteriorIndependentCoupling_eq_independent
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : H → K → V) (τ : Coloring M → H) [Nonempty (Coloring M)]
    (hτ : AdaptiveObservationRule ι τ) (ν : PMF (Coloring N)) :
    adaptiveExteriorIndependentCoupling M N ι τ ν =
      independentColoringCoupling (PMF.uniformOfFintype (Coloring M)) ν := by
  classical
  apply PMF.ext
  rintro ⟨c, d⟩
  rw [adaptiveExteriorIndependentCoupling_apply M N ι τ hτ,
    independentColoringCoupling_apply]

/-- Every charged output comes from an actual predecessor whose stopped
exterior was revealed. Fibre membership fixes that exterior, and stopping
compatibility then identifies the predecessor's branch with the output's
branch. -/
theorem exists_revealedPredecessor_of_mem_support_adaptiveExteriorIndependentCoupling
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : H → K → V) (τ : Coloring M → H) [Nonempty (Coloring M)]
    (hτ : AdaptiveObservationRule ι τ) (ν : PMF (Coloring N))
    {c : Coloring M} {d : Coloring N}
    (hp : (c, d) ∈ (adaptiveExteriorIndependentCoupling M N ι τ ν).support) :
    ∃ c₀ : Coloring M,
      observedPattern M (ι (τ c₀)) c = observedPattern M (ι (τ c₀)) c₀ ∧
        τ c = τ c₀ := by
  classical
  rw [adaptiveExteriorIndependentCoupling, PMF.mem_support_bind_iff] at hp
  obtain ⟨c₀, _hc₀, hp⟩ := hp
  have hc : c ∈ (fiberResamplingLaw M (ι (τ c₀))
      (observedPattern M (ι (τ c₀)) c₀)).support :=
    (mem_support_independentColoringCoupling hp).1
  have hpattern : observedPattern M (ι (τ c₀)) c =
      observedPattern M (ι (τ c₀)) c₀ :=
    observedPattern_eq_of_mem_support_fiberResamplingLaw M (ι (τ c₀))
      (observedPattern M (ι (τ c₀)) c₀) hc
  have hrestrict : restrict (ι (τ c₀)) c.1 = restrict (ι (τ c₀)) c₀.1 :=
    congrArg Subtype.val hpattern
  exact ⟨c₀, hpattern, (hτ c₀ c hrestrict.symm).symm⟩

/-- The selected branch and revealed feasible pattern are independent of every
observable of the second colouring. The factorization is over the actual
post-exploration pair law, not over an auxiliary array of independent signs. -/
theorem adaptiveExteriorIndependentCoupling_expect_summary_mul
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : H → K → V) (τ : Coloring M → H) [Nonempty (Coloring M)]
    (hτ : AdaptiveObservationRule ι τ) (ν : PMF (Coloring N))
    (G : (Σ h : H, FeasiblePattern M (ι h)) → ℝ)
    (F : Coloring N → ℝ) :
    Coupling.expect (adaptiveExteriorIndependentCoupling M N ι τ ν)
        (fun z => G (adaptiveExteriorSummary ι τ z.1) * F z.2) =
      Coupling.expect (PMF.uniformOfFintype (Coloring M))
        (fun c => G (adaptiveExteriorSummary ι τ c)) * Coupling.expect ν F := by
  rw [adaptiveExteriorIndependentCoupling_eq_independent M N ι τ hτ]
  exact independentColoringCoupling_expect_mul
    (PMF.uniformOfFintype (Coloring M)) ν
      (fun c => G (adaptiveExteriorSummary ι τ c)) F

/-- The corresponding coupling between two literal finite square-lattice
uniform proper-colouring laws, with possibly different domains and alternating
internal boundary colours. -/
noncomputable def squareLatticePairAdaptiveExplorationCoupling
    (D E : Finset (ℤ × ℤ)) {i j i' j' : ZMod 3}
    (hij : i ≠ j) (hi'j' : i' ≠ j') (ι : H → K → D)
    (τ : Coloring (squareLatticeModel D i j) → H) :
    PMF (Coloring (squareLatticeModel D i j) ×
      Coloring (squareLatticeModel E i' j')) := by
  letI : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  exact adaptiveExteriorIndependentCoupling (squareLatticeModel D i j)
    (squareLatticeModel E i' j') ι τ (squareLatticeUniformLaw E hi'j')

/-- The adaptive coupling of the two actual finite-domain laws has exactly the
product form of Ray--Spinka's first, independently explored step. -/
theorem squareLatticePairAdaptiveExplorationCoupling_eq_independent
    (D E : Finset (ℤ × ℤ)) {i j i' j' : ZMod 3}
    (hij : i ≠ j) (hi'j' : i' ≠ j') (ι : H → K → D)
    (τ : Coloring (squareLatticeModel D i j) → H)
    (hτ : AdaptiveObservationRule ι τ) :
    squareLatticePairAdaptiveExplorationCoupling D E hij hi'j' ι τ =
      independentColoringCoupling (squareLatticeUniformLaw D hij)
        (squareLatticeUniformLaw E hi'j') := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  exact adaptiveExteriorIndependentCoupling_eq_independent
    (squareLatticeModel D i j) (squareLatticeModel E i' j') ι τ hτ
      (squareLatticeUniformLaw E hi'j')

/-- Actual-law cross-factorization for the adaptively revealed exterior. -/
theorem squareLatticePairAdaptiveExplorationCoupling_expect_summary_mul
    (D E : Finset (ℤ × ℤ)) {i j i' j' : ZMod 3}
    (hij : i ≠ j) (hi'j' : i' ≠ j') (ι : H → K → D)
    (τ : Coloring (squareLatticeModel D i j) → H)
    (hτ : AdaptiveObservationRule ι τ)
    (G : (Σ h : H, FeasiblePattern (squareLatticeModel D i j) (ι h)) → ℝ)
    (F : Coloring (squareLatticeModel E i' j') → ℝ) :
    Coupling.expect (squareLatticePairAdaptiveExplorationCoupling
        D E hij hi'j' ι τ)
        (fun z => G (adaptiveExteriorSummary ι τ z.1) * F z.2) =
      Coupling.expect (squareLatticeUniformLaw D hij)
        (fun c => G (adaptiveExteriorSummary ι τ c)) *
          Coupling.expect (squareLatticeUniformLaw E hi'j') F := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  exact adaptiveExteriorIndependentCoupling_expect_summary_mul
    (squareLatticeModel D i j) (squareLatticeModel E i' j') ι τ hτ
      (squareLatticeUniformLaw E hi'j') G F

end

end SquareIce.RaySpinka
