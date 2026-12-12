import SquareIce.RaySpinka.Exploration.FiniteExploration

/-!
# Adaptive finite-exploration domain Markov resampling

The fixed-region theorem `explorationResamplingLaw_eq_uniform` is extended to
an arbitrary family of observation regions. A stopping rule chooses a region using
only the pattern revealed on that region. Resampling uniformly in the selected
extension fibre then preserves the original uniform colouring law exactly.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

variable {V H K : Type*} [Fintype V] [Fintype K]

/-- A finite adaptive observation rule: its selected history is determined by
its own revealed pattern. This is the finite stopping-time compatibility
condition for the regions `ι`. -/
def AdaptiveObservationRule {M : FiniteColoringModel V}
    (ι : H → K → V) (τ : Coloring M → H) : Prop :=
  ∀ c d : Coloring M,
    restrict (ι (τ c)) c.1 = restrict (ι (τ c)) d.1 → τ c = τ d

/-- Reveal the pattern on the adaptively selected region, then resample its
uniform boundary-compatible extension fibre. -/
noncomputable def adaptiveExplorationResamplingLaw (M : FiniteColoringModel V)
    (ι : H → K → V) (τ : Coloring M → H) [Nonempty (Coloring M)] :
    PMF (Coloring M) :=
  (PMF.uniformOfFintype (Coloring M)).bind fun c =>
    fiberResamplingLaw M (ι (τ c)) (observedPattern M (ι (τ c)) c)

/-- Exact point mass of one fixed-region resampling kernel. Off its own
extension fibre the mass is zero; on the fibre it is the reciprocal fibre
cardinality. -/
theorem fiberResamplingLaw_apply_observed_of
    (M : FiniteColoringModel V) (ι : K → V) (c d : Coloring M) :
    fiberResamplingLaw M (ι) (observedPattern M ι c) d =
      if observedPattern M ι d = observedPattern M ι c then
        (Fintype.card (Extension M ι (restrict ι d.1)) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  split_ifs with h
  · rw [← h]
    exact fiberResamplingLaw_apply_observed M ι d
  · by_contra hn
    have hd : d ∈ (fiberResamplingLaw M ι (observedPattern M ι c)).support := hn
    exact h (observedPattern_eq_of_mem_support_fiberResamplingLaw M ι
      (observedPattern M ι c) hd)

/-- The fibre selected by the second colouring is exactly the set of first
colourings which charge it under adaptive resampling. -/
theorem adaptiveExplorationResamplingLaw_summand
    (M : FiniteColoringModel V) (ι : H → K → V) (τ : Coloring M → H)
    (hτ : AdaptiveObservationRule ι τ) (c d : Coloring M) :
    fiberResamplingLaw M (ι (τ c)) (observedPattern M (ι (τ c)) c) d =
      if restrict (ι (τ d)) c.1 = restrict (ι (τ d)) d.1 then
        (Fintype.card (Extension M (ι (τ d)) (restrict (ι (τ d)) d.1)) : ℝ≥0∞)⁻¹
      else 0 := by
  classical
  split_ifs with hcd
  · have hbranch : τ d = τ c := hτ d c hcd.symm
    have hp : observedPattern M (ι (τ c)) d = observedPattern M (ι (τ c)) c := by
      apply Subtype.ext
      change restrict (ι (τ c)) d.1 = restrict (ι (τ c)) c.1
      rw [← hbranch]
      exact hcd.symm
    rw [fiberResamplingLaw_apply_observed_of, if_pos hp, ← hbranch]
  · by_contra hn
    have hd : d ∈ (fiberResamplingLaw M (ι (τ c))
        (observedPattern M (ι (τ c)) c)).support := hn
    have hp := observedPattern_eq_of_mem_support_fiberResamplingLaw M (ι (τ c))
      (observedPattern M (ι (τ c)) c) hd
    have hreg : restrict (ι (τ c)) c.1 = restrict (ι (τ c)) d.1 :=
      congrArg Subtype.val hp.symm
    have hbranch : τ c = τ d := hτ c d hreg
    apply hcd
    rw [← hbranch]
    exact hreg

/-- **Adaptive domain-Markov disintegration.** A pattern-determined finite
stopping rule followed by uniform extension-fibre resampling preserves the
uniform colouring law, with no residual mixture or error term. -/
theorem adaptiveExplorationResamplingLaw_eq_uniform
    (M : FiniteColoringModel V) (ι : H → K → V) (τ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ : AdaptiveObservationRule ι τ) :
    adaptiveExplorationResamplingLaw M ι τ = PMF.uniformOfFintype (Coloring M) := by
  classical
  apply PMF.ext
  intro d
  rw [adaptiveExplorationResamplingLaw, PMF.bind_apply]
  rw [tsum_fintype]
  simp_rw [adaptiveExplorationResamplingLaw_summand M ι τ hτ]
  simp_rw [PMF.uniformOfFintype_apply]
  let E := Fintype.card (Extension M (ι (τ d)) (restrict (ι (τ d)) d.1))
  have hcard : (Finset.univ.filter fun c : Coloring M =>
        restrict (ι (τ d)) c.1 = restrict (ι (τ d)) d.1).card = E := by
    dsimp [E]
    rw [← Fintype.card_subtype]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun c => Iff.rfl)
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard]
  have hEpos : 0 < E := by
    dsimp [E]
    exact Fintype.card_pos_iff.mpr ⟨⟨d, rfl⟩⟩
  have hE0 : (E : ℝ≥0∞) ≠ 0 := by exact_mod_cast hEpos.ne'
  have hEtop : (E : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top E
  calc
    (E : ℝ≥0∞) * ((Fintype.card (Coloring M) : ℝ≥0∞)⁻¹ * (E : ℝ≥0∞)⁻¹) =
        (Fintype.card (Coloring M) : ℝ≥0∞)⁻¹ * ((E : ℝ≥0∞) * (E : ℝ≥0∞)⁻¹) := by
      ac_rfl
    _ = (Fintype.card (Coloring M) : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.mul_inv_cancel hE0 hEtop, mul_one]

/-- Adaptive reveal-and-resample law for the literal finite square-lattice
model (whose vertices are the subtype `D`). -/
noncomputable def squareLatticeAdaptiveExplorationResamplingLaw
    (D : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    (ι : H → K → D) (τ : Coloring (squareLatticeModel D i j) → H) :
    PMF (Coloring (squareLatticeModel D i j)) := by
  letI : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  exact adaptiveExplorationResamplingLaw (squareLatticeModel D i j) ι τ

/-- The literal finite square-lattice uniform law is preserved by adaptive
exploration and uniform resampling in the selected extension fibre. -/
theorem squareLatticeAdaptiveExplorationResampling
    (D : Finset (ℤ × ℤ)) {i j : ZMod 3} (hij : i ≠ j)
    (ι : H → K → D) (τ : Coloring (squareLatticeModel D i j) → H)
    (hτ : AdaptiveObservationRule ι τ) :
    squareLatticeAdaptiveExplorationResamplingLaw D hij ι τ =
      squareLatticeUniformLaw D hij := by
  let _ : Nonempty (Coloring (squareLatticeModel D i j)) :=
    squareLatticeColoringNonempty D hij
  exact adaptiveExplorationResamplingLaw_eq_uniform
    (squareLatticeModel D i j) ι τ hτ

end SquareIce.RaySpinka
