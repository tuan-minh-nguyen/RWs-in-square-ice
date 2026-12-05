import SquareIce.Probability.RaySpinkaFiniteNativeLawBridge
import SquareIce.Probability.RaySpinkaSourceProcessFinalLaw

set_option warningAsError true
open scoped ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.SecondLargeDomain.Client
open SquareIce.RaySpinka.WholeInteriorLimit
open SquareIce.TorusLimit.M7
noncomputable section

/-- Every vertex of the smaller source domain and every nearest neighbour
belongs to the larger domain. The larger internal boundary is then disjoint
from the smaller domain. -/
def StrictColoringDomainInclusion (D E : Finset Lattice) : Prop :=
  D ⊆ E ∧ ∀ z ∈ D, ∀ w, ColoringAdjacent z w → w ∈ E

theorem boundary_not_mem_of_strictColoringDomainInclusion
    {D E : Finset Lattice} (h : StrictColoringDomainInclusion D E)
    (z : E) (hz : z ∈ internalBoundary E) : z.1 ∉ D := by
  intro hD
  rcases (mem_internalBoundary z).mp hz with he | hn | hw | hs
  · exact he (h.2 z.1 hD (east z.1) (Or.inl rfl))
  · exact hn (h.2 z.1 hD (north z.1) (Or.inr (Or.inr (Or.inl rfl))))
  · have hwest : ColoringAdjacent z.1 (west z.1) :=
      Or.inr (Or.inl (by simp [east, west]))
    exact hw (h.2 z.1 hD (west z.1) hwest)
  · have hsouth : ColoringAdjacent z.1 (south z.1) :=
      Or.inr (Or.inr (Or.inr (by simp [north, south])))
    exact hs (h.2 z.1 hD (south z.1) hsouth)

/-- A small-domain colouring is extended by the actual alternating boundary
values, then restricted to the larger domain. -/
def embedNestedColoring {D E : Finset Lattice}
    (h : StrictColoringDomainInclusion D E)
    (c : Coloring (squareLatticeModel D 0 1)) :
    Coloring (squareLatticeModel E 0 1) := by
  refine ⟨fun z => extendColor D c z.1, ?_, ?_⟩
  · intro z w hzw
    exact (isProperColoring_iff_adjacent _).mp (extendColor_proper D c) _ _ hzw
  · intro z hz
    change extendColor D c z.1 = alternatingColor 0 1 z.1
    have hnot := boundary_not_mem_of_strictColoringDomainInclusion h z hz
    simp [extendColor, hnot]

/-- The comparison into the larger finite sample space preserves the small
colouring everywhere after padding, not merely on the observation region. -/
theorem extendColor_embedNestedColoring {D E : Finset Lattice}
    (h : StrictColoringDomainInclusion D E)
    (c : Coloring (squareLatticeModel D 0 1)) :
    extendColor E (embedNestedColoring h c) = extendColor D c := by
  funext z
  by_cases hz : z ∈ E
  · simp only [extendColor, dif_pos hz, embedNestedColoring]
  · have hzD : z ∉ D := fun hD => hz (h.1 hD)
    simp only [extendColor, dif_neg hz, dif_neg hzD]

/-- The first marginal used in the resampler is the exact finite source
uniform law, after the actual proper-colouring extension. -/
theorem raw_uniformColoringProbability_eq
    (D : Finset Lattice)
    [MeasurableSpace (Coloring (squareLatticeModel D 0 1))]
    [MeasurableSingletonClass (Coloring (squareLatticeModel D 0 1))] :
    (pmfProbabilityMeasure (squareLatticeUniformLaw D
      (by decide : (0 : ZMod 3) ≠ 1))).map
      (measurable_of_finite (extendColor D)).aemeasurable =
      (extendedColoringProbability D).map measurable_subtype_coe.aemeasurable := by
  have hp : extendedColoringProbability D =
      pmfProbabilityMeasure (extendedColoringLaw D) := rfl
  rw [hp, ← pmfProbabilityMeasure_map _ _ measurable_subtype_coe,
    ← pmfProbabilityMeasure_map _ _ (measurable_of_finite (extendColor D)),
    extendedColoringLaw, PMF.map_comp]
  rfl

/-- Apply the finite-history resampling theorem using the actual two finite
colouring spaces. The source marginal, rather than a freely chosen padded law,
is used for convergence. The failure premise is to be supplied by the
protected source-process theorem, not by a coordinatewise estimate. -/
theorem nonempty_properInteriorExteriorCoupling_of_actualFiniteHistory
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
    (D : ℕ → Finset Lattice) (E : Finset Lattice)
    [∀ n, MeasurableSpace (Coloring (squareLatticeModel (D n) 0 1))]
    [∀ n, MeasurableSingletonClass (Coloring (squareLatticeModel (D n) 0 1))]
    [∀ n, Nonempty (Coloring (squareLatticeModel (D n) 0 1))]
    (hDE : ∀ n, StrictColoringDomainInclusion E (D n))
    (law : ∀ n, PMF (Ω n))
    (f : ∀ n, Ω n → Coloring (squareLatticeModel (D n) 0 1))
    (g : ∀ n, Ω n → Coloring (squareLatticeModel E 0 1))
    (hf : ∀ n, (law n).map (f n) = squareLatticeUniformLaw (D n)
      (by decide : (0 : ZMod 3) ≠ 1))
    (μ : ProbabilityMeasure ProperColoring) (C : Set Lattice)
    (I : Finset Lattice) (ε : ℝ)
    (hμ : Tendsto (fun n => extendedColoringProbability (D n)) atTop (𝓝 μ))
    (hD : ∀ z : Lattice, ∀ᶠ n in atTop, z ∈ D n)
    (hind : ∀ n (u : (↥((D n : Set Lattice) \ C) → ZMod 3) → ℝ)
        (w : Coloring (squareLatticeModel E 0 1) → ℝ),
      Coupling.expect (law n) (fun ω => u (fun z => extendColor (D n) (f n ω) z.1) *
        w (g n ω)) =
        Coupling.expect (law n) (fun ω => u (fun z => extendColor (D n) (f n ω) z.1)) *
        Coupling.expect (law n) (fun ω => w (g n ω)))
    (hbound : ∀ᶠ n in atTop, (law n).toMeasure.real {ω |
      (extendColor (D n) (f n ω), extendColor E (g n ω)) ∈ interiorDisagreement I} ≤ ε) :
    Nonempty (ProperInteriorExteriorCoupling μ (Set.univ \ C) I (2 * ε)) := by
  let pad := fun n => extendColor (D n)
  let cmp := fun n => embedNestedColoring (hDE n)
  have hpad : ∀ n, Measurable (pad n) := fun n => measurable_of_finite _
  apply nonempty_properInteriorExteriorCoupling_of_finalHistoryLaws
    law f g pad hpad cmp μ (fun n => (D n : Set Lattice)) C I ε
  · have hraw : ∀ n,
        (pmfProbabilityMeasure ((law n).map (f n))).map (hpad n).aemeasurable =
        (extendedColoringProbability (D n)).map measurable_subtype_coe.aemeasurable := by
      intro n
      rw [hf n]
      exact raw_uniformColoringProbability_eq (D n)
    simp_rw [hraw]
    exact (ProbabilityMeasure.continuous_map
      (continuous_subtype_val : Continuous (Subtype.val : ProperColoring →
        Lattice → ZMod 3))).tendsto μ |>.comp hμ
  · exact hD
  · exact hind
  · intro n
    exact (measurable_of_finite (fun ω : Ω n =>
      (pad n (f n ω), pad n (cmp n (g n ω)))))
      (isClopen_interiorDisagreement I).1.measurableSet
  · filter_upwards [hbound] with n hn
    simpa only [pad, cmp, extendColor_embedNestedColoring] using hn

end
end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
