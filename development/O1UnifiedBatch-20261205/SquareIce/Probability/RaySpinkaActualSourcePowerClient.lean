import SquareIce.Probability.RaySpinkaActualInitialDomains
import SquareIce.Probability.RaySpinkaMeasuredHistoryLaw
import SquareIce.Probability.RaySpinkaSourceProcessPower

set_option warningAsError true
set_option maxHeartbeats 1600000

/-! Application of the conditional decrement and success assertions of
Ray--Spinka, Section 4.2, to the actual finite domains. The complete
observation failure bound is a conclusion, not an additional input. -/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.ProtectedIteration.ProcessInputs
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.WholeInteriorLimit
open SquareIce.TorusLimit.M7
open LoopGeometry

noncomputable section

/-- The finite strictly enclosed set, excluding the initial circuit. -/
def strictInitialDomain (G : LoopGeometry (0 : Lattice)) : Finset Lattice :=
  G.enclosed.filter fun z => z ∉ G.circuit

/-- The large-aspect-ratio application, with constants independent of r,t.
The remaining source assertions concern the original exploration law,
not a law on its finite outputs or the desired whole-region estimate. -/
theorem nonempty_properInteriorExteriorCoupling_of_actual_source_process
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, StandardBorelSpace (Ω n)]
    (r t C₀ : ℕ) (hr : 1 ≤ r) (hC₀ : 1 ≤ C₀)
    (ht : 128*(C₀*r) ≤ t)
    [∀ n, MeasurableSpace (Coloring
      (squareLatticeModel (sourceLargeDiamond t n).enclosed 0 1))]
    [∀ n, MeasurableSingletonClass (Coloring
      (squareLatticeModel (sourceLargeDiamond t n).enclosed 0 1))]
    [∀ n, Nonempty (Coloring
      (squareLatticeModel (sourceLargeDiamond t n).enclosed 0 1))]
    [MeasurableSpace (Coloring (squareLatticeModel (sourceSmallDiamond t).enclosed 0 1))]
    [MeasurableSingletonClass (Coloring (squareLatticeModel (sourceSmallDiamond t).enclosed 0 1))]
    (ν : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)]
    (f : ∀ n, Ω n → Coloring (squareLatticeModel (sourceLargeDiamond t n).enclosed 0 1))
    (g : ∀ n, Ω n → Coloring (squareLatticeModel (sourceSmallDiamond t).enclosed 0 1))
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hfLaw : ∀ n, Measure.map (f n) (ν n) =
      (squareLatticeUniformLaw (sourceLargeDiamond t n).enclosed
        (by decide : (0 : ZMod 3) ≠ 1)).toMeasure)
    (μ : ProbabilityMeasure ProperColoring) (S : Set Lattice)
    (I : Finset Lattice) (hI : I ⊆ vertexBox 0 (r+1))
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond t n).enclosed) atTop (𝓝 μ))
    (hind : ∀ n, IndepFun (fun ω (z : ↥(((sourceLargeDiamond t n).enclosed :
      Set Lattice) \ S)) => extendColor (sourceLargeDiamond t n).enclosed (f n ω) z.1)
      (g n) (ν n))
    (ℱ : ∀ n, Filtration ℕ (inferInstance : MeasurableSpace (Ω n)))
    (prime : ∀ n, ℕ → Ω n → Option (Finset Lattice))
    (success : ∀ n, ℕ → Ω n → Prop)
    (hinit : ∀ n ω, prime n 0 ω = some (strictInitialDomain (sourceSmallDiamond t)))
    (hmono : ∀ n i ω, sourceScale 0 (prime n (i+1) ω) ≤ sourceScale 0 (prime n i ω))
    (hcommon : ∀ n i ω D, success n i ω → prime n i ω = some D →
      ∀ z ∈ D, extendColor (sourceLargeDiamond t n).enclosed (f n ω) z =
        extendColor (sourceSmallDiamond t).enclosed (g n ω) z)
    (hΔ : ∀ n i, StronglyMeasurable[ℱ n (i+1)]
      (fun ω => (sourceLoss 0 (prime n) i ω : ℝ)))
    (C c theta b epsilon : ℝ)
    (hC : 1 ≤ C) (hc : 0 < c) (hθ : 0 < theta) (hθc : theta < c/4)
    (hb0 : 0 < b) (hb1 : b < 1) (hepsilon : 0 < epsilon)
    (hepsM : epsilon * Real.log (1+(2*C*Real.exp c)*theta/(c/4-theta)) ≤ theta/2)
    (hsource : ∀ n i, ∀ᵐ ω ∂((ν n).trim ((ℱ n).le i)), ∀ u : ℕ,
      (condExpKernel (mΩ := inferInstance) (ν n) (ℱ n i) ω).real
        {ω' | 2*u+1 ≤ sourceLoss 0 (prime n) i ω'} ≤ C * Real.exp (-c*u))
    (hsuccessMeasurable : ∀ n k j, j ≤ k → MeasurableSet[ℱ n k] {ω | success n j ω})
    (hgateMeasurable : ∀ n k j, j ≤ k →
      MeasurableSet[ℱ n k] {ω | DyadicScaleGate 0 C₀ (r+1) (prime n j ω)})
    (hstop : ∀ n j, ∀ᵐ ω ∂((ν n).restrict
        (protectedNonSuccessEvent 0 (prime n) (success n) C₀ (r+1) (2*j))),
      b ≤ (condExpKernel (mΩ := inferInstance) (ν n) (ℱ n (2*j)) ω).real
        {ω' | protectedTau (success n) (2*(j+1)) ω' ≤ 2*(j+1)}) :
    Nonempty (ProperInteriorExteriorCoupling μ (Set.univ \ S) I
      (2*(protectedPowerConstant theta b epsilon
        (Real.log (128*(C₀ : ℝ))/Real.log 2) *
        ((r : ℝ)/t)^protectedPowerAlpha theta b epsilon))) := by
  obtain ⟨q,L,hq,hbox,htop⟩ := exists_actualInitialScale C₀ r t hC₀ hr ht
  have ha : r ≤ C₀*r := by simpa using Nat.mul_le_mul_right r hC₀
  have hrt : r ≤ t := by omega
  have hstrict : vertexBox 0 (2^(q+L)) ⊆ strictInitialDomain (sourceSmallDiamond t) := by
    intro z hz
    exact Finset.mem_filter.mpr (hbox z hz)
  let K := Real.log (128*(C₀ : ℝ))/Real.log 2
  have hscale : -Real.log ((r : ℝ)/t)/Real.log 2 ≤ (L : ℝ)+K :=
    sourceScale_log_ratio hC₀ hr (hr.trans hrt) htop
  apply nonempty_properInteriorExteriorCoupling_of_measuredActualHistories
    (fun n => (sourceLargeDiamond t n).enclosed) (sourceSmallDiamond t).enclosed
    (fun n => (sourceLargeDiamond_admissible t n).2.2.2.2)
    ν f g hf hg hfLaw μ S I _ hμ (sourceLargeDiamond_exhausts t) hind
  filter_upwards [] with n
  exact measureReal_finalDisagreement_le_power_of_cited_source
    (μ := ν n) (ℱ := ℱ n) (v := 0) (prime := prime n) (success := success n)
    (colors := fun ω => (extendColor (sourceLargeDiamond t n).enclosed (f n ω),
      extendColor (sourceSmallDiamond t).enclosed (g n ω)))
    (q := q) (L := L) (rObs := r) (t := t) (ell := (L : ℝ)) (K := K)
    hI (hcommon n) (hmono n)
    (fun ω => ⟨strictInitialDomain (sourceSmallDiamond t), hinit n ω, hstrict⟩)
    hq le_rfl (hΔ n) hC hc hθ hθc (hsource n)
    (hsuccessMeasurable n) (hgateMeasurable n) (hstop n)
    hC₀ (by omega) hrt hb0 hb1 hepsilon hepsM (by positivity) hscale

end
end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
