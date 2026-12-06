import SquareIce.TorusLimit.O1EvenTorusLawAdapter
import SquareIce.Components.O1WholeSpaceOrientedSourceInput
import SquareIce.TorusLimit.BalancedPlaneE1Client
import SquareIce.Components.BoxedComponentFlip

set_option warningAsError true

/-! Exact conditional clients for the two small law/source adapters.  These
are not model inhabitants: every raw limit, uniqueness, source map, height and
oriented probability premise remains visible in the client signatures. -/

open scoped ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.E1.BalancedPlaneLimit.Client

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.M7

noncomputable section

/-- Raw-even, balanced and both-zero-winding convergence all use the literal
supplied law. -/
theorem evenTorusLimit_commonLaw_client
    (π : ProbabilityMeasure Environment)
    (hπ : Tendsto evenTorusProbability atTop (𝓝 π))
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    (of_evenTorusLimit π hπ U).law = π ∧
      Tendsto balancedProbability atTop (𝓝 (of_evenTorusLimit π hπ U).law) ∧
      Tendsto zeroWindingProbability atTop (𝓝 (of_evenTorusLimit π hπ U).law) := by
  exact ⟨of_evenTorusLimit_law π hπ U,
    (of_evenTorusLimit π hπ U).balanced_tendsto,
    of_evenTorusLimit_zeroWinding π hπ U⟩

/-- A non-symmetric real observable rules out a merely formal marginal test. -/
theorem evenTorusLimit_nonSymmetricArrow_client
    (π : ProbabilityMeasure Environment)
    (hπ : Tendsto evenTorusProbability atTop (𝓝 π))
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    (∫ ω, (if arrow 0 ω (3, -2) = 1 then (7 : ℝ) else -3)
      ∂(of_evenTorusLimit π hπ U).model.π) = 2 :=
  SquareIce.TorusLimit.E1.Client.nonSymmetricArrow_observable
    (of_evenTorusLimit π hπ U)

example : OddFace (1, 0) := by norm_num [OddFace, Int.odd_iff]

open scoped Classical in
/-- The raw limit used by the adapter also supplies the actual bounded native
component flip, not a source spin-flip surrogate. -/
theorem evenTorusLimit_nativeFlip_client
    (π : ProbabilityMeasure Environment)
    (hπ : Tendsto evenTorusProbability atTop (𝓝 π))
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (seed : Lattice) (hseed : OddFace seed) :
    MeasurePreserving (fun ω : Environment =>
      if hC : (complementComponent (normalizedHeight ω) seed).Finite then
        environmentComponentFlip ω hseed hC else ω)
      ((of_evenTorusLimit π hπ U).law : Measure Environment)
      (of_evenTorusLimit π hπ U).law := by
  simpa only [of_evenTorusLimit_law] using
    SquareIce.Components.measurePreserving_componentFlip_of_evenTorusLimit
      hπ seed hseed

end

end SquareIce.TorusLimit.E1.BalancedPlaneLimit.Client

namespace SquareIce.UnpinnedDKKLM.Client

open Components InfiniteVolume OrderedRectangleCrossings

noncomputable section

/-- Instantiate the direct constructor and consume all four fields at `m = 1`
and, for the arms, the valid real annulus `r = 4`, `R = 8`.  In particular this
client uses both orientations and does not take zero counts. -/
theorem wholeSpaceOriented_source_client
    {Ω : Type*} [MeasurableSpace Ω] (D : StationaryModel) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (arrows : Ω → Environment)
    (height : Ω → Lattice → ℤ)
    (harrows : AEMeasurable arrows μ) (hmap : Measure.map arrows μ = D.π)
    (hrep : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (cLin : ℝ) (hcLin : 0 < cLin) (hcLin1 : cLin < 1)
    (cArm : ℝ) (hcArm : 0 < cArm)
    (hrect : ∀ (x : Lattice) (t : ℝ) (d : Fin 4) (m : ℕ) (sign : ℤ),
      sign = 1 ∨ sign = -1 → 32 ≤ t →
        (μ[|Set.univ])
          {s | HasOrderedCrossings (height s) x (crossingN t) d sign (2*m)} ≤
          ENNReal.ofReal ((1 - cLin ^ (48 : ℝ)) ^ m))
    (harm : ∀ (x : ℝ × ℝ) (R r : ℝ) (m : ℕ) (s t : ℤ),
      ((s = 1 ∧ t = -1) ∨ (s = -1 ∧ t = 1)) →
      4 ≤ r → r ≤ R / 2 → ∀ hshift : r + 1 ≤ R - 1,
        (μ[|Set.univ])
          {u | m ≤ continuousSignedK (height u) x r R hshift s t} ≤
          ENNReal.ofReal ((r / R) ^ (cArm * (m : ℝ)^2))) :
    ∃ S : SourceInput D μ arrows height,
      Measure.map arrows μ = D.π ∧ S.beta = cArm ∧ S.q = logLinearQ cLin ∧
      μ {s | HasOrderedCrossings (height s) 0 (crossingN 32) 0 1 (2*1)} ≤
        ENNReal.ofReal ((logLinearQ cLin)^1) ∧
      μ {s | HasOrderedCrossings (height s) 0 (crossingN 32) 0 (-1) (2*1)} ≤
        ENNReal.ofReal ((logLinearQ cLin)^1) ∧
      μ {u | 1 ≤ continuousSignedK (height u) (0 : ℝ × ℝ) 4 8 (by norm_num) 1 (-1)} ≤
        ENNReal.ofReal (Real.rpow (4 / 8) (cArm * (1 : ℝ)^2)) ∧
      μ {u | 1 ≤ continuousSignedK (height u) (0 : ℝ × ℝ) 4 8 (by norm_num) (-1) 1} ≤
        ENNReal.ofReal (Real.rpow (4 / 8) (cArm * (1 : ℝ)^2)) := by
  let S := SourceInput.ofWholeSpaceOrientedDKKLM D μ arrows height
    harrows hmap hrep cLin hcLin hcLin1 cArm hcArm hrect harm
  have hSbeta : S.beta = cArm := rfl
  refine ⟨S, hmap, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact S.rectangle_plus 0 32 0 1 (by norm_num)
  · exact S.rectangle_minus 0 32 0 1 (by norm_num)
  · simpa only [hSbeta, Nat.cast_one] using
      S.arm_plus (0 : ℝ × ℝ) 8 4 1 (by norm_num) (by norm_num) (by norm_num)
  · simpa only [hSbeta, Nat.cast_one] using
      S.arm_minus (0 : ℝ × ℝ) 8 4 1 (by norm_num) (by norm_num) (by norm_num)

end

end SquareIce.UnpinnedDKKLM.Client
