import SquareIce.Probability.RaySpinkaProtectedNativeReturn
import SquareIce.Probability.RaySpinkaUnconditionedReturnEmptyFibres

set_option warningAsError true

/-!
# Native return-time probability client

The client applies the index-retaining raw stopping-time theorem to the actual
Ray--Spinka `DomainData` and the unconditioned interior law. Its only remaining
statistical input is the source complete stopped `{N ≥ 2, N' ≤ b}` event.
Reflection geometry is required only on nonempty corrected-return fibres;
empty fibres are handled by the accepted zero-mass argument.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.ProtectedIteration.NativeReturn.Client

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.ProtectedIteration.NativeReturn
open SquareIce.RaySpinka.UnconditionedStoppedReturn
open SquareIce.RaySpinka.UnconditionedReturnEmptyFibres
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.Cor43SourceGeometry

noncomputable section

/-- The actual source return estimate, expressed as the raw protected first
return time on the complete unconditioned interior law. -/
theorem probability_sourceDomain_native_protectedTau_returnDepth_lower
    {v : ℤ × ℤ} {K a s : ℕ} (G : DomainData v K a s) (C : ℕ)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (ha : a0.1 ∈ G.current.circuit)
    (h0 : (0 : ℤ) % 2 = 0)
    (hgeom : ∀ j ≤ loopCountBound G C,
      Nonempty (SurvivingExtension G.current a0 0 h0
        (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry G.current a0 ha 0 h0 (2 * zeroHeightReturnIndex j))
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    (hgood : 1 / 2 ≤ Coupling.probability (interiorUniformLaw G.current a0 0)
      {h | CompleteSourceLoopCountEvent (testBox G) G.current a0 h0
        (loopCountBound G C) h}) :
    1 / (4 * Real.sqrt (loopCountBound G C + 2)) ≤
      Coupling.probability (interiorUniformLaw G.current a0 0)
        {h | protectedTau
          (NativeExactZeroReturnAt (testBox G) G.current a0 h0 (returnDepth G C))
          (returnDepth G C) h ≤ returnDepth G C} := by
  apply probability_native_protectedTau_le_of_exactZero_lower
  exact UnconditionedReturnEmptyFibres.probability_sourceDomain_unconditioned_stopped_returnDepth_exactZeroFirstInside_uniform_lower
    G C a0 ha h0 hgeom hgood

/-- The exact protected non-success complement at the same native horizon.
The optional prime process is arbitrary here; in particular this theorem does
not identify its scale-exit law or strengthen the conclusion to `tau < zeta`. -/
theorem probability_sourceDomain_native_protectedNonSuccess_returnDepth_le
    {v : ℤ × ℤ} {K a s : ℕ} (G : DomainData v K a s) (C C₀ r : ℕ)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (ha : a0.1 ∈ G.current.circuit)
    (h0 : (0 : ℤ) % 2 = 0)
    (hgeom : ∀ j ≤ loopCountBound G C,
      Nonempty (SurvivingExtension G.current a0 0 h0
        (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry G.current a0 ha 0 h0 (2 * zeroHeightReturnIndex j))
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    (prime : ℕ → InteriorExtension G.current a0 0 → Option (Finset (ℤ × ℤ)))
    (hgood : 1 / 2 ≤ Coupling.probability (interiorUniformLaw G.current a0 0)
      {h | CompleteSourceLoopCountEvent (testBox G) G.current a0 h0
        (loopCountBound G C) h}) :
    Coupling.probability (interiorUniformLaw G.current a0 0)
      (protectedNonSuccessEvent v prime
        (NativeExactZeroReturnAt (testBox G) G.current a0 h0 (returnDepth G C))
        C₀ r (returnDepth G C)) ≤
      1 - 1 / (4 * Real.sqrt (loopCountBound G C + 2)) := by
  apply probability_protectedNonSuccess_le_of_native_tau_lower
  exact probability_sourceDomain_native_protectedTau_returnDepth_lower
    G C a0 ha h0 hgeom hgood

/-- Specialize the optional domain to the actual native trace. The stopping
and scale events then use the same source trace and the same unconditioned
interior law. -/
theorem probability_sourceDomain_nativeTrace_protectedNonSuccess_returnDepth_le
    {v : ℤ × ℤ} {K a s : ℕ} (G : DomainData v K a s) (C C₀ r : ℕ)
    (a0 : (G.current.enclosed : Set (ℤ × ℤ))) (ha : a0.1 ∈ G.current.circuit)
    (h0 : (0 : ℤ) % 2 = 0)
    (hgeom : ∀ j ≤ loopCountBound G C,
      Nonempty (SurvivingExtension G.current a0 0 h0
        (2 * zeroHeightReturnIndex j)) →
      StoppedHistoryGeometry G.current a0 ha 0 h0 (2 * zeroHeightReturnIndex j))
    [Fintype (InteriorExtension G.current a0 0)]
    [Nonempty (InteriorExtension G.current a0 0)]
    (hgood : 1 / 2 ≤ Coupling.probability (interiorUniformLaw G.current a0 0)
      {h | CompleteSourceLoopCountEvent (testBox G) G.current a0 h0
        (loopCountBound G C) h}) :
    Coupling.probability (interiorUniformLaw G.current a0 0)
      (protectedNonSuccessEvent v
        (nativeReturnPrime G.current a0 h0 (returnDepth G C))
        (NativeExactZeroReturnAt (testBox G) G.current a0 h0 (returnDepth G C))
        C₀ r (returnDepth G C)) ≤
      1 - 1 / (4 * Real.sqrt (loopCountBound G C + 2)) := by
  exact probability_sourceDomain_native_protectedNonSuccess_returnDepth_le
    G C C₀ r a0 ha h0 hgeom _ hgood

end

end SquareIce.RaySpinka.ProtectedIteration.NativeReturn.Client
