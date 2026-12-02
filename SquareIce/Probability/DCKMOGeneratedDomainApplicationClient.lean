import SquareIce.Probability.DCKMOGeneratedDomainApplication

set_option warningAsError true

/-! Literal native consumers at the threshold supplied by DCKMO. -/

open MeasureTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.SignedCrossingSign

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing.GeneratedApplication.Client

open SquareIce.RaySpinka.DCKMOBoundaryPushing.GeneratedApplication

noncomputable section

/-- The cited source input yields a positive height-102 lower bound on the
literal centred flat square at its own threshold. -/
theorem native_flat_height102_at_cited_threshold
    (hinput : DCKMOGeneratedDomainCircuitInput) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧
      c ≤ flatSquareCircuitProbability
        (-2 * (N : ℤ) - 1) (4 * (N : ℤ) + 1) (by omega)
        ((N : ℝ) - 1 / 2) (2 * (N : ℝ)) 102 := by
  obtain ⟨c, hc, N, hN⟩ := exists_pos_flatSquareCircuitProbability_height102_of_dckmo hinput
  exact ⟨c, N, hc, hN N le_rfl⟩

/-- At that same threshold, the actual outer zero-even-boundary law has the
height-100 circuit lower bound produced by the accepted trace comparison. -/
theorem native_outer_height100_at_cited_threshold
    (hinput : DCKMOGeneratedDomainCircuitInput) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧
      let a : ℤ := -2 * (N : ℤ) - 1
      let m : ℤ := 4 * (N : ℤ) + 1
      let hm : 0 ≤ m := by dsimp [m]; omega
      let _ : Fintype (squareEvenDomainFaces a m) := Fintype.ofFinite _
      let _ : Admissible (squareEvenZeroBoundary a m).data :=
        squareEvenZeroBoundary_admissible a m hm
      c ≤ (planarSignedUniformMeasure (squareEvenZeroBoundary a m).data).real
        ((fun g => g.1) ⁻¹' positiveSquareAnnulusCircuitEvent
          (squareEvenDomainFaces a m) ((N : ℝ) - 1 / 2) (2 * (N : ℝ)) 100) := by
  obtain ⟨c, hc, N, hN⟩ := exists_pos_square_height100_circuit_probability_of_dckmo hinput
  exact ⟨c, N, hc, hN N le_rfl⟩

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing.GeneratedApplication.Client
