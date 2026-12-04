import SquareIce.Probability.RaySpinkaProposition41NativeAnnulus

set_option warningAsError true
set_option maxHeartbeats 800000

/-! Downstream native finite-law and no-jump clients for the valid `a = 3`
one-scale annulus comparison. The unit law is used only for probability event
inclusion; its fuel-one assignment is not claimed to be stopped. -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Proposition41NativeAnnulus.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open SquareIce.RaySpinka.Proposition41AnnulusGeometry
open SquareIce.RaySpinka.Proposition41AnnulusGeometry.Client
open SquareIce.RaySpinka.Proposition41NativeAnnulus
open LoopGeometry

noncomputable section

local instance nativeAnnulusClientPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The exact one-scale diagonal buffer on the native annulus. -/
theorem sourceScaleObstruction_noJump_a_three (k : ℕ) (hk : 0 < k) :
    ∀ a b, DiagonalAdjacent a b →
      a ∉ vertexBox 0 (2 ^ 3 * k) → b ∈ vertexBox 0 k → False := by
  apply no_outer_to_inner_jump_diagonal_vertexBox_zero
  have hp : 2 ^ 3 * k = 8 * k := by ring
  rw [hp]
  omega

/-- Both native counts are literally one on the actual selected trace. -/
theorem sourceScaleObstruction_native_counts_eq_one (k : ℕ) (hk : 0 < k) :
    outsideCount (vertexBox 0 k)
        (genuineDomainTrace 1 (sourceScaleObstructionRoot k)) = 1 ∧
      annulusIntersectionCount (vertexBox 0 k) (vertexBox 0 (2 ^ 3 * k))
        (genuineEssentialTrace 1 (sourceScaleObstructionRoot k)) = 1 := by
  obtain ⟨γ, hElig, htrace, hout, hcross⟩ :=
    sourceScaleObstruction_counts_eq_one_a_three k hk
  change outsideCount (vertexBox 0 k)
      (essentialDomains (genuineEssentialTrace 1 (sourceScaleObstructionRoot k))) = 1 ∧
    annulusIntersectionCount (vertexBox 0 k) (vertexBox 0 (2 ^ 3 * k))
      (genuineEssentialTrace 1 (sourceScaleObstructionRoot k)) = 1
  rw [htrace]
  exact ⟨hout, hcross⟩

/-- Genuine downstream finite-law use of the accepted probability transport.
No stopped-trace or statistical-source structure is inserted. -/
theorem probability_unit_sourceScaleObstruction_tail_le_a_three
    (k : ℕ) (hk : 200 ≤ k) (n : ℕ) :
    Coupling.probability (PMF.pure ()) {_x : Unit |
        n ≤ outsideCount (vertexBox 0 k)
          (genuineDomainTrace 1 (sourceScaleObstructionRoot k))} ≤
      Coupling.probability (PMF.pure ()) {_x : Unit |
        n ≤ annulusIntersectionCount (vertexBox 0 k) (vertexBox 0 (2 ^ 3 * k))
          (genuineEssentialTrace 1 (sourceScaleObstructionRoot k))} := by
  exact probability_outsideCount_tail_le_annulusIntersectionCount_tail
    (PMF.pure ()) (fun _ : Unit => sourceScaleObstructionHeight k)
    (fun _ => sourceScaleObstructionRoot k) (fun _ => 1)
    (vertexBox 0 k) (vertexBox 0 (2 ^ 3 * k)) n
    (fun _ => sourceScaleObstruction_outsideCount_le_annulusIntersectionCount_a_three k hk)

end
end SquareIce.RaySpinka.Proposition41NativeAnnulus.Client
