/-
New corollary of the Apache-2.0 MarkovProcess-derived resolvent API and the
project's existing actual massive-response theory. No upstream theorem statement
for this square-ice response asymptotic is claimed.
-/
import SquareIce.InfiniteVolume.StationaryModelResolvent
import SquareIce.InfiniteVolume.ActualMassiveResponse

open Filter Topology
open SquareIce.Analysis.ContractiveResolventAPI
open scoped InnerProduct ComplexConjugate
open RCLike

namespace SquareIce.InfiniteVolume.StationaryModel

noncomputable section

variable (D : StationaryModel)

/-- Algebraic form of the large-mass response normalization. -/
lemma mass_mul_massiveResponse (α : PositiveShift) (V : D.H) :
    (α : ℝ) * D.massiveResponse α.property V =
      2 * re (inner ℂ V ((α : ℂ) • D.resolventOperator α V)) := by
  have hα : 0 < (α : ℝ) := α.property
  change (α : ℝ) * D.massiveResponse hα V = _
  rw [D.massiveResponse_eq_two_re_inner hα]
  change (α : ℝ) * (2 * re (inner ℂ V (D.resolventOperator α V))) =
    2 * re (inner ℂ V ((α : ℂ) • D.resolventOperator α V))
  rw [inner_smul_right]
  have hre : re (((α : ℝ) : ℂ) * inner ℂ V (D.resolventOperator α V)) =
      (α : ℝ) * re (inner ℂ V (D.resolventOperator α V)) :=
    RCLike.re_ofReal_mul (K := ℂ) (α : ℝ) _
  rw [hre]
  ring

/-- Exact large-mass asymptotic of the actual massive response on every
bounded `L²` observable. -/
theorem tendsto_mass_mul_massiveResponse (V : D.H) :
    Tendsto (fun α : PositiveShift => (α : ℝ) * D.massiveResponse α.property V)
      atTop (nhds (2 * ‖V‖ ^ 2)) := by
  have hR := D.tendsto_scaledResolvent_apply V
  have hinner : Tendsto (fun α : PositiveShift =>
      inner ℂ V ((α : ℂ) • D.resolventOperator α V)) atTop (nhds (inner ℂ V V)) :=
    ((innerSL ℂ V).continuous.tendsto V).comp hR
  have hre : Tendsto (fun α : PositiveShift =>
      re (inner ℂ V ((α : ℂ) • D.resolventOperator α V))) atTop (nhds (re (inner ℂ V V))) :=
    (RCLike.continuous_re.tendsto _).comp hinner
  have htwo := hre.const_mul (2 : ℝ)
  have hself : re (inner ℂ V V) = ‖V‖ ^ 2 := by
    rw [inner_self_eq_norm_sq]
  rw [hself] at htwo
  have heq : (fun α : PositiveShift => (α : ℝ) * D.massiveResponse α.property V) =
      (fun α : PositiveShift => 2 * re (inner ℂ V ((α : ℂ) • D.resolventOperator α V))) := by
    funext α
    exact D.mass_mul_massiveResponse α V
  rw [heq]
  exact htwo

#print axioms mass_mul_massiveResponse
#print axioms tendsto_mass_mul_massiveResponse

end
end SquareIce.InfiniteVolume.StationaryModel
