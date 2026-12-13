/-
Square-torus six-vertex row transfer and trace formula.

The flux/interlacing, row-sum, closed-chain and trace mechanisms are independently
re-elaborated on Lean 4.33.1 from the Apache-2.0 PottsDiscontinuity-lean sources
`SixVertex/Defs.lean`, `Interlace.lean`, `TransferMatrix.lean`, `RowTransfer.lean`,
`PathSum.lean`, and `TraceFormula.lean` at immutable commit
435fb57856860eda7a65c8fec9e5fb29eff2b46b.  No upstream module or upstream olean
is imported.  The root `rootPartition` transport is new project integration.

Only the straight-normalised slice `a=b=1` has a trace formula here.  No arm,
FKG, discontinuity, or spectral asymptotic statement is claimed.
-/
import SquareIce.SixVertex.FiniteRowTrace
import SquareIce.SixVertex.WeightedBridge

open Finset Matrix
open scoped BigOperators
open SquareIce.Environment.Torus.SixVertexBridge
open SquareIce.Environment.Torus.SixVertexWeightedBridge

namespace SquareIce.Environment.Torus.SixVertexRowTrace

noncomputable section

/-- The straight-normalised partition function is exactly a transfer-matrix trace.
The hypotheses are precisely positive torus dimensions; loops at size one are included. -/
theorem rootPartition_one_one_eq_trace (n : ℕ) (c : ℝ) :
    rootPartition 1 1 c n = Matrix.trace ((transferMatrix (n + 1) c) ^ (n + 1)) := by
  rw [rootPartition_eq_Z6V]
  exact Z6V1_eq_trace (Nat.succ_pos n) (Nat.succ_pos n) c

/-- The actual equal-unit root partition function is the unit-parameter trace. -/
theorem rootPartition_unit_eq_trace (n : ℕ) :
    rootPartition 1 1 1 n = Matrix.trace ((transferMatrix (n + 1) 1) ^ (n + 1)) :=
  rootPartition_one_one_eq_trace n 1

/-- Consequently the root ice-state cardinality is the unit transfer-matrix trace. -/
theorem card_iceEnvironment_eq_trace (n : ℕ) :
    (Fintype.card (IceEnvironment (n + 1)) : ℝ) =
      Matrix.trace ((transferMatrix (n + 1) 1) ^ (n + 1)) := by
  rw [← rootPartition_unit_eq_trace, rootPartition_one]

/-- New downstream use: the weighted-root expectation has the trace as its exact normaliser. -/
theorem weightedExpectation_one_one_eq_trace_quotient (n : ℕ) (c : ℝ)
    (f : IceEnvironment (n + 1) → ℝ) :
    weightedExpectation 1 1 c n f =
      (∑ ω, rootIceWeight 1 1 c n ω * f ω) /
        Matrix.trace ((transferMatrix (n + 1) c) ^ (n + 1)) := by
  rw [weightedExpectation_eq_quotient, rootPartition_one_one_eq_trace]

end
end SquareIce.Environment.Torus.SixVertexRowTrace
