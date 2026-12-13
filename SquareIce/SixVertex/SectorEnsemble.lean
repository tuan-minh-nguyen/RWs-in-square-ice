import SquareIce.SixVertex.SectorTrace

set_option warningAsError true

/-!
# Exact legal-sector decomposition of the finite torus ensemble

These are finite torus identities.  They do not identify the two-direction
periodic torus with the cylinder in DCKMO Theorem 1.6.
-/

open Finset Matrix Filter
open scoped BigOperators Topology
open SquareIce.Environment.Torus.SixVertexBridge
open SquareIce.Environment.Torus.SixVertexWeightedBridge

namespace SquareIce.Environment.Torus.SixVertexRowTrace

noncomputable section

/-- A first-row up-arrow count greater than the width has zero partition
function, on the actual finite configuration ensemble. -/
theorem sectorPartition_eq_zero_of_lt (c : ℝ) {N k : ℕ} (hk : N < k) (m : ℕ) :
    sectorPartition c N m k = 0 := by
  classical
  unfold sectorPartition
  apply Finset.sum_eq_zero
  intro ω _
  have hcard : (stateRows ω.vert 0).card ≤ N := by
    simpa using Finset.card_le_univ (stateRows ω.vert 0)
  have hne : (stateRows ω.vert 0).card ≠ k := by omega
  simp [hne]

/-- The legal counts `0, …, N` exhaust the actual weighted torus partition
function.  No illegal or repeated sector is included in the sum. -/
theorem sum_sectorPartition (c : ℝ) (N m : ℕ) :
    ∑ k : Fin (N + 1), sectorPartition c N m k.val = Z6V1 c N (m + 1) := by
  classical
  simp_rw [sectorPartition]
  rw [Finset.sum_comm]
  unfold Z6V1 Z6V
  apply Finset.sum_congr rfl
  intro ω _
  let k : Fin (N + 1) :=
    ⟨(stateRows ω.vert 0).card, Nat.lt_succ_of_le (by
      simpa using Finset.card_le_univ (stateRows ω.vert 0))⟩
  rw [Fintype.sum_eq_single k]
  · simp [k, w6V1]
  · intro b hb
    have hne : (stateRows ω.vert 0).card ≠ b.val := by
      intro h
      apply hb
      apply Fin.ext
      exact h.symm
    simp [hne]

/-- At square-ice weights, the legal sectors partition the exact finite
ice-rule configuration count. -/
theorem sum_sectorPartition_one (N m : ℕ) :
    ∑ k : Fin (N + 1), sectorPartition 1 N m k.val =
      (Fintype.card {ω : ArrowConfig N (m + 1) // ω.IceRule} : ℝ) := by
  rw [sum_sectorPartition]
  exact Z6V_one_eq_card_ice N (m + 1)

/-- The diagonal blocks of all legal sectors account exactly for the trace
of the full transfer-matrix power on the finite torus. -/
theorem sum_sectorTransferMatrix_trace {N : ℕ} (hN : 0 < N) (c : ℝ) (m : ℕ) :
    ∑ k : Fin (N + 1), Matrix.trace (sectorTransferMatrix N k.val c ^ (m + 1)) =
      Matrix.trace (transferMatrix N c ^ (m + 1)) := by
  calc
    _ = ∑ k : Fin (N + 1), sectorPartition c N m k.val := by
      apply Finset.sum_congr rfl
      intro k _
      exact (sectorPartition_eq_trace hN c m k.val).symm
    _ = Z6V1 c N (m + 1) := sum_sectorPartition c N m
    _ = _ := Z6V1_eq_trace hN (Nat.succ_pos m) c

end

end SquareIce.Environment.Torus.SixVertexRowTrace
