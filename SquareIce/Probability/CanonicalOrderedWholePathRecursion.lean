/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Recursive ordered whole-path decompositions of the canonical exponential clock.
-/
import SquareIce.Probability.CanonicalOrderedFutureBlockLaw

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory

namespace SquareIce.FixedTimePoisson.NaturalFiltration.OrderedBlocks

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FixedTimePoisson.NaturalFiltration

/-- The right-nested product space of all whole-path blocks after `s`.
With no later time it is the complete future; otherwise its first factor is the
whole path to the next time and its second factor is the remaining tuple. -/
@[reducible] def FutureBlockSpace (s : ℝ≥0) : List ℝ≥0 → Type
  | [] => ℝ≥0 → ℕ
  | t :: ts => (Set.Iic (t - s) → ℕ) × FutureBlockSpace t ts

/-- The product measurable space on a recursively ordered block tuple. -/
@[reducible] instance futureBlockSpaceMeasurableSpace (s : ℝ≥0) :
    ∀ ts, MeasurableSpace (FutureBlockSpace s ts)
  | [] => inferInstance
  | t :: ts =>
    @Prod.instMeasurableSpace _ _ inferInstance (futureBlockSpaceMeasurableSpace t ts)

/-- Deterministically split a fresh path into all of its ordered whole-path
blocks.  Every middle coordinate retains all lags in its closed interval. -/
noncomputable def futureBlockData (s : ℝ≥0) :
    (ts : List ℝ≥0) → (ℝ≥0 → ℕ) → FutureBlockSpace s ts
  | [], x => x
  | t :: ts, x =>
    (truncatePath (t - s) x, futureBlockData t ts (advancePath (t - s) x))

lemma measurable_futureBlockData (s : ℝ≥0) :
    ∀ ts, Measurable (futureBlockData s ts)
  | [] => measurable_id
  | t :: ts =>
    (measurable_truncatePath (t - s)).prodMk
      ((measurable_futureBlockData t ts).comp (measurable_advancePath (t - s)))

/-- The actual ordered whole-path blocks after `s` on the canonical clock. -/
noncomputable def futureBlockTuple (s : ℝ≥0) :
    (ts : List ℝ≥0) → RateTwoClockSpace → FutureBlockSpace s ts
  | [], g => canonicalFuturePath s g
  | t :: ts, g => (canonicalBlockPath s t g, futureBlockTuple t ts g)

/-- The exact right-nested product marginal for `futureBlockTuple`. -/
noncomputable def futureBlockLaw (s : ℝ≥0) :
    (ts : List ℝ≥0) → Measure (FutureBlockSpace s ts)
  | [] => canonicalCountPathLaw
  | t :: ts => (canonicalBlockPathLaw s t).prod (futureBlockLaw t ts)

/-- Recursive splitting of a fresh future agrees almost everywhere with the
literal ordered blocks of the canonical count. -/
theorem ae_futureBlockData_canonicalFuturePath (s : ℝ≥0) :
    ∀ (ts : List ℝ≥0), List.IsChain (· ≤ ·) (s :: ts) →
      (fun g ↦ futureBlockData s ts (canonicalFuturePath s g)) =ᵐ[rateTwoGapLaw]
        futureBlockTuple s ts
  | [], _ => Filter.EventuallyEq.rfl
  | t :: ts, hchain => by
    have hst : s ≤ t := (List.isChain_cons_cons.mp hchain).1
    have htail : List.IsChain (· ≤ ·) (t :: ts) := (List.isChain_cons_cons.mp hchain).2
    filter_upwards [ae_advancePath_canonicalFuturePath hst,
      ae_futureBlockData_canonicalFuturePath t ts htail] with g hg hgt
    apply Prod.ext
    · rfl
    · change futureBlockData t ts (advancePath (t - s) (canonicalFuturePath s g)) =
        futureBlockTuple t ts g
      rw [hg]
      exact hgt

/-- At one recursion step, the first complete block is independent of the
entire remaining block tuple, including its unbounded final future. -/
theorem indepFun_canonicalBlockPath_futureBlockTuple {s t : ℝ≥0} (hst : s ≤ t)
    (ts : List ℝ≥0) (hchain : List.IsChain (· ≤ ·) (t :: ts)) :
    IndepFun (canonicalBlockPath s t) (futureBlockTuple t ts) rateTwoGapLaw := by
  have h := (indepFun_canonicalBlockPath_futurePath hst).comp
    measurable_id (measurable_futureBlockData t ts)
  apply h.congr Filter.EventuallyEq.rfl
  exact ae_futureBlockData_canonicalFuturePath t ts hchain

/-- **Finite ordered whole-path future decomposition.**  For every deterministic
ordered nonempty time list `s :: ts`, all bounded blocks and the complete final
future have exactly the indicated right-nested product law. -/
theorem hasLaw_futureBlockTuple (s : ℝ≥0) :
    ∀ (ts : List ℝ≥0), List.IsChain (· ≤ ·) (s :: ts) →
      HasLaw (futureBlockTuple s ts) (futureBlockLaw s ts) rateTwoGapLaw
  | [], _ => hasLaw_canonicalFuturePath s
  | t :: ts, hchain => by
    have hst : s ≤ t := (List.isChain_cons_cons.mp hchain).1
    have htail : List.IsChain (· ≤ ·) (t :: ts) := (List.isChain_cons_cons.mp hchain).2
    exact (indepFun_canonicalBlockPath_futureBlockTuple hst ts htail).hasLaw_prod
      (hasLaw_canonicalBlockPath s t) (hasLaw_futureBlockTuple t ts htail)

/-- The initial past and the entire subsequent ordered block tuple. -/
noncomputable def orderedWholePathTuple (r : ℝ≥0) (rs : List ℝ≥0)
    (g : RateTwoClockSpace) : (Set.Iic r → ℕ) × FutureBlockSpace r rs :=
  (canonicalPastPath r g, futureBlockTuple r rs g)

/-- The product law of the initial past and all subsequent whole-path blocks. -/
noncomputable def orderedWholePathLaw (r : ℝ≥0) (rs : List ℝ≥0) :
    Measure ((Set.Iic r → ℕ) × FutureBlockSpace r rs) :=
  (canonicalPastPathLaw r).prod (futureBlockLaw r rs)

/-- The complete initial past is independent of every later whole-path block
and of the final future simultaneously. -/
theorem indepFun_canonicalPastPath_futureBlockTuple (r : ℝ≥0)
    (rs : List ℝ≥0) (hchain : List.IsChain (· ≤ ·) (r :: rs)) :
    IndepFun (canonicalPastPath r) (futureBlockTuple r rs) rateTwoGapLaw := by
  have h := (indepFun_canonicalPastPath_canonicalFuturePath r).comp
    measurable_id (measurable_futureBlockData r rs)
  apply h.congr Filter.EventuallyEq.rfl
  exact ae_futureBlockData_canonicalFuturePath r rs hchain

/-- **Arbitrary finite ordered whole-path product law.**  The list `r :: rs`
contributes one coupled past, `rs.length` complete intermediate paths, and one
complete final future.  No endpoint-only projection is involved. -/
theorem hasLaw_orderedWholePathTuple (r : ℝ≥0)
    (rs : List ℝ≥0) (hchain : List.IsChain (· ≤ ·) (r :: rs)) :
    HasLaw (orderedWholePathTuple r rs) (orderedWholePathLaw r rs) rateTwoGapLaw :=
  (indepFun_canonicalPastPath_futureBlockTuple r rs hchain).hasLaw_prod
    (hasLaw_canonicalPastPath r) (hasLaw_futureBlockTuple r rs hchain)

/-- Four deterministic times give an exact product law for the past, two whole
intermediate paths, and the final whole future. -/
theorem hasLaw_canonicalPastPath_twoBlockPaths_futurePath
    {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    HasLaw (fun g ↦ (canonicalPastPath r g, canonicalBlockPath r s g,
      canonicalBlockPath s t g, canonicalFuturePath t g))
      ((canonicalPastPathLaw r).prod ((canonicalBlockPathLaw r s).prod
        ((canonicalBlockPathLaw s t).prod canonicalCountPathLaw))) rateTwoGapLaw := by
  have hchain : List.IsChain (· ≤ ·) [r, s, t] := by
    simp [List.isChain_cons_cons, hrs, hst]
  exact hasLaw_orderedWholePathTuple r [s, t] hchain

/-- The same recursively ordered block tuple for the AE cadlag realization. -/
noncomputable def realizedFutureBlockTuple (s : ℝ≥0) :
    (ts : List ℝ≥0) → RateTwoClockSpace → FutureBlockSpace s ts
  | [], g => realizedFuturePath s g
  | t :: ts, g => (realizedBlockPath s t g, realizedFutureBlockTuple t ts g)

/-- The corresponding realized initial past and all of its subsequent blocks. -/
noncomputable def realizedOrderedWholePathTuple (r : ℝ≥0) (rs : List ℝ≥0)
    (g : RateTwoClockSpace) : (Set.Iic r → ℕ) × FutureBlockSpace r rs :=
  (realizedPastPath r g, realizedFutureBlockTuple r rs g)

/-- AE transport of every finite ordered block and of the final future to the
actual cadlag realization. -/
theorem ae_futureBlockTuple_eq_realizedFutureBlockTuple (s : ℝ≥0) :
    ∀ ts, futureBlockTuple s ts =ᵐ[rateTwoGapLaw] realizedFutureBlockTuple s ts
  | [] => ae_canonicalFuturePath_eq_realizedFuturePath s
  | t :: ts => by
    filter_upwards [ae_canonicalBlockPath_eq_realizedBlockPath s t,
      ae_futureBlockTuple_eq_realizedFutureBlockTuple t ts] with g hg hgt
    exact congrArg₂ (·, ·) hg hgt

theorem ae_orderedWholePathTuple_eq_realized (r : ℝ≥0) (rs : List ℝ≥0) :
    orderedWholePathTuple r rs =ᵐ[rateTwoGapLaw] realizedOrderedWholePathTuple r rs := by
  filter_upwards [ae_canonicalPastPath_eq_realizedPastPath r,
    ae_futureBlockTuple_eq_realizedFutureBlockTuple r rs] with g hg hgt
  exact congrArg₂ (·, ·) hg hgt

/-- Exact finite ordered whole-path product law for the AE cadlag clock. -/
theorem hasLaw_realizedOrderedWholePathTuple (r : ℝ≥0)
    (rs : List ℝ≥0) (hchain : List.IsChain (· ≤ ·) (r :: rs)) :
    HasLaw (realizedOrderedWholePathTuple r rs) (orderedWholePathLaw r rs) rateTwoGapLaw :=
  (hasLaw_orderedWholePathTuple r rs hchain).congr
    (ae_orderedWholePathTuple_eq_realized r rs).symm

/-- Simultaneous past/future-block independence for the realized clock. -/
theorem indepFun_realizedPastPath_realizedFutureBlockTuple (r : ℝ≥0)
    (rs : List ℝ≥0) (hchain : List.IsChain (· ≤ ·) (r :: rs)) :
    IndepFun (realizedPastPath r) (realizedFutureBlockTuple r rs) rateTwoGapLaw :=
  (indepFun_canonicalPastPath_futureBlockTuple r rs hchain).congr
    (ae_canonicalPastPath_eq_realizedPastPath r)
    (ae_futureBlockTuple_eq_realizedFutureBlockTuple r rs)

end SquareIce.FixedTimePoisson.NaturalFiltration.OrderedBlocks
