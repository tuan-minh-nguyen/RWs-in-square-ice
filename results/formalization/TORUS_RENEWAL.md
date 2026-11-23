# Torus clock-renewal bridge (Track 1)

Files: `TorusRenewal.lean`, `TorusRenewalAudit.lean`, `TorusRenewalAudit.out`.

## What is proved

All declarations use the actual definitions in `SquareIce.Probability.TorusWalk`
and `SquareIce.Probability.TorusTauberian`; no surrogate process is introduced.

* `walkState_tail` and `displacement_tail`: if `D_j = C_{a+j}`, then the walk
  driven by `D`, freshly started at the torus vertex of `walkState start C a`,
  has lifted displacement `Z_{a+k} - Z_a`. Its integer coordinate therefore
  starts at zero without identifying the current torus vertex with a fixed
  full-plane base point.
* `prefixState_tail` and `nextChoiceKernel_tail`: after any skeleton time `a`,
  the original conditional next-choice kernel through time `a+k` is exactly the
  suffix chain's kernel restarted at the current vertex.
* `restartedNextChoiceKernel_eq` and
  `map_skeletonLaw_nextChoice_restarted`: the genuine Ionescu--Tulcea joint law
  of the retained finite history and next choice is the history law composed
  with this restarted kernel. This is a one-step measure identity, not an
  assertion about the whole future trajectory.
* `countThrough_succ`: the cumulative count through `k.succ` is the previous
  cumulative count plus `N k.succ`.
* `finitePathIncrement_eq_restartedDisplacement`: every positive cylinder
  increment is exactly the fresh suffix displacement at the new interval's
  realized Poisson count.
* `quenchedCylinderIncrementMoment_succ_eq_restarted` and
  `annealedCylinderIncrementMoment_succ_eq_restarted`: the actual finite-torus
  second moments are rewritten using that restart observable. The annealed
  theorem retains every uniform-environment weight and the actual
  `finiteJointLaw`; it has no stationarity hypothesis.

## Precisely what remains for `CylinderPositiveIncrementStationarity`

The results above do **not** prove positive-increment stationarity. Two
probabilistic identifications are still needed after conditioning on a realized
past count and choice history:

1. extend the proved one-step kernel identity to the full suffix trajectory law
   up to the new interval's Poisson count; and
2. average that restart law over the current vertex/environment pair, using
   translation invariance of uniform torus environments, to identify it with
   the initial `timeDisplacementLaw n start (d k.succ)` after projection onto
   the independent new clock.

The second step must use the translated environment seen from the walker. No
stationary embedding into the full plane and no fixed-base-point environment
embedding is asserted here. The moment equalities in this file are pathwise or
finite-sum algebraic reductions only.

## Verification

From `.ultramath/smwq085mh/m1`:

```bash
export LEAN_PATH="$PWD/../../../.lake/build/lib/lean:$LEAN_PATH"
lean -o TorusRenewal.olean TorusRenewal.lean
export LEAN_PATH="$PWD:$LEAN_PATH"
lean TorusRenewalAudit.lean | tee TorusRenewalAudit.out
```

Both commands completed successfully with Lean 4.33.1 (commit 819816b2e0a3bf4).
The audit checks all central results above. Each reported declaration depends
only on `propext`, `Classical.choice`, and `Quot.sound` (some path-only results
use just `propext` and `Quot.sound`). A scan over source and audit found no
`sorry`, `admit`, `axiom`, or `opaque`. The coordinator's ongoing full-tree
rebuild was not rerun or modified.
