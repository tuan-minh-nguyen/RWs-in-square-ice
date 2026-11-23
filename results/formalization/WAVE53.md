# Wave 53: canonical independent increments and adjacent finite mechanisms

All eight accepted directions of `smwsx4xbt` are integrated and fully checked.
Together with the previously integrated bounded interval-law module, the
current checkpoint is **576 local modules / 374 audits**. The board's solved
state is not `thm:main` or `qip`.

## Canonical clock processes

Two independently constructed proofs now discharge the former renewal `hseq`
premise. `Probability/SuccessiveRenewalDecomposition.lean` conditions a whole
initial-vector/tail independence statement on the exact left straddle, then
re-associates products using two genuine independence relations. It proves
`hasIndepIncrements_actual_rateTwo_canonicalCount`, the whole past-vector/
last-count product law with the earlier vector's coupled joint law retained,
and `hasIndepIncrements_actual_rateTwo_realizedCount` and
`hasIndepIncrements_actual_quenchedRealizedCount`.

`Probability/CanonicalPrefixIndependence.lean` supplies a different proof:
arbitrary prefix/tail/overshoot cylinder factorisation lifted through a
two-sided pi-system, followed by the finite-prefix count dictionary. It proves
`hasIndepIncrements_canonicalCount`, with no `hseq` premise. Its generic
renewal declarations are under `SquareIce.PoissonRestart.CanonicalPrefix` to
coexist with the first construction; the original member source is preserved.
Two failed coordinator namespace delimiters are retained in
`BUILD_576-namespace-failed.log` and `BUILD_576-namespace-close-failed.log`.
The corrected module and aggregate are fully verified.

`CanonicalDisjointIntervalLaw.lean` has the exact ordered canonical increment
and point-measure Poisson laws for every `s ≤ t`, including zero/equal times.
Its finite consecutive-Ioc joint product theorems still explicitly request
`HasIndepIncrements`; the new theorem supplies that premise, but arbitrary
disjoint Borel PPP laws, optional sampling and spatial FCLT are not thereby
constructed.

## Deterministic-time and corrector path work

* `DeterministicTimeUnfinishedJump.lean` proves fixed-straddle preservation of
  the whole quenched skeleton, independence of exponential overshoot, and
  integrability/centre cancellation for the actual unfinished-jump correction
  `-J_k-(1/2-R_k)d_k`. The pathwise continuous-process reconstruction has the
  correct arrival indexing, including zero. Global count-varying
  integrability, optional sampling and real-time filtration remain open.
* `CanonicalJumpCondition.lean` independently proves the common-space
  count/skeleton transport and quenched fourth-jump-energy Tonelli limit, with
  eventual normalized smallness of every corrected skeleton jump up to the
  random horizon and the literal paper normalization. This consumes a uniform
  bounded family and two series gates for the literal physical corrector; it
  is not a proof of that band, J1 tightness or spatial corrector removal.

## Adjacent exact mathematics

* `ReversibleResolventConvexity.lean` proves the exact positive-mass second
  derivative and global convexity of reversible resolvent energy, the
  left-secant bound and finite-increment response criteria. It uses no
  forbidden Rλ² comparison or reversed resolvent-mass estimate. The physical
  energy window and matching response estimates still remain.
* `SixVertexWeightedBridge.lean` proves the general local-product and
  root-partition transport, normalized arbitrary observable/cylinder laws, and
  exact recovery of root `uniformData` and `uniformMeasure` at `(1,1,1)`.
* `PivotalArmSurvival.lean` proves, for the original two-profile zero-winding
  environment, the exact old-zero conditional no-cut ratio and the
  `≥1/2` no-cut/literal-no-radius bounds and D≤2N set forms. No eligible
  disjoint exploration cover or radius-uniform arm tail is supplied.

## What is still not established

No arbitrary-Borel PPP, deterministic-time compensated martingale, full J1
or covariance result, physical unbanded corrector estimate, uniform pivotal
family, physical small-mass response, DKKLM/DCHLRR input, `thm:main` or `qip`
is established by this checkpoint. The next campaign is attacking these
specific gates, not merely accumulating conditional wrappers.

## Evidence

* [BUILD_576.log](BUILD_576.log) builds all 576 local modules.
* [verification/run-576.log](verification/run-576.log) ends `Verified 374
  audits and scanned 576 local Lean source files`; only `propext`,
  `Classical.choice`, and `Quot.sound` occur in the audited declarations.
* [verification/wave53-sources-and-audits.sha256](verification/wave53-sources-and-audits.sha256)
  and [verification/run-576-checkpoint.sha256](verification/run-576-checkpoint.sha256)
  pin the checkpoint. All eight members' original files and complete forests
  remain under `.ultramath/smwsx4xbt/`; each accepted submission was read and
  independently reproduced before coordinator integration.
