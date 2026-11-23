# Wave 54: exact six-vertex row trace and a fixed tiled-corrector jump component

The first two accepted modules of `smwsyfdsn` are now fully verified with the
root aggregate: **578 local modules / 376 audits**. This is a bounded wave,
not an asymptotic or FCLT theorem.

## Exact weighted finite-volume identity

`SquareIce/SixVertexRowTrace.lean` supplies the complete cyclic flux,
interlacing/cardinality, row-sum and closed-chain argument from their actual
Lean definitions. It proves `Z6V1_eq_trace` for every positive pair of torus
dimensions and every real `c`, including loop cases, then exactly transports
that result to `rootPartition 1 1 c n`. Consequently the root cardinality is
a unit-parameter trace, and arbitrary weighted-root observations have the
explicit trace normalizer. The matrix has diagonal two, as dictated by the two
cyclic flux solutions, and no general three-parameter or asymptotic Bethe
answer is inferred. The public PottsDiscontinuity mechanisms were reviewed at
an immutable commit, given the proper Apache provenance, and independently
re-elaborated under the pinned Lean 4.33.1 rather than imported.

## Concrete physical corrector input

`ActualTiledCorrectorJumpCondition.lean` supplies a fixed, literal
`tiledTrialVector` to the previously proved canonical fourth-jump/Lindeberg
mechanism. Its band is the sum of the actual finite-range potential bounds,
not a radial truncation. The two dyadic series gates are now proved
geometrically. In particular quenched normalized corrected fourth-jump energy
is summable and has an explicit total majorant, and almost surely every
corrected skeleton jump up to the random canonical horizon is eventually
normalized-small at the literal dyadic paper normalization. The corrector's
cell, datum pair, mass and coordinate are fixed across scales, so growing-cell
band growth, scale-dependent qjump, spatial corrector removal and J1
convergence remain open. This theorem must not be substituted for the paper's
full spatial process estimate or for the three separate full-field moments.

## Verification and boundary

[BUILD_578.log](BUILD_578.log) builds all 578 local modules.
[verification/run-578.log](verification/run-578.log) reports `Verified 376
audits and scanned 578 local Lean source files`. Only `propext`,
`Classical.choice` and `Quot.sound` occur in the audited declarations.
Integrity records are
[verification/wave54-sources-and-audits.sha256](verification/wave54-sources-and-audits.sha256)
and [verification/run-578-checkpoint.sha256](verification/run-578-checkpoint.sha256).
All 70 row/trace principal declarations and all 13 fixed-corrector principal
declarations have independent full-signature audits. Root aggregated
compatibility passes; member sources are byte-identical to their accepted
exports. Nothing here proves arbitrary-Borel PPP, completed real-time
compensation, a global arm/cellwise estimate, main small-mass response,
`thm:main` or `qip`.
