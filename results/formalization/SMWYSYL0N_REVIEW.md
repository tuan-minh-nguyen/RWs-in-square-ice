# `smwysyl0n`: four bounded technical reviews

## Outcome and proof boundary

Four independent technical reviews were read and accepted with explicit bounded
scope. `smwysyl0n` then ended **solved as a review swarm**. This establishes no
new main mathematical theorem. It adds no proof or client module to the root,
and does not change the 1,315-module/855-audit registry.

Full `qip`, full O1, `MainMomentStatement` and `thm:main` remain unproved.
Conditional QIP also has not been assembled. Acceptance here means that the
reviews identified useful, accurately stated interfaces and corrections; it is
not proof promotion of any open input they discuss.

## Review A: full-plane E1/statistics

Original report: `.ultramath/smwysyl0n/m1/review-direction-A.md`.

The coordinator replayed the member's 16 native interface checks against the
current root OLEans, using Lean 4.33.1 and its usual `LEAN_PATH`. It exited 0
without errors. The combined output is preserved at
[smwysyl0n-A-interface-check.out](verification/smwysyl0n-A-interface-check.out).
This checks declaration signatures, not the full source theorem arguments.

The primary sources were obtained again independently:

- DKKLM, [arXiv:2603.06268v1](https://arxiv.org/abs/2603.06268v1), source archive
  SHA-256 `24a1b65651bef74a454d0621bbaf768f9f413173586fe4fdf259aa7289e2aac0`;
- DCHLRR, [arXiv:1911.00092v2](https://arxiv.org/abs/1911.00092v2), source archive
  SHA-256 `5dbe15b166f8706fecaaacf9e24037c2c2f07405785408ea21d60c0bef5a4b2b`.

The portions checked directly in their TeX establish the following:

1. DKKLM's displayed balanced statement is ordered `lim_L lim_M`. Its raw
   arbitrary-rectangle convergence is a separate assertion, represented—not
   proved—by `RectangularTorusLimitInput` in this project.
2. The same text separately states uniqueness of the flip-invariant ergodic
   Gibbs measure. Using that for a balanced cluster requires an actual
   infinite-volume DLR and ergodic-decomposition argument, currently missing.
3. The Lemma 18.7 slice argument fixes the transverse size: its lower bound
   `1-(1-eta^L)^(M/2)` gives high probability for fixed `L` as `M` grows. It
   does not give a size-uniform square-diagonal bound or the two diagonal
   probabilities tending to one.
4. DCHLRR's torus height law has both arrow-count balances, hence corresponds
   to the native both-zero-winding law, not merely the raw or balanced law.
   A full both-zero-winding limit to the E1 law, or a direct plane-law proof,
   is required before applying the bounded-observable transfer.

The review also correctly distinguishes `CoherentE3Input` from the false
unrestricted legacy E3 input, requires literal geometric arm/crossing targets,
and keeps one common AE finiteness witness. Its proposals for winding
asymptotics, DLR uniqueness, coupling, or conditional QIP are still open tasks.
The coordinator did not independently re-prove every other citation and
calculation in the 596-line review; the verdict accepts its review function,
not all of those claims as new formal results.

## Review B: changing-cell response

Original report: `.ultramath/smwysyl0n/m2/changing_cell_review.md`, with
`Checks.lean`. The checks were replayed successfully against current root
OLEans. Output: [smwysyl0n-B-interface-check.out](verification/smwysyl0n-B-interface-check.out).

The six residual/mass-interpolation signatures agree with the report. The
critical arithmetic correction is exact: with `p·q=s` and
`O=2s+s*d/2`, the existing coarse bound gives

```text
64*O - 2s = 126*s + 32*s*d.
```

It therefore cannot produce a residual of order `s*d` merely by assuming an
ideal `celiso`. The proposed direct fair-phase residual lemma, using area
bounds, `integral_augmentedLocalDifference_eq_phase_integral`,
`localDifference_moment_eq`, and `phaseCentreResponse_eq_jointCellQuadratic`,
keeps the datum subtraction before inserting cell statistics. It is a planned
next theorem, not an already proved lemma. It has no phase-orbit factor 64 and
also no claim to finish `celiso/celdec/celshort/celwide/celall`, omitted-stream
statistics or the physical small-mass response. Root `2*lambda` versus source
mass and the distinction between reflected harmonic/coarse Poincare and
ordinary Dirichlet Poincare remain visible.

## Review C: quenched process and covariance

Original report: `.ultramath/smwysyl0n/m3/QIP_REVIEW_DIRECTION_C.md` and its
private interface probe. That probe was replayed successfully. Output:
[smwysyl0n-C-interface-check.out](verification/smwysyl0n-C-interface-check.out).

The relevant current signatures agree with the report:

- `paperSpatialScale sbar T = sqrt(T*sbar(sqrt T))`;
- `normalizedIdentityCovariance_of_corrected_polarized_L2` needs corrected
  axis and `e1+e2` moments plus normalized residual `L2` vanishing;
- the current vector Whitt application has a deterministic `H n`, whereas
  the manuscript has a path-dependent occupied-time compensator;
- the supplied qequ split and prefix-loss obstruction have their exact stated
  hypotheses, not an automatic general reconstruction on the physical model.

The corrected blueprint now distinguishes `E[d_r^p]` from `E[q_r^p]`, the
pathwise `qgood` error integral from a square-mean bound, and Whitt-internal
tightness from an independent Aldous proof. The direct terminal-`L2` covariance
route is independent of optional terminal-product UI. The changing augmented
process, common predictable covariation, fourth jumps, escape localization,
adapter to the actual compensator and terminal residual remain open.

## Review D: verification/optimization

Original report and private profiler:
`.ultramath/smwysyl0n/m4/VERIFICATION_REVIEW.md` and
`.ultramath/smwysyl0n/m4/verify_square_ice_profile.py`.

The coordinator ran the read-only inventory again with output restricted to
the member directory. It reproduced 1,315 source files, 855 unique registered
audits, 22,116 permitted axiom groups and 348 axiom-free declarations, with
no missing registered files/logs or nonstandard axiom findings. The final
markers in `BUILD_1315_dependency_aware.log` and `verification/run-1315.log`
agree. The recovered serial/jobs-two audit durations are 1,979.314 and
1,065.001 seconds; resumed build and combined durations are 1,265.284 and
2,330.285 seconds. These are measurements of those runs, not a from-empty
benchmark or a promise for later edits.

The optional design is content-keyed development/resume caching, using exact
source and audit bytes, complete cluster hashes, semantic/environment
fingerprints, atomic success records and exact registration identities. It
must replay and revalidate output, run the final source scan live, invalidate
on all changes and reject mixed snapshots under a single writer. No such cache
implementation is claimed here. Historical logs cannot be seeded into a trust
cache. The ordinary complete `--jobs 2` gate remains required for integration.
Foreign-artifact integrity, full cache-hit timing, from-empty reproduction and
additional concurrency were not verified.

### Coordinator's complete recheck after the reviews

A subsequent dependency-aware build used its cache for all 1,315 modules,
followed by 855 fresh registered audit invocations with `--jobs 2`. These took
1,224 seconds. Finalization confirmed 22,116 permitted axiom groups, 348
axiom-free declarations, no wide-scan forbidden constructs, and identical
source/configuration/registered-audit snapshots before and after the run. The
complete audit log has SHA-256
`d377570b51d5f1635a65339bd1577d56e133ef54c1612e095999ba3c046b45f0`.
The unrelated tracked `IntegratedAudit.log` was byte-for-byte preserved and is
not part of publication staging. The cache build log has SHA-256
`c2cea8f88265251d799b84e0a3d2f18d1a1414dc125ee8926b4873b4d2ea871b`.

The first finalization failed only because the coordinator parsed a Python-
formatted audit list as JSON. After repairing that parser, finalization
replayed the completed outputs with exit 0, without re-running the successful
audits. See [final-1315-gate.json](verification/final-1315-gate.json) and
[source-1315-scan.txt](verification/source-1315-scan.txt). The log also records
that the prior broad-build log, which had 284 old warnings and SHA-256
`81898b887...`, was replaced by the new cache-only recheck. The warnings were
not zeroed by re-elaborating repaired source: the current run simply did not
repeat them. The earlier broad-build log has no separate retained raw copy;
this limitation is explicit rather than presenting the cache log as a
warning-free rebuild.

## Documentation corrections and next targets

`PROOF_BLUEPRINT.md`, `QIP_STRATEGY.md` and `REMAINING_OBLIGATIONS.md` retain
the above distinctions. Duplicated/malformed material left by an incomplete
editing attempt was removed; `PROOF_BLUEPRINT.md.tmp` was deleted. The review
adds no hidden custom axiom or altered public mathematical statement.

The first recommended actual mathematical target is the direct fair-phase
residual-defect lemma described in Review B, including its two axes and exact
`-2*datum` subtraction. An alternative is an actual changing-cell field
instantiation with a finite, clearly scoped set of coherent comparison steps.
Either target requires statement, client, fresh compilation and axiom review
in its own right; neither may be advertised as the completed physical
`celiso` or QIP because it elaborates.
