# SMX6WFMBD m2 — whole-interior limiting coupling

Parent: `42da24ce46b4d4284c13b09d783ea715d66a019b`, a clean but only
targeted-cache-checked local source. Public `main` is unchanged.

## Verified bounded stage

The coordinator-reviewed submission adds
`SquareIce/Probability/RaySpinkaWholeInteriorLimit.lean`, its client, and a
compiler-attributed dynamic audit. The integrated module removes the single
trailing space after `preimage_arrowDisagreementAt_subset q hzq'` at line 307;
all declaration text is otherwise unchanged. For probability couplings on full finite-
alphabet fields, convergence of both exact marginals, eventual exterior
visibility, exact first-exterior/whole-second independence and a uniform
bound on one finite-interior disagreement event, it extracts a subsequential
limit retaining all three properties. The event is the existing
`CovarianceL4.finiteDisagreement I`, so only one event probability is
preserved, not a pointwise/observation-cardinality sum.

The proper-colouring version uses exact marginal supports and measurable
closed-subtype inverses, not arbitrary proper padding. Native transport keeps
exact marginals and full exterior independence. If both supporting colours of
an observed arrow are in the common interior, arrow disagreement is included
in the one colour-interior event. The genuine native covariance consumer uses
the existing fourth-moment estimate and ends with `sqrt ε`, not
`sqrt(J.card)`. The actual common-law client uses the previously integrated
identification with its explicit `H`, `U`, `hmax` inputs.

This closes only the finite-to-full-plane mechanism and its native/L4
transport. It does not construct faithful finite Ray–Spinka couplings, a
power `C*(r/t)^α`, the conditional `q>2` Hölder estimate, actual cell mean
defects, the changing-cell recursion, `prop:local.mixing`, `celcoupl`, O1–O3,
`qip`, `MainMomentStatement`, or `thm:main`. The earlier raw-coupling worker
ended without a submission, so those remain primary open mathematics.

## Verification boundary

The member's own reproducer was independently rerun in
`SMX6WFMBD_M2_COORDINATOR_REPLAY.log` and exited 0: exact BASE/pins,
warning-fatal source/client/audit/assigned-BASE aggregate with four regular
native OLEans, absolute symlink overlay and real copied state, oracles and
BASE integrity. The audit records 103 full `@` signatures and 111 individual
axiom entries (eight retained metadata artifacts), with only `propext`,
`Classical.choice` and `Quot.sound`.

The integrated root passed `BUILD_SMX6WFMBD_M2_TARGETED.log`:
**2,179 modules**, exit 0 in 13.19 seconds with 7,565,064 KiB peak RSS,
using dependency-aware cache. `verification/run-SMX6WFMBD-m2-targeted.log`
passed the new audit from **1,352 registered audits** while scanning all
2,179 sources. This is a selected native/cache-assisted check, not a new full
build/registry gate, hosted CI check, or publication. The manifest records
all package hashes and the exact updated build state.
