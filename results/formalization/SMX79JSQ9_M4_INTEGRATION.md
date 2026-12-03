# SMX79JSQ9 m4 integration — second large-domain conditional resampling

Parent: public `main` `3716ea51cd3ad510112d4c9e35031038c962e13d`. The four
accepted packages are integrated separately from the active members' pinned
base. O4 is untouched.

## Exact bounded mathematics

`Probability/RaySpinkaSecondLargeDomainResampling` implements the manuscript's
A5 stage. Given a finite preceding joint law `p` on `(X,Y)`, it keeps a retained
triple `(X,Z,Y)` with point mass `p(x,y)*conditionalFirst p y z`. On a charged
fibre the conditional kernel is normalized `p`; on a zero-mass fibre its
arbitrary uniform completion has no effect.

Forgetting either the original or resampled coordinate recovers `p`, and both
coordinates of the visible `(X,Z)` pair have exactly `p.map Prod.fst`. The
construction uses the preceding first-exterior/whole-second factorization on
each conditioning slice to prove factorization of the retained exterior against
the whole new second, including genuine measure-theoretic `IndepFun`. It does
not replace conditional independence by an unconditional independent product.

One triangle inclusion gives the whole-interior failure bound `2ε`, with no
sum over the observation region. The raw-padding client supplies exact
marginals, independence and the eventual event estimate to the literal
`nonempty_properInteriorExteriorCoupling` consumer at tolerance `2ε`.

This discharges the finite A5 construction and its raw-padded client. The
preceding protected pair and its quantitative bound, convergence and exhaustion
remain explicit inputs. A1–A4/A6, the finite power, full local covariance,
cell targets, QIP and the main theorem remain open.

## Independent reproduction and integrated checks

`SMX79JSQ9_M4_COORDINATOR_REPLAY.log` records the coordinator's rerun of the
member's reproducer: exit 0 in 9.98 s, pinned source/toolchain checks,
warning-fatal fresh source/client elaboration, and the dynamic full-signature
and `collectAxioms` audit of **56 public/generated**, zero private and zero
metadata-only entries. All use only `propext`, `Classical.choice` and
`Quot.sound`.

`BUILD_SMX79JSQ9_M4_TARGETED.log` freshly elaborates the two new modules and
umbrella: **2,212 modules**, three fresh elaborations, exit 0 in 8.70 s and
7,525,792 KiB peak RSS with dependency-aware caches.

`verification/run-SMX79JSQ9-m4-targeted.log` passes **1 of 1,363 unique
registered audits**, scans all **2,212 sources**, independently invokes Lean
once, and confirms only the three permitted axioms. This is not a new cold
build, complete 1,363-audit registry, or hosted CI check.

The source/client/audit copies are byte-identical to the accepted submission.
The obligation register now marks A5 complete while retaining its preceding
finite-coupling and limiting inputs.
