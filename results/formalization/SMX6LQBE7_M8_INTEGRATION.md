# SMX6LQBE7 m8 integration — coefficient-eight stopped oscillation

Parent: `b68734644744e2328df3c969c7e64bd4b89b0f88`.
The fifth accepted package adds two canonical probability modules and one
registered audit. It proves a two-sided stopped-bracket estimate with
coefficient eight and transports it to original positive-count arrival-left
oscillation. **It does not prove the absolute backward estimate `hpositive`
or `hback`.**

## Two-sided martingale envelope

For a real process `M`, the module defines
$$E(M,N)=\sup_{k\le N}(M k)^+ + \sup_{k\le N}(-M k)^+.$$
Every pairwise increment through `N` is bounded by this envelope. The separate
`integral_sq_partialSups_le_of_submartingale` helper revives the discrete Doob
L2 proof rather than a naive terminal-plus-triangle estimate: a submartingale
terminal L2 value supplies L2 control of its finite running maxima, with the
adapted nonnegative cross terms retained.

For an L2 real discrete martingale,
`integral_twoSidedRunningEnvelope_sq_le_eight_of_martingale` applies that
argument to positive and negative parts separately. Each has coefficient four;
Cauchy for their sum costs two, and exact terminal identity
$(x^+)^2+((-x)^+)^2=x^2$ gives the desired coefficient $2(4+4)=8$.
The intermediate L2 integrability of all relevant values and maxima is proved.

Optional stopping on the literal reversed completed process uses the actual
reverse-filtration stopping time and its raw/bracket equalities. The finite
stopped bracket is compared with the terminal stopped bracket, with integrals
and required finiteness proved on the same adjoint trajectory. One uncapped
monotone-convergence step then gives the coefficient-eight stopped two-sided
envelope without introducing another adjoint model.

## Original positive-count pair oscillation

`qfbOriginalArrivalLeftOscillationSqENN` is the supremum of squared differences
between any two original arrival **left** residuals, including the terminal
left endpoint. It is not the absolute maximum from the separate age-zero
channel. Its joint measurability is proved on the original augmented path.
Exact finite terminal-minus-adjoint identities cancel the terminal value
between any two endpoints and identify it with pairwise increments on the
literal reversed clock/state/choice prefix. On good successor-count paths,
the finite envelope is included as a capped value of the uncapped stopped
one.

The principal
`lintegral_originalArrivalLeftOscillationSqENN_positive_le_eight_stoppedBracket`
transports each fixed-count reversed prefix by the exact original-to-adjoint
law identity, retains every successor-count stratum, moves the sum inside the
environment integral, and applies the single uncapped coefficient-eight
terminal-bracket budget. The native client uses the actual
`tiledArrowWeightedOriginCurrent` and its established fixed-bond bound. No
clock/measure/model, normalizing observable or reversal hypothesis is changed.

## Precisely missing

The separate age-zero/right endpoint is not contained in this pair
oscillation. In particular, no absolute interval maximum is dominated here.
One still needs an age-zero/right-channel inclusion or another absolute anchor,
compatible with a two-sided family and zero anchor, before deriving the sharp
positive bound; the initial right endpoint alone is not the required result.

Moreover, the current conclusion is annealed on tiled augmented quenched law
and does not provide original quenched Dynkin-law transport. Literal
`hpositive`, `hback`, the precise target `8I+(2-exp(-2T))D`, the full FCLT,
`qip`, `MainMomentStatement`, `thm:main` and O1--O3 remain open. The older
coefficient-12 absolute estimate is a distinct dependency, not a special case.

## Review and verification

The coordinator read both sources and independently reran exact-BASE/pin
reproduction. It checks shared lock, forbidden/read/UTF-8/empty oracles,
absolute and negative overlay tests, fresh warning-fatal main/client builds,
aggregate compatibility, regular native OLEans and every tracked/cached BASE
input. The retained replay is
`SMX6LQBE7_M8_COORDINATOR_REPLAY.log`.

The dynamic inventory has **54 entries = 53 main + one client**, including
nine canonical-private and 17 metadata entries. All 37 full available `@`
signatures plus the 17 explicit metadata entries are retained, with individual
permitted axiom reports and no unavailable attribution. Only `propext`,
`Classical.choice` and `Quot.sound` occur. The two modules match the accepted
package byte-for-byte.

`BUILD_SMX6LQBE7_M8_TARGETED.log` freshly elaborates both new modules and the
aggregate, giving **2,129 modules**.
`verification/run-SMX6LQBE7-m8-targeted.log` selects this package and the
previous adaptive-numerator audit: **2 of 1,328 unique registered audits**,
scanning all 2,129 local sources with permitted axioms only. Its detailed
inventory is `verification/OriginalBackwardStoppedRangeAudit.log`.

This is targeted cache-assisted verification, not a full gate or an endpoint
solution. Other campaign packages and the full gate remain pending.
