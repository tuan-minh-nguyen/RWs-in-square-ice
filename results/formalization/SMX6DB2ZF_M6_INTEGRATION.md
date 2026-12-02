# SMX6DB2ZF m6 integration — coefficient-twelve backward interval

Parent: `5b650056e981b7f09b4fcaa842492d1e2eb40c2f`.
The eighth accepted successor package adds two canonical probability modules
and one registered dynamic audit. It sharpens the annealed bracket coefficient
from 18 to 12, while keeping the exact refined drift and all other
statistics unchanged. It does not prove coefficient 8, quenched `hpositive`,
original `hback` or QIP.

## Mathematical scope

The actual original residual at an arbitrary real time is its terminal value
minus completed-arrival value plus unfinished-age drift. A three-term square
inequality supplies
`H ≤ 4Q + 2R + 4D`.

Here `Q` is the normalized original terminal residual square, `R` is the
literal terminal-anchored reversed completed-arrival maximum, and
`D=(4*B*T)^2`. The inequality uses nonnegativity of residual squares, the
literal completed maximum bound and the exact `0≤age≤T` inequality.

Integrating terms uses the already-established one-adjoint-fibre terminal
budget and the unchanged stopped completed-arrival maximum budget after exact
countwise reversal. Thus the terminal contribution is at most `4*A` and the
completed contribution at most `2*(4*A)`, giving positive-count estimate
`12*A + 4*D*P(N_T ≠ 0)`. No stratum weights are discarded or paired with an
unbounded sequence of separately relaxed brackets.

Exact Poisson count mass replaces the positive-count probability with
`1-exp(-2T)`. The old coarse zero-count bound costs `D*exp(-2T)`.
Combining strata therefore gives the full annealed estimate

`H ≤ 12*A + ofReal((4-3*exp(-2T))*D)`.

Terminal count, measure, positive/zero strata, norm, stopping time and
left-limit backward processes are not altered. This is an analytic sharpening
from the existing constants, not a claim of a sharper natural stopped
martingale estimate or an adjoint-law replacement.

The native `lintegral_tiledOriginalBackwardResidualIntervalMaxSqENN_le_exactCountMass_twelve`
client applies this to the actual `tiledArrowWeightedOriginCurrent`, using the
preexisting genuine fixed-bond witness, not a fresh current-bound hypothesis.

The literal quenched positive-count `hpositive`, coefficient 8, original
`hback`, O1--O3, `qip`, `MainMomentStatement` and `thm:main` remain open.

## Verification

`SMX6DB2ZF_M6_COORDINATOR_REPLAY.log` independently reruns exact BASE/pins/package
and protected source/cache checks, proper lock and absolute-source CP overlays,
fail-closed forbidden/missing/directory/comment/empty-input oracles, allowed
ordinary decide, empty-log warning-fatal native source/client/audit/aggregate
elaboration and before/after integrity of all **5,968 tracked inputs and 2,090
cached OLEans**.

The complete inventory has **4 main entries + one client entry**, all with
full `@` signatures and individual allowed axiom reports and no private or
metadata-only entries. Only `propext`, `Classical.choice` and `Quot.sound`
occur.

The two modules and audit match the accepted package byte-for-byte.
`BUILD_SMX6DB2ZF_M6_TARGETED.log` freshly elaborates both canonical modules
and the aggregate and repeats the dynamic inventory. The measured local
candidate checkpoint is **2,103 modules / 1,315 unique registered audits**.
The full registry/publication gate follows separately.
