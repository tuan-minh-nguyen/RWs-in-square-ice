# Wave 57: completed-arrival martingales and a faithful QIP statement

The full **593-module / 391-audit** checkpoint passes, integrating the final
four accepted contributions of `smwt0y9n5`. All eight goals of that swarm
were checked individually; they are bounded mathematical progress, not the
completion of `thm:main` or `qip`.

## Continuous-time and bracket development

`CompletedArrivalTwoTime.lean` proves generic Banach-valued unbounded optional
sampling using a fixed stopped-time sigma algebra and an ordinary finite
approximation. It proves monotonicity and the actual completed-arrival
`Filtration`, with a genuine real-indexed stopped completed-jump `Martingale`.
The continuous residue is kept explicitly:
`E[Y_t | F_(tau_s)] = Y_s + (E[R_t | F_(tau_s)] - R_s)`.  This FILTRATION
contains the next arrival and is NOT the smaller continuous-path natural
past. No false residue-zero or continuous-path martingale claim is made.

`RealTimeStrongMarkov.lean` relates the immediate residual overshoot and
outgoing choice under the exact conditional product kernel Exp(2) times
`nextChoiceKernel` on a positive-count straddle. Its correction is explicit,
and the conditional centre cancellation on the actual real-time pre-jump past
is proved, including the initial empty-history case. It does not assume the
whole future skeleton or full straddling gap is independent/exponential.

`CompletedJumpSecondMoment.lean` proves exact second moments of the completed
innovation and completed process. The nuanced density is the actual integral
against the history-dependent outgoing-choice kernel plus one quarter of the
squared drift norm, with the rate-two holding second moment computed from
`Exp(2)` by integration. The cross terms are handled by true L2 pull-out and
zero conditional innovation mean, not any fourth-moment or bracket shortcut.
These are one-step predictable-bracket inputs, not a normalized FCLT.

## The actual invariance target

`QuenchedJ1Statement.lean` constructs bounded-horizon cadlag paths and the
usual local `J1` infimum over increasing order-isomorphisms along with the
reverse/composition distortion proofs. It therefore provides a true
pseudo-emetric and Borel space for these horizon local time-change metrics,
and transports the correct normalized original walk path and standard
planar Brownian paths. `qip D sbar` is now a **definition** including pi-AE
quenched and annealed local path convergence, and full I2 covariance
convergence. The axis and diagonal-sum covariance premises are proved to
imply the full matrix target through root polarization. It is not asserted.

Not proved are global bounded-horizon equivalence/Polish data, physical cutoff
identification, continuous natural-path martingale and normalized bracket,
actual tightness/FCLT/corrector removal, or the real limit. The statements of
open DKKLM/DCHLRR obligations remain external rather than being hidden by
these target/process interfaces.

## Evidence

[BUILD_593.log](BUILD_593.log) builds all 593 modules.
[verification/run-593.log](verification/run-593.log) ends `Verified 391
audits and scanned 593 local Lean source files.` Audit reports use only
`propext`, `Classical.choice` and `Quot.sound`. Entire independent audits
cover all 27 QuenchedJ1 statements, 20 CompletedArrivalTwoTime statements,
14 completed-jump second-moment statements (plus aggregate checks), and 17
RealTimeStrongMarkov declarations. New imports are one aggregate per file
unique at root and source copies/original forests remain untouched.
See [wave57-sources-and-audits.sha256](verification/wave57-sources-and-audits.sha256)
and [run-593-checkpoint.sha256](verification/run-593-checkpoint.sha256).
