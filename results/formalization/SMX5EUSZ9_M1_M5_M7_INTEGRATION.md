# SMX5EUSZ9 late m1/m5/m7 integration

## Review status

These three submissions were read in full, judged separately, and reproduced
afresh before acceptance. `smx5eusz9` ended solved for six independently
accepted bounded packages; two directions ended without solutions. Solved
means those bounded statements were checked, never that O1/O2/O3/QIP/main is
complete. The late packages were excluded from the previous 1,966/1,234 green
checkpoint and are integrated separately here.

`SMX5EUSZ9_M{1,5,7}_COORDINATOR_REPLAY.log` preserves the actual coordinator
runs. The current submitted sources match the hashes tested by those runs.
Every new source/audit was freshly elaborated with warning-as-error enabled,
with permitted axioms only, and the frozen base's complete source/OLean digest
was unchanged around the three reproductions. A comment-stripped scan found
no forbidden construct.

For subsequent reviews, the exact published baseline `6313644` is available
at the separate clean worktree `.scratch/o123-publication-6313644`, including
its own exact-cache artifacts. The current fifth integration worktree is not
a dependency source that is claimed to remain frozen while modules are added.

## m1: mixed natural-time compensated products

`ObservedFiniteSegmentPredictableProduct` proves a mixed fresh-clock product
moment, with independent rate-two residual clocks but arbitrary correlated
bounded predictable spatial coefficients. Its second moment is 1/4 and the
conditional fresh moment is evaluated on the entire completed prefix.
The resulting covariation is strongly predictable on `observedFiniteFiltration n`;
its conditional expectation and compensated-product martingales use the
actual finite clock/spatial measure and original `observedFiniteKernel`.
The inverse-square amplitude normalization, zero tail, fixed-window identity,
and both mixed lag terms are kept explicit.

`ObservedNextChoicePredictableProduct` instantiates this with real parts of two
literal next-choice observables. It proves finite/full and actual-kernel
clients, exact arrival/real-time window residuals, càdlàg regularity on a
good clock fibre, symmetry/Cauchy--Schwarz, and recovery of the diagonal
physical bracket. The occupied integral retains the unfinished holding term
separately from completed-arrival covariation.

Independent reproduction checked 37 core plus 28 physical declarations.
Source hashes are `d5028af9f7bb2eee81a7381ae4c1f834c3769ae00869022092aec50dc2297f9b`
and `b5f40aac275c68c131097af6985513b9be214d3b6d4feca37fee6df550a48694`;
the audit hash is `d6913d4440e152150fd37b72802808e3dec23424c73cdaa96d2332a7b6975497`.

This is not a continuous-time martingale/predictability theorem, an actual
corrected-natural representative, an arbitrary spatial optional-stopping
result, a vanishing unfinished/mixed-lag budget, a normalized bracket limit,
qcur, tightness or QIP.

## m5: separated actual sign cylinders

`ActualSeparatedSignMoments` proves the exact factorization of arbitrary
real observables of disjoint finite sign cylinders. The proof partitions one
uniform Boolean law with `splitSigns`, then transports it through the actual
finite flip-generated sign law using equicardinal sign fibres. This is a
finite-uniform theorem, not an added independence premise or a stationary
surrogate.

The `HeightEnsemble` statements retain the nonempty complete-selected-field
conditioning fibre. Nonlinear band observables with arbitrary real
coefficients factor on disjoint index sets, and a band's odd mean gives the
zero cross-moment against the square of a disjoint band. A genuine four-height/
two-component nested ensemble exercises the statement. Thirteen declarations
were dynamically checked, including generated ones and the eleven principals.

Source/audit hashes are `be614ca955e597d13a934a967459a5e0e7944b1e8657319a09cf12fc229c7cae`
and `0fbc8ca4aa7ac27bb84fc5ae4b6a607067755f38e7ab54c06bec9e8287d5fb28`.

Still missing are coherent disjoint cylinder representations on the intended
full-plane model, correct coupling marginals, exterior/independent-region
factorization, boundedness/integrability transport and the failure-probability
bound. No far-cell covariance or Ray–Spinka decay follows.

## m7: native colour restriction and arrow boxes

`RaySpinkaNativeColoringLocalDetermination` reconstructs the native
alternating-extension environment through the actual `heightColorEquiv` and
proves the exact pushforward `nativeEnvironmentLaw` from the finite proper-
colouring uniform law, not an auxiliary measure.

Colours in radius R+1 determine both native coordinate arrows in radius R:
the extra vertex is needed for the two endpoints. Integer heights are cast
to modulo three and lifted back using the literal ±1 alternative, so modular
congruence alone is not mistaken for arrow equality. Label coverage and
restriction equality remain hypotheses. The literal cumulative-cell,
centered product and adaptive-common-interior-support clients preserve
the existing arrow radius plus one, stationary-model/hfinite premises, phase,
offset, dyadic cutoff, cell anchoring and centering values. The coupling
support theorem assumes no success probability or independent regions.

The accepted source contains its own audit block and is installed unchanged,
with SHA `01145227d196328810948d44128dfaef8f026938ae232608d2ae56c9e548977c`.
The separately registered canonical-module audit independently checks all
14 current-module declarations (public/generated=14, private=0) with full
signatures and permitted axioms. It checks the complete module inventory
rather than treating the ten principal public names alone as sufficient.

No actual S.pi law identification, full coupling, cross-region
factorization or coverage probability is inferred. The actual signed far-cell
covariance remains untouched.

## Targeted integration checks

`BUILD_SMX5EUSZ9_M1_M5_M7.log` passes the canonical build with 5 freshly
elaborated modules including the umbrella, for 1,970 source modules in total.
`O123_SMX5EUSZ9_M1_M5_M7_TARGETED.log` executes all three new audit files
(not merely the files bearing the audited names), scans all 1,970 sources,
and verifies 3 of the 1,237 registered audits with allowed axioms only.

The full 1,237-audit gate remains required on this candidate. The main
manuscript, original reflected law, external Jordan exhaustion, regularized-
band qtail, genuine separated-region covariance, untruncated phase multiplier
and changing-cell scale recursion remain open. No O4 work, development-folder
removal, cache-free release, or `main` advance is included.
