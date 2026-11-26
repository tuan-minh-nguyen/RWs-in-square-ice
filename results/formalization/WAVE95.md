# Wave 95: moment assembly, mixed cancellation and weighted reflection

**Verified scope.** Swarm `smwwt6ew5`, Lean 4.33.1 and pinned
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Six bounded submissions
are independently accepted: F, H, E, D, bounded C and bounded G. Directions B
and A abandoned after leaving useful artifacts; those are separately reproduced
by the coordinator and must not be called board acceptances. The complete integrated gate covering every accepted and late fragment passed
at **974 modules / 691 audits / 903 aggregate imports / 1,166 artifacts**.
Principal `qip`, conditional QIP, `thm:main` and `MainMomentStatement` remain
unproved. The swarm's `solved` state refers only to these fragment directions,
not to the paper's formalisation.

## Accepted F — explicit omitted forcing on the finite-orbit client (`d5/m3`)

`Analysis/ConstantStreamOmittedForcingClient.lean` supplies eight public
results. On any stationary model and a constant face field, the negative-X and
negative-Y omitted coefficients have exact $L^2$ norm one. On the genuine
`FiniteOrbitExample.model`, constant half-stream, the diagonal coefficient has
squared norm $8/16=1/2$ from a kernel-decided finite sum, hence norm
$\sqrt2/2$. Therefore the literal `axisOmittedForcingNorm` is
$2+\sqrt2/2>2$ and the existing `rect22`, axis-zero, mass-$1/4$ residual cap is

$$16+16(2+\sqrt2/2)^2=88+32\sqrt2.$$

The native response theorem specializes to this upper cap. It is not an exact
value of the response, a positive primal budget, a changing-cell estimate, or a
small-$\lambda$ asymptote. Its original eight direct/eight aggregate probes are
standard-axiom-only. The coordinator reran the member reproducer and checked
the complete baseline source/cache hashes.

## Accepted H — positive-mass actual cell moments (`d1/m8`)

`Probability/TiledCorrectorQjumpPositiveMassStatistics` and its client provide
ten declarations. For $0<\nu$, the actual weighted-cell minimizer obeys

$$\lVert p_\nu\rVert^2\le \lVert p_0\rVert^2+
 \nu^{-2}\lVert q_0-Sp_0\rVert^2.$$

The existing endpoint-half-weight energy estimate then yields the appropriate
fourth-energy bound. On the genuine coordinate datum, assuming
$\max(1,\nu^{-1})\le s$ and $2C\le s$, inspection of the source defect gives
$\lVert q_0-Sp_0\rVert\le s+2C$, so the bracket is at most $5s^4$ and the
native estimate is at most $50\,\operatorname{area}(U)s^8$. Integration over
the actual `jointLaw` gives `coordinateFourthCellMoment` bounded by the same
quantity and by $50N^2s^8$ on `squareRect N`.

For a changing bounded source family, this feeds the already integrated
sextic-tail input at $K=50$ in both axes. Retaining every separate radius,
growth, physical-scale and $k\ge2$ hypothesis, its sum bound has coefficient
$800mC_{\rm scale}$ from $16\cdot50$. The genuinely nonconstant `rect22FaceX`
client instantiates $\nu=1/4$ and $s=4$. This does not construct a paper cutoff
family or prove the radius-to-scale or small-$\nu$ relation. In particular the
condition $\max(1,\nu^{-1})\le s$ worsens as $\nu\downarrow0$. No QIP follows.

The coordinator reran `verify.sh`, obtained ten direct/aggregate standard-only
reports, and checked source and artifact inventories.

## Accepted E — a fixed beyond-unit finite-prefix exit (`d6/m4`)

`Probability/RawFiniteExitBeyondUnit` and its client provide fourteen
probes (thirteen permitted axiom groups and the axiom-free
`firstTwoEqualEvent`). On the existing deterministic diagonal environment,
outgoing east and south each have mass $1/2$ after every native translated
`prefixState`. At radius $a=3/2$, two equal directed choices first exit at
index two, whereas unequal choices, including a return, do not. The actual
`nextChoiceKernel`/Ionescu–Tulcea `compProd` gives skeleton probability $1/2$.

The independent rate-two clock's exactly-two-arrival event combines with this
prefix to yield

$$\mathbf P_{\rm real}(\text{realized exit at }3/2\text{ by }t)
 \ge \exp(-2t)t^2,$$

strictly positive for $t>0$ and at least $e^{-1}/4$ at $t=1/2$. A separate
explicit east–west–east–east path has first exit at index four. These results
are for one deterministic environment, one radius and a fixed finite prefix.
No uniform growing-ball escape law, general spatial restart, corrector bound,
Aldous estimate or tightness is supplied. The member `reproduce.sh` was rerun
successfully and its baseline inventory compared byte-for-byte.

## Accepted D — conditional covariance-to-moment assembly (`d2/m6`)

`Probability/QipMainMomentAssembly` and its client provide eight declarations.
The normalized full-plane annealed second-moment trace tends to two from the
literal `NormalizedIdentityCovariance`; weak path convergence is not used to
infer convergence of an unbounded product.

If explicit positive constants give both-sided bounds
$c\,t\sqrt{\log t}\le\operatorname{paperSpatialScale}(\bar s,t)^2
\le C\,t\sqrt{\log t}$ eventually, covariance supplies the native
`TimeLogBoundsFrom`. A new deterministic reverse transfer derives
`LaplaceLogBounds` from those time bounds using native nonnegativity,
interval/exponential integrability, rate-two-clock estimates and the existing
block inequality. The early finite interval uses a separately proved rough
majorant; the upper tail uses the block series and the lower tail the half
interval $[t/2,t]$. With $t=\lambda^{-1}$, this gives the exact native
`MainMomentStatement (fullPlaneAnnealedSecondMoment D start)`.

The literal corollary `mainMomentStatement_fullPlane_of_qip` therefore states

$$\text{two-sided squared-`paperSpatialScale` log bounds}+\operatorname{qip}
 \Longrightarrow
 \operatorname{MainMomentStatement}(\text{actual full-plane moment at }0),$$

consuming only `hqip.choose_spec.2.2`, the covariance clause. This is **not**
an unconditional `thm:main`, does not prove `qip`, and leaves the physical
$a_T=\sqrt T\,V(h_{\le\sqrt T})^{1/4}$ identification, its square
$T\sqrt{V(h_{\le\sqrt T})}$, cutoff variance and both-sided logarithmic scale
estimate undischarged. Neither path-convergence clause supplies product UI
here. Eight direct and eight aggregate logs are byte-identical and permitted-
axiom-only, and the rerun `REPRODUCE.sh` compares source/cache/status against
its baseline.

## Accepted bounded C — positive-mass one-axis AE obstruction (`d7/m7`)

`Probability/CorrectedNaturalNullVisibilityObstruction` and its client supply
eleven declarations. `CorrectedNaturalAEPrefixReconstruction` retains the
original observation and measurable-reconstruction interface, but relaxes
only strict-prefix equality to AE recovery on each good positive-count
stratum. On the nonconstant `diagonalArrowObservable` and deterministic
diagonal environment, define $E(l,u)$ by first gap in $(l,u]$, second gap
greater than one, and first choice south. Its exact native quenched mass is

$$\operatorname{ofReal}(e^{-2l}-e^{-2u})\,
  \operatorname{ofReal}(e^{-2})\,(1/2).$$

It has nonzero quenched mass for $0\le l<u$.

For $u\le1$, good-clock members of this cylinder have one arrival by time one
and the second after time one, and their axis-zero corrected past is the same
nonconstant $t\mapsto-t$. Non-atomicity of the first exponential gap lets one
choose two good, reconstruction-valid points with distinct first gaps after
removing any null set. Their equal corrected pasts and reconstructed prefixes
contradict the exact strict-prefix data. Hence no fixed-time-one or all-time
AE reconstruction exists for this interface. This extends the individual-path
counterexample to an AE/null-visible positive-mass obstruction. Acceptance
does **not** close the original joint two-axis visibility question: it neither
rules out an enlarged observation sigma-algebra nor settles general `hnull`
or null completion. All eleven direct/aggregate reports passed and the 2,828
source/cache inventory entries matched.

## Accepted bounded G — explicit maximal-winding complement (`d8/m2`)

`TorusLimit/BalancedMaximalWindingComplement` and client provide ten
probes. On each positive even torus, for every subset $S$ of exactly half the
rows and each global vertical orientation $v$, a truly native striped balanced
configuration is constructed. Horizontal arrows are constant on each
horizontal cycle and vertical arrows are constant, so the ice rule holds.
The horizontal signed sum is $2|S|-2m=0$, while the vertical signed sum is
$\pm2m$, so the added horizontal zero-winding condition fails. Both $S$ and
$v$ are recovered from the arrows, giving an injection of two disjoint striped
sectors beside the both-zero-winding configurations. Hence

$$N_{\mathrm{ZW}}(2m)+2\binom{2m}{m}\le N_{\mathrm{Balanced}}(2m).$$

With the actual balanced law, this yields $p_k<1$ and

$$0<\frac{2\binom{2(k+1)}{k+1}}{N_{\mathrm{Balanced}}(2(k+1))}
 \le \mathbb P_{\rm balanced}[\text{complementary winding event}]=1-p_k.$$

At size two the injected ratio is exactly $2/5$, the independently computed
actual complement. This does **not** bound any limiting density away from zero
or one: the explicit ratio may tend to zero, and the accepted cluster parameter
$p$ can still be zero or one without contradiction. No $\pi=\nu$, uniqueness,
mixing, complement moment, Gibbs identification or QIP follows. The source
DKKLM inspection was not used as a substitute for a volume-uniform comparison.
The coordinator checked the native winding predicates and reran the complete
reproducer: fresh client/root-plus-candidate aggregate, ten direct and ten
aggregate standard-only reports, identical source/cache inventories. Its
bounded acceptance closes this fragment direction only.

## Late independently reviewed A — weighted vertex reflection, not energy (`d4/m1`)

Only the successfully elaborating
`Analysis/CellJoinedReflectedFold.lean` is retained. Its nine declarations
construct the native weighted-rectangle triple and coordinate fold, prove
range/coordinate identities and at most $3\cdot3=9$ vertices per fibre, and
retain actual endpoint half-weights. Each coordinate weight is at most twice
the corresponding folded target weight, so vertex weights carry factor four.
Consequently the native `orderedVertexMoment` of the folded function is at
most $36=9\cdot4$ times its original moment. This is deliberately not a free-
cube factor-nine claim.

The failed `CellJoinedReflectedEnergy.lean` is excluded. Gradient orientation
at reflection seams, edge-fibre/cardinality bookkeeping and weighted energy
bounds were not finished; diagnostic `sorry` names printed in its failed logs
are goals, not a source accepted with a placeholder. Direction A remains
unaccepted. The coordinator replay compiled only the passing fold, the exact
root-plus-candidate aggregate with one additional import, and nine independent
full-`@`/axiom probes. `foldCoord` is axiom-free; the other eight use only
permitted logical axioms. Two harmless unused-hypothesis lint warnings remain.
Root source/cache hashes before and after the replica are identical.

The fold is a native weighted-rectangle adaptation of
`nitromannitol/Percolation-Cluster-Homogenization`, immutable revision
`14d0d209af3261da9a24da0e3f41426c69237885`,
`PercolationClusterHomogenization/Proofs/Cluster/SobolevFold.lean`, Apache-2.0,
upstream Lean 4.32.0. The coordinator checked the upstream source and licence
at that exact revision. Native endpoint weights and all weighted proofs are
re-elaborated here on Lean 4.33.1; no foreign OLean or Moser theorem follows.

## Late independently reviewed B — positive-count mixed cancellation (`d3/m5`)

`Probability/CorrectedNaturalMixedCurrentCompensation` and client provide
seventeen declarations. The actual history-dependent next-kernel calculation
has completed Hermitian product moment equal to outgoing-choice covariance
plus $1/4$ times the drift product. Centered holding eliminates only the
clock/choice cross integrals, not the spatial off-diagonal term. With
integrable innovations, the completed positive-index Doob density is AE equal
to that kernel moment.

On the $(a+1)$-arrival stratum at positive deterministic $s$, with the literal
conditional quenched law, the complete mixed current plus unfinished residue
has conditional mean zero on `realTimeStratumPast`:

$$\mathbb E[\text{current occupation}\mid\mathcal P]=
  \text{completed Hermitian bracket density},$$
$$\mathbb E[\text{unfinished Hermitian residue}\mid\mathcal P]=
  -\text{completed Hermitian bracket density}.$$

The self term $R_i\overline{R_j}$ and both past/current product terms remain.
Using overshoot mean $2^{-1}$, density strict-past measurability and an
explicit norm cap, the equivalent mixed corrected product minus fixed-time
occupation minus the completed-holding residual also has conditional mean
zero. The nonzero-raw-walk diagonal client specializes this to axes zero/one
and time/count one. It does not set the observable, off-diagonal product,
current correction, or holding residual to zero.

This is late-reviewed, not a board acceptance. Neither the initial no-arrival
stratum with bottom past, all-count pre-stopping projection, joint-natural
tower restriction, common continuous-time version, mixed martingale nor
normalized covariation is proved. Prefix/null-visibility remains an explicit
blocker. Seventeen direct and aggregate full-schema checks and independent
axiom reports passed on rerunning `verify.sh`, without diagnostics, with only
permitted axioms and unchanged root source/cache. The script's baseline is
regenerated at replay time; its older 960-path integrity receipts are retained
and are not misreported as a final root gate.

## Verified integration and evidence

The wave adds **14 source modules, eight direct audits and 87 unique public
declarations** to Wave 94. Eleven accepted-member modules contribute 61
probes, and the two separately reviewed late fragments contribute three
modules/26 probes. No abandoned direction was retroactively accepted. All
new declarations have full-`@` direct and independent aggregate schemas plus
independent axiom reports.

The staged 969-module and 972-module gates passed, with 13,193 and 13,243
permitted axiom groups respectively, before the final density package was
added. Its two new candidate modules were then freshly compiled with the exact
combined 903-import aggregate, and its ten direct and aggregate reports
matched. With that package registered, the complete gate passed at
**974 modules / 691 audits / 903 aggregate imports / 1,166 artifacts**. The
whole report has **2,337 unique integrated probes**, **13,263 permitted axiom
groups** and **47 unique axiom-free declarations**, with only `propext`,
`Classical.choice` and `Quot.sound`. No custom axiom, `sorryAx`, `native_decide`,
`unsafe`, `opaque` or unelaborated candidate is included.

For counting diagnostics only, axiom-free names are distinct, whereas each
axiom group is reported once directly and once through the aggregate. The two
older definitions and the new `firstTwoEqualEvent` are still
counted once despite their two reports. Counting report occurrences instead
caused one preliminary coordinator arithmetic warning; it was corrected from
the raw logs and is not a proof-status discrepancy.

The final evidence is [`BUILD_974.log`](BUILD_974.log) and
[`verification/run-974.log`](verification/run-974.log), with numerical checks
in `verification/wave95-targeted-pass.json`, hash receipts in
`verification/run-974-checkpoint.sha256`, and source/audit hashes in
`verification/wave95-sources-and-audits.sha256`. The previous 969 and 972
module gates are preserved rather than overwritten and do not include all
late/accepted additions. No from-empty rebuild is claimed: compilation was
incremental against the verified baseline cache, with fresh new modules and
aggregate. The two harmless unused-hypothesis lint warnings in the late fold
remain reported. The member reproductions use private cache overlays; their
root source/cache integrity checks are not themselves the full-root gate.

No theorem statement was weakened or replaced during integration. The final
conditional corollary still has its exact covariance and scale hypotheses.
The mixed result is still positive-count-only and the fold is still a vertex
moment bound. A closed board and these native fragments do not prove `qip`,
conditional QIP, `thm:main` or `MainMomentStatement`.

## Remaining work for the next wave

The zero-arrival mixed case and subsequent all-count joint-natural projection,
genuine joint visibility/null completion, reflected-gradient seam energy,
physical cutoff/`sbar` identification, a nonlocal volume-uniform winding
comparison, singular raw/phase norm compatibility, actual changing-cell
statistics, and paper-normalized terminal UI/covariance assembly remain open.
The conditional small-mass response, complete normalized covariation, maximal
path/tightness, corrector removal and actual stationary Gibbs/sign/radius
inputs are not supplied by this wave. `QipMainMomentAssembly` must not be
cited as discharging those hypotheses.
