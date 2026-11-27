# `smwz4o153`: potential statistics and native cutoff-zero fidelity

## Scope

Three accepted packages have been integrated as six library/client modules and
three audits. `AESaturatedFairLocalStatistics` develops the actual-phase-joint
potential and massive-primal statistics. `AESaturatedFairLocalMass` supplies
a separately written proof of the same Poincare core together with its distinct
residual-current assembly; the overlap is a cross-check, not a second
mathematical advance. `NativePhaseJointMultiplicityDictionary` gives the exact
raw/one-copy relation and connects the literal fair cell to the native
cumulative normalized field at cutoff zero.

All three members' replay scripts passed and the coordinated directions are
accepted only with the restrictions in this report. They are bounded pieces of
the paper's argument. `qip`, `E1`, changing-scale
`celiso/celshort/celwide/celall`, the physical response limit,
`MainMomentStatement` and `thm:main` remain unproved.

## Actual cell potential and massive-primal comparison

For any `FiniteRangeMap` on a finite cell `U`, the first package puts
$$P=\int \texttt{Rect.vertexInner}\,u\,u,\qquad M_\lambda=2\lambda P+\nu G,$$
where `u` is the actual zero-boundary `localPotential` and `G` is its
Dirichlet-gradient second moment. It proves
$$P\le U.m^2G,\qquad M_\lambda\le(2\lambda U.m^2+\nu)G.$$
The normalized vertex norm, positive weight, finite-measure integrability and
truthful horizontal-radius factor are all explicit; there is no unweighted or
asymptotic radius substitution.

On the literal `augmentedPhaseJointCellDataMap` over
`(law D).prod(offsetLaw U)`, the matched fair response evaluation gives the
coarse quadratic rather than assuming a new `celiso` input. With native unit
axis `p`, `P_datum=(p,s*p)`, `s=fairSbar` and `d=fairDefect`, the package proves
$$P\le(2/\nu)N^2s,$$
$$\left|M_\lambda-(s-\nu)\right|\le
 2\lambda N^2G+s\sqrt d,$$
and, when `1 <= s`, `d <= 1` and `lambda*N^2*s^2 = 1`,
$$M_\lambda\le((2+\nu)(2/\nu))s.$$
Here `d <= 1` remains a real hypothesis. The nonzero dihedral/reversal
augmented client introduces it only as the premise of an implication; positivity
of matched local energy is not misrepresented as small defect.

Three exact legacy identifications apply to the old `fieldCellDataMap` over
`jointLaw D U` alone: `cellPotentialMoment` is stationary
`tiledPotentialValue` squared, and `cellMassivePrimalMoment` equals
`twoJointMassiveEnergy` and `celmass2Primal` without deleting the `2*lambda`
mass. Those equalities do not assert that the phase-augmented product law is
`jointLaw`. No global `FiniteRangeFaceField` is fabricated.

The independently written `AESaturatedFairLocalMass` package adds
`augmentedResidualCurrentSq`, `augmentedResidualSeamSq`,
`augmentedResidualTransverseSq` and their full sum. For either matched axis,
the complete assembly obeys `nu * full = s*d`. Discarding only the proved
nonnegative seam/transverse corrections gives the two-axis current bound.
This is not a proof of `U4`, `N4`, `N2xi` or either omitted-stream tail.

## Raw versus one-copy normalization

The second, distinct library identifies
`saturatedSummand = componentMultiplicity * normalizedSummand` on every active
marked component. Raw and one-copy fields are consequently not interchangeable
by renaming. A finite component with `dualRadius <= 1` must be a singleton,
using `SingletonComponent.one_lt_dualRadius_of_mem_ne`. Thus every active
marked component at dyadic level zero has unit multiplicity.

It follows unconditionally at cutoff zero that the literal
`augmentedPhaseJointCellDataMap`, its `localPotential`, its Dirichlet gradient
and the integrated second moment coincide with those of the native
`cumulativeNormalizedPhaseField`. The common carrier is again the original
phase-law product with uniform offsets. The corresponding matched fair
`celener` theorem transports `|nu*gradientMoment-(s-nu)| <= s*sqrt d` to this
literal field, retaining finite-component hypotheses, reflection/transposition/
height-reversal invariance and `d <= 1`.

The successor identity says that a later cumulative cutoff is the previous
field plus the next normalized dyadic band. No zero-band equality has been
promoted over that additional field. Conversely, a genuine sixteen-environment
orbit client gives an active nonzero cutoff-zero raw value; a separate
four-mark defect sample proves the normalized summand and normalized complete
component are exactly one quarter of the raw values, and therefore unequal.
That obstruction does not construct a positive residual or refute the matched
residual estimate.

## What remains open

The missing work includes a raw-to-normalized response dictionary at positive
cutoffs, the exact successor-corrector system with all cross terms, a correct
phase-lifted bounded-covariant response carrier, and actual scale-dependent
control of `d`. The independent higher moments and omitted-stream inputs must
be instantiated on that carrier. These statistics do not construct the
intended plane law, identify `fairSbar` with spectral variance, prove a
changing-scale contraction, establish `d -> 0`, or supply E1, physical response,
QIP or the main moment theorem.

## Validation and cache accounting

The three root audits check 21, 20 and 32 declarations respectively (73 in
total), including locally generated instances. Every declaration uses only
`propext`, `Classical.choice` and/or `Quot.sound`, as applicable. Library
`#check` blocks were moved to audit-only files; bare member imports became
canonical `SquareIce.*` imports; the source libraries do not import the root
umbrella.

The focused canonical integration compiled all six libraries/clients, the
root aggregate and all three audits before any root file was written. The
subsequent dependency-aware full gate compiled these six sources and the root
aggregate again, with 1347 cached modules. It verified **1354 local Lean
sources** and **874 registered audits**, with **22,411 permitted axiom groups**
and **348 axiom-free declaration reports**. The broadened forbidden-construct
scan passed. Build/audit elapsed **1195 seconds**; the before/after frozen-input
fingerprint was `39f1ab902034c343793dbef33e3a788112bd6a4818120946e98e27cb572d2486`.
This is an incremental, cache-assisted proof build, not a from-empty rebuild
or a count of newly completed paper theorems.

Evidence: `BUILD_1354_dependency_aware.log`, `verification/run-1354.log`,
`verification/final-1354-gate.json`, `verification/source-1354-scan.txt` and
`SMWZ4O153_INTEGRATION.sha256`. The generated unrelated
`verification/IntegratedAudit.log` change is left out of the package manifest.
