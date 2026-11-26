# Wave 99: cumulative cutoffs, marked visibility and small-mass jumps

**Board and review state.** Swarm `smwx4shf8`, Lean 4.33.1 and pinned
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, developed from the
verified Wave 98 mathematical root `bbd517608f736706c73dd3ecd6b3dba69c2aac1a`.
All eight directions ended and seven bounded directions were accepted:
H arbitrary-optional stopping windows, D non-singleton component signs,
E corrector-marked visibility, G exact phase-closure obstruction, C explicit
small-mass full-process jumps, F a common completed-arrival mixed residual,
and B real corrected/annealed terminal moments. Direction A ended without a
formal submission. Its native module and client were reviewed independently
and reproduced by the coordinator as a **late artifact, not a board
acceptance**. Literal `qip`, conditional QIP, `thm:main` and
`MainMomentStatement` remain unproved.

The packaging scope is 16 source modules, eight direct audits and 145 public
declarations. The accepted packages contain 115 declarations and the late
cumulative-spectrum package contains 30. Every declaration has one direct and
one matching aggregate full-`@`/axiom probe in the candidate review, and the
integrated axiom audit contains 145 new unique probes.

## Accepted H — countable arbitrary-optional stopping windows (`d1/m2`)

`ContinuousCorrectedCountableStoppedWindowFourth` and client provide ten
declarations. For a nonempty countable family, both endpoints of each ordered
window are arbitrary bounded corrected-natural real optional times, with no
countable-range condition. The simultaneous running maximum satisfies

`E[(sup_q ||X_(σ_q)−X_(τ_q)||)^4] ≤ 16 * continuousCorrectedFourthMomentBudget F T`.

Each stopped value is dominated by the established deterministic-horizon
path maximum, giving the constant 16 from the triangle inequality rather than
from the family's cardinality. Countability of the family supplies AE
measurability, domination supplies integrability, and the same normalization
holds after division by a deterministic fourth power with inverse-zero
semantics retained. The client constructs the actual finite-grid spatial hit
on `{1/2,1}` at `closedBall 0 1` and adds lag `1/2`, proving the required real
natural stopping and common-horizon facts.

This estimate is at a fixed horizon and is not lag-small. It supplies no
uncountable supremum over all stopping rules, Aldous modulus, all-time or
scale-uniform growth bound, changing-corrector maximum, bracket limit, `J₁`
tightness or corrector-removal theorem.

## Accepted D — exact non-singleton sign sector (`d2/m8`)

`NonSingletonActualComponentSigns` and client provide eighteen declarations.
The zero defect four-torus sample has `complementComponent ... seed = envelope 0`
exactly, rather than merely an enclosing envelope. The previously missing
reverse inclusion uses explicit admissible diagonal paths through the four
component points. An explicit clopen finite-height `defectCylinder` pins all
needed component and neighbour values. On every full-plane environment in
this cylinder, the same component equality holds, yielding literal
`FiniteComponentAt`, `ncard = 4`, and physical `oddSpin = -1` at every literal
component point.

The actual stationary full-plane four-torus translation-orbit law strictly
charges this cylinder because the uniform pushforward preimage contains the
exhibited sample. The client proves a distinct second point `(3,0)` and its
sign `-1`; no exact numerical cylinder probability is inferred because other
orbit indices could agree on the finite support.

This is a bounded local deterministic sign sector. It does not prove fair,
independent or conditional selected-spin laws, arbitrary/nested component
geometry, a radius value or tail, volume-uniform/cluster positivity,
full-plane component finiteness, or DKKLM/Gibbs identification.

## Accepted E — corrector-marked first-prefix visibility (`d5/m4`)

`CorrectedNaturalCorrectorMarkedVisibility` and client provide 26
declarations. The observation explicitly adds the first gap, both axes of
initial/terminal-count corrected state, and initial/terminal scalar correctors
to the original joint corrected path. It is a measurable function of the
native quenched clock/choice space and induces `correctorMarkedPastSigma`.

On every good one-arrival stratum, the terminal count is one, so the exact
identity corrected state = raw displacement + corrector makes the observed
state-minus-corrector difference the literal first raw spatial jump. A total
four-way decoder retrieves the directed first choice and the first gap, hence
`realTimePast 0`, pointwise and without null completion. The client preserves
the Wave 98 collision: old corrected paths coincide while actual terminal
corrector marks are `-3` and `-2`, causing enlarged observations to differ.
Concrete witnesses reconstruct their distinct pasts, and a prescribed-east
nonzero-mass cylinder reconstructs under its explicit good-clock hypothesis.

The extra state/corrector marks are inputs to this observation, not proved to
be generated by the old corrected filtration. This discharges neither the old
prefix reconstruction `R` nor null visibility `hnull`; it proves no arbitrary-
prefix, general filtration, predictability, normalized covariation or QIP
result. The previous unenriched positive-mass obstruction remains intact.

## Accepted G — exact old-closure obstruction and phase defect (`d6/m7`)

`SingularSheetPhaseClosureObstruction` and client provide twelve declarations.
For summable `K`, every singular-Wiener operator `S+T_K` is at exact distance
`π` from the summable raw-convolution image, not merely outside it. The lower
bound follows by reducing a comparison to the sharp Wiener obstruction, while
choosing `L=K` realizes `||−S||=π`. No sequence of summable raw convolutions
can therefore converge in operator norm to such an `S+T_K`, excluding each as
the raw target of the old summable-kernel `PhaseNormClosure` wrapper.

Separately, the scaled cutoff-one defect is represented by the same scalar
multiple on both actual phase APIs, has phase norm bounded by raw norm at the
same exponent, and tends to zero in phase operator norm. The four-torus
vertical-arrow client is nonzero at every stage and has exact inverse-scale
norm multiplication. This does not represent the singular sheet or any full
`A_N` on the phase side, fit the old closure premise, exclude another
non-summable or strong-topology route, or prove general CCW/Mikhlin transfer.

## Accepted C — explicit small-mass full-process budgets (`d7/m1`)

`SmallMassFullFieldQjump` and client provide fourteen declarations. Without
assuming `ν⁻¹ ≤ s`, the exact constant-competitor factor is

`smallMassFourthFactor ν s = (1 + 4*ν⁻¹^2*s^2)^2`.

With `0<ν`, `1≤s` and `2*G.bound≤s`, cell fourth energy is at most
`2*|U|*smallMassFourthFactor` and full-field fourth moment is at most
`16*|U|*smallMassFourthFactor`. The uniform potential band is rebuilt through
the actual Dirichlet/Poincaré estimate, so the rate-two clock comparison still
applies. For `0<ν≤1`, the resulting actual full-process envelope is

`800 * timeCut(t) * |U| * ν⁻¹^4 * s^4`.

On the literal normalized dyadic band, square radius `N` and canonical
amplitude `A_n` yield `800*timeCut(t)*N²*ν⁻⁴*A_n⁴`, with both amplitude
compatibility conditions proved internally. Paper normalization gives
`800*m*|U|*ν⁻⁴*sCell⁴/(T*s²)`. The nonconstant east-arrow client uses `ν=1/4`
and `s=2`, genuinely outside the old `s≥4` regime, and bounds the full process
by 13,107,200.

The common AE component-finiteness input remains. Dyadic summability still
uses explicit `A_n²≤Cscale*s_n²` and `Summable(N²*ν⁻⁴*A_n²/2ⁿ)` hypotheses;
no physical scale/radius/tail law or uniform `ν→0` asymptotic is proved. This
is not quenched selection, tightness, corrector removal or QIP.

## Accepted F — common completed-arrival mixed residual (`d8/m3`)

`CorrectedNaturalCommonOptionalRepresentative` and client provide nineteen
declarations. A native next-holding conditional-kernel estimate controls the
mixed bracket density by the sum of two axis energy caps. The absolute
conditional holding increment retains integration over every completed-arrival
past. Consequently, under explicit stopping-time, AE-finiteness and summable-
tail hypotheses, the mixed stopped holding defect is integrable and has zero
mean; same-stopping-time completed/holding residual integrability follows.
The first-arrival specialization uses the already proved finiteness and tail
inputs.

The first-arrival completed/holding residual is strongly adapted and
integrable on `completedArrivalRealTimeFiltration`. On one common AE good-clock
event, its real extension is càdlàg and for every nonnegative time the actual
two-axis product equals fixed occupation + current/unfinished correction +
completed/holding residual. The current occupation and all unfinished
self/cross terms remain unchanged. An exact `count+1` identity supplies
first-arrival consistency, and the axes-0/1 client at time `1/3` has nonzero
drift.

This is not all-time UI, arbitrary real ordered optional sampling, a
conditional-expectation right version on the joint corrected-natural past,
normalized predictable covariation, a bracket limit, residue disappearance,
tightness, corrected covariance or QIP.

## Accepted B — real corrected and annealed terminal moments (`d3/m6`)

`PhysicalCorrectedTerminalRealMoment` and client provide sixteen declarations.
The real and imaginary parts of terminal second moments are partitioned
exactly; a genuinely real-valued corrector makes the continuous corrected
process real, including the regular/fallback clock. On an arbitrary filter,
convergence of actual normalized physical occupation, inverse-square scale
converging to zero and eventual positive time imply the normalized real
corrected terminal-moment limit, with outgoing-current and complete
unfinished self/cross residue explicitly controlled.

The new environment-preserving annealed Tonelli identity reassociates the
actual clock × (environment × choices) sample to environment × (clock ×
choices) without forgetting the environment. Under fixed-time `MemLp`, the
annealed squared real terminal coordinate equals the environment integral of
the normalized quenched real moment. An AE occupation limit and one explicit
integrable eventual dominant then give the annealed real corrected
second-moment limit, in precisely the coordinates used by the accepted
polarized covariance reduction.

The physical occupation limit, integrable dominant and fixed-time `MemLp`
statistical inputs remain unproved. The corrected `(e₁+e₂)` moment to two,
off-diagonal limits, and separate walk-minus-corrected residual `L²`
negligibility remain open. The explicit diagonal residual has exact second
moment `(a_T⁻¹*T)^2`, not zero. No covariance, QIP or main-moment theorem is
claimed by this reduction.

## Late independently reviewed A — cumulative nonperiodic cutoff (`d4/m5`)

`CumulativeNonperiodicSpectral` and client provide thirty declarations. This
package ended abandoned on the board and is **not an accepted direction**. Its
unsubmitted but compiling sources were inspected and independently replayed
by the coordinator. It defines the one-copy cumulative activation event by a
finite component, nonzero potential and `dualRadius ≤ 2^N`, and proves it is
exactly the union of the corresponding native dyadic bands. Disjointness of
bands gives the per-seed partial-sum formula. On a component whose radius is
already within the cutoff, the marked cylinder is exhausted and the literal
normalized-height increment is reconstructed.

`cumulativeNormalizedPhaseField` is a finite sum of genuine bounded covariant
one-copy dyadic fields on the same nonperiodic augmented carrier; its `L²`
observable translates through the literal action and equals the sum of band
observables. `cumulativeSpectralWeight` and `cumulativeZeroAtom` retain the
zero mode. At level one, both spectral weight and total second moment contain
an explicit real cross-mode pairing. Additivity is equivalent to that pairing
vanishing; it is not inferred from conditional signs or separate-band
Parseval. The zero atom has the same cross-mode term, and a supplied periodic
resolution still gives a zero-aware spectral-energy sandwich around the new
cumulative field.

The explicit singleton orbit sample is active at radius level zero and gives
a nonzero normalized cutoff contribution throughout nested future levels.
This does not prove a nonperiodic spectral measure, all-translate or
conditional-sign orthogonality, cumulative additivity, corrected mass,
original-height `qhcomp`, small-mass response, a Gibbs/DKKLM law or QIP.
Component finiteness remains an explicit AE input wherever required.

## Independent replay and remaining obligations

All seven accepted packages were independently reread and rerun with their
member reproducers. The late cumulative package was rebuilt independently in
a clean coordinator overlay together with its client, direct audit and exact
947-import baseline plus two candidates. All eight candidate checks used only
`propext`, `Classical.choice` and `Quot.sound`, found no forbidden proof
placeholders or foreign artifacts, and left the root sources/cache untouched.
These private replays are evidence for candidate review, not for the final
whole-root integration gate.

The next unresolved mathematical gates are the actual cumulative corrected
mass and physical small-mass response; the original-height `qhcomp` and
simultaneous component/sign/radius laws on the intended full-plane model;
physical changing-cell statistics and the remaining scale comparison/tail
series; the corrected axis and plus-axis moment limits and separate residual
second-moment negligibility; availability of state/corrector marks or another
valid common observation in the natural filtration; a normalized natural
predictable covariation; phase representation of the singular sheet;
maximal-path/Aldous/`J₁` tightness and corrector removal; and final
Whitt/Green–Kubo/Tauberian assembly. A solved fragment board and increasing
module/audit counts do not establish `qip`, conditional QIP or the main
moment statement.

## Verified integration gate

The full coordinator-owned incremental gate passed. It measured **1034 modules / 723 registered audits / 963 aggregate imports / 1,226 artifacts**, **3,073 unique integrated probes**, **14,711 permitted axiom groups** and **49 unique axiom-free declarations**, with no new axiom-free declarations beyond Wave 98. The build took 47 seconds; build plus all audits took 894 seconds against verified local caches, not from empty.

All audited declarations use only `propext`, `Classical.choice` and `Quot.sound`, with no scanned proof placeholders or `sorryAx`. One unused-`Complex.zero_im` simp warning remains in `PhysicalCorrectedTerminalRealMoment`; it is a lint diagnostic, not a proof failure.

The authoritative outputs are [`BUILD_1034.log`](BUILD_1034.log), [`verification/run-1034.log`](verification/run-1034.log), and the machine-derived [`wave99-targeted-pass.json`](verification/wave99-targeted-pass.json). Hashes are in [`run-1034-checkpoint.sha256`](verification/run-1034-checkpoint.sha256) and [`wave99-sources-and-audits.sha256`](verification/wave99-sources-and-audits.sha256). This is a verified bounded integration, not a proof of the literal paper targets. The next remote synchronization checkpoint is Wave 103.
