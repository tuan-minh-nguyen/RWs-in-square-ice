# Wave 98: full-field, covariance and spectral mechanisms

**Verified scope.** Swarm `smwx2o2qr`, Lean 4.33.1 and pinned
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, developed from commit
`58a2cd9d33a17e29ceafc8e70642c9c38f032f6a`. Five bounded directions are
accepted: H lag-sensitive corridor control, F non-summable singular
approximation, D exact flat-family radius statistics, A polarized terminal
covariance, and E periodic augmented spectra. Directions G, B and C ended
abandoned; their useful artifacts were separately completed/reviewed by the
coordinator and are **not** board acceptances. Literal `qip`, conditional QIP,
`thm:main` and `MainMomentStatement` remain unproved.

The complete root gate has **1018 modules / 715 registered audits / 947 aggregate
imports / 1,210 artifacts**. It contains 13 new modules and eight direct audits:
ten accepted modules with 134 declarations, and three late modules with 154.

## Accepted H — lag-sensitive real-time corridors (`d4/m4`)

`PhysicalContinuousIncrementModulus` and client provide fourteen declarations.
For `0<r≤t`, the actual two-axis corrected increment satisfies
`∫‖D(r,t)‖² ≤ Σ_i(2E_i(t−r)+E_i+B_i(t)+B_i(r))`. The occupied physical energy
uses the actual lag, while `B_i(s)` retains the completed-arrival and unfinished
self/cross residue explicitly. The native continuous corridor then gives both
unnormalized and amplitude-normalized corridor probabilities over every real
`u∈[r,t]`, by the existing countable dyadic refinement. This is deterministic-
endpoint second-moment control, not a stopping-time supremum, global modulus,
Aldous estimate, tightness or corrector-removal theorem. The left endpoint must
remain positive, and unfinished-residue growth remains visible.

## Accepted F — norm approximation outside the summable Wiener class (`d1/m3`)

`SingularSheetNonSummableApproximation` and client supply 31 declarations.
For summable `K`, `reciprocalSheetKernel+K` is non-summable but has an exactly
absolutely convergent all-input raw-L² convolution. Its operator is `S+T_K`
whose defect is exactly `T_K`. If it were a summable raw convolution `T_L`,
subtraction would give `S=T_(L−K)`, contradicting the Wave 97 uniform π lower
bound. The entire affine coset is therefore outside the summable raw-operator
image. Nevertheless the fixed-cutoff companion has raw ℓ¹ mass two, so scaling
by `(N+1)⁻¹` gives norm convergence to `S`, with

`√2/(N+1) ≤ ‖A_N−S‖ ≤ 2/(N+1)`.

A nonzero delta client proves nonconstancy and `A_N≠S`. This does not make the
previous summable-Wiener norm-closure wrapper applicable and supplies no phase
representation, augmented CCW/Mikhlin theorem or physical response.

## Accepted D — exact marked component geometry (`d3/m2`)

`FlatFamilyRadiusStatistics` and client provide 24 declarations. Every actual
flat-singleton complementary component equals its seed; hence all marked
components are finite and, at odd seeds, have the native
`componentRadiusTop = 1`. The joint strict marked radius tail above any `L≥1`
is empty, with no single-seed-tail argument repeated. Imposing these geometric
clauses is an event equality on every sign fibre, so the arbitrary finite
physical sign law and finite-height remote factorization retain exactly
`2^(−|ι|)`. Genuine flat-odd/sign-flip atoms make every applicable finite signed
geometry fibre positive, with the three-seed client factor `1/8` and alternating
strictly charged state. The level-two tail is zero under zero-winding and
balanced ambient laws without asserting balanced sign factorization. These are
finite marked geometry statements, not global component finiteness, DKKLM tails,
volume-uniform flat-sector positivity or full remote/spin specifications.

## Accepted A — polarized L² covariance reduction (`d2/m8`)

`QuenchedJ1TerminalL2Covariance` and client provide fifteen declarations.
The raw normalized coordinate decomposes into the corrected coordinate plus an
explicit normalized residual. Fixed-time product expansion keeps all three
mixed residual terms and residual², with budget
`√(AiBj)+√(AjBi)+√(BiBj)`. The pointwise residual is
`a_T⁻¹ Re(F(eta0)−F(etaT)+∫ corrected drift)`, retaining both endpoints and the
regular fallback. Polarization then shows that corrected axis second moments
tending to one, corrected `e₁+e₂` moment tending to two and residual normalized
L² moments tending to zero yield literal `NormalizedIdentityCovariance D sbar 0`.
No terminal fourth trace or quenched-J1 premise is used. The diagonal-drift
client gives the nonzero residual in both signs.

The corrected moment limits, their rate, residual L² negligibility, actual
common covariation, terminal trace, J1/tightness and small-mass response remain
open. This is not a proof of QIP or MainMomentStatement.

## Accepted E — augmented periodic spectral resolution (`d8/m5`)

`AugmentedCutoffSpectral` and client provide fifty declarations. For a supplied
period of the literal checkerboard action on
`Lp ℂ 2 (D.π.prod phaseLaw)`, finite Fourier projections are self-adjoint,
idempotent, translation-eigenoperators and resolve identity. Parseval identifies
their weights, and the `q=0` atom can be removed exactly. In particular,
`λ(q)=0 ↔ q=0`. The physical half-angle symbol is proved to equal
`Transverse.multiplier` in the constructed spectrum, yielding the corrected
sandwich around `4(‖V‖²−zeroAtom)`. Origin-to-translated-face covariance follows
from the actual phase action. The saturated dyadic-band specialization keeps
its common-AE component-finiteness hypothesis. Evenness gives a period
constructor, and the nonconstant two-torus phase-sign client has norm and total
spectral mass exactly one.

This is a genuine finite augmented action, not a surrogate law, but it is not a
cumulative nonperiodic `h≤L` spectral measure or multiplicity-free cumulative
cutoff. It does not prove corrected-mass or original-height `qhcomp`
identification, a DCHLRR/Gibbs theorem, physical small-mass response or QIP.

## Late independently reviewed G — stopped mixed covariation (`d6/m7`)

`CorrectedNaturalCommonHermitianCovariation` supplies ten declarations.
Mixed stopped raw products and brackets inherit uniform integrability from the
two actual diagonal stopped square/bracket estimates. Their compensated differences are therefore integrable. Ordered first-arrival times satisfy
optional sampling, yielding a real-indexed martingale on the completed-arrival
real-time filtration, and the actual mixed centered-holding process is proved a
discrete martingale. `hτ`, finiteness and summable tails remain explicit. This
is not free optional sampling without tails, a common normalized natural
covariation or tightness.

The coordinator independently found and repaired residual successor predictable-density elaboration, alias/product-integral, function-sum and final martingale-orientation errors in the private copy. No public statement changed. All ten
matching direct and aggregate reports passed at 934+1 imports. The original
abandoned sources and failed logs remain distinct.

## Late independently reviewed B — bounded-covariant full-field jumps (`d7/m6`)

`BoundedCovariantFullFieldQjump` supplies 61 declarations. It constructs the
local Dirichlet inverse measurably, covariant tiled minimizing fields and
marginal bands, then proves full-field jump/envelope comparisons, gradient and
fourth-moment estimates, and the annealed fourth-jump budget

`≤ 800 * timeCut t * area(U) * s^8`.

Its normalized full-field dyadic series is summable under the exact mass/source
amplitude and scale-tail hypotheses. This is a real changing-process full-field
advance beyond the older scalar-cell moments. The inverse-mass condition
`max 1 ν⁻¹ ≤ s`, source bound, scale comparison and summable radius/scale tail
remain hypotheses, not small-ν conclusions. The coordinator replaced only a
failed final nonlinear normalization with the explicit square-band inequalities;
public statements and tail premises are unchanged. Sixty-one direct and
aggregate full-schema reports passed. Existing unused-simp and unused-change
warnings are unrelated to this proof repair and remain documented.

## Late independently reviewed C — positive-mass prefix collision (`d5/m1`)

`CorrectedNaturalJointCorrectorCollision` supplies 83 declarations. The explicit
three-periodic ice environment and bounded three-arrow observable produce actual
nonzero corrector increments between distinct states. On a good one-arrival
stratum the two corrected coordinates coincide on an east/south branch but
`realTimePast 0` differs. The native outgoing PMF gives both choices probability
1/2, and an east/south swap preserves the reduced clock×first-choice law.
Strict equality of their corrected paths then contradicts any
`JointCorrectedNaturalAEPrefixReconstruction` on a positive-mass interval of
first gaps in `(2/3,3/4]` and second gap greater than one. Every good-stratum
measurability, decoder-length and AE field is retained, so arbitrary exceptional
null sets do not rescue this deterministic first-prefix decoder. This is not the
old one-axis collision and uses both actual corrected axes.

This obstruction concerns one explicit environment/observable and the first
strict prefix. It is not universal concealment or a refutation of the zero-
corrector reconstruction theorem, general conditional Markov law, Gibbs null
visibility or normalized covariation. The member never formally submitted it;
it remains a coordinator-reviewed late artifact. The independent replay passed
83+83 matching full-schema and axiom reports.

## Integrated gate and exact remaining boundaries

The private combined overlay verified all 288 direct and 288 aggregate
declarations, with only `propext`, `Classical.choice` and `Quot.sound` and no new
axiom-free declarations. The final root gate measured:

| metric | verified value |
|---|---:|
| modules | **1018** |
| registered audits | **715** |
| aggregate imports | **947** |
| artifacts | **1,210** |
| unique integrated probes | **2,928** |
| permitted axiom groups | **14,421** |
| axiom-free declarations in the full run | **49** |

Authoritative outputs are [`BUILD_1018.log`](BUILD_1018.log) and
[`verification/run-1018.log`](verification/run-1018.log), with machine counts
in `verification/wave98-targeted-pass.json` and hashes in
`verification/run-1018-checkpoint.sha256` and
`verification/wave98-sources-and-audits.sha256`. The build and full audit were
incremental against verified local caches and took about 15m45, not from empty.
The retained unused-simp/unused-change warnings are not proof failures.

The highest-priority remaining problems are actual cumulative physical spectra
and corrected-mass/scale response; original-height `qhcomp` and small-mass
response; general observable/corrector reconstruction and null-completion;
global selected-sign/component laws; common normalized natural covariation,
optional-time representatives and J1 tightness; phase-domain transfer and
legitimate changing-process tails. No physical Gibbs/DKKLM/DCHLRR status or
principal QIP/moment theorem is promoted by this wave.
