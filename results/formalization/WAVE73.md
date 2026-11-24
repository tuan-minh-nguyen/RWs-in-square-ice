# Wave 73: stopped variation, cell localization and a cutoff obstruction

This checkpoint integrates seven accepted directions of `smwva1qxe`, plus one
independently reviewed coordinator rescue of a useful member counterexample.
It adds **eight source modules, eight audit files and 55 declarations**. The raw
end-of-scope count is **725 local modules / 521 registered audits / 654 aggregate
imports / 917 artifacts** (725 ordinary `.olean` and 192 sidecars). There are
**8,844 permitted axiom groups**, of which **110 are the 55 new declarations'
audited both per-module and integrated**, with **43 axiom-free declarations**,
no new axiom-free declaration and no warnings/errors in the final root checks.

The seven accepted board entries are checked bounded fragments, not completed
proofs of the paper. The abandoned raw/phase direction did not supply the
unfinished raw-bridge part of its candidate. Only its completed obstruction
estimate and its direct consequence were cleaned and checked independently by
the coordinator; this is not an eighth accepted member submission. Literal
`qip`, conditional QIP and `MainMomentStatement` remain open.

## Exact first-bridge corrector window

`Probability/FiniteGridFirstBridgeCorrector.lean`, from member `m2`, partitions
the stopped corrector square on the genuine finite-grid hitting fibres. On
`{τ=s}` it is exactly the unfrozen path-dependent corrector increment from
`s` to `s+δ`. The set-integral identity is also exact. Define

```text
ℬ = Σ_(s∈insert S grid) ∫_{τ=s} N_(s,δ)².
```

Then the stopped corrector energy is at most `(2F.bound)²ℬ`, while
`ℬ≤K((2δ)²+2δ)` recovers the Wave 72 comparison. The full stopped increment
is bounded by `3(KQ+(2F.bound)²ℬ+(1+8F.bound)²δ²)`. **Seven declarations,
including two definitions**, are audited. No independence or optional strong-
Markov step is assumed. The retained budget is not proved uniformly small;
growing-grid Aldous control and tightness remain open.

## Amplitude-normalized adjacent-scale regret

`Probability/NormalizedDyadicCellScaleRegret.lean`, from member `m1`, normalizes
the literal dyadic local-minimizer fourth energy by its own canonical amplitude:
`X_n=E_n/A_n⁴`. It proves `0≤X_n≤50|U|` and exponential-weights-regret bounds
for the exact joint-law second moment `M_n=∫|X_n-X_(n+1)|²`:

```text
Σ_n 2^(-n) M_n ≤ 2 (50|U|)²,
Σ_k 2^(-N-k) M_(N+k) ≤ 2 (50|U|)² 2^(-N).
```

**Eleven declarations, including four definitions**, are audited. The joint
measurability and integrability used by the integrals are proved, with `hfinite`
retained. The exponential weights cause the tail decay. This is not unweighted
or paper-normalized summability, changing-cell minimizer transport, a common-
competitor energy regret, a rate of individual regret convergence, Moser
iteration or QIP.

## Actual cell coefficient-one return without Fubini

`Probability/NormalizedDyadicCellCoefficientOneReturn.lean`, from member `m4`,
instantiates the actual bounded-covariant sampled-cell law and its normalized
dyadic specialization. The previous probability, measurability, compact `L¹`
envelope and rectangle-Fubini consequences supply the entire native rate-one
continuation chain, including the outer-layer constant. **Three declarations,
including one definition**, are audited.

Only the explicit pointwise coarse-minimizer focal-slit estimate `hpoint`
remains, with `hfinite` in the dyadic version. There is no separate `hFubini`,
`hmeas`, `hdom` or `hM` input. No slit estimate/decay, all-entry scale-uniform
cell estimate or physical-unit response is proved.

## Exact defect and energy caps

`Analysis/FullResponseDefectEnergyCap.lean`, from member `m8`, uses the exact
relation `2a−R=2g` and Wave 72 defect control to prove

```text
λ g_λ ≤ R_λ,
Σ_(n<N) m_n² a_n g_n/(2‖V‖²) ≤ N‖V‖²/2.
```

The first holds without a nonzero-forcing premise. The coercive denominators
are retained exactly, including the mass-doubled correction in the defect
bound. If `θ>0` and `θa_n≤g_n` on the finite window, then the corresponding
weighted sum of `a_n²` is controlled both by `4(a_N−a_0)/θ` and by the explicit
linear envelope `N‖V‖²/(2θ)`. The original `phi 0` specialization retains
`[D.π.IsOpenPosMeasure]`, used only to prove nonzero-ness, and retains the
actual norm denominator on the left. **Four declarations** are audited.

The comparable-defect premise is supplied only on a finite range. The results
prove no asymptotic, logarithmic response, monotone/vanishing defect,
scale-uniform bound or coefficient-one return.

## Finite post-splice coordinate laws

`Probability/RaySpinkaAdaptiveConcretePostSpliceCoordinate.lean`, from member
`m6`, carries out two distinct computations. First, every ordered pair from the
explicit finite adaptive fibre satisfies its radius-two common-zero loop. On
the independent pair law, reflection of only the donor preserves the law and
negates the first spliced centre. Hence for the genuine assigned heights,

```text
E[F(first post-splice centre)] = (F 2 + F (-2))/2.
```

Second, outside every possible splice enclosure, the original adaptive splice
preserves the exact original first-height coordinate PMF. This includes its
reveal-empty `diamondSampledHeight` specialization. **Nine declarations,
including four definitions**, are audited.

The independent-fibre centre law is not identified with the original full-
colouring splice law. The original interior centre and whole output joint law
remain uncomputed. Nested-scale mixing, infinite-volume coupling and QIP are
not supplied.

## Joined-cell cutoff localization and half-power energy

`Analysis/CellJoinedCutoffSobolev.lean`, from member `m3`, proves

```text
orderedCutoffDrift c f η ≤ δ² κ M_m(f)
```

from nonnegative conductance, `degree_c(x)≤κm(x)` and cutoff jump control only
on pairs with `c x y > 0`; zero conductances are not assigned fictitious
positive weights. It composes with Wave 72 signed Caccioppoli. For the literal
joined cell it also supplies a deliberately crude but unconditional finite
degree/mass constant from exact mass, edge-weight and bond-indicator bounds.
The resulting inequality has all actual signed generator/source hypotheses.

The ordinary nonconstant-conductance graph Dirichlet energy satisfies

```text
D_joined(shift b (f x)^n) = 2 bondHalfPowerSum U n b f
≤ 16 n² β² bondShiftLowerMoment U n b f,
```

under the unchanged `hb`, `hB` and `hqjoin` assumptions. **Ten declarations,
including three definitions**, are audited. The factor two is proved by the
ordinary ordered-sum/mass/off-diagonal calculation. No sharp or scale-uniform
Sobolev constant, complete Moser iteration, physical generator identification
or changing-cell moment rate is supplied.

## Predictable variation on an actual real-time grid

`Probability/FiniteGridPredictableVariationConvergence.lean`, from member `m5`,
constructs genuine cumulative conditional quadratic variation

```text
A_n = Σ_(k<n) E[(Y_(k+1)-Y_k)² | N_k]
```

for a real continuous-linear observation `Y` of the actual normalized corrected
path on the real-time grid `s+nδ`, with its sampled joint natural filtration.
It proves finite-time `L²` and martingale facts, the literal continuous-increment
identity, and at the first shifted-variation exceedance

```text
E[(Y_n^τ)²] ≤ E[Y₀²] + M+1.
```

Stopped increments are the original increments restricted to `{k<τ}`, whose
measurability places the conditional variance only before stopping; no crossing
jump bound is needed. Uniform second moments give `L¹` control and stopped-martingale
convergence. On the finite-envelope event the hitting time is infinite and the
original and stopped paths coincide. The countable cap intersection proves
almost-everywhere convergence on `(∃M, ∀n, A_n≤M)`. **Nine declarations,
including four definitions**, are audited.

This is a fixed discrete-grid result. It does not prove that envelope has
positive probability, construct a continuous bracket or its normalization,
control a mesh, prove tightness/FCLT/J1 convergence, eliminate unfinished
corrections, or prove the main targets.

## Counterexample to sharp-cutoff operator-norm convergence

`Analysis/SingularSheetRawNormObstruction.lean` is the coordinator-reviewed,
trimmed rescue of the completed first portion of member `m7`'s abandoned
candidate. For each `N>0`, phased unit test blocks supported on separated
positive-frequency bands satisfy

```text
1/6 ≤ ‖partialReciprocalOperator (3*N) − partialReciprocalOperator N‖.
```

The proof uses coherent phases, exact support and reciprocal-kernel calculations,
and a lower cosine bound to sum the separate positive contributions. Hence the
sharp reciprocal cutoff sequence is **not operator-norm Cauchy**. **Two**
declarations are audited.

The unfinished sheet-to-raw bridge in that abandoned source was omitted. Warnings
in part of the retained source were repaired independently, and the two
theorems were checked directly, through a 654-import aggregate and in exact
axiom audits. This negative result does not disprove convergence of another
raw/phase approximating sequence and supplies no positive approximation theorem.
The strong bounded-row-energy sheet estimates from Wave 72 remain valid.

## Public-code review and use boundaries

The wave required continued GitHub search and inspection of immutable proof
bodies. At `facebookresearch/atlas-lean` PR 380, immutable head
`99015e812c8e83220704d76859a416a3ff6b1e47` (Lean 4.35.0), the stopped predictable-
variation convergence proof was reviewed. Its licence has a separate usage
restriction followed by Apache text; it remained inspection-only. Native
conditional-variation definitions, truncated-energy identities and uniform
integrability were freshly elaborated.

The subsequently found `mrdouglasny/lgt` source at
`b8793ccf6a51e00e9e2b1685ba191b8626e37137` (Lean 4.30.0, Apache-2.0)
provides finite-link Haar/gluing and finite-spin Gibbs mechanisms. It does not
supply square-ice full-plane DLR, DKKLM signs or open support. TauCeti PR 2685 is
an explicitly `sorry`-containing roadmap that excludes FCLTs, not a dependency.

Members additionally documented exact source review of DeGiorgi, CoarseGraining,
Lattice-Probability, SuperdiffusionCLT, CERW, critical-long-range-conductance
and pinned Mathlib mechanisms. TauCeti PR 42083 at
`375a276f19e26ebb0c67add274ba390e221b3d9c` (Lean 4.37.0-rc1, Apache-2.0)
was inspected for either-sign continuous-PDE Caccioppoli/local boundedness;
its continuous PDE scaling was not replaced by a graph theorem, and it was
also inspection-only. No foreign artifact or dependency was imported.

No search result was treated as proof evidence, and no nonexistence claim was
inferred from a null search.

## Verification evidence

All seven submitted modules were read semantically and independently replayed
before acceptance, including each source/audit/direct client and candidate
aggregate/client where supplied. Member replay evidence is not treated as
integration. The coordinator rescue was checked independently in a fresh
source/audit/direct-root and 654-import aggregate/client chain. No module was
accepted based only on a correct-looking statement or a foreign toolchain.

Root integration uses full `SquareIce.*` imports and full-qualified integrated
probe names. The first full integrated pipeline, `BUILD_724.log` and
`verification/run-724.log`, freshly elaborated all seven new sources and the
aggregate, then ran all **520/520** registered audits and scanned **724**
sources with no warnings/errors. The obstruction module was then added,
and `BUILD_725.log` plus `verification/run-725.log` ran the same global gate
with **521/521** audits over **725** sources. Both builds are cache-assisted,
not from-empty.

The final evidence is `verification/wave73-sources-and-audits.sha256`
and `verification/run-725-checkpoint.sha256`, covering all eight new
source/audit pairs and the current ledgers. Root group counts are log-derived
and include the integrated declaration ledger; subtracting previous wave
headline counts is not a sound way to reconstruct individual declaration counts.

The principal gates remain physical small-mass/logarithmic response and unit
return, native slit and scale-uniform changing-cell statistics, actual
future/path independence and mesh-uniform tightness, full-plane Gibbs/DLR/open
support, arbitrary random continuous-time brackets, normalized covariance and
complete J1/FCLT assembly, and both literal `qip` and `MainMomentStatement`.
No dependency, Lake manifest, toolchain, project push or GitHub synchronization
was performed.
