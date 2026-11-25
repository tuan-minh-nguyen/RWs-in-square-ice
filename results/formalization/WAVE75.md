# Wave 75: compensated variation, walker statistics and path annealing

This checkpoint integrates all six accepted submissions of `smwvex7eo`: **six
source modules, six audit files and 37 declarations**. The checked scope is
**738 local modules / 534 registered audits / 667 aggregate imports / 930
artifacts** (738 ordinary `.olean` and 192 sidecars), **9,046 permitted axiom
groups** and **43 axiom-free declarations**. The 37 new declarations add 74 groups
across per-module and integrated audits, all with `propext`, `Classical.choice`
and `Quot.sound`. The final root build and full audit have no warnings/errors.

The solved board means checked fragments only. Literal `qip`, conditional QIP
and `MainMomentStatement` remain open. No foreign artifact or new named theorem
is silently promoted to proof of these targets.

## Compensated square of a real discrete martingale

`Probability/FiniteGridCompensatedSquare.lean`, from member `m6`, proves for
every square-integrable real martingale

```text
E[(X_(n+1)−X_n)² | N n] = E[X_(n+1)²−X_n² | N n]  almost everywhere.
```

The eigenvalue increment is centred, the adapted factor is pulled out of the
product and the square expansion is correct: `(a−b)²=(a²−b²)−2b(a−b)`. The
abandoned interpolation draft had the cross-term sign wrong; this is corrected,
not merely given a more convenient proof style. `predictablePart` is then
identified with the actual cumulative finite-grid conditional quadratic
variation. Square integrability gives the required L2/product/integrable pieces,
and a faithful strongly adapted version yields `X_n²−A_n` a genuine martingale.
**Three declarations** are audited.

This is discrete Doob compensation, not a continuous-time bracket, its
normalization/limit, Walker unknown moment or FCLT/J1 convergence.

## Fixed-stratum raw walker/corrector second moment

`Probability/RealTimeWalkerSecondMoment.lean`, from member `m7`, defines the
spatial-past statistic with the true outgoing jump energy and an
`age²+1/4` multiple of the current drift. It proves nonnegativity, computes the
real raw next innovation's second moment against `realTimeNextKernel`, and
specializes to AE conditional error given the genuine one-stratum `realTimePast`:

```text
E[|I − age*d|² | past] = E|I|² + |age*d|².
```

Mixed terms vanish using completed innovation centring, while the age term and
residual exponential variance preserve their squares. The full future kernel's
correct immediate marginal is used directly, leaving history-dependent choice
trajectories untouched. `memLp_rateTwoCenteredValue` supplies holding
integrability. **Four declarations, including one definition**, are audited.

This does not supply spatial-future independence, arbitrary stopping Markov,
normalized bracket limits, mesh-uniform Aldous, qip or MainMomentStatement.
Walker correction and actual statistical averages still need further control.

## Original adaptive-splice conditional-good centre

`Probability/RaySpinkaAdaptiveOriginalGoodCentre.lean`, from member `m4`, uses
the actual original finite-colouring adaptive pair law. The empty-observation
extension proof gives a true equivalence with original colourings normal-forms,
hence `Prod.snd` is the independent uniform original pair.

On the explicit good event, the raw common-zero splice's first output is the
second original donor's centre. The good set consists precisely of plus/minus
colourings, with four ordered pairs. Their genuine assigned centre values are
`2` and `−2`. Hence for every `F : ℤ → ℝ`,

```text
E_good[original centre] = (4/(N*N)) * (F 2 + F (-2))/2,
(N*N)/4 * E_good[original centre] = (F 2 + F (-2))/2,
```

where `N = Fintype.card (Coloring diamondModel)`. The proper nonempty colouring
instance gives `N ≠ 0`, so normalization is actually proved. **Four declarations,
including two definitions**, are audited.

This does not identify the entire success event, off-event centre or joint output
law, interior support, nested mixing/regulated region this weak coupling, DLR,
QIP, or MainMomentStatement. It is not substituted with the independently
generated adaptive-fibre pair law.

## Top-valued component-radius moments

`Components/ComponentRadiusTopMoments.lean`, from member `m8`, accepts one
stationary odd-seed polynomial radius tail with `C ≥ 0` and proves finite
moments at every real `0 < q < β`. At each uncrossed threshold a crossed event
is charged by the next cap, and the consecutive caps otherwise agree. The
series becomes a genuine geometric series with ratio `2^(q-β) < 1`. The
resulting `lintegral` is controlled by

```text
1 + ∑' n, (C+64^β) · 2^((n+1)q) · (2^n)^(-β).
```

On the AE finite-component event supplied by the tail, the capped radius is
eventually the true finite radius and converges to it. The uncapped literal
`ENNReal.rpow` moment follows by monotone convergence. If instead the component
is infinite, the positive power is infinite and `R.toReal = 0` is intentionally
not substituted as a radius. All odd seeds inherit the bound through the actual
stationary tail translation; it is not a separately assumed tail family.
Natural-power and `toReal`-Bochner integrability versions are also proved.
**Ten declarations, including two definitions**, are audited.

DKKLM's statistical theorem itself stays external: there is no proof of arms,
radii, exponent or Gibbs model here, nor of a component count, qhtail, actual
cell statistics or response. The result is per-seed, not a sum over a family.

## Finite atomic flat-pair and cylinder positivity

`TorusLimit/ZeroWindingFlatPairAtomicPositivity.lean`, from member `m2`, proves
exact original finite-torus positivity for the *unsigned* flat-pair event. The
flat-odd representative has both required traditional odd-face star values,
hence belongs to `FlatPairEvent x y`. Mapping a nonempty finite uniform law,
the explicit preimage atom has positive cardinality, so

```text
0 < π.real (FlatPairEvent x y),
```

for every positive-even zero-winding law and its balanced counterpart.
Normalized-height cylinders containing that same atom still meet the event
positively under zero-winding finite volume. This is not just nonemptiness of one
cylinder: the atomic preimage mass is computed.

Subject to distinct residues of the centres and their separation from all
cylinder sites, the proved nonnull common conditioning event gives the exact
quarter signed probability from the established finite remote-sign identity.
**Six declarations** are audited. This is finite finite-event work; no uniform
lower bound is supplied. It gives no weak-cluster positivity, infinite-volume
support or full-plane DLR/DKKLM result.

## Quenched-to-annealed bounded-horizon J1 convergence

`Probability/QuenchedJ1Annealing.lean`, from member `m3`, reconstructs the
actual environment mixture. It defines the Markov independent
clock/skeleton-by-environment kernel and proves by Tonelli and the symmetric
product interchange

```text
(independentAnnealedLaw D start).map dropAnnealedEnvironment
  = quenchedClockSkeletonKernel start ∘ₘ D.π.
```

For bounded continuous test functions on the literal càdlàg `J1` path space,
the annealed expectation is exactly the environment integral of each quenched
expectation. Strong this measurability of the family supplies environment
measurability through the integral kernel. Under common domination by the test's
norm, dominated convergence then passes almost-everywhere quenched local J1 to
the literal `AnnealedLocalJ1Convergence D sbar M 0`.

**Ten declarations, including three definitions/instances**, are audited.
The genuine additional `hpath` strong-measurability premise is retained. It
is weaker than the ordinary per-law quenched weak-limit measurability, not
silently deduced from it. The theorem does not prove that missing regularity,
quenched convergence, normalized brackets/covariance, actual cutoff law,
QIP or MainMomentStatement. It supplies one clear final-assembly step.

## Background-code review

External Lean projects were actually inspected rather than simply searched for
names. Atlas PR877 at `3dbf7405076b3992348128ca79810c9bb9de39f3` supplies
exponential-renewal Poisson increment and `isPoissonProcess` bodies at Lean
4.35.0. It is inspection-only under the existing licence boundary. TauCeti
PR38585 at `ac4141a517161ce2416ff7c063bfbb5e14e056a0` supplies scalar stopped
count identities and countable-range/dyadic approximation at Lean 4.37.0-rc1
Apache-2.0. The recorded PR was closed/unmerged, and the arguments are not full
future-path independence or enlarged-history independence, so not importable
as a square-ice walker or stopped-second-moment theorem.

`nitromannitol/critical-long-range-conductance` and
`nitromannitol/Centrally-Excited-Random-Walk` supply useful path-mixture and
martingale-congruence interfaces, inspected by members at immutable commits.
`TBUGTB/brownian-motion` at
`4b4a72c5ef0048f3cf804407886b9c782c8b5a0d` supplies continuous Brownian
modification, marginal laws, increments and `wienerMeasure`; other stochastic-
calculus modules with unfinished proofs were excluded. Caccioppoli,
CoarseGraining/DeGiorgi and normalization arguments were inspected only.
Native proofs plus pinned Mathlib supply what was actually reused; no foreign
artifact or upgraded Lean dependency was imported. DKKLM primary-source radius
input kept its actual hypotheses and is not treated as proved by citation.

## Verification evidence

Every submission was read semantically and independently replayed before
acceptance. Direct root and aggregate/client elaborations were checked under
Lean 4.33.1 and pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
Member evidence never substituted for the coordinator's root build.

All six new modules were integrated with proper `SquareIce.*` imports and audits.
The committed integrated audit had 198 unique probes; **37 unique new probes**
were added exactly once, for **235 integrated probes** and **534 registrations**.
Previous member work was not borrowed as verification of completion. Full
independent 528-baseline-audit replays were not falsely attributed to members;
`BUILD_738.log` and `verification/run-738.log` are the current authoritative
integrated checks. `verification/wave75-sources-and-audits.sha256` and
`verification/run-738-checkpoint.sha256` are the corresponding integrity records.

The targeted joint Poisson independent-increment family and space of the focal
slit-coarse-error estimate were both attempted but ended without a submission;
they have not been seen as proofs. Remaining gates are actual walker/drift
statistical and mesh control, continuous normalized covariance/arbitrary-time
bracket and tightness, focal-slit/scale-uniform cell statistics, original full
output law, weak-cluster/DLR/open support, coherent circular response and both
literal main targets. No GitHub push or new synchronization was performed.
