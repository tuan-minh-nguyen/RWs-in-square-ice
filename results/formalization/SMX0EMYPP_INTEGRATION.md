# `smx0emypp`: conditional common torus limit and reversible transport

## Result and trust boundary

This integration supplies a genuine common-limit application to the finite
entropy and reversible infrastructure in the preceding 1,542-source / 957-audit
checkpoint (`b30af84`). It is a proof **conditional on exactly three sourced
mathematical premises**, not a proof of the entire paper. `qip`,
`MainMomentStatement` and `thm:main` remain unproved, as do complete coherent
component statistics, physical small-mass response and corrected-process FCLT.

The main new definition is

```text
SquareIce.TorusLimit.CommonLimit.Bridge.commonLimitCertificate H U
```

where `H : RectangularTorusLimitInput` and
`U : M7.MaxEntropyColoringUniquenessInput Entropy.boxTopologicalEntropy`.
Its law is definitionally `H.law`. No common-limit certificate, balanced
tendency, both-zero-winding tendency, finite entropy floor, winding-probability
limit or uniform slice floor is supplied as a new proof assumption.

`balancedProbability_tendsto H U`, `zeroWindingProbability_tendsto H U` and
`commonProbabilityLimit H U` expose the full positive-even-square tendencies
of balanced and both-zero-winding tori, together with the raw square tendency,
to the one actual `ProbabilityMeasure Environment`. This is not a statement
about one-dimensional marginals alone and is not a stationary-law existence
input dressed up as a completed construction.

## What the finite-sector argument proves

At box index `n`, the raw source is the actual finite uniform measure on
`IceEnvironment (n+1)`, independently producted with uniform `ZMod 3`. The
balanced and both-zero-winding arguments use, separately, their actual nonempty
source subtypes at `N = 2*(k+1)` and box index `n = 2*k+1`. The modules
`Bridge/RawUniformFiber.lean` and `CommonLimitConstruction.lean` prove exact
identities of the corresponding shifted-box laws with maps of those uniform
products. The source subtype is not silently replaced by the raw torus.

A fixed-colour fibre injects into the reviewed shifted-box fibre. Applying the
generic uniform-product estimate in `ConditionalFiber.lean` gives every
separate atom the upper bound

$$\frac{2^{2(n+1)}}{\#\,\mathrm{source}},$$

including a zero atom. Positivity of the source cardinalities is made explicit
by the positive-even source instances; no division by a zero common boundary
class is used. The Shannon-entropy consequence is

$$\log(\#\,\mathrm{source})-2(n+1)\log 2.$$

This is a uniform per-fibre argument, not a global mean-mass estimate or a
colour-by-colour recount. The older singular
`SquareIce/TorusLimit/CommonLimit/LocalFiber.lean`, which had unresolved
elaboration problems, is not copied or used. The independently integrated
`Entropy/LocalFibers.lean` remains in use.

The three corrected finite-sector count densities tend to
`Entropy.boxTopologicalEntropy`. Subtracting the deterministic linear
`2*N*log 2` correction leaves the quadratic density limit unchanged. Together
with the actual raw, balanced and both-zero-winding translation invariance,
these bounds put the shifted-colouring clusters at maximal entropy. The maximal
colouring recovery theorem identifies each colouring law with
`shiftedColoringLaw H.law` using the supplied `U`; the existing anchoring
dictionary recovers the native environment limit `H.law`. No Gibbs/DLR
specification, numerical entropy-rate identity, Bernoullicity, global mixing or
winding probability asymptotic is added.

## One model and the reversible application

The certificate's `balancedPlaneLimit` is constructed from the newly proved
balanced full tendency and from transposition transported by the raw torus
limit. It is not populated with another finite, periodic or stationary test
law. The both-zero-winding full tendency on this same model is then used by
the identity-subsequence DCHLRR transfer.

With `PositiveLogTorusDCHLRRInput D`, the final
`log_heightVariance_on_stoppedWalkRadius H U D` retains the original positive
constant `K` and proves both-sided variance bounds on the stopped-walk radius
with lower factor `K⁻¹` and upper factor `2*K`. The original sourced estimate
is required only at torus distance at least two; the existing native lemmas
handle distance zero and one, followed by the regularized logarithm. The
proved Euclidean/Manhattan comparison keeps the factor two rather than using
a false constant-one replacement.

The final `components_hMinusEnergy_log_growth H U D` chooses the one `K>0`
before the mass quantifier. For every positive `lambda ≤ 1/2` satisfying
`72*K ≤ log lambda⁻¹`, both original axes satisfy
`(K⁻¹/144)*log lambda⁻¹ ≤ hMinusEnergy ≤ (2*K)*log lambda⁻¹` on the same model.
This is specifically reversible `hMinusEnergy`, not nonreversible
`massiveResponse`. It does not alter `K`, mass `2*lambda`, sources, signs or
the physical response definitions.

## Exact retained external inputs

1. `RectangularTorusLimitInput`: the raw arbitrary-rectangle torus limit in
   DKKLM's theorem/discussion, not its merely ordered balanced limit.
2. `M7.MaxEntropyColoringUniquenessInput
   Entropy.boxTopologicalEntropy`: an operational uniqueness interface for
   genuinely stationary maximal-entropy proper three-colouring laws. A
   general equivalence with other entropy-rate definitions and a numeric
   entropy value are not claimed in Lean.
3. `PositiveLogTorusDCHLRRInput`: the uniform two-sided torus logarithmic
   estimate at distance at least two. The false unshifted strengthening at
   distance zero or one is not used.

No inhabitant of these sourced premises was fabricated, and the corresponding
published theorems are not re-proved in Lean. The `smx0emypp/m8` premise audit
compared the exact interfaces against DKKLM arXiv:2603.06268v1, Ray–Spinka
arXiv:2004.00028v1 and DCHLRR arXiv:1911.00092v2, including the raw/ordered
limit distinction and the regularized-log correct comparisons. Its review
verifies premise fidelity only within its declared scope; it does not
independently establish every mathematical consequence of these papers.

## Canonical integration and checked scope

Original synchronized base:
`da54ff63f0dfd750975ffd224c82af64112559c4`. Published immediate
predecessor: `b30af84b067c4dd1b05b228824148fc8aba3922d`.
The staged sources originated in `.ultramath/smx0emypp/m4/` and its accepted
finite-entropy predecessors. `.scratch/common-delivery/provenance.json`
records their source identities. Bare imports were canonicalized, including
`CommonLimit.FiniteEntropy`, and no original private-local module name is left
registered in the root.

Eight files were added to the canonical library:

- `SquareIce/TorusLimit/ConditionalFiber.lean`;
- `SquareIce/TorusLimit/ConditionedEquivariance.lean`;
- `SquareIce/TorusLimit/EntropyRigidity.lean`;
- `SquareIce/TorusLimit/Bridge/RawUniformFiber.lean`;
- `SquareIce/TorusLimit/CommonLimitConstruction.lean`;
- `SquareIce/TorusLimit/Bridge/CommonLimitBridge.lean`;
- `SquareIce/TorusLimit/Bridge/CommonLimitClient.lean`;
- `SquareIce/TorusLimit/Bridge/CommonLimitReversibleClient.lean`.

The umbrella imports the final `CommonLimitReversibleClient`. The four audits,
immediately before `IntegratedAudit.lean`, are
`ConditionalFiberAudit`, `ConditionedEquivarianceAudit`,
`EntropyRigidityAudit` and `CommonLimitApplicationAudit`. The rigidity
client's one-point `probabilityMeasure_fin_one_subsingleton` lemma and its
one-point invocation were placed in `EntropyRigidityAudit.lean` itself, rather
than introducing a ninth library file merely to house a test client. All 68
new declarations have full-`@` signatures with `pp.fullNames`, `pp.universes`
and `pp.explicit`, plus individual axiom reports.

Five accepted packages were independently replayed before integration:

| Package | Bounded checked scope |
|---|---|
| `m4` | Primary construction and final reversible client; 43 full-`@` reports and complete-root elaboration |
| `m7` | Independent source audit; 76 reports including subtype maps and density identities |
| `m5` | Alternate three-recovered-colours construction; 50 reports |
| `m8` | 52 client/API checks and the separate primary-source premise audit described above |
| `m1` | Sequential release verification: 632 declarations across 23 modules, a 27-file mechanism scan and unchanged reused canonical objects |

The acceptance scope of each is what its declarations and retained premises
say; no finite-orbit model, analytic surrogate or uncompiled helper was
promoted to an intended full-plane theorem. The canonical in-place build and
audit are the authoritative integration tests, not member-board labels.

### Final canonical gate

The final complete root build and serial registry checked **1,550 local Lean
source files** and **961 registered audits**. It reported **25,346 nonempty
permitted-axiom groups** and **371 axiom-free reports**, with 68 new full-`@`
signature/axiom pairs. Only `propext`, `Classical.choice` and `Quot.sound`
occur, and there were no warnings or Lean errors. Frozen inputs were
byte-identical before and after, with digest
`b827d6eb19ad8bf82910e78dff2c78e211dbf8fb60667063d48cb09f1ff9f7f3`.

The final build used all 1,550 cached module artifacts. The complete build and
registry took **2,194 seconds**, with 2,193 seconds in the serial registry.
These are canonical records:

- `BUILD_1550_dependency_aware.log`;
- `verification/run-1550.log`;
- `verification/final-1550-gate.json`;
- `verification/source-1550-scan.txt`.

The first audit run exposed one leftover mid-file `import` in
`ConditionedEquivarianceAudit.lean`, after its signatures. It was a duplicate of
the already canonical header import. The coordinator deleted that duplicate
without changing a declaration, checked this audit and the entire
`CommonLimitApplicationAudit.lean` directly, and then reran **all** 961 audits.
The failed run and the subsequent no-op restart caused by a retained build-log
filename are kept separately in `.scratch/integrate-common-application/`.
Neither partial attempt is used as evidence of a successful full registry.

The build was incremental and cache-assisted, **not from empty**. Frozen
source/configuration/audit hashes were compared before and afterward. The
admitted axioms are only `propext`, `Classical.choice` and `Quot.sound`;
forbidden proof bypasses were scanned after comments and strings were
removed. These checks show kernel elaboration, signed declaration coverage
and logical-assumption hygiene for the current tree, not mathematical
completion of the paper.

## Explicit remaining obligations

The integrated source does **not** prove: the three sourced mathematical
inputs themselves; simultaneous selected-sign/parent/external/circuit/radius/
crossing/`hfinite` realization; changing-scale
`celiso`/`celshort`/`celwide`/`celall`/`celmass2`; omitted-tail and glued
residual statistics; `dualSkewEnergy ≤ C*a^(3/2)`;
`SmallMassMassiveResponseLogBounds`; corrected-natural covariation and
normalized-bracket limits; off-diagonal and `e1+e2` coverage; tightness,
Whitt/FCLT or bounded-horizon J1; physical scale comparison; `qip`,
`MainMomentStatement` or `thm:main`.

The raw pre-stopping Hermitian covariation and monotone compact-window
transport already in `main` retain their independent statistical premises;
their combination with this entropy result does not close a process gate.
Future work should start from these exact obligations instead of introducing
aliases for the completed common-limit certificate.
