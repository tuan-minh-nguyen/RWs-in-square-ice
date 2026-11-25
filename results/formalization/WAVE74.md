# Wave 74: actual restart, incidence, raw bridge and localized variation

This checkpoint integrates all six accepted submissions of `smwvcattz`, plus one
bounded coordinator rescue of the completed interpolation portion of an
abandoned draft. It adds **seven source modules, seven audit files and 64
checked declarations**: 56 from the accepted submissions and eight from the
bounded coordinator rescue. The verified scope is **732 local modules / 528
registered audits / 661 aggregate imports / 924 artifacts** (732 `.olean` and
192 sidecars), **8,972 permitted axiom groups**, and **43 axiom-free
declarations**. The 64 new declarations account for 128 per-module and
integrated ordinary axiom groups, all with `propext`, `Classical.choice` and
`Quot.sound`. Root build and audit logs have no warnings or errors.

The solved board means checked fragments, not completion of the paper.
Literal `qip`, conditional QIP and `MainMomentStatement` remain open.

## Spatial hitting-fibre restart and cardinality-free bridge budget

`Probability/RestartHittingFibre.lean`, from member `m3`, proves that the actual
corrected spatial path through deterministic time `s` is independent of
`realizedClockLag s δ`. On each positive arrival straddle, the corrected past is
reconstructed from the strict clock/choice prefix, with a separate initial case.
Residual-gap renewal and conditioned quenched-product independence give the
full corrected-past/future-gap result. The residual count dictionary then
identifies the actual lag, and countable-stratum deconditioning removes the
straddle. At `s=0`, the corrected past is the zero path.

Each actual finite-grid hitting fibre is proved measurable in its own
corrected-path past. A terminal fibre uses strict prior grid non-hits; a
nonterminal fibre additionally has a hit at its value, and non-grid or
above-horizon fibres are empty. Hence

```text
∫_{τ=s} N_(s,δ)² = P.real{τ=s} ((2δ)²+2δ),
correctedFiniteGridBridgeClockBudget = (2δ)²+2δ,
E‖stopped corrector increment‖² ≤ (2F.bound)² ((2δ)²+2δ).
```

The exhaustive finite fibres have disjoint union of probability one, yielding
the exact budget without the previous cardinality factor. **Fifteen**
declarations are audited, including one definition. This does not prove spatial
skeleton/future independence, a general arbitrary-stopping strong-Markov
property, or control of every walker/drift term. Mesh-uniform Aldous,
tightness and bracket normalization remain open.

## Intrinsic joined-cell degree bound

`Analysis/CellJoinedLocalDegree.lean`, from member `m1`, proves exact endpoint
incidence identities for the literal two-copy joined graph. Four
left/right/horizontal/vertical injection arguments preserve the exact edge
weights and give the local bound

```text
conductanceDegree (joinedConductance U) x ≤ 8 * joinedWeight U x.
```

Boundary-representative doubling and second-copy interior vertices are handled
separately. Positive coordinate weights turn the endpoint sum into the mass
ratio without unit-conductance substitution or fictitious positive bonds. The
cutoff Caccioppoli estimate now uses κ=8, with only positive-conductance jump
bounds and the exact signed joined-generator source as premises. **Six**
declarations are audited, including one definition. Eight is an upper bound,
not a claim of optimality or a path-Poincare/Sobolev/Moser theorem.

## Finite-cell mass perturbation

`Analysis/FiniteCellMassPerturbation.lean`, from member `m4`, proves for
arbitrary pair datum `Q` and all positive ν,μ,

```text
|q_ν(Q)-q_μ(Q)| ≤ |ν-μ| B_νμ(Q).
```

Forward and reverse affine-competitor bounds are both retained. The zero
competitor yields `Fν²≤ν⁻¹Eν(Q)` and `Rν²≤νEν(Q)`, so the resulting `B` uses
only constant-datum energy, not an unknown inverse matrix or minimizer bound.
Symmetry and polarization give entrywise coarse-matrix bounds, followed by
literal `Rect.streamOperator R h` and arbitrary real weighted-entry forms.
**Six declarations, including two definitions**, are audited.

The identity `|ν⁻¹-μ⁻¹|=|ν-μ|/(νμ)` is proved with the positivity hypotheses.
This is not proximity to the identity, a slit-smallness estimate or an
operator-norm/scale-uniform cell estimate; `hpoint` remains unsupplied.

## Exact two-sided sheet/raw equivalence

`Analysis/SingularSheetRawBridge.lean`, from member `m5`, constructs
`sheetRawLinearIsometryEquiv : SheetLp ≃ₗᵢ[ℂ] RawLp 2` with exact
representatives, both inverse laws, norm and inner-product preservation.
Counting-measure AE equality is pointwise, and every raw representative has
square-summable norm, so this is genuinely two-sided.

The literal pointwise kernel identity follows from a convergent `lp.single`
expansion for an arbitrary sheet, with no finite-support premise. Summability
of the fixed truncated kernel yields exactly

```text
rawConvolutionOperator 2 (truncatedSheetKernel N) (sheetToRaw a)
  = sheetToRaw (partialGlobalSheetOperator N a).
```

The inverse supplies the same identity for arbitrary raw inputs. **Sixteen**
declarations are audited. This is only fixed-truncation compatibility, not
operator-norm convergence, untruncated singular-kernel assignment, general CCW
transference, or a replacement for the independent non-Cauchy counterexample.

## Raw strong approximation on bounded-row-energy inputs

`Analysis/SingularSheetRawStrongApproximation.lean`, from member `m6`, defines
`E∘singularGlobalSheetOperator∘E⁻¹` as a continuous raw operator. For finite
horizontal support with `Summable (rowL1Mass²)` it proves

```text
‖P_N v-T v‖ ≤ sqrt(globalRowL1Energy) * symbolError N,
```

plus a uniform `sqrt(E)` family estimate and pairwise cutoff estimate. Composing
the actual sheet limit with the exact continuous isometry proves genuine raw-
`L²` convergence on each supplied rectangular input. The raw singular value is
an ordinary finite horizontal sum, not a divergent two-dimensional kernel series.
**Eight declarations, including two definitions**, are audited.

No arbitrary-input or operator-norm limit is claimed. Consequently the distinct
sharp-cutoff obstruction is not contradicted. General CCW/Mikhlin, normalized
brackets, tightness, response and `qip` remain open.

## One odd-seed tail to simultaneous AE component finiteness

`Components/SingleSeedRadiusTailAllFinite.lean`, from member `m2`, proves the
difference of odd faces is even. Stationary translation of the genuine
`componentRadiusTop` tail therefore propagates one odd-seed polynomial tail to
all odd seeds with unchanged constant, exponent and `L≥64` range. The existing
top-valued translation preserves infinite components and exact finite radii.
With positive exponent it yields

```text
∀ i : OddFaceIndex, ∀ᵐ ω, FiniteComponentAt i.1 ω,
∀ᵐ ω, ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω.
```

A countable AE intersection packages simultaneous `AllFiniteAt` for the
saturated dyadic band. **Five declarations** are audited.

The single-seed DKKLM radius-tail hypothesis, its positive arm exponent and the
intended full-plane Gibbs model remain explicit. This is not a proof of DKKLM,
actual arm/radius tails, component moments or the Gibbs/full-plane law. The
arbitrary scale of the saturated band has no role in this finiteness lemma.

## Bounded predictable interpolation, rescuing only the completed portion

`Probability/FiniteGridPredictableCandidate.lean` is an independently checked
coordinator rescue from member `m8`'s abandoned draft. It retains the exact
scaffold before its unfinished conditional-expectation/square assembly.
For `realTimeGridIndex s δ t`, it proves the interval characterization and
monotonicity. `gridStepProcess s δ A` is piecewise constant while the standard
grid times increase, with right-continuity and left limits at every time.
A left-continuous/piecewise construction assembled from right-supported pieces
proves `IsStronglyPredictable` for an arbitrary continuous-time filtration
when `A 0=0` and each `A(n+1)` is strongly measurable at the corresponding grid
past. No erroneous use of a missing future expectation is smuggled into t=0.
Under pathwise monotonicity the grid-step process is locally bounded variation.
Conditional-square nonnegativity then gives this almost surely for the native
grid conditional quadratic variation. **Eight declarations, including two
definitions**, are audited.

This supplies a faithful grid-interpolated candidate, not a continuous-time
angle-bracket normalization, its compensated product at arbitrary times, a
mesh limit, covariance convergence, tightness/FCLT or QIP. The abandoned rest
of the interpolation draft was not rescued and is not proof.

Two other directions ended without solutions: a positive actual weak-cluster
flat-pair event and the original adaptive-splice conditional-good centre law.
The coordinator attempted the latter but did not obtain a complete verified
proof. That unfinished draft was **not** integrated. Accordingly full-plane
support/open-DLR and the original complete output distribution remain open.

## Public Lean sources

Continued searches and exact immutable-body review included:

* Atlas PR 380 at `99015e812c8e83220704d76859a416a3ff6b1e47`, Lean 4.35.0,
  for the stopping/energy mechanism. It is inspection-only with its recorded
  licence boundary.
* `mrdouglasny/lgt` at `b8793ccf6a51e00e9e2b1685ba191b8626e37137`, Lean 4.30.0,
  finite-link and finite-spin Gibbs/Haar constructions, not full-plane DLR.
* `TBUGTB/brownian-motion` at `4b4a72c5ef0048f3cf804407886b9c782c8b5a0d`,
  Lean 4.30.0-rc1, Apache-2.0, whose `Gaussian/BrownianMotion.lean` was checked
  for continuous Brownian modification, marginal Gaussian laws, independent
  increments and `wienerMeasure`. Several other stochastic-calculus and capacity
  files retain `sorry`; it supplies no martingale FCLT, bracket or J1 theorem.
* TauCeti PR 42083 at `375a276f19e26ebb0c67add274ba390e221b3d9c`, Lean
  4.37.0-rc1, Apache-2.0. Actual either-sign continuous-PDE Caccioppoli/local
  bound bodies were read, but they are not discrete graph cell theorems.
* CoarseGraining and DeGiorgi at the recorded immutable revisions, for affine
  competitors and localization. Their continuous hypotheses are not square-ice
  cell statistics.
* `vltanh/lean4-harmonic-analysis` at
  `4c9fb088fe3ed7452430f825730e3d23fa4d0a6a`, Lean 4.36.0-rc2, for multiplier-
  proof comparison. No augmented-action CCW result or raw strong approximation
  was imported.

TauCeti Roadmap PR 2685 was identified as an intentionally unfinished roadmap
and not used as a theorem. No foreign artifacts or dependency pins were changed.
DKKLM primary source provenance at arXiv 2603.06268v1 and bibliography
(Theorem 17.1, Lemma 19.1, Theorem 19.7) was checked for the retained radius-tail
boundary; source text is not proof evidence in Lean and was not replaced by an
axiom.

## Verification evidence

Every accepted submission was reviewed semantically and reproduced independently
before acceptance, including exact signature and axiom audits and aggregate/client
checks. The exact m5 bridge included by the m6 approximation is the identical
source integrated here once, not a duplicate root module or artifact.

The coordinator rescue was separately elaborated through its source, exact audit,
direct-root client, 661-import aggregate and aggregate client. No unverified later
assembly from that member draft is included. Integration kept namespace
`DiscreteMikhlin` distinct from `SquareIce`, used fully-qualified imports and
checked the exact 198 integrated probes.

`BUILD_732.log` records all **732** modules and `verification/run-732.log` records
**528/528 audits**, **732 sources**, and **8,972 permitted axiom groups** with only
the three permitted axioms, on a cache-assisted not-from-empty build. All **0**
warnings/errors in the final root pass apply to the actual final checkpoint.
The integrity files are `verification/wave74-sources-and-audits.sha256` and
`verification/run-732-checkpoint.sha256`.

Remaining principal gates include actual walker/drift terms and mesh-uniform
tightness; continuous natural bracket/covariance convergence; native focal-slit
and scale-uniform cell statistics; original post-splice law and weak-cluster
positivity/full-plane Gibbs support; positive physical small-mass/logarithmic
response and final QIP/moment assembly. No push or GitHub synchronization was
performed.
