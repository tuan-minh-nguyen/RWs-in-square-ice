# Remaining formalisation obligations

## Status and trust boundary

This file lists the mathematics still needed for the attached square-ice
paper. It is a work order, not a proof or an estimate of completion. The exact
targets are the literal `qip`, full O1, `MainMomentStatement` and `thm:main`;
all remain unproved. A closed Ultramath board, a compiling conditional module
or a registered axiom audit is evidence only for the declarations and explicit
hypotheses in that module, never for the main paper.

### Active milestone

Prove the statements of the manuscript with its cited theorems as
explicit Lean hypotheses. For each citation used this way, record the
source theorem and its hypotheses, and prove that the invocation
applies to the objects and laws in the manuscript. Keep the native
proof of the cited theorem in the backlog.

The immediate priority is the common full-plane law and the transfer
of the required height estimates to that law. The paper's component
and changing-cell estimates, physical response and second-moment
bounds, and martingale convergence under the stated normalization
remain proof obligations. In particular, a cited input about one torus
ensemble does not supply a limit for a different ensemble, and a
cited martingale limit theorem still requires its bracket and jump
hypotheses on the manuscript's process.

A result proved at this milestone is conditional on the cited
hypotheses in its Lean statement. Record those hypotheses in the
verification status. Section 5 keeps the source statements and
the checks required to apply them.

### Section 6 through Proposition 6.12

We prove the [long radius comparison](../../SquareIce/Analysis/PlanarLongRadiusComparison.lean).
For every unit datum we prove the [joint estimates of Lemmas 6.4 and 6.5](../../SquareIce/Analysis/PlanarTrialEstimates.lean).
In the iteration for Proposition 6.6 we
[identify the squared coefficient](../../SquareIce/Analysis/PlanarScaleComparison.lean)
up to an error of order $u^{7/4}$, where $u$ is the cell coefficient at
the chosen cutoff. The constants and the lower threshold for the side
are uniform over each compact interval of sufficiently large rates.

For [Proposition 6.9](../../SquareIce/Analysis/PlanarRateLimit.lean)
we take the unrestricted rectangular torus limit, uniqueness of the
colouring law of maximal entropy, the Ray–Spinka colouring limit and
finite exploration estimates, and the DKKLM crossing, arm and signed
circuit estimates as inputs. We derive the conditional sign law and
local mixing for that same limit. We apply the [signed circuit bound](../../SquareIce/Analysis/PlanarUnpinnedCircuit.lean)
on the unpinned spin law. Reanchoring preserves the event that the two
circuits have opposite signs. We prove the [matrix and scalar estimates
at rate one](../../SquareIce/Analysis/PlanarRateComparison.lean) at the
least dyadic cutoff in the manuscript.

In [Lemma 6.10](../../SquareIce/Analysis/GridComplexCellBound.lean)
we prove the bound on compact subsets of the right half-plane uniformly
over all rectangles, real streams and real data.

In [Lemma 6.11](../../SquareIce/Analysis/PlanarCellMaximum.lean)
we prove the maximum estimate for both potentials with constant $2^{12}$.
For the planar cutoff, we verify the bound on adjacent faces almost surely,
simultaneously for every admissible datum on the given square.

In [Proposition 6.12](../../SquareIce/Analysis/PlanarLocalLimit.lean)
we work on the same rectangular limit and at the same least dyadic
cutoff as in Proposition 6.9. We prove the [six estimates](../../SquareIce/Analysis/PlanarLocalEstimates.lean)
uniformly for $|p|\le 2$. In the [fourth moment estimate](../../SquareIce/Analysis/PlanarLocalMoments.lean)
we prove the stronger bound $Cr^2\bar{\mathbf s}_r^4$ and apply
$\bar{\mathbf s}_r\ge 1$. We prove the [two divergence identities](../../SquareIce/Analysis/PlanarLocalExtension.lean)
on the cell and at every lattice vertex. At fixed phase and offset we
determine both base densities at the origin from the arrows in
$Q_{7R_r}$. The occupation estimates of Proposition 6.13 remain open.

The current [statement list](../../README.md#verification-status) and
the audits for [6.1–6.3](../../tests/square_ice/Section613Audit.lean),
[6.4–6.8](../../tests/square_ice/Section648Audit.lean),
[6.9–6.10](../../tests/square_ice/Section6910Audit.lean) and
[6.11–6.12](../../tests/square_ice/Section61112Audit.lean) supersede the
historical entries below for these results. The proof of the quenched
invariance principle remains open.

### Ray–Spinka source-dependency review and current checkpoint

The latest completed full gate, for the SMX8QPAWY integration on base
`bc0dfbf1d2df29e819774c4d5fb53a78b61bf43d`, covers **2,353 modules and
1,429 unique registered audits**. All 2,353 local sources were scanned, and only
`propext`, `Classical.choice` and `Quot.sound` occur in audited declarations.
All 1,422 reference-covered logs are byte-identical; the seven new audits were
freshly elaborated, and five mismatches were repaired by independent replay.
All 1,429 registered audit hashes verify. The scope, excluded m6 attempt and
verified archive are in [SMX8QPAWY_INTEGRATION.md](SMX8QPAWY_INTEGRATION.md)
and `verification/run-SMX8QPAWY-full-summary.log`.
The immediately preceding full gate is SMX8MCK5S, on base
`b2e12429353902792772cf7e92e9ff6f77793c05`, covering **2,338 modules and
1,422 unique registered audits**. Its scope, bounded Abel-sheet result and
archive are in [SMX8MCK5S_INTEGRATION.md](SMX8MCK5S_INTEGRATION.md) and
`verification/run-SMX8MCK5S-full-summary.log`. The preceding full gate is
SMX8IU94K, on base
`b5f5230e506a617cf957d51be85ea87cee6cd50e`, covering **2,322 modules and
1,414 unique registered audits**. Its scope, protected-namespace correction
and archive are in [SMX8IU94K_INTEGRATION.md](SMX8IU94K_INTEGRATION.md) and
`verification/run-SMX8IU94K-full-summary.log`.
The preceding full gate is SMX8DNPET, on base
`f6711346a601c16f025a342c5e0341edf6bba53d`, covering **2,306 modules and
1,406 unique registered audits**. Its scope and evidence are in
[SMX8DNPET_INTEGRATION.md](SMX8DNPET_INTEGRATION.md) and
`verification/run-SMX8DNPET-full-summary.log`.
The preceding full gate is SMX83RGLC, on base
`cc5f9e2b330d2ec8f7bd4eab393a02a875023ad9`, covering **2,286 modules and
1,398 unique registered audits**. Its scope and archive are in
[SMX83RGLC_INTEGRATION.md](SMX83RGLC_INTEGRATION.md) and
`verification/run-SMX83RGLC-full.log.xz`.
The earlier full gate, at
`7430355c2766aadcb424203dbe0f0bd0b637051a`, covers **2,266 modules and
1,389 unique registered audits**. Its interrupted-and-resumed procedure is described in
[SMX7SCNX7_FULL_VERIFICATION.md](SMX7SCNX7_FULL_VERIFICATION.md). The later
focused scalar-trial increment covers 2,269 modules and 1,390 registered
audits but is not a new complete registry. The previous full gate is
[SMX7M124R_FULL_VERIFICATION.md](SMX7M124R_FULL_VERIFICATION.md). The earlier
full 2,238-module/1,376-audit gate is
[SMX7HNMD8_FULL_VERIFICATION.md](SMX7HNMD8_FULL_VERIFICATION.md). The earlier
full 2,205-module/1,359-audit and 2,217-module/1,366-audit gates are preserved
in [SMX75C2I1_FULL_VERIFICATION.md](SMX75C2I1_FULL_VERIFICATION.md) and
[SMX79JSQ9_FULL_VERIFICATION.md](SMX79JSQ9_FULL_VERIFICATION.md). These are
current verification counts, not proof completion or a claim that the older
proof-scope checkpoints below describe the newest modules.

Two independently reviewed source routes are now recorded in
[RS_SOURCE_DEPENDENCY_ROUTE_M1.md](RS_SOURCE_DEPENDENCY_ROUTE_M1.md) and
[RS_SOURCE_DEPENDENCY_ROUTE_M2.md](RS_SOURCE_DEPENDENCY_ROUTE_M2.md). They read
arXiv:2004.00028v1 directly. Ray–Spinka Definition 2.1 and Theorem 3.1 give a
per-vertex power with retained-exterior/whole-second independence, not the
manuscript's single whole-observation-region event. Proposition 2.2 obtains a
regional total-variation estimate only through the cardinality union bound.
That route does not prove `celcoupl` or `celmix` without the rejected
cardinality loss. The simultaneous construction in Section 4.2 still has its
probability estimates (4.6)–(4.8) for a fixed target vertex. The required
internal route is the protected stop before scale exit, one common circuit
enclosing the observation box, and then the manuscript's separate second
large-domain conditional resample.

The second stage itself is now proved in
`Probability/RaySpinkaSecondLargeDomainResampling` and its client. The retained
triple `(X,Z,Y)` samples `Z` from `Law(X|Y)` conditionally independently of the
retained `X`; both visible marginals are the original larger-domain law, the
retained first exterior is independent of the whole new second, and one event
union gives failure at most `2ε`. The raw-padding client applies
`nonempty_properInteriorExteriorCoupling` literally. This discharges A5 only:
the original protected pair, its whole-region power, convergence and exhaustion
inputs remain prerequisites. See
[SMX79JSQ9_M4_INTEGRATION.md](SMX79JSQ9_M4_INTEGRATION.md).

Two applicability gaps must not be hidden behind a citation. First,
`survivingUniformLaw` is uniform on heights whose genuine trace survives a
fixed depth. It is not the unconditioned current-domain law on which
Corollary 4.3 assumes the global event `{N≥2, N'≤C log Δ}` of mass at least
`1/2`. The reviewed `RaySpinkaUnconditionedStoppedReturn` package now proves
the exact weighted law bridge and the unconditioned global-return theorem;
its `DomainData` and `Height01` clients use the complete stopped event with
existential per-configuration stopping fuel, not `M<b+2`. This discharges the
A2 law/return disintegration. The literal global bounded-loop mass remains an
input, as do per-return reflection geometry and nonemptiness.
`ReturnDyadicGate` is still a separate unproved statistical enclosure gate,
not a consequence of the first-inside predicate or the new return theorem.
Second, `probability_sourceDomain_commonZeroObservationAgreement_uniform_lower`
takes domination of one fixed second height against **every** surviving first
height. The reviewed `RaySpinkaAdaptiveAbsoluteOrderedKernel` package now
constructs a support-aware alternative: one correlated absolute ordered pair,
with both signed heights disintegrated over that pair, and a Step-1 history
mixture whose two signed current-law mixtures are exact. Its client gives the
common-zero splice and whole-observation agreement on ordered joint support.
The remaining Step-1 work is to identify `low`/`high` with the actual shifted
current laws produced by the source selector and carry them through the
recursion. The rejected universal domination is not used, but neither the
adaptive selection, unconditioned return law, protected whole-box event nor
any full coupling probability follows from this kernel alone. Corollary 4.3
supplies no whole-box circuit enclosure or protected final-scale mass.

The bounded `RaySpinkaSourceSimpleRecursion` and
`RaySpinkaSourceSimpleNextLaw` packages now construct the shifted source-simple
next state on proved source-stable revealed fibres. They preserve pre-shift
levels and shell stability and prove the exact uniform zero-boundary child
interior marginal, with retained shifted exterior.
[SMX7M124R_INTEGRATION.md](SMX7M124R_INTEGRATION.md) records the new bounded
`Probability/RaySpinkaPairedAdaptiveRecursion` package: it identifies the
zero-boundary interior with the planar signed carrier and advances both actual
source selectors recursively whenever they have common enclosure, common
normalization shift and literal post-shift absolute domination. Surviving
fuel-bounded iterates therefore identify both actual source traces and retain
whole-region common-zero agreement. The depth-zero signed laws and the
client's actual radius-six/radius-four exterior are identified, and the
explicitly constructed product law separates the retained high exterior from
the whole low output. This is not an identification of the complete revelation
history or fresh conditional uniform laws at later depths. Positive survival
probability, protected geometry/scale decrement and a quantitative coupling
remain unproved inputs/work.

`Probability/RaySpinkaUnconditionedReturnEmptyFibres` now removes the former
universal surviving-fibre nonemptiness assumption: an empty corrected return
fibre has zero projected history mass, and only nonempty fibres require
reflection geometry. Its complete stopped `{N≥2,N'≤b}` event is proved
equivalent to the accepted bounded-good history using
`outsideCount = firstInsideIndex`. The DomainData and initial uniform
zero/one-height clients retain the global event mass at least `1/2` and
nonempty-fibre reflection geometry as explicit inputs. This is applicability,
not the global loop-count probability, equation (4.8), enclosure, protected
power or quantitative coupling. See
[SMX7SCNX7_M1_INTEGRATION.md](SMX7SCNX7_M1_INTEGRATION.md).
`Probability/RaySpinkaAdaptiveConditionalLaw` subsequently proves the exact
joint next-observation product: the full retained normalized exterior is a point
mass and the fresh zero-boundary child is uniform, with the full shifted height
given by their splice. Allowed `ShellFiber` resampling preserves the selected
source-simple outermost circuit and exact level at an arbitrary zero-normalized
parent. The radius-six/four client and its compatibility theorem identify the
reference exterior used by the accepted paired recursion. This is not an
arbitrary-depth factorization: later successors still lack the reference
raw-outermost/finite-fibre certificates needed for induction. See
[SMX7SCNX7_M2_INTEGRATION.md](SMX7SCNX7_M2_INTEGRATION.md). These two
increments cover 2,250 modules and 1,383 registered audits, with only their
focused audits freshly run after the full 2,246/1,380 gate. The global loop mass,
full adaptive history and protected coupling remain unproved.
`Probability/RaySpinkaProtectedWholeBoxGeometry`/Stop/Probability/FinitePower
now proves the optional-domain return-gate link, all-arrow-colour enclosure,
fixed-horizon tau<zeta/common-zero whole-box agreement, conditional
`F_{2j}` two-attempt tail and explicit positive finite-power conversion for the
whole native arrow-support disagreement event. The equation-(4.7) MGF engine
is reused only under its real adapted-loss input.
`Probability/RaySpinkaProtectedProcessInputs` now proves the scale-exit
inclusion into this exact native stopped loss, using StoppedStepSpec telescopes
at the first failed gate and `le_enclosedDyadicExponent` for the initial
`q₀+L` enclosure. It proves its conditional-annulus MGF bound, finite-prefix
measurability and the complementary raw `tau≤n` failure bound without
strengthening to `tau<zeta`. Its client feeds all three into the same
finite-power theorem. The actual annulus probabilities, adaptedness, raw
two-attempt success bound, stopped histories/initial geometry and
common-zero/colour data remain explicit inputs. No full coupling or local
mixing is claimed. See
[SMX83RGLC_M3_INTEGRATION.md](SMX83RGLC_M3_INTEGRATION.md). The focused
increment reaches 2,271 modules and 1,391 registered audits. The actual adaptive
histories, initial geometries and global controlled-loop mass remain open.
Thus `measureReal_protectedArrowSupportDisagreement_le_power`
is a real `C*(rObs/t)^alpha` client with no observation-cardinality loss, not
yet the completed finite coupling or local mixing. The second resampling also
must be fed this estimate. See
[SMX7SCNX7_M3_M5_INTEGRATION.md](SMX7SCNX7_M3_M5_INTEGRATION.md).

On the cell side, the source review isolated the fair canonical normalization,
and `SMX79JSQ9`'s reviewed m5 package has now proved its evaluation and the
actual odd contiguous-grid scalar phase-imbalance estimate in
`Analysis/O3CanonicalMeanEvaluation`. At `t²=s⁻¹`,
`normalizedMeanCellErrorBound = d/2`. Its final actual-field client gives
`|gridMean−1| ≤ meanCellDefect(fairM)/2+K*s/N²`, with
`K=√(√(648+32768*C*L^4))`; it uses fourth moments, never assumes equal phase
means. The reviewed m8 package `Components/O3FairCelstartManuscriptScale`
also proves the selected-band initial fair comparison
`∫dualCellEnergy_new ≤ meanCellDefect_old/2+C(log s/(νs)+s⁻²)`, including
absorption of the exceptional rough term. Exact scopes and the targeted root
checks are in [SMX79JSQ9_M5_M8_INTEGRATION.md](SMX79JSQ9_M5_M8_INTEGRATION.md).

These are completed scalar and initial-comparison fragments, not `celnewl2`,
`celnewgd`, `celdec` or `celshort`. Separated-cell covariance, defect-moment
integration and good-event probability remain open. The deterministic
changed-cutoff comparison is now proved in
`Analysis/CellChangedCutoffComparison`: its actual upper `celnewup`, weighted
trace and dual/operator-norm bounds hold on contiguous fields, with a
triadic pointwise squared-error client; see
[SMX79JSQ9_M7_INTEGRATION.md](SMX79JSQ9_M7_INTEGRATION.md). The moment and
probability inputs still must be supplied to the fixed triadic contraction's
`hAfine` and cellwise `herror`. `Analysis/O3CelnewGoodEvent` now proves the
whole-global-H/simultaneous-per-cell cutoff comparison on the actual mean
matrix, its literal nested `hAfine` client, and fourth/second-Markov plus
log-tail union absorption to `C*s⁻¹²` with no `s⁴⁶` loss discarded. Actual
regularized height and cutoff domination, celsmall/e_V/celavp statistics,
log-tail/measurability and thresholds remain, so `celnewgd` and `hAfine` are
not unconditional. See [SMX7SCNX7_M3_M5_INTEGRATION.md](SMX7SCNX7_M3_M5_INTEGRATION.md).
`Analysis/O3ContiguousCellMatrixMoment`/NativeCovariance/ChangedMatrix now
proves the old-average `S_V` fragment with the actual per-cell checkerboard
centres, finite matrix polarization, coherent local moments and native
whole-support covariance at q=4. `tileMass=N⁻²` and the changed-cell matrix
identifications are exact, as is the finite-range square-moment integrability.
Still required are the real `hsep`/whole-support `hrate`, integration over the
two phases, H/e_V residual moments and exact scale absorption to
`C[d+(log s)²/s]`; hence this does not complete `celnewl2` or `herror`.
See [SMX7SCNX7_M4_INTEGRATION.md](SMX7SCNX7_M4_INTEGRATION.md). The combined focused m3/m5 increment has **2,263 modules and 1,387 registered
audits**. The wide task still needs the fixed-ratio
two-circuit logarithmic lower bound, not a reuse of the initial-window lower
bound as though it were that estimate. All principal
coupling, full cell-recursion, QIP and main-theorem targets remain open.

For `celwide.variance`, the coordinator-reviewed but deliberately unsubmitted
m6 salvage `Analysis/O2NativeCelwideTwoCircuit` proves native face-path and
component-sum reconstruction, so unequal endpoint heights force an actual
component with unequal endpoint potentials. It also proves the even-face
potential alternative and the inner/outer radius bounds, the latter retaining
its representative box and Jordan-interior requirements. This is a bounded
geometric fragment, not a wide variance client. Two further packages now
exist. `Analysis/O2NativeCelwideFixedRatioProbability` proves the `c²`
opposite-circuit estimate and strict positivity from the explicitly represented
DKKLM input, as well as exterior measurability, nested Jordan support and the
reversal-safe reanchoring union. `Analysis/O2NativeCelwideLogAssembly` proves
the ratio-128 orthogonal-block and logarithmic/spectral assembly and derives
linear growth only after the actual error/window premises, retaining all
regularization and Dirichlet terms. See
[SMX7BBGHI_INTEGRATION.md](SMX7BBGHI_INTEGRATION.md). The earlier geometric
fragment is scoped in [SMX79JSQ9_M6_SALVAGE.md](SMX79JSQ9_M6_SALVAGE.md).

The additional bounded salvage
`Analysis/O2NativeCelwideTwoCircuitLocalization` proves the exact even-face
alternative, side-cell and exhaustive-cycle geometry, outer Fill inclusion,
and `r≤128A`. The independently accepted
`Analysis/O2NativeCelwideTwoCircuitLocalizationClosed` now proves the full
shell certificate: inner and centre value `2*c` with raw sign, zero outer
potential, outer Jordan membership, `Q_{A-2}⊂dualFill`, and `A<r≤128A` from
the literal nested event. No connectivity or probability premise is added.
The independently accepted `Analysis/O2NativeCelwideJordanFaceConnectivity`
package now constructs the actual ordinary-Adjacent discrete paths inside
that Jordan carrier and from its outside to arbitrarily large boxes, retaining
all vertices of the recursion and circuit support. This discharges the discrete
connectivity bridge; localization itself is completed in
`O2NativeCelwideTwoCircuitLocalizationClosed`. See
[SMX7EUZF9_M2_INTEGRATION.md](SMX7EUZF9_M2_INTEGRATION.md) and
[SMX7EUZF9_M1_INTEGRATION.md](SMX7EUZF9_M1_INTEGRATION.md). The direct
`Analysis/O2NativeCelwideRegularizationBudget` package now proves the
cutoff-uniform squared approximation defect and the combined
regularization/Dirichlet upper budget for the actual explicit spectral client;
these are no longer assumptions `hclose` or `herrors`. See
[SMX7EUZF9_M3_INTEGRATION.md](SMX7EUZF9_M3_INTEGRATION.md). The unaveraged
shell second moment is now discharged by
`Analysis/O2NativeCelwideFixedRatioSecondMoment`: it is literally
`4*P.mass.toReal²`, below each full ratio-128 unaveraged squared norm. The
paired `O2NativeCelwideFixedRatioLinearClient`/CircuitClient modules discharge
radius normalization and the large-window step by explicit computation,
yielding the two-sided dyadic transverse estimate
`((4P.mass.toReal²)/(2 log 128))*L ≤ T/2 ≤ (2K/log 2)*L`.
See [SMX7HNMD8_M1_M2_INTEGRATION.md](SMX7HNMD8_M1_M2_INTEGRATION.md).
`Analysis/O2NativeCelwideFixedRatioReal` and its client now construct a global
upper-moment constant, threshold indices and a real scale-width constant for
the real outer endpoint. Under the literal ratio hypotheses they prove
`(4P.mass.toReal²)/(4log128)*h ≤ T/2 ≤ (2K/log2)*h`, with
`h=log(R'/dyadicScale n)`. The proof supplies the radius normalization,
regularization, Dirichlet and absorption steps internally. It still does not
identify or prove the complete `celwide.variance`, `celwide`, `celall` or
`qrate`; the represented full-plane DKKLM input itself remains an external
cited object. See [SMX7M124R_INTEGRATION.md](SMX7M124R_INTEGRATION.md).
In parallel, `Analysis/O3WideCorrectorGluing` now closes the deterministic global
weighted insertion, residual and old/new dual-energy expansion: exact edge-weight
pairing, canonical old potential gluing, real primal/dual admissibility,
variational comparison and the full signed defect are all proved without adding
covariance or shell inputs. The constant-macro cumulative client is included.
See [SMX7HNMD8_M3_INTEGRATION.md](SMX7HNMD8_M3_INTEGRATION.md).
`Analysis/O3WideCorrectorInsertionMoments` now proves the actual expected
`tileMass`-weighted `insertionDefectEnergy` fourth-moment budget, including all
macro/projection/`ν` terms and genuine finite-range integrability. Its
coherent old-corrector fourth bound uses the native fourth-moment input.
`Analysis/O3WideMacroBoundaryComparison` proves exact cross-term cancellation,
`Σtile = global + s⁻¹*boundaryDefect`, and the logarithmic absorption for the
actual cumulative client. The expectation bound and integrability of the
complete boundary defect remains an explicit statistical input; finite-range
integrability itself is now discharged in the native client below. The slow
macro moments, source/center oscillation estimates, old-cell expectation and final numerical
`sbar⁻³⁰`/spectral/probability assembly still must be proved, as must the
scalar/corrector comparison and full `celwide`, `celall`, `qrate`, QIP and main
theorem. See [SMX7M124R_INTEGRATION.md](SMX7M124R_INTEGRATION.md).
`Analysis/O2CelwideVariance` now proves the literal `lem:celwide.variance` after
repairing two convention errors: native band `k` is `(2^k/2,2^k]`, so manuscript
`psi_j` is native `j+1`, while its averaging radius remains `rho_j`; and
`2^j=dyadicScale(j+1)`. The exact `manuscriptCore` retains both radii and native
indices. `actual_celwide_variance_real_client` obtains nonnegative finite signed
covariance density, zero atom, projected-current trace and the two-sided real
bound for half the transverse integral; the angular client removes the
projection expression. The native D,E/radius/crossing/coherent/DKKLM inputs,
`10<E.beta` and real ratio/core/width hypotheses remain, and no construction of
`P` or uniform dependence on the manuscript's `c1,C1` is asserted.
[SMX7SCNX7_M6_INTEGRATION.md](SMX7SCNX7_M6_INTEGRATION.md) records the accepted
literal lemma and its focused **2,252-module/1,384-audit** integration. This
does not prove `celwide.scalar`, `celwide.correctors`, Proposition `celwide`,
`celall`, `qrate`, QIP or `thm:main`, and focused audits are not a new complete
registry after the full 2,246/1,380 checkpoint.
The bounded `Analysis/O3WideCorrectorBoundarySupport`/Statistics package further
proves exact vanishing on transverse interior edges, boundary mass `2*r`, the
complete `128*r⁻¹*H²*A²` cap and joint fourth-moment expectation bound without
an independence hypothesis. Its native exact/logarithmic client proves the
previous energy/defect integrability obligations from finite range. The fixed
phase `(M,K]` face maximum is identified with the original arbitrary-radius
field on the exact translated face image, with an explicit maximum-moment
bound. This supplies the source `S₄` boundary input, not the macro trial
`A₄`/`hscale`, old-cell mixing/pairing, regularized δQ/slow moments, final
`sbar⁻³⁰` or complete corrector comparison. Its envelope can be lossier than
the paper's incident-edge/slow-macro allocation. See
[SMX7SCNX7_M7_INTEGRATION.md](SMX7SCNX7_M7_INTEGRATION.md). The focused
integration reaches 2,256 modules and 1,385 registered audits.
`Analysis/O3CelwideScalarTrial`/CutoffMoments and its native client now realize
the resolvents by the actual checkerboard translation, prove literal weighted
`potZero`/`solZero` admissibility of the scaled cutoff trials (including far
half-weights and a two-edge-zero cutoff), and transfer spatial/cutoff-gradient
and native p=4 moment bounds with the C_grad+C_potential/a coefficient. These
are genuine trial-field components, not `celref`: real-input .re identification,
smooth O(a^(-2)) differences, stationary/cutoff replacement, slow moments,
change of stream and the final h²/sbar⁴+log(sbar)/sbar² comparison remain.
See [SMX7SCNX7_M8_INTEGRATION.md](SMX7SCNX7_M8_INTEGRATION.md). Its focused
integration reaches 2,269 modules and 1,390 registered audits after the full
2,246/1,380 checkpoint.

### SMX8QPAWY: seven bounded advances, with old average still open

All seven accepted packages were independently reproduced before integration.
The complete gate has **2,353 modules** and **1,429 unique registered audits**,
with all sources scanned and every audit hash checked. The **36:39.23** registry
compared 1,422 reference-covered logs and elaborated seven new audits, repairing
five discrepancies by independent replay. See
[SMX8QPAWY_INTEGRATION.md](SMX8QPAWY_INTEGRATION.md) for exact declarations,
replays and archive measurements. This is a bounded checkpoint, not completion
of the common-law random model, full-cell asymptotics or QIP.

`O2FirstFamilyB2A1SpectralStrong` proves the literal B2A1 pointwise mass limit,
reflected raw/physical dictionaries and native spectral strong physical $L^2$
limits of rows one and three, with the existing $2*faceScale$ bound and the
checked nonzero mass-zero symbol at $(0,\pi/2)$. It identifies the limits with
`massZeroFirstCorrectorMatrix` on the balanced-plane nonzero observable. It does
not prove summability of a mass-zero kernel, raw norm convergence, B1A1 rows,
finite-$p$ transference, the other stream matrices or full O2.

`MeasurableGlobalCircuitParent` gives an actual least-coded immediate parent on
a nonempty countable signed-circuit record, with measurable parent existence
and total parent-or-self map. It uses strict Jordan/no-intermediate nesting and
native potential/fill identities. Uniqueness and sign reversal retain the exact
alternation input. It does not prove cross-record whole-cycle measurability or
same-sign nesting. `MeasurableWholeExteriorCycle` then genuinely selects the
complete cycle by least code, proving actual simple dual-interface support,
signed native circuit validity and exact external-edge identity. Both the
circuit and sign fields are measurable on the full environment. Its dyadic
common-law clients retain H, U, A/hK, the new geometry’s `_hX`, hcross and P;
the older classical choice is not identified with this new selector, and parent
ordering/common AE realization is not thereby finished.

`O3CelwideConditionalProjectionOrthogonality` proves orthogonality of disjoint
regularized dyadic shells after translations, massive resolvents, both scalar
correctors, both forward-gradient correctors and the zero-mass forward-gradient
projection. It uses the corrected coherent sign law, not invented independence.
Its actual defect client retains the first-shell geometric hypotheses and exact
linear-$\mu$ budget, rather than `celref` or full `celstationary` cancellation.

`O3CelnewNestedNativeH16` supplies the literal $CH(\log\bar s)^8$ cutoff-height
cap, and `O3CelnewNestedNativeOldMatrix` its rough matrix fourth moment,
including the explicit $CB\bar s^2$ square-root factor. These do not prove the
actual oscillation rate or a uniform $CE\bar s^{-198}$: treating the displayed
constants as scale-independent leaves only $\bar s^{-196}$. The independent
old-average $CA\bar s^{-400}$ and simultaneous good event remain open.

`RaySpinkaMultiscaleTerminatedTrace` shows that every radius-$2N$ cone admits a
genuine positive prefix, one selected zero-diamond child, and then no eligible
continuation, proving stopped trace $N+1$, exact domain/count/loss lists and
finite-law stability. This does not solve general non-simple histories,
protected tau<zeta, global source tails or positive loop/coupling statistics.

`O2CurlProjectionLp` gives mass-independent finite-$p$ estimates for the actual
backward-curl projected vector via uniform positive-mass bounds and Fatou,
with common hf2/hfp sources and the true augmented lattice action. It does not
assert a mass-zero kernel, operator-norm convergence, complementary projection,
or the corresponding small residual needed on a changing cell.

**m6 was not accepted.** Its conditional fair-centred second-moment bound helped
clarify that a naïve reuse of the identity-centred bound would incorrectly retain
`meanCellDefect/2`, but that is only intermediate work. It did not obtain the
required nested fourth-moment $CA\bar s^{-400}$ estimate. The latest draft has a
parse error in nested transport at line 1038 and a deterministic elaboration
timeout at line 1095, so no finished audit or accepted proof of the required
old-average rate exists. The intermediate draft is not imported here and is not
called a full solution or a counterexample to the paper.

These seven verified packages are the entire accepted wave. An earlier
construction of E3/E4/exterior geometry, stationary cubic cancellation,
old-average and true oscillation decay, simultaneous changing-cell statistics,
`celref`/`celwide`/`celall`, protected loop statistics and QIP all remain open.
No subsequent wave or missing assumption is promoted by this checkpoint.

### SMX8MCK5S: eight checked bounded advances

All eight directions were independently reproduced before integration. The
complete gate has **2,338 modules** and **1,422 unique registered audits**, with
all sources scanned and all audit hashes checked. The 34:02.54 final registry compared
1,414 reference-covered logs and ran eight new audits, with five repairs by
independent replay. [SMX8MCK5S_INTEGRATION.md](SMX8MCK5S_INTEGRATION.md)
contains the exact scope and evidence. A solved bounded board is not completion
of the geometric/statistical inputs required by the full paper.

`CommonLawCanonicalE135` joins the corrected coherent-sign source-energy
identity, canonical exterior realization, uniform source moments and cumulative
logarithmic bound on one limit and one finiteness field. Its rectangular-limit,
maximal-entropy, canonical DKKLM, crossing and positive-circuit premises remain
explicit. This does not produce a global parent/measurable-cycle construction
or an unconditional common model.

`RaySpinkaProposition41NativeAnnulus` proves the complete diamond-boundary
vertex set by Jordan separation, the exact diagonal no-jump buffer, and the
valid ratio-three comparison on the actual selected trace with both counts one.
It does not revive the refuted all-scale predicate: its accepted ratio-one
counterexample remains a genuine obstruction. Arbitrary crossing geometry,
box routing, longer stopped traces and source statistical laws remain open.

`O2AbelSingularSheet` is a genuine nonperiodic Abel-regularized singular-sheet
transfer in physical strong complex $L^2$. Its logarithmic symbol is purely
imaginary and bounded by $2\pi$; the completed operator is independent of the
admissible Abel sequence, has that same norm cap and commutes with augmented
translation. The native phase-series/lattice convolution dictionary is proved,
and the balanced-plane client's original observable remains explicit. This is
not raw operator-norm convergence, untruncated summability or general finite-$p$
transfer, and it does not complete the other multiplier channels or O2.

`O3CelnewNestedNativeHeightTail` supplies the optimized logarithmic-exponential
height bound on each actual nested cutoff height and removes only the height
tail/integrability premises from the simultaneous good-event client.
`O3CelnewResidualScaleAbsorption` proves a finite-range joint-Hölder residual
bound and its exact $CE*sbar^{-198}$ absorption from actual fourth-root
oscillation, H16 logarithmic and old-matrix caps. The old-average
`CA*sbar^{-400}` input, the actual oscillation/decay statistics and a fully
simultaneous good event are still not supplied. Moment caps and these two
conditional clients must not be presented as an unconditional `celnewgd` or
`celnewl2` proof.

`O3WideCorrectorCelisoCellPairing` computes the exact adjacent matrix
$L^2$-norm error and its expectation bound for actual horizontal tiles, with
odd-cell phase increments and tile mass preserved. It leaves arbitrary datum
functions rather than identifying the full $Z_Q$, and proves neither adjacent
smallness nor global old/corrector energy comparison. Its genuine finite
symmetric law is not the intended infinite-volume statistical law.
`O3CelwideEnergyReplacementMoments` discharges integrability on the common
phase-augmented law for all energy/defect/cross-term terms and their expected
cosine/sqrt bounds, but proves no orthogonality, stationarity identification,
defect smallness or `celref` scale comparison.

`O3FiniteSetRealMoments` gives arbitrary real $p\ge2$ finite-set-maximum
interpolation on the actual interval band, using the next even exponent and
its original `bandJ`/finite-cardinality factors. The original legacy
`E3PhysicalComponentSignInput`, hradius and hcross premises are retained; it is
not a common coherent-model, changing-cutoff, tail or good-event result.

The next work must construct the actual global parents and measurability,
protected-loop/coupling statistics, old-average and oscillation rates, and
stationary/conditional-orthogonality inputs, then complete the changing-scale
assembly. The bounded sheet transfer does not replace them.

### SMX8IU94K: checked native-input advances and negated assumptions

All eight SMX8IU94K packages were independently reproduced before integration.
The complete build has **2,322 modules**, and the complete registry has
**1,414 unique registered audits**, with all sources scanned, every registered
audit hash verified and only `propext`, `Classical.choice` and `Quot.sound`.
The complete 35:29.35 registry compared 1,406 reference-covered logs and ran
the eight new audits freshly. See
[SMX8IU94K_INTEGRATION.md](SMX8IU94K_INTEGRATION.md) and its archive/hash
records for the exact scope.

`CanonicalActualExternalBoundaries` constructs genuine signed exterior circuits,
component/Jordan containment and countable-AE certificates, plus bounded
finite-parent and common-model clients. Strict same-sign nesting,
consecutive-parent alternation, global parent ordering and measurable selection
of a whole circuit are still separate obligations. This is not a complete
E1/E3/E4/E5 realization.

`O2SecondScalar2MassMatchedSaturation` proves raw operator norm exactly one for
every $0<\mu\le4$ and rejects norm-to-zero convergence of positive raw mass
sequences tending to zero. It does not supply approximation or transference;
its raw topology is not the accepted physical fixed-vector strong topology.

`RaySpinkaProposition41AnnulusGeometry` supplies a genuine selected-trace
counterexample: for every $k\ge200$, a one-point carrier with stop one and
$a=1$ violates the literal all-scale `OutsideCountLeAnnulusIntersection`.
The outside count is one and the annulus count zero, although the loop domain
contains the chosen outer box. **Do not reintroduce the unrestricted
comparison.** This is not a counterexample to the source Ray–Spinka
proposition; subsequent work must prove and use the applicable
root-non-enclosure/crossing geometry, not treat its no-jump routing hypotheses
as automatic.

`RaySpinkaTwoStepDeepHistory` supplies exactly two actual successors with
terminal `diamond 2`, not a third or arbitrary depth.
`RaySpinkaProtectedNativeReturn` proves the raw exact-zero `protectedTau≤n`
equivalence, observation-box common-zero enclosure and explicit return bounds
using complete `interiorUniformLaw` and the accepted empty-fibre result. These
do not prove strict `tau<zeta`, scale-exit bounds, conditional two-attempt
statistics, the complete loop-count probability or the global coupling.

`O3CelnewNestedNativeMoments` gives actual finite-range/integrability and
even-height bounds on nested cells; the native residual client still has
oscillation, $H^{16}$ and old-matrix quantitative caps rather than proving
their decay. In particular this does not supply `sbar^(-198)`,
`sbar^(-400)`, a sharp logarithmic height tail, simultaneous `celnewgd` or
`celnewl2`. `O3CelwideEnergyReplacement` is an exact replacement decomposition
with both cross terms retained, not conditional orthogonality, stationary
covariance, the intended pair of streams or `celref`.
`O3WideCorrectorNativeCellPairing` proves the true paired half-difference
and matrix norm formula, but no oscillation/adjacent-difference rate,
incident-edge allocation, sharp `hscale`, `sbar^(-30)` or final corrector
comparison.

The next O1/O2/O3 campaign must therefore construct the actual common-law and
statistical inputs and complete the scaling/assembly, not weaken these open
requirements into finite-moment caps or completed-board labels.

### SMX8DNPET: checked native advances and remaining obligations

All eight SMX8DNPET packages were independently reproduced and integrated.
The complete build has **2,306 modules**, and the complete registry has
**1,406 unique registered audits**. Every source is scanned and all registered
audit hashes verify; only `propext`, `Classical.choice` and `Quot.sound` occur.
The output archive and command summary are in
[SMX8DNPET_INTEGRATION.md](SMX8DNPET_INTEGRATION.md) and
`verification/run-SMX8DNPET-full-summary.log`.
The earlier SMX83RGLC full 2,286-module / 1,398-audit checkpoint is preserved.

The new raw-reference and source-law applicability fragments do not finish the
intended adaptive process. The missing deeper raw/simplicity/reference data,
a valid root/crossing geometry to replace the later-refuted unrestricted
`OutsideCountLeAnnulusIntersection`, source statistical RS inputs and actual
per-return probabilities remain obligations. The real optional-prefix
adaptation and exact-return proper common-zero outputs do not discharge the
genuine `StoppedStepSpec`, protected Tau/Zeta or history-restricted two-attempt
statistics. The centred full-plane family proves its translation and exact
floor-radius/tolerance comparison only under the original finite-process,
padding, exhaustion and probability inputs.

`O3ContiguousCellChangedL2Moments` now proves the exact conditional joint moment
and numerical absorptions on both phases. The nested centres, fair-phase moment
transport and literal good-complement formula have their actual base geometry.
The residual caps and nested scale package nevertheless still require real
`celavp`, `celsmall`, old-average/cutoff-height/nested-residual statistics and
simultaneous `hgood`/`celnewgd`. Full `celnewl2` is not complete.

`O3CelwideSmoothCutoff` proves genuine second-order pure/mixed cutoff estimates
and exact primal product budgets but not stationary/stationary-cell replacement,
change of stream, conditional orthogonality or the complete `celref` trial.
`O3WideCorrectorNativeBoundaryTransport` removes the old finite-range boundary
obstacle and transports the exact native trial macro A4 to the full defect and
logarithmic client, but sharp `hscale` remains an explicit implication.
Incident-edge/slow allocation, old-cell/pair stats, C*sbar⁻³⁰ and final energy
comparison remain open, as do `celshort`/`celwide`/`celall` and the full common
E1 model and general singular nonperiodic multiplier transference.

### SMX83RGLC: accepted bounded advances and remaining actual inputs

All eight members of `smx83rglc` were accepted only after independent source,
client and axiom review. Their checked reproduction scripts pass. They are
bounded mathematical fragments, not a completed proof of QIP or `thm:main`.
Full declarations and nonclaims are recorded in
[SMX83RGLC_INTEGRATION.md](SMX83RGLC_INTEGRATION.md).

`RaySpinkaEquation48GlobalMass` reduces the literal stopped global-count mass
to explicit native Ray–Spinka Proposition-4.1 input.
`RaySpinkaAdaptiveDeepHistory` builds an arbitrary-depth stable-fibre induction
for every supplied complete reference raw-outermost history and supplies the
paired stopped source views. `RaySpinkaWholeInteriorPower` feeds the protected
power through genuine proper padding, the second resampler and the full-plane
limit, keeping the exact `1-2/q` covariance exponent. It also proves the
contiguous far-cell separation arithmetic. None of these constructs the actual
native adaptive process/reference certificates, all compatible initial inputs,
or the centred full-plane coupling family with matching tolerances/scales.

`O3ContiguousCellChangedL2` integrates the native old-average estimate over
both genuine phases and assembles the operator-valued `herror` bound with exact
factor 768. Area-weighted residual and aligned-tile sums have no cardinality
loss. This does not discharge native `hsep`/whole-support `hrate`, the higher
joint gauge moments, the per-tile `celsmall`/`e_V` cap, or the numerical
`C[d+(log s)^2/s]` absorption. `O3CelnewRegularizedMaximum` supplies native
regularized maxima and exponential log-squared tails, but the final good-event
geometry, scale, simultaneous `hgood` and literal `C*sbar^-12` `celnewgd` remain
open.

`O3CelwideScalarRealInput` proves exact real-input and massive-resolvent
identification for the native/manuscript fields and reindexes the projection
residual to the actual `manuscriptCore`. Smooth cutoffs and their `O(a^-2)`
differences, stationary/cutoff replacement, slow moments, stream replacement,
conditional orthogonality and the `(1±t)` `celref` energy comparison remain
open. `O3WideCorrectorMacroMoments` gives the genuine native macro trial its
`A4` estimate, but sharp `hscale`, finite-range/fourth-moment boundary transport,
old-cell and slow/primal/dual statistics, incident-edge allocation,
`C*sbar^-30`, and final corrector energy comparison remain open.

The next work must construct these missing native inputs and complete the
remaining calculations, not weaken or relabel any of them as solved. The staged
integration and its final gate status are recorded separately; this ledger entry
does not substitute a closed board or a targeted audit for the complete registry.

### DCKMO comparison on the finite uniform planar law

`DCKMOCrossingComparison.lean` identifies the normalized interval law
with the actual absolute-profile law conditioned on the least absolute
boundary. It proves the same-domain comparison for ordinary crossings at
zero reference level, with factor two in general and factor one when
every crossing path meets the original boundary. The focused build also
checks the conditioning, enlarged-boundary comparison and the existing
conditioning client.

`DCKMODomainChange.lean` identifies the enlarged outer law with the
fixed-exterior restriction and transports the crossing event exactly.
It proves the ordinary-crossing comparison of DCKMO Corollary 2.7 on
induced face graphs at reference level zero, with threshold change
`k + 2` to `k` and the factor-one boundary-contact case. Inner
admissibility and leastness are the boundary hypotheses in the statement.

`DCKMOPrimalDomains.lean` proves the separator, shared-boundary, and
parity facts for domains generated by primal vertices. It also gives a
connected finite example in which the source dual graph omits an induced
edge. Each omitted edge has two fixed boundary faces. The compatibility
condition on their prescribed values gives equality of the signed
height constraints. Crossing events on the two edge sets still require
their own identification in each application. See
[the proof](dckmo-crossing-comparison/PROOF.md) and
[the scope](dckmo-crossing-comparison/SCOPE.md).

`DCKMOBoundaryTraceLaw.lean` proves the exact conditioning on a
realized signed trace for the finite uniform law on induced face
graphs. The conditioned support factors into the inner and exterior
completions, the trace has positive mass, and the inner law can be
identified with the existing exact-boundary law after an even shift.
The same module proves total probability over all realized traces,
and the bound of one in absolute value on a zero-boundary collar
under the stated incidence condition.

`DKKLMSquareTrace.lean` constructs the ordinary perimeter and the
even diagonal circuit for a square with odd width in face indices.
Both lists are closed and have no repeated vertices before the
closing endpoint. The outer side faces have at most one ordinary
neighbor, so every ordinary simple circuit lies in the inner square.
The inner square has the source primal-generated boundary and
nearest-neighbor edge set. The actual finite uniform zero-height
boundary law is admissible, and its ordinary perimeter has trace
bounded by one in absolute value with probability one. The
half-integer face-centre coordinates match the squares in Lemma 16.5
with radii `2*n` and `2*n + 2`.

`DKKLMSquareRegion.lean` realizes the diagonal boundary as a simple
cycle in the graph of even boundary faces and identifies the face
centres lying on its embedded trace. For every even diagonal simple
cycle in the physical square of radius `2*n + 2`, every face in the
closure of the bounded complementary region belongs to the proposed
domain.

`DKKLMSquareEnclosure.lean` proves that the complementary component
containing the point $(a+1,a+1)$ is bounded and its closure contains
exactly the proposed face centres. Together with the upper inclusion for
every competing circuit, this identifies the largest enclosed face set
in the square of radius `2*n + 2`. This is the face set of the induced
ordinary graph used for the zero-boundary perimeter trace.

`DKKLMSquareCircuitLaw.lean` defines the ordinary circuit event with
annular support and the inner square in the bounded complementary
region. Restriction to the inner face set preserves this event.
For every realized perimeter trace of the outer zero even boundary
law, the conditional probability at height $k$ is at least the
probability at height $k+2$ for the exact flat boundary on the inner
square. The same comparison holds after averaging over the traces.
For (295)–(296), the remaining estimate is a scale-uniform positive
lower bound at height $102$ for the flat law.

`SixVertexSectorTrace.lean` identifies the actual partition function
at a fixed first-row up-arrow count with the trace of the corresponding
block of the transfer matrix. The normalized log partition function
and normalized log partition ratios now have limits as the length
tends to infinity at fixed width. At width $N$, the log partition limit is $N^{-1}\log\rho$,
where $\rho$ is the largest eigenvalue of the block.
At $\mathsf c=1$ the normalized Bethe bound for the cylinder
exploration is proved with a lower bound uniform in the slice
height. The strip-to-square circuit comparison is also proved.
The remaining part of DCKMO Theorem 1.7 at this weight is the
cylinder-to-strip comparison in Lemmas 4.3–4.5. This requires the
three regions of each selected triple of slices, the disjointness
of the filled row arcs, and the two conditional probability
estimates on these regions. DKKLM Theorem 16.4 and Corollary 16.6
at (331) then require the corresponding comparison under the
spin law. See [the Proposition 3.4 plan](PROP34_COMPLETION_PLAN.md).

[DKKLM Sections 16 and 19](https://arxiv.org/html/2603.06268v1) ·
[DCKMO Theorems 1.6 and 1.7 and Section 4.3](https://doi.org/10.4171/jems/1436)

### Current checkpoint: level-raised minima, obstructions, and highest-path fragments

The current integration covers **1,743 local modules**, with **1,111 unique
registered audits and all 1,743 local sources scanned**. Only `propext`,
`Classical.choice` and `Quot.sound` occur in audited declarations. The latest
full **serial** registry completed in 47:26.92 with no swap and exit status 0,
after the final root build. The five accepted `smx2zti86` submissions and their
335 declarations are scoped in
[SMX2ZTI86_INTEGRATION.md](SMX2ZTI86_INTEGRATION.md); its other three directions
ended without solutions. The compact final record is
`verification/run-SMX2ZTI86-serial-summary.log`; it distinguishes the completed
local gate from any separate GitHub-hosted CI run.

The new level-raised construction proves exact admissibility and leastness on
the finite planar fibre, with boundary-contact crossing comparison only. The
first-contact splice does not establish global highest-path domination.
Exterior-history conditioning is proved, but exterior support of a genuine
highest crossing and the actual `hNC` identification remain missing. A new
auxiliary-edge counterexample rules out raw full-fibre/lift substitution and
requires support-aware transport. A separate low-height completion refutes a
signed-circuit inclusion from unsigned low height alone. DCKMO Section 4 input
is presently finite path/edge combinatorics, not the free-energy estimate.

Consequently (331), a general highest crossing, a scale-uniform positive
protective fraction, `AdaptiveOrderedPairDecrement`, `qip`,
`MainMomentStatement`, and `thm:main` remain unproved. The earlier transport,
finite-energy and geometric mechanisms remain scoped in
[SMX2S7U2N_INTEGRATION.md](SMX2S7U2N_INTEGRATION.md) and
[SMX2W2I95_INTEGRATION.md](SMX2W2I95_INTEGRATION.md). A completed specialist
board or global audit is not proof completion.

**Earlier main-6/E8 checkpoints.** The previous completed gates covered
1,715 local sources and 1,087 audits, including the 204-declaration E8 exterior
extension with all 1,086 captured references byte-identical. Those records
remain in `BUILD_MAIN6_SYNC.log`, `verification/run-MAIN6-sync-summary.log`,
and `verification/E8WindowCircuitComparisonAudit.log`. The initial supplied
E8 geometric/planar integration subsequently covered 1,717/1,089, recorded in
`BUILD_ECF997F_INTEGRATION.log` and `verification/run-ECF997F-serial-summary.log`.

The tracked manuscript `paper/main.tex` is byte-identical to the supplied
`main-6.tex`: 292,865 bytes, SHA-256
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.
`paper/main.pdf` is 735,357 bytes, **75 pages**, SHA-256
`e1d64963bae12b641472e4c8f27515cf70fc4d05b1260642b26afcff2d25b6e9`.
The source/PDF review and exact hash manifest are
[PAPER_SOURCE_MAIN6.md](PAPER_SOURCE_MAIN6.md) and
[PAPER_SOURCE_MAIN6.sha256](PAPER_SOURCE_MAIN6.sha256). A fresh compilation was
checked separately because PDF trailer dates make different runs non-identical.
The commit-visible checks are defined in
[`.github/workflows/checks.yml`](../../.github/workflows/checks.yml); a local
pass is not evidence that a GitHub-hosted run has passed.

**Mathematical scope remains open.** This checkpoint establishes none of the
intended realization, changing-cell statistics, actual qcur, physical response,
common predictable covariation, tightness, QIP, `MainMomentStatement` or
`thm:main`, and it discharges none of the retained external/cited assumptions.

### Earlier checkpoint (chronological provenance)

The earlier completed global gate checked **1,615 local sources** and **1,024
registered audits**, reporting **26,271 nonempty permitted-axiom groups** and
**373 axiom-free reports**. The 135 new declarations have full-@/axiom
coverage. Only `propext`, `Classical.choice` and `Quot.sound` occur. Logs are
`BUILD_1615_dependency_aware.log` and `verification/run-1615.log`; build plus
serial registry took 2,488 seconds with unchanged frozen inputs and the
verified cache, not from empty. Scope is documented in
[SMX0URJY2_INTEGRATION.md](SMX0URJY2_INTEGRATION.md). These historical counts
are not the current checkpoint and must not be substituted for it.


Latest proof/scope records:

- [PAPER_SOURCE_MAIN6.md](PAPER_SOURCE_MAIN6.md): Sections 4 and 6 now contain
  the exact massive-resolvent bridge, Lax--Milgram construction, symmetric
  variational response, $L^4$ skew and uniform $L^p$ multiplier estimates,
  detailed `celshort`/`celwide`/`celall`/`celmass2`, transverse-energy
  comparison, matrix-valued inverse/Schur defects, symmetric-coefficient
  analyticity and local occupation estimates. These sharpen the required Lean
  targets; they are not kernel proofs or additional Lean assumptions.
- `E8WindowCircuitComparison.lean`, `E8WindowAssociation.lean` and
  `E8WindowMarkov.lean`: actual normalized both-zero law transfer,
  prescribed-positive-open-contour exchange, and the homogeneous Markov
  identity on the full exterior fibre. Connectivity, support, geometry and
  positive conditioning-mass hypotheses remain explicit. They do not prove
  actual geometric (330), nondegenerate (331), an adaptive decrement, QIP or
  `thm:main`.
- `GeometricPartialCircuitEvents.lean` and
  `NondegenerateSurroundingCircuitBridge.lean`: genuine open circuits and the
  Jordan/noncontractibility requirement. Agreement-only circuits are not the
  DKKLM event; the nondegenerate example does not supply a positive bound.
- `ExposedStartFibreObstruction.lean` and
  `ExposedDomainStabilityObstruction.lean`: a genuinely nonempty odd-support
  resampling region without a canonical all-positive-start blocker (hence
  $\delta\le0$), and a stable one-path-cell correction with positive local
  protective mass. Neither is a general adaptive exploration or decrement and
  neither contradicts DKKLM.
- `FiniteGeometricHighestPathCounterexample.lean` and
  `ProjectedBothZeroFourPointObstruction.lean`: respectively rule out oriented
  lexicographic code-minimality as the desired highest-path construction and
  the generic projected both-zero four-point route, even on a positive-edge
  cylinder. The latter is not a counterexample to DKKLM's particular (330).
  Do not revive either disproved shortcut under a new name.


- `SMX0LFCC5_INTEGRATION.md`: fair augmented fixed-cutoff residual statistics
  with full current and N2/N4 premises retained; raw corrected-skeleton Freedman;
  transverse/qtnorm to `qsize`; exact native flip escape correction conditional
  on vanishing escape; clock integrability and mean-only occupation identities;
  CPST fibre non-uniqueness; finite-period physical source zero-mode exclusion;
  and an AE normalized cell-residual limit with qgood/tail inputs explicit.
  None supplies changing-cell asymptotics, physical response, normalized
  corrected-path convergence or QIP.
- `SMX0N0OJN_INTEGRATION.md`: arrow-only fair marginal and `L²` residual transport
  with explicit `hdecomp`/`hw`; harmonic fair scales and pointwise `qident`/`qadd`
  bounds with actual qident/error convergence still missing; terminal
  divergence-current probability summability with `qcur` as input; exact
  positive nonzero modes at arbitrarily large periods; fourth-moment completed
  clock occupation with spatial/unfinished/random-count inputs retained; and
  two exact obstructions to literal all-time `hnull` and to vanishing native
  escape on positive flat-star sectors. These are not counterexamples to the
  paper, proofs of changing-cell/physical-response statistics, or QIP/results.
- `SMX0OQWBB_INTEGRATION.md`: actual base corrector and omitted-dual operator bound,
  with residual identification, N4/N2 and changing-cell statistics open;
  conditional dyadic normalization convergence with explicit qadd/qident/log
  inputs; two-cutoff cell gauge without probability or centred-sign inputs;
  terminal current integrability without the linear qcur estimate; exact Poisson
  spatial/unfinished occupation tails without qgood; restricted flat-family
  flips without global invariance/positive-mass assumptions; and AE-completed
  projected covariation without a common predictable path or bracket limit.
- `SMX0T361C_INTEGRATION.md`: exact added-sign linear shear cancellation under E3,
  residual covariance defect, qfb terminal/bracket algebra, normalized trial control,
  regular/project bracket bridge and fourth covariance. E3 realization, residual
  matching, changing-cell tail/contraction, qcur and projected limits remain open.
- `SMX0URJY2_INTEGRATION.md`: exact added-sign linear shear cancellation under E3,
  residual covariance defect, qfb terminal/bracket algebra, normalized trial control,
  regular/project bracket bridge and fourth covariance. E3 realization, residual
  matching, changing-cell tail/contraction, qcur and projected limits remain open.
- `SMX0S4RGD_INTEGRATION.md`: trial-skew/residual comparison, persistent qcur
  obstruction, exact global-reversal barrier for mixed shear, two-cutoff massive
  estimate, changing-cell-free omitted tail convergence, completed regular
  covariation under reconstruction, and bracket convergence under projected limits
  plus a literal/projected defect. These remain conditional mechanisms; actual
  residual factorization, changing-cell statistics, qcur assembly, physical
  response and normalized bracket limits are still open.
- `SMX0OQWBB_INTEGRATION.md`: base corrector/omitted residual and completed projected covariation.
- `SMX0JO7MN_INTEGRATION.md`: native flip measurability and restricted-stratum
  mass convergence without flip equimeasure; fixed-mass physical-source and
  Laplace trace identities; fixed-cutoff tiled-cell reality; normalized
  changing-path cell-residual probability summability under retained inputs;
  CPST reflection/fibre non-identification; cumulative fixed-phase celiso; and
  arbitrary bounded stopped lag bounds under supplied right-version/version
  premises. No intended coherent realization, changing-cell statistic,
  physical response or corrected-path convergence is constructed.
- `SMX0G4ZWA_INTEGRATION.md`: restricted finite-cylinder flips and common-limit
  marked signs; cumulative raw/normalized fixed-phase matrix normalization;
  common-cutoff omitted tails; exact full/reversible gap identities and
  arbitrary-mass response transport; abstract spectral obstruction to a
  stand-alone reversible three-halves argument; arbitrary stopped-increment
  identities and corrected-real covariation plus Whitt reduction. None of these
  discharges changing-cell estimates, physical response, actual bracket
  convergence or full realization/QIP.
- `SMX0EMYPP_INTEGRATION.md`: actual finite-sector uniform-source identities,
  per-atom and Shannon-entropy bounds, maximal-colouring recovery, the common
  environment law and its balanced/both-zero-winding full convergence, one
  balanced-plane model, and the DCHLRR-to-radius and both-axis `hMinusEnergy`
  reduction. `RectangularTorusLimitInput`, maximal-entropy uniqueness and
  positive-log DCHLRR remain the three explicit sourced inputs. This closes no
  coherent-component, changing-cell, physical-response, process or QIP gate.
- `SMX0ARC3O_PHASE1_INTEGRATION.md`: compact-window convergence in probability
  for monotone diagonal bracket paths via a deterministic-limit/closed-set
  argument and exact grid error. It requires the actual pointwise bracket
  convergence and creates neither rates nor raw/corrected covariation.
- `HANDOFF_COMMON_TORUS_LIMIT.md`: exact reflected-counting, entropy and
  common-limit/reversible work order; explicit ray-Spinka uniqueness and DCHLRR
  inputs are retained. This work is not yet proof of the common limit or main
  theorem.

- `SMX08TMG1_INTEGRATION.md`: the actual stopped-walk-radius conversion and four
  conditional both-axis `hMinusEnergy`/`reversibleEnergy` clients, with the
  original balanced-plane/DCHLRR/mass-window premises intact. The independently
  reproduced counterexample rules out a constant-one metric shortcut. This is
  not a construction of the height law or physical small-mass response.
- `SMX0991ZQ_WINDING_AUDIT.md`: a balanced nonmaximal-complement witness at
  every larger even torus, preventing reuse of the sharp two-torus striped
  exhaustion; exact cardinal identities and an independent source/finite-count
  scope audit. Neither requested probability-one limit nor a nonzero-density/
  mixing premise is established, and finite counts are not extrapolated.

- `SMX06OR8N_INTEGRATION.md`: exact square-axis environment, normalized-height
  and unsigned physical-drift transport; an actual measure-preserving $L^2$
  transpose unitary; reversible/full-resolvent transport under their respective
  generator hypotheses; and conditional both-component reversible logarithmic
  windows on a supplied balanced-plane model. Full-plane log-height statistics,
  DCHLRR inputs, physical small-mass response, changing cells and QIP remain open.

- `SMWZRQHOG_INTEGRATION.md`: grouped physical-component cumulative fourth
  moments and linear complete old/new absolute-band bound with inverse-third-
  log weighted summability, and exact reversible zero-mode/projections with
  an explicit failure of the unprojected derivative-window shortcut. All
  physical-response, projected-current and changing-scale premises remain.
- `SMWZRQHOG_FIRST_INTEGRATION.md`: unconditional diagonal Green lower window;
  conditional reversible/physical response reductions retaining covariance and
  dual-skew gaps; exact observed bracket-BV/mixed-lag identities; exact
  width-two probabilities and growth; volume-changing conditioning separation;
  and non-stoppingness of the literal arrival count. None of these closes the
  common plane realization, lower-response or normalized-process convergence.
- `SMWZP5SRS_INTEGRATION.md`: the genuine physical next-choice observable and
  almost-everywhere càdlàg observed-arrival assembly; explicit unequal-scale
  band joint budgets and weighted residuals under retained statistics;
  exact nonperiodic covariance/Green and finite-range upper response windows;
  exact larger-transverse width-two enumeration with balanced probability
  uniformly at most $1/2$ on every even size at least four. None of these
  results discharges the common intended realization, lower-response or
  dual-skew bounds, corrected-process normalized convergence or QIP.
- `SMWZNRTNP_INTEGRATION.md`: exact full-kernel projectivity and
  normalized process/bracket law; nonperiodic box-Cesàro zero mode and zero
  invariant observable; native absolute-band quadratic rate and inverse-
  fourth-log summability; nonempty ordered two-row slices with floor 1/9.
  No intended two-dimensional plane, small-mass logarithm or continuous/QIP
  process is asserted.
- `SMWZLU87A_INTEGRATION.md`: unconditional finite-cutoff native joint
  moments; exact period-four source and bounded response; arbitrary-finite
  observed-arrival process and compensated-square martingales; exact N×2
  balanced enumeration. No cutoff-uniform rate, nonperiodic response,
  continuous-time/coherent process or full rectangular realization is claimed.
- `SMWZJ0CDN_SM_WZKAE7N_INTEGRATION.md`: a finite two-period predictable
  martingale and compensated square on the actual finite observed kernel;
  explicit old-minimizer absolute-face conversion; sharp actual two-torus
  slices; exact periodic low/dyadic source bounds and response-amplitude
  floors. Each has explicitly bounded scope. No all-arrival process, uniform
  rectangle realization, small-mass logarithm or QIP conclusion is claimed.
- `SMWZJ0CDN_INTEGRATION.md`: absolute-face L2 reduction for the complete
  old-minimizer band source; evaluated unequal-cutoff finite-orbit mixed-input
  obstruction; conditional coherent rectangular common-law and centred-height
  transport. No absolute-band smallness, changing-cell statistical estimate,
  unconditional intended realization, physical response or QIP is claimed.
- `SMWZH0EHE_INTEGRATION.md`: full four-face weak-(1,1) endpoint with AE
  genuine-corrector dictionary; massive band correction/residual/polarization
  stability preserving B/B_F and integrability; capped current-holding and
  unfinished/mixed brackets with nonzero normalized clients. No changing-cell,
  continuous normalized/FCLT, small-mass or QIP conclusion is claimed.
- `PIVOTAL_GATES.md`: prioritized contracts for coherent realization,
  changing-cell/small-mass response, continuous compensated process and final
  assembly. This is a work order, not a proof-completion assertion.
- `SMWZFLIB6_ASSEMBLY_INTEGRATION.md`: actual normalized four-torus strict
  flux/weak-equator obstruction; full massive-primal/polarization and matched
  residual identities with a nonempty client; conditional residual-gap moments
  on the original observed history-conditioned spatial kernel. No scale-decay,
  physical response, spatial independence or QIP closure is claimed.
- `SMWZFLIB6_INTEGRATION.md`: the two literal augmented B1A1 gradient
  rows with both wnorm and HasWeakType mass-uniform bounds, and a nonzero
  two-torus unit-L1 client. The full weak vector, B1A2/B2A1 and singular-
  kernel transfer are not thereby proved, nor are the main paper's conclusions.
- `SMWZENACD_INTEGRATION.md`: literal residual-current obstruction;
  absolute-datum complete band-forcing comparison; two-scale equator/current;
  arbitrary finite ordered clock paths; finite observed clock/choice kernels;
  augmented massive-resolvent defect; and a conditional same-law centred-height
  variance bridge. None proves physical response, changing-scale contraction,
  omitted-tail smallness, discrete Mikhlin, optional stopping, DCHLRR/winding
  inputs, E1, QIP or thm:main.
- `SMWZDO27Z_INTEGRATION.md`: bounded-carrier Poincare/direct dual
  estimates, exact changing-normalization defect/current identities, ordered
  three-block whole-path clock law and a constant-field complete-band-forcing
  obstruction. None supplies hEnergy, changing-cutoff equator control, actual
  band smallness, an arbitrary n-block/optional-stopping law or QIP.
- `SMWZBYIP3_INTEGRATION.md`: countable disjoint-union independence,
  summable-limit void probability, raw/normalized fourfold mean-cell blocks,
  exact skew-band coercivity and a direct mass/omitted-stream dual budget.
  Band-smallness, full massive response, changing-cutoff defect decay and the
  physical process/QIP conclusions remain unproved.
- `SMWZ9QLA3_INTEGRATION.md`: literal bounded tiled potential and
  finite-cutoff hU4, integrable successor-gradient response, exact cumulative
  mean-cell pressure/inverse-flux correction, and finite-block clock
  independence/product Poisson laws. No infinite-cutoff identification, matrix
  ordering, response asymptotic, arbitrary-Borel PPP or QIP is claimed;
- `SMWZ7AI10_INTEGRATION.md`: bounded augmented-cell covariance,
  observable measurability and fourth-gradient statistics; full cumulative
  raw/normalized excess; joint-carrier N2 and phase N4 at a common cutoff; the
  rate-two whole-residual product law and strict-prefix independence, with an
  exact one-interval Poisson law. Tiled U4, bounded/phase response,
  multi-interval increments and actual real-path-prefix independence remain
  outside the accepted scope;
- `SMWZ6BCUU_INTEGRATION.md`: positive-cutoff raw/multiplicity moment
  dictionary and nonzero client, joint phase-carrier native cutoff and omitted
  increments, finite-range native-budget response assembly with exact carrier
  obstruction, and the literal successor-corrector system/massive polarization.
  E3, cumulative `celiso`, direct bounded/phase response and scale-dependent
  defect control remain outside this proof scope;
- `SMWZ4O153_INTEGRATION.md`: actual phase-joint Poincare and
  massive-primal statistics, precise legacy-only equality with `celmass2Primal`,
  residual current/seam/transverse assembly, and native raw/normalized
  multiplicity with the exact cutoff-zero dictionary. Overlapping Poincare
  proofs are retained only as independent cross-checks. Positive cutoffs,
  `d≤1`, physical response and changing-scale/QIP conclusions remain open;
- `SMWZ36K25_INTEGRATION.md`: actual fair-phase evaluation of the direct
  residual defect, matched zero-boundary `celener` with explicit `d≤1`, and
  exact two-axis seam/transverse residual decomposition. These retain the
  `-2<p,q>` term and original product law. They prove neither strict residual
  positivity, changing-scale smallness, E1 nor plane-law QIP;
- `SMWZ230ND_INTEGRATION.md`: actual fair Young, duality and
  zero-trial bounds, the fair native normalized diagonal matrix and the exact
  matched-axis joint-cell `2*s+s*d/2` and `s*d/2` identities. The actual
  `-2<p,q>` term is retained. These are finite normalized-cell statements,
  not scale-uniform smallness, E1, changing-cell contraction or plane-law QIP;
- `SMWZ10KWN_INTEGRATION.md`: complete-index saturated-field covariance,
  native fixed-band scalar pp/qq blocks and the full `sbar`/`d` diagonal
  normalization, with duality signs and a positive normalized-energy client.
  This is not numerical asymptotics, changing-scale `celiso` or plane-law
  realization; two overlapping covariance proofs were retained as independent
  checks only;
- `SMWYZZR70_INTEGRATION.md`: fixed-band mixed cancellation and one-phase
  positivity/product bounds, same-marked scalarity criteria, and evaluated
  four-observable fair response with exact local residual transport. No full
  same-marked field covariance, numerical source response or scale estimate
  is supplied;
- `SMWYYLH49_INTEGRATION.md`: constructive proof of the previously retained
  `hfair` compatibility, with an off-diagonal fixed/reindexed phase identity
  and a nonzero augmented-law client. Three proof packages were replayed,
  with one canonical package integrated;
- `SMWYWDXRF_INTEGRATION.md`: exact native shear with nonzero finite clients,
  adjacent-dyadic Young comparison, and an explicitly augmented transposition
  construction with `hfair` still retained;
- `SMWYV7HTP_INTEGRATION.md`: direct residual defect, actual positive-energy
  dyadic client, and conditional scalar residual corollary, registered through
  `AEChangingCellResidualDirectDefectAudit` with its own gate/hash records;
- `SMWYSYL0N_REVIEW.md`: four bounded independently checked review bundles,
  the raw/ordered/zero-winding distinction and Whitt/verification corrections;
  these reviews establish no new main mathematical fragment;
- `PROOF_BLUEPRINT.md`: detailed source-faithful chain from Gibbs/component
  statistics through changing cells to response, quenched tightness and
  covariance, with the required formulas and retained hypotheses;
- `SMWYNA2VV_INTEGRATION.md`: direct unphased moments, two-cell fair-phase
  residual gluing and exact diagonal-arrow Doob-grid brackets;
- `SMWYKYR97_INTEGRATION.md`: phase-mean/odd decomposition and budgets,
  sharp winding-conditioning gates, direct local residual dictionary, and a
  deterministic covariation segment on diagonal-arrow data;
- `SMWYISXFI_INTEGRATION.md`: a literal level-zero cumulative-phase
  obstruction, the exact four-torus signed-sector law, covariance transport
  between original and fourfold cell responses, and conditional all-axis
  covariation with pathwise local bounded variation;
- `SMWYHNISK_INTEGRATION.md`: phase-blindness of the scalar-promotion
  interface, exact two-torus flat-sector masses, finite-stratum Hermitian
  covariance and a nonzero fourfold AE mean-cell client;
- `SMWYFGAM2_INTEGRATION.md`: same-law conditional signs, AE mean-cell duality,
  phase-zero N2/N4 and projected moment bounds;
- `SMWYEPGK3_INTEGRATION.md`: conditional four-block mean-cell assembly, weighted phase N4, finite parents and diagonal compensators;
- `SMWYAACAG_INTEGRATION.md`: joint coherent-sign transport, phase cutoff
  dictionary, scalar hN4, square-cell hU4 and the scalar-promotion obstruction;
- `SMWYBBVKF_INTEGRATION.md`: finite flips, phase N2, mean-cell duality and
  conditional diagonal convergence;
- `SMWYCO4JC_PHASE_INTEGRATION.md`: projected joint-natural compensation,
  restricted flat-sector limiting flips, nested parent geometry and phase L4;
- `QIP_STRATEGY.md`: current critical path and distinctions between stages;
- `DEPENDENCIES.md`: chronological provenance record;
- `QIP_CONDITIONAL_TARGET.md` and `QIP_EXTERNAL_REMAINING.md`: retained
  conditional programme and the status of cited mathematical inputs.

Use the declarations in the current source, not historical descriptions of
work in progress, when selecting a target.

### Labels

- **Available:** a Lean declaration exists, with exactly the object and
  hypotheses described. It is not automatically a proof of the corresponding
  manuscript result.
- **Partial:** a meaningful checked mechanism exists, but its intended
  physical instantiation or later argument remains open.
- **Open native:** paper-specific mathematics still required; it must not be
  inserted as an informal axiom merely to finish the formalisation.
- **Cited input:** a named published theorem whose literal hypotheses and
  application to this model must be checked. Being named in the manuscript
  does not itself provide a construction of that theorem in Lean.
- **Planned interface:** a proposed declaration name, not yet an existing
  theorem. Its mathematical content may not be weakened for convenience.

## 1. Current reuse map: what not to prove again

The following distinctions are especially important for selecting new work.
Every item remains bounded by its stated premises and does not solve the
principal target by itself.

### E1, physical components, signs and parent/external geometry

| Available now | Scope that must not be overstated |
|---|---|
| `NativeJointComponentDLR` | Finite flip-word transport proves the coherent E3 observable law from all per-seed native `MeasurePreserving` flip hypotheses on one model, including duplicate marked components. It does not construct that flip family or independence of geometry. |
| `FiniteComponentFlipDLR` | Whole-period flat-family flips preserve their conditional finite law. A single native `boundedComponentFlip` is **not** measure-preserving on any nonzero even zero-winding torus lift. The proof uses heights -1 and 1 at period translates; this is not a counterexample to a limiting full-plane law. |
| `NativeFlatFamilyLimitFlip` | On a real zero-winding weak cluster, native flip preserves the restriction of the law to a full flat-family sector. The proof uses local continuity and residue-unique finite windows. Normalization additionally needs positive sector mass. Arbitrary non-flat families, all-seed hflip and intended E1 remain open. |
| `BalancedDiagonalUniformity` | One rectangular-size-independent conditional slice floor gives `1-(1-ε)^(2*(k+1)) ≤ evenTorusVerticalPeriodProbability k`, hence the full even-square limit with a separately supplied raw rectangular limit. Columnwise floors give only an accelerated diagonal. No uniform slice family or raw rectangular limit is constructed. |
| `NestedParentExternalBoundary` | FiniteParentExternalBoundary now orders active interiors at one face to derive strict parent edges, no-between and uniqueness, with sign reversal and a genuine three-layer nonempty measured client. Raw versus origin-normalized potentials retain their distinct gauges. This is finite/local machinery, not full-plane E4, DLR or a radius law. |
| `orientedComponentPotential` and the source/normalized flip identities | Signed potential has the exact `componentForm s` gradient, finite support and exterior normalization. Source uncentred difference is `2χ`; native origin-normalized difference is `2(χ(z)-χ(0))`. Do not drop the nonzero origin gauge. |
| Radius/crossing, nesting and finite conditional-support modules | Actual statistical probability estimates and simultaneous AE full-plane laws remain inputs. Local circuit existence, raw Jordan inclusion or conditional shapes do not supply the required radius tail, arm exponent, protective shell or entire family of parents. |

### Cell estimates, covariance and physical response inputs

| Available now | Scope that must not be overstated |
|---|---|
| `CellDirichletSobolevL4` and `NativeTiledTrialU4` | Two-coordinate telescoping, zero-boundary Poincare, offset averaging and constant-datum comparison prove actual square-cell `hU4`. The explicit nonnegative constant is `4*correctorGradientConstant` in the response client. `hN2`, `hN4` and `celiso` remain separate client inputs. |
| `NativeN2DyadicBudget` and `NativeN4DyadicBudget` | These discharge scalar hN2/hN4 shapes at common dyadic scales under the real crossing-arm/radius interface and cumulative cutoff dictionary. Geometric inputs and changing-field dictionary are not created by the algebra. |
| `NativePhaseCumulativePathDictionary` | Arbitrary-path endpoint identities hold at both checkerboard phases, including the negative-x, negative-y and diagonal paths. The phase field is covariant under the checkerboard action. It does not identify a scalar four-face promoter by itself. |
| `NativeUnphasedPromotionObstruction` | Even covariance plus agreement at the origin and one odd face forces agreement of a promoter with the original unphased field everywhere. This precisely exposes why the previous scalar four-face promotion route cannot avoid odd covariance. |
| `NativePhaseCumulativeN2Bridge` | Actual Environment×Phase L2 omitted increments use both phase anchors and all three paths. The shared unit-datum bound is `160*dyadicIncrementSecondFactor*(s*d+s⁻¹)` for β≥14. The factor 2 comes from two translated origin tails. |
| `NativePhaseCumulativeN4Bridge` | Actual phase L4 residual has the same path/anchor data and exact `‖T‖⁴ = (‖v₀‖⁴+‖v₁‖⁴)/2` averaging. The bound is `2*nativeShiftedTailBound4` for β>18. Literal three-face omitted increments are constructed; the weighted budget is in the following NativePhaseN4DyadicBudget result. |
| `NativePhaseN4DyadicBudget` | Three literal L4 omitted norms give `3*(2*nativeShiftedTailBound4)`, with the derived budget `(9216/ν)*K²`; the shared unit-datum N2 has constant `160F`. All β>18/geometric/dictionary inputs remain. The new phase coefficient is not identified with scalar `celmass2N4` or its physical response: the augmented covariance/dual-residual dictionary remains open. |
| `AEChangingCellResidualDirectDefect` and `AEChangingCellResidualDirectDefectScalar` | Direct two-axis centre response minus exact datum pairing, with a strict positive local-energy client and a conditional `s*d/2` corollary. No η, 64-fold orbit cap, constructed scalar evaluation, full `celiso` or physical response is supplied. |
| `AEChangingCellResidualConstantShear` | Exact native celgaug conversion for coarse and centre responses, preserving the direct datum pairing at nonzero sheared data. Its actual finite-orbit client is not transpose-invariant and gives no scalar-cell evaluation. |
| `AEChangingCellResidualDirectDefectCutoffComparison` | Finite-range residual difference for two saturated actual bands on one law, with the exact Young constants. Adjacent bands are componentwise disjoint and use one hfinite. Mixed cancellation, a cumulative full-cutoff identity and summable control remain open. |
| `AEChangingCellResidualDihedralModel`, `...Comparison` and `...Client` | Explicit dihedral/reversal average with transported AE finiteness and affine seed reindexing. Fixed-phase transposition is proved, not mistaken for equal bands. The subsequent translated-fair-phase reconstruction discharges `hfair` for this family. Original-law full celiso and scalar evaluations remain open. |
| `AEChangingCellResidualDihedralFourBlock` | Fixed-band four-by-four response with zero mixed blocks by reversal and arbitrary-data fair conversion for a reindexed transposed marked representative. Same-marked covariance remains a separate criterion, not a consequence of the conversion. |
| `AENormalizedMeanCellFixedBand` and `...Scalarity` | Actual fixed-band matrix is symmetric and nonzero, with both mixed blocks zero, `qq00>0` and `pp00*qq00≥1`; pp/qq scalarity is exactly equivalent to explicit same-marked reflection/transpose covariance on native axes. Neither scalarity nor that covariance is asserted. |
| `AESaturatedFairMeanCell` | Four-observable fair four-block with explicit half-two-axis-trace pp/qq coefficients, reversal-cancellation, positive qq and exact local energy/`F-R` transport retaining `-2⟨p,q⟩`. No same-mark scalarity, numerical response, changing-scale defect or QIP conclusion. |
| `AESaturatedSameField` and `AESaturatedFixedBandNormalization` | Complete all-odd seed saturation at a fixed scale determines the band by proof irrelevance; the actual oriented primitives, zero gauges, finite-component fibres and radius interval are stable under reflection/transposition. The native fixed-band matrix has the literal `sbar`/`d` diagonal shape, with `d≥0`, positive flux coefficient and `ν≤sbar`. It is not the changing-cutoff theorem, a numerical response or a construction of the intended plane law. |
| `AEFairMeanCellDuality`, `AESaturatedFairNormalization` and `AESaturatedFairPhysical` | Actual fair Young/duality/positivity and zero-trial normalization; fair native matrix `diag(sbar(1+d/2)I, sbar⁻¹I)` on a complete saturated AE band; exact matched-axis `2*s+s*d/2` and `s*d/2`, including the `-2<p,q>` term. These are finite-cell identities, not scale-smallness, E1 or physical response. |
| `RawComponentConditionalMoments`, `NativePhaseAugmentedBoundedBridge`, `NativeCelmass2ResponseAssembly`, `NativeSuccessorCellCorrector` | Exact positive-cutoff multiplicity excess, literal joint phase-carrier/native path $L^2$ tails, conditional native-budget response plus finite-range replacement obstruction, and successor minimizer Euler equations/integrated massive polarization. E3, canonical cumulative `celiso`, direct bounded operator and changing-scale/physical response remain open. |
| `NativeAugmentedBoundedCellTrial/Response`, `RawCumulativePhysicalComparison`, `NativePhaseAugmentedN2DyadicBudget`, `WholeResidualStrongMarkov` | Literal bounded-cell covariance/measurability and integrated fourth-gradient bound; cumulative cross-band covariance and nonnegative diagonal excess; joint N2 plus phase N4 budgets at one cutoff; full post-straddle exponential future and strict-gap-prefix independence. No tiled hU4, response assumption, multi-interval independent increments or QIP conclusion. |
| `NativeAugmentedBoundedTiledTrialU4`, `NativeAugmentedSuccessorResponse`, `RawCumulativeMeanCellCorrection`, `CanonicalFiniteUnionJointLaw` | Literal bounded tiled L4/hU4; arbitrary-tilt mixed-gradient integrability and successor Euler systems; bounded raw/normalized exact pressure/flux correction; independence and exact product laws on arbitrary finite disjoint clock unions. No infinite-cutoff link, matrix ordering, physical response or all-Borel PPP conclusion. |
| `CanonicalCountableUnionJointLaw`, `RawCumulativeMeanCellDihedral`, `NativeSuccessorBandCoercivity`, `NativeAugmentedBoundedDirectDualBudget` | Independence of countable disjoint interval unions with exact void law; cumulative fourfold blocks; coercive gradient/residual estimates; direct mass and omitted-stream dual bound. No full HasIndepIncrements, small band forcing, matrix order or physical-response conclusion. |
| `NativeAugmentedBoundedDirectPrimal`, `ChangingScaleDefect`, `CanonicalOrderedFutureBlockLaw`, `BandForcingIncrementObstruction` | Bounded Poincare and direct mass/dual bounds; old-normalization defect and current correction; whole-path past/middle/future law; exact nonzero source with zero increment budgets. Statistical hG/N4/N2, hfinite and unit-rate conditions remain explicit; no full hEnergy, changing-scale contraction, actual band forcing or QIP. |
| `NativeAugmentedDirectResidualObstruction`, `BandForcingAbsoluteDatum`, `ChangingScaleEquatorTwoScale`, `CanonicalOrderedWholePathRecursion`, `ObservedFiniteSegmentLaw`, `AugmentedResolventDefect`, `E1BothWindingHeightVariance` | Exact residual-current counterexample and sharp finite-cell forcing estimate; exact equator/current dictionary; arbitrary ordered clock blocks; prefix-conditioned finite observed kernel; two-sided Green resolvent and defect; conditional same-law centred height-variance bounds. Every statistical/equator/DCHLRR/winding premise remains explicit; none of the main theorem or QIP is discharged. |
| `NewB1A1WeakOneTransference` | Weak-(1,1) row bounds at every positive mass for east/diagonal B1A1 first-corrector kernels on the actual augmented carrier, with finite constants and nonconstant client. No full weak vector, other kernel family, physical response or QIP. |
| `ChangingScaleActualStrictFlux`, `AESaturatedFairEnergyAssembly`, `ObservedFiniteSegmentMoments` | Exact numerical normalized-cell flux/current mismatch and positive equator; signed polarization, doubled residual and Cauchy energy estimate; finite observable-gap compensated first/second moments. Finite scopes, hfinite/symmetry/bounded-input and positive-stratum premises all retained; no changing-scale asymptotic, full physical response, tightness, E1 or QIP. |
| `NativeAbsoluteBandJointMoments`, `RowBandSmallMassSpectrum`, `ObservedFiniteSegmentPredictableFinite`, `NativeBalancedTwoRow*` | Finite-cutoff integrability with full old residual; exact period-four source and bounded response; arbitrary-finite martingales with actual spatial histories; exact fixed-transverse balanced probabilities. Cutoff statistics, nonperiodic response and continuous-time coherence remain open. |
| `ObservedFiniteSegmentCoherence`, `CumulativeNonperiodicCesaro`, `NativeAbsoluteBandStatisticalRate`, `NativeBalancedOrderedTwoRow` | Exact kernel/coefficient projectivity; nonperiodic zero-mode control; native absolute-band quadratic rate and weighted summability; nonempty two-row ordered slices with floor 1/9. Unified plane statistics, small-mass/Schur inputs and physical continuous-time convergence remain open. |
| `NativeAbsoluteBandResponseRate` and `ObservedPhysicalCadlag` | Every literal level/new absolute face pair remains explicit, preserving the full old-minimizer datum and physical $2\lambda$ coefficient; weighted residuals follow under retained statistical inputs. A canonical genuine next-choice coefficient yields finite martingales and an AE càdlàg real-time profile, with the actual clock marginal. No unweighted contraction, lower response, full corrected-process adaptation, bracket limit, tightness or QIP. |
| `NonperiodicWalkEnergy`, `NonperiodicEvenLiftResponse`, `NonperiodicFiniteRange`, `NonperiodicGreenLog`, `NonperiodicResponseLogWindow` | Actual augmented covariance/Green identity, finite $(2R+1)^2$ box and uniform $4(1+\log(1+\mu^{-1}))$ Green cap. Phase-even normalization yields finite-range upper physical response windows, not a lower square-root logarithm, dual-skew bound or scale-uniform rate. |
| `NativeBalancedWidthTwo*` | Literal marked transfer trace gives exact balanced cardinality for every positive even width-two transverse size and the upper probability bound $1/2$ at every even transverse size at least four. Clients: $10/18=5/9$, $50/114=25/57$, $322/858=161/429$. Not a square/rectangle limit, floor, winding/mixing coefficient or plane realization. |
| `NativeAbsoluteBandKhintchineRate` | Exact $(1,2^N]$/native-level dictionary plus physical-component Khintchine gives cumulative fourth moments $O((N+1)^2)$, then linear complete absolute-band growth and inverse-third-log weighted sums. The full old-minimizer, mixed terms, physical $2\lambda$, E3/radius/crossing and channel integrability hypotheses are preserved. No unweighted smallness, response or actual intended realization. |
| `ReversibleZeroModeWindow` | Exact scalar kernel formulas, unprojected-window failure at $(K\|V\|+1)^{-2}$, and projection off the unit joint $S,A$ kernel with projected window/operator estimates retained. The evaluated constant-mode failure is not a `D.phi` window or a small-mass response. |
| `NonperiodicGreenLowerWindow` | The diagonal Green lower log window is unconditional; physical reversible/response corollaries retain nonnegative covariance, reversible energy and dual-skew control. Checkerboard negative covariance must not be discarded. |
| `ObservedFiniteSegmentPredictableTwoPeriod`, `NativeAbsoluteBandConversion`, `NativeBalancedSliceSharpTwo`, `PhysicalDyadicSourceBand` | Genuine two-period compensated process; explicit absolute-face old-minimizer datum cap; sharp finite two-slice probability 1/3; complete periodic dyadic source estimates. Next-choice/arbitrary-arrival synthesis, joint-band statistical smallness, size-uniform realization and small-mass response remain open. |
| `NativeAbsoluteBandResponse`, `ChangingScaleActualMixedObstruction`, `NativeRectangularCoherentRealization` | Literal absolute-face second-moment control of the complete old-minimizer source and physical successor responses; nonzero actual mixed-scale finite-orbit inputs; conditional common rectangular law for balanced/zero-winding and centred-height transport. Band smallness, all raw/mixing/radius inputs and main response remain open. |
| `FullVectorWeakOneOne`, `NativeMassiveBandResponse`, `ObservedFiniteSegmentCappedLag` | Full PiLp 1 weak-(1,1) and actual representative endpoints; successor band massive/residual stability; exact holding-capped/unfinished/mixed compensation. Absolute-band smallness, glued-current statistics, multi-arrival predictable bracket and FCLT remain open. |
| `AESaturatedFairLocalStatistics`, `AESaturatedFairLocalMass`, `NativePhaseJointMultiplicityDictionary` | Normalized zero-boundary potential and massive-primal estimates, legacy-law-only exact dictionaries, full residual-current assembly and native cutoff-zero raw/normalized equivalence. `d≤1` remains an input; no positive-cutoff promotion or physical response is proved. |
| `AESaturatedFairResidual`, `AESaturatedFairCelener` and `AESaturatedFairResidualSemantics` | Evaluated actual fair residual `ν∫z_i² ≤ sd/2`; matched finite-cell `celener` conditional on `d≤1`; exact seam/transverse identities `ν(R_i+S_i+T_i)=sd/2`. No positive-residual example, changing-scale asymptotic or QIP. |
| `NativeMeanCellDuality` | Cell energy expansion and celdual give mean Young, `ab≥1`, nonnegative defect, positive inverse-flux coefficient and `sbar≥ν` under explicit four-orbit coarse integrability. Reflection/transposition scalarity proves the pp/qq normalization. Its empty-band client only tests the constant normalization. |
| `Celmass2LocalStatistics` and finite-cell duality/Poincare tools | Local potential, gradient, primal and residual-current consequences of a fixed-datum `celiso` are available. These are not `celshort`, `celwide`, `celall`, full changing-field `celiso`, or a small-mass response theorem. |

### Continuous-time process, bracket and tightness tools

| Available now | Scope that must not be overstated |
|---|---|
| Actual clock/count increments, continuous corrected paths, completed/unfinished arrival decompositions and joint-natural conditional identities | These supply probabilistic representations at prescribed times and ordered pairs, not arbitrary spatial stopping independence or normalized covariation. |
| `CorrectedNaturalProjectedHermitianCompensator` | `B_ij(t)=E[O_ij(t)|N_t]` is strongly adapted at fixed times, pointwise-integrable and zero initially. `V_i conj(V_j)-B_ij` is a genuine joint-natural martingale. The completed/holding residues remain in the all-count proof. |
| Projected Hermitian increment and normalized grid identities | Ordered conditional increments are conditional literal physical-occupation increments, without requiring mixed-occupation adaptedness. A separate version is chosen for each deterministic time: this is not common predictability, càdlàg local BV, a mesh limit or normalized convergence. |
| Corrected-natural optional sampling, stopped-process UI, class-DL and countable stopping-window moment bounds | Exact bounded-horizon controls, with explicit hypotheses. The common terminal fourth budget is not lag-small, does not cover every uncountable stopping rule and is not an Aldous modulus. |
| `CorrectedNaturalContinuousOccupation` and conditional continuous/local-variation occupation versions | These versions need genuine prefix reconstruction and null-visibility hypotheses. The first-prefix collision after a nonzero corrector and enlarged/null-completed filtrations are separate unresolved issues. Do not assume a strong predictable literal product compensator. |
| `CorrectedNaturalRawExitVisibility` | Raw exits are visible for a prescribed zero-corrector/constant-drift path reconstruction. This is not generic nonzero-corrector visibility, an escape probability or a growing-ball corrector maximum. |
| `ScaledSquareIceArrivalMeasurability`, càdlàg accelerated paths and J1 corrector-removal interfaces | Strong path measurability and fixed-time/J1 reductions are checked. They are not tightness, a weak limit or covariance convergence. |
| `WhittContinuousBracketJump` and the corrected Brownian application schema | A supplied continuous covariation discharges only the Whitt bracket-jump premise. The actual covariation, its regularity and deterministic convergence still remain. |

### Multiplier, multiplier-dependent moment and analytic tools

| Available now | Scope that must not be overstated |
|---|---|
| Fejér circle/axis approximation and finite-support transference | Smooth summable examples have explicit operator approximation. They do not instantiate the singular nonperiodic symbol, discrete Mikhlin or augmented action transference. |
| `SingularSheetRawConvolution` and reciprocal weak-(1,1) toolkit | There is a formula on the native raw `L²` domain and an exact weak-(1,1) endpoint on integer/counting L¹. It is not an L¹ strong bound or a phase-compatible norm theorem. |
| Raw/phase cutoff dictionaries and exact mismatch witnesses | Those computations identify where compatibility contributes and exactly where finite cutoffs differ. Derive any required norm approximation from them; existence of a dictionary alone is not transference. |
| `WienerSummableObstruction` and distance-π refinements | Summable approximants cannot converge in the intended raw operator norm. Do not spend another direction repeating a raw summable/norm-closure proof. This does not refute all non-summable or alternative phase-side routes. |
| Finite torus/full-plane Green–Kubo formulas, Schur variation budgets and Tauberian assembly | Genuine bridges reduce moment targets to the physical small-mass response with specified constants. They do not establish a logarithmic response, nonperiodic spectral identification or small-mass concentration. |

## 2. Mathematical constraints and rejected shortcuts

These rules prevent repeating actual false or inadequate claims.

1. **One actual model.** E1, sign/geometry, radius laws, cell statistics and the
   QIP process must be simultaneous on the intended plane model, not transported
   between arbitrary stationary measures chosen separately.
2. **No universal strong all-environment band data.** With unbounded genuine
   components that marked carrier is uninhabitable; use the genuine AE phase/
   band interface. Do not prove an AE statement by committing to an empty band.
3. **No independence from conditional signs.** Independent symmetric component
   signs conditional on geometry do not imply independent component geometries,
   Gaussian/Wick identities or free-fermion contraction. Square ice is not on
   the appropriate free-fermion slice.
4. **Do not rename finite or conditional constructions.** An arbitrary torus
   cluster is not the prescribed balanced full-sequence limit; a single nested
   example is not global E4; a fixed-grid law is not a predictable continuous
   covariation; explicit hceliso is not entire four-block celiso.
5. **Respect the fixed-torus counterexample.** A period-residue flip is not a
   native single-seed flip globally. Use a limiting restricted-law argument
   with positive/clopen conditioning denominators, or establish another true
   mechanism.
6. **Scalars and phases are different objects.** The scalar omitted-face
   consumer does not automatically become valid after replacing it by the new
   phase coefficient. Prove the physical dictionary and norm/covariance
   compatibility before claiming a physical response using the phase bounds.
7. **Preserve boundary/gauge conventions.** The uncentred source potential and
   origin-normalized flip differ by `χ(0)`. Zero-mean or gauge-uniform cell
   bounds are not valid without specifying a gauge section or the same cell
   boundary construction as the paper. Schur correctors are nonlinear in cell
   height.
8. **Do not discard residuals.** The joined-cell coefficient-128 recurrence
   retains baseline/source/boundary terms; dropping them can reverse an
   inequality (the existing counterexample produces `8196 ≤ 4600`). The
   translated residual-majorant gap shows why a source-independent cap is not
   available.
9. **Rejected weighted-norm transport is withdrawn.** Multiplying by signs is
   not generally an isometry for the `R_λ`-weighted resolvent norm. Any idea
   relying on such a comparison must be re-proved at its actual source rather
   than resurrecting the withdrawn estimate.
10. **The original finite orbit is not transpose-invariant.** Do not infer full
    transpose/fourfold scalarity from a constant-stream or one-orbit example.
    The intended `celiso` square symmetry and normalization must come from the
    actual phase and DKKLM orbit law.
11. **Do not confuse sufficient with necessary conditions.** A windowed
    spectrum estimate, positive finite-mass bound or deterministic scale
    window can be useful without proving the whole logarithmic response.
12. **Examine zero/default cases manually.** Positive conditioning masses,
    source integrability, true sums, convergence of random series and normal
    distribution of Brownian limit moments are separate obligations; Lean's
    notation does not establish them automatically.

## 3. Dependency-respecting route

1. Supply the raw rectangular/DKKLM limit interface and construct the intended
   E1 law. Use either a genuine size-uniform diagonal-conditioning estimate or
   the separate infinite-volume DLR/ergodic-uniqueness argument; neither
   ordered cylinders nor compactness supplies the full positive-even balanced
   sequence. Independently identify a full **both-zero-winding** limit to that
   same law before transferring DCHLRR.
2. Establish simultaneously the corrected `CoherentE3Input`, E4/E5 nested
   parents, actual radius/crossing traps and changing-cell dictionary on that
   model, using one common AE finiteness witness. Legacy unrestricted E3 and
   fixed-torus flip invariance are not available for this construction.
3. Finish the actual mean-cell statistics, multiplier/field bridges and
   changing-cell scale sequence `celiso/celdec/celshort/celwide/celall`.
4. Convert the native cell/cutoff and spectral bounds into the physical
   small-mass response. In parallel obtain correct changing-cell qerr/qjump/
   bracket statistics with a common normalization.
5. Build a common augmented raw/environment filtration and a common predictable
   local-BV covariation on it, including the compensated-product martingales;
   do not assume the disproved generic corrected-prefix reconstruction. Prove
   the deterministic normalized bracket and process-jump conditions.
6. Instantiate Whitt on the actual augmented, path-dependent compensator and
   filtration. The current deterministic vector `H` does not encode the
   occupied-time correction. Whitt proves tightness internally once its inputs
   hold; a native re-proof or alternative Aldous route must prove that internal
   tightness explicitly. For raw-path conversion, prove growing-ball correctors,
   the $n$-then-$L$ escape localization and Slutsky removal; a second
   independent raw-tightness proof is not then required.
7. Obtain arrow-AE quenched J1 convergence by removing offsets/phases, and
   annealed J1 convergence from the existing strong-measurability transport.
   Obtain the identity covariance **separately** by direct corrected terminal
   moments and residual $L^2$ removal, generalized to the changing augmented
   family. Terminal-product UI is an optional alternative, not a further
   requirement of this direct route.
8. Independently, feed the Green–Kubo identity and two-sided physical response
   into the proved Tauberian transfer to establish MainMomentStatement and
   then the main theorem. Neither target is a corollary of the other merely by
   restating their definitions.

## 4. Native work orders

### O1 — Intended model, DLR flips, signs, parents and radius laws

**Status:** partial; there are useful finite and sector-restricted limiting
laws, but no same-model full-plane E1/E3/E4/E5 package.

Retain the compactness, torus/rectangular convergence, component geometry and
fair-sign transports already available. In particular, the new flat-family
limiting theorem is a genuine restricted native-flip result, not a global
invariance claim, and the nested parent example uses actual Jordan interiors,
not sup-norm substitutes.

Using cited maximal-entropy uniqueness, `CommonLimitConstruction.lean`
constructs the shared unconditioned, balanced and both-zero-winding
even-square limit and the existing E1 record with its symmetries.
`paperHeightVariance` proves the Euclidean-distance statement on the
manuscript's law with DKKLM's raw rectangular convergence on positive even
sides and the DCHLRR finite-torus estimate as explicit cited inputs. See
[the source notes](TORUS_LIMIT_SOURCES.md). A native proof of the broader
rectangular convergence remains open.

`PeriodicLocalReplacement.lean` turns the local arrow change on a
fixed box into a permutation of the actual uniform tori.
`BoxedComponentFlip.lean` transfers its invariance to the common limit,
then exhausts the boxes. The resulting full-plane theorem covers the
native component flip at every odd seed and fixes the configurations
whose component at that seed is infinite.

`HeightGauge.lean` proves that reanchoring a height at the origin
preserves the agreement edges, components, dual fill and discrete radius.
`AgreementPlanarGeometry.lean` places every actual open odd diagonal in
the complement of the embedded agreement graph and identifies the even
agreement edge at each component boundary step.
`UnpinnedComponentFiniteness.lean` proves measurability of prescribed finite
components and simultaneous almost-sure finiteness on the arrow marginal,
using DKKLM Theorem 17.1(i) and Lemma 18.7(iii) as explicit inputs.

`PlaneAgreementComponents.lean` transfers the alternating circuit defect
bound of DKKLM (334) and Theorem 19.7 to the discrete dual radius at every
real scale `L ≥ 64`, using integer outer annuli and the exact arrow
marginal. The input circuit pairs are stated with their Jordan interiors.
The comparison with the manuscript's filled region in the plane and the
conditional estimates on changing cells remain open.

`BoundedOddComponent.lean` indexes finite components by their sets of odd
faces and proves that the potential and dual fill are independent of the
seed within a component. The external circuit and parent must be constructed
on this component indexing before transferring strict nesting and
alternation.

`FilledPlanarRegion.lean` identifies the filled region with the complement
of the unbounded exterior component. `OddFaceInPlanarComponent.lean`
shows that every complementary component contains an odd face.
`PlanarComponentRadius.lean` now proves the manuscript's planar radius
bound on the arrow marginal, with constant `64 ^ β` for `L ≥ 64` and
with the source circuit defect bound as an explicit input. It also obtains
a single full-measure event of boundedness at every point of the complement.
`PlanarExternalBoundary.lean` constructs the actual finite set of external
agreement edges using the closures of the component and its unbounded
exterior. Its ordering as a simple circuit and the parent rule remain open.

Open work:

1. finish the Lean check connecting `measurePreserving_componentFlip_of_evenTorusLimit`
   to `coherentE3Input_of_all_native_flips` and the marked-sign identities on
   the common arrow law. Construct nonempty changing sectors on the same law;
2. define actual parent/external entries, prove nesting/sign-reversal and
   reconstruct their potentials with finite-record measurability, then take
   the necessary countable AE intersections, sharing one finiteness witness;
3. instantiate actual crossing-arm/radius/circuit interfaces with power tails
   and protective rates. Show every conditional probability required in the
   changing-cell family, not merely the algebraic tail conversion;
4. connect the geometric sign law, finite bands and all three relevant faces to
   the actual changing-field source and covariance data.

The DKKLM boundary/circuit interface has these additional explicit obligations:

1. identify `PolarBoundary = Q ∩ B`, on concrete scar-free and scarred domains,
   rather than accepting a support-only substitute;
2. prove actual both-zero geometric association (330) without the disproved
   generic four-point condition, and then the nondegenerate homogeneous
   positive open-circuit lower bound (331), uniformly at the required scales;
3. replace lexicographic selection by the planar upper-envelope construction,
   with below-path exterior stability and the prescribed open-contour support,
   connectivity and interior-square checks required by the E8 comparisons;
4. construct stable adaptive explored families whose resampling region handles
   every negative start below the last revealed positive crossing; frozen full
   start-index histories and empty-fibre shortcuts are not stable observations;
5. obtain the non-frozen, volume-uniform protective fibre numerator/counting
   bound and adaptive ordered-pair decrement on actual exterior fibres.

**Completion test:** one model-level realization of E1 and a single simultaneous
AE package of the necessary signs, boundaries, radius/count tails, sector
positivity and injective finite-family choices. No cluster relabelling,
empty-band witness or desired conclusion replaced by an input structure.

### O2 — Multiplier and augmented-action transference

**Status:** open at the actual singular nonperiodic and physical norms. There
are exact raw representations, mismatch calculations and useful approximation
obstructions, but no complete general transfer.

Needed:

1. prove the remaining square-ice symbol estimates and direction/mass/cutoff
   bounds, including genuine original-cell and vector/matrix cases;
2. construct approximants consistent with the checkerboard action and its
   translation direction. Check phase sign, projection, sector and normalizer
   conventions in the operator and in the consuming matrix;
3. establish operator-norm or the precise strong topology convergence required
   by the consumer, with no silently changed raw/phase norm;
4. handle mass-zero/high-frequency and off-diagonal effects without converting
   a singular item into a summable model whose limit fails in norm;
5. verify literal dependence hypotheses of discrete Mikhlin and CCW before
   applying them. A smooth period Fejér model is insufficient.

**Completion test:** actual `eq:mul1`/`mul2`/`mul3` consumers with the native
source/matrix kernel, exact augmented action and physical `Lᵖ` norms. A norm
comparison or exact counterexample is an acceptable intermediate result, not a
replacement for the transfer.

### O3 — Finite cells, source equations and changing-cell Moser control

**Compilation status of the historical entries below.** Their original
"submitted, not certified" wording records the historical drafts. Those local
modules and their registered audits, where they remained in the tree unchanged,
are now covered by the complete 2,322-module/1,414-audit SMX8IU94K gate above;
this does not certify the historical exact-rational test narratives or promote
their remaining mathematical premises. The subsequent list also identifies
accepted finite identities that should be reused rather than proved again.
The changing-cell statistics and full O3 completion remain open.

**Submitted, not yet certified:** the finite deterministic proof of
`lem:cell.maximum` now reaches the original two potentials under the
unit adjacent-face increment bound. The following modules form the
dependency chain.

- `CellInhomogeneousSobolev.lean` and `CellJoinedInhomogeneousSobolev.lean`:
  weighted chain variation, unrestricted-boundary fourth-moment bound and
  exact joined energy/moment identities.
- `CellJoinedMoserDoubling.lean` and `CellJoinedMoserIteration.lean`:
  defect-retaining source recurrence, normalized exponent doubling and
  pointwise limit independent of the minimum vertex mass.
- `CellJoinedQjoin.lean`: one centred residual representative for every
  compatible test, with no zero-boundary assumption on the residual.
- `CellJoinedStreamGenerator.lean`: exact signed plaquette pairing,
  weighted row/column identities and half-power cancellation. The new
  positive-edge regrouping identifies the horizontal coefficient as the
  upper-minus-lower face value and the vertical coefficient as the
  left-minus-right face value. The signed copies cancel on every
  identified boundary edge. Full-weight edges use the unit adjacent-face
  increment bound; no bound on the absolute stream is used for the rates.
  The one-cell and nonconstant two-cell clients are included in the audit.
- `CellJoinedPhysicalSource.lean`: all-test physical source identity,
  pointwise source bound, both-sign iteration, exact normalized joined
  second moment, removal of the positive shift with one common centred
  residual, and the original two-potential maximum estimate (all pairs of
  vertices, controlling the sum of the separate maxima). The new
  `fieldCellFaceData_adjacent_bound` transports the full-plane unit
  increment bound through the actual grid-offset cell restriction.

All new declarations are submitted for Lean elaboration and registered
axiom audits. The mathematical proof was independently tested by exact
rational enumeration on 150 cell/field combinations of sizes 1 through 5
in both directions, with 84,000 ordered vertex-pair checks of the
regrouping and rate bound (not a Lean verification).
No completed build or audit for these additions has been confirmed.
The actual common-law masked-field realization and its unit increments
must still be connected to the restriction theorem; the changing-cell
probabilistic estimates remain open. Square-cell hU4 is already checked,
but this is not cell scalarity or changing-cell statistics. O3 is not
closed.

The new `CellLocalCurrent.lean` submits the exact plaquette current
of `qcomm`, the discrete product rule and polarization, the two weak
`qdens` identities for the actual coefficient-one minimizer, and their
pointwise counterparts via the weighted finite-cell gradient adjoint.
The second current and density are stated before multiplication by
`sbar⁻¹`. The same centred residual is chosen before all vertex tests.
The module imports `CellJoinedQjoin` directly, independently of the new
Moser modules. Its 39 public declarations and a unit-cell client are
registered in `CellLocalCurrentAudit.lean`; elaboration and audit remain
unconfirmed. The plaquette formula was checked by symbolic expansion
and the 84,000 exact rational rate comparisons were reproduced separately.

For subsequent estimates reuse the previously audited
`CellEnergyResidual` energy and Poincare estimates,
`NativeTiledTrialU4.augmentedTiledTrialL4_hU4_of_square` (see
SMWYAACAG_INTEGRATION.md), and
`CumulativeFixedPhaseCeliso` fixed-phase scalarity and entrywise
integrability (see SMX0JO7MN_INTEGRATION.md). The last result is on its
bounded augmented carrier, not a changing-scale statement for the
actual full-plane cutoff. Use only the verified O2 results at their
literal hypotheses; no O2 completion is assumed. The scaled second density identity, global weighted extension,
probabilistic moment estimates and changing-scale comparisons remain open.

Quantitative deterministic estimates are now submitted in
`CellLocalCurrent.lean`:
`sum_cellFaceEdgeSq` retains the exact twice-weighted face-energy sum;
`cellSkewCurrent_norm_le` bounds the actual plaquette current by
`4 * H * M * ‖A‖` under the pointwise bounds on g and A;
`cellAverageMul_norm_le` and `cellPrimalResidualFourth_le` control
bounded vertex multiplication and the fourth edge moments.
`cellEnergyResidualCurrent_norm_le` assembles both physical current
bounds with constant 160 and the term 4*s*V, using the native
`streamOperator_norm_apply_le`. It explicitly requires the primal
datum norm comparison and q norm bound, and uses the original
normalization s >= 1. The exact boundary incidence identity
`sum_weighted_cellEdgeAverage` and
`cellProductDensity_normalized_sq_le` establish the density averaging
bound with squared-norm factor 2. The symbolic commutator expansion
and 288 exact-rational current tests (rectangular sizes 1 through 6)
passed, as did another 288 exact-rational density contraction tests.
These checks are not Lean certification. The new 14 declarations
have individual declaration and axiom audits, not yet confirmed.
The next batch addresses the datum comparison, mean-zero Poincare,
and the normalized local energy moment transfer, as described below.

Two new modules submit the remaining deterministic Poincare and
energy-moment inputs. `CellMeanZeroPoincare.lean` applies the previously
verified natural-number left-path inequality to a shifted chain,
then decomposes the rectangular variance into row variance and the
variance of the row averages. Its squared bound is the actual
directional energy with coefficients m² and n², and on a square of
side r it is r² times the normalized gradient energy. It imposes
no zero boundary condition. `CellLocalEnergyMoments.lean` proves the
constant-datum stream bound with the normalized face mean square,
the full constant-competitor energy estimate for both minimizing
fields, orthogonality of the primal datum and its Dirichlet
correction, and the sum of the two potential second moments for
any centred residual representative. In particular this avoids
using the maximum height, which would lose the required powers of
the normalization. The all-order finite face Jensen inequality
and `integral_localCellEnergy_pow_le_of_faceMoments` transport
the even height-moment estimates to the minimizing energy on a
single probability measure and one finite-range local face map.
The face-moment premise is explicit and is not asserted for the
actual cutoff law yet.

The two new modules have 15 public declarations with registered
audits. Independent exact-rational checks in the current session:
512 rectangular Poincare and variance-decomposition tests,
512 constant-datum stream norm tests, and 3,072 normalized face-power
tests at orders one through six, all on rectangles of side lengths
one through eight. All passed; no Lean certification is inferred.
The actual common-law cutoff moment inputs, measurable centred
residual and maximum estimates, base-density assembly, weighted
stationary extension, and the use of the rate theorem for the first
line of qmom remain obligations. O3 remains open.


**Cross-obligation batch (submitted, not yet certified).** The verified
`CumulativeFairResidual.cumulativeNormalized_fairMeanCellMatrix_celiso`
already supplies the full fair-phase four-block identity for the normalized
cumulative augmented carrier under the stated finiteness and symmetry
hypotheses, including positive flux coefficient, nonnegative defect and
inverse-flux scale at least nu. Use this result rather than repeating
fixed-phase scalarity. Its audit is recorded in
`verification/CumulativeFairResidualAudit.log`. Identification of the
manuscript law and all retained geometry/sign inputs remains explicit.

- `NativeO3LocalMoments.lean`: six declarations transport all even
  cumulative height moments, of order (N+1)^p at moment 2p, through the
  native phase and actual offset cell, using the original arbitrary-radius
  physical-component moments and the level-zero amplitude bound. The
  resulting energy moment bound is on the same joint law, with the explicit
  scale premise N+1 <= s^2 (the version with a constant multiplier still
  needs to be exposed). The simultaneous adjacent-face increment bound
  uses the verified cumulative masked-gradient identity and all-offset
  restriction. The common-law crossing, radius and E3 sign inputs are
  hypotheses, not new axioms.
- `CellLocalCurrent.lean`: two additional exact identities identify the
  weighted mean of the local density with the edge pairing and the total
  weighted divergence with zero. The infinite stationary weighted extension
  is not yet established.
- `O3ProtectedCutoffComparison.lean`: four declarations replace the
  cutoff-dependent bound for the protected quadratic shear by the pure-flux
  zero-variation bound 4/nu times the squared potential datum norm. The
  resulting error is that factor times the original interval second-moment
  bound. The integrated protected response difference uses the audited
  added-sign cancellation, with integrability of the two indicated terms
  retained. The exceptional-event estimate and contraction are not proved.
- `O3ScaleSelection.lean`: two declarations submit exact power rounding
  and joint triadic-side/dyadic-cutoff rounding, retaining factors three
  and two. This does not establish admissibility or iteration through all
  intermediate scales.

The remaining height maximum needs the quantitative dependence on moment
order (fixed-order height moments alone are insufficient). The verified
exponential-count estimates, factorial moment bound and conditional-sign
even-moment constants provide a route to that dependence. The audited
`fourthEnergy_le_two_area_mul_norm_pow_four` also supplies a direct
alternative for the fourth edge moment, without the height maximum.
The wide-interval variance and insertion estimates still need the actual
nonperiodic spectral/multiplier and changing-cell inputs; use the verified
deterministic results in `WideInterval` and O2 only at their literal
hypotheses. No contraction or complete celall conclusion is asserted.

All 14 declarations in this batch have registered signature and axiom
checks. No completed Lean build for the new submissions has been confirmed.


**Quantitative moment-order and maximum batch (submitted, not yet
certified).** `O3QuantitativeBandMoments.lean` retains the same two
constants for every moment order p. The physical count moment bound is
controlled by A B^p p!, the exact arbitrary-radius band moment of order
2p by A (B bandJ)^p (2p)!, and the complete cumulative field at cutoff
2^N by A (B(N+1))^p (2p)!. The proof uses the audited exponential count
moment bound, the exact conditional sign coefficient and the actual
interval/level-zero decomposition; no independence between faces or
levels is added.

`NativeO3MaximumMoments.lean` transfers the factorial bound to the same
fair-phase/offset cell law. For a cell with at most 4^N faces and fixed
natural k, it bounds the expectation of the 2k-th power of the maximum
absolute cumulative height by C_k (N+1)^(3k). The high moment order is
p=N+k+1; the cardinality is absorbed before reducing to order k.
This suffices for the cumulative-height maximum input in qmom when
both cell sides are at most 2^N. It is not the full arbitrary-radius
finite-set celmax statement with its optimal dependence on the size
of that set.

The generalized local energy result in `NativeO3LocalMoments.lean`
now retains N+1 <= L*s^2 for any fixed nonnegative L. Combining its
second energy moment with the audited area-exact fourth-energy estimate
submits E[<|F|^4+|R|^4>_U] <= C area(U) s^4, stronger than the
s^8 requirement of qmom on squares. This argument bypasses the maximum
estimate for this particular fourth-moment obligation. The measurable
centred residual, eighth potential maximum, current and base-density
moments, full weighted stationary extension, and changing-cell
comparisons still require assembly.

All 13 new public declarations in this batch are individually registered
for signature and axiom checks, with no confirmed new Lean build.


**Canonical potential and base-density batch (submitted, not certified).**
`CellCanonicalResidual.lean` chooses the centred residual once from the
actual qjoin theorem, proves uniqueness on squares using the mean-zero
Poincare inequality and positivity of every vertex weight, and transports
both pointwise density equations and the squared Moser estimate to that
same representative. It defines the two manuscript base densities,
including the inverse normalization on the second, and proves their
combined normalized squared vertex norm is at most
1024*(s²+H²)*localCellEnergy. The comparison uses the literal constant
datum and actual flux, without an additional boundary assumption.

`NativeO3PotentialMoments.lean` uses the finite local face map on the
common environment/phase/offset law, so every observable of the chosen
residual is measurable and integrable at each fixed cutoff and cell.
The pointwise sum of the squared potential values is bounded by a
universal constant times r²*(localCellEnergy+s²+H²). Using the
previously submitted fourth energy moment and eighth height maximum,
the module submits the eighth maximum bound C*r^8*s^24 for both
potentials, on squares with at most 4^N faces and N+1 <= L*s².
The base-density squared norm bound C*s^8 is integrated on the same
law by scaled Young's inequality, without independence. The canonical
physical current norm estimate is instantiated with the actual
minimizer and the same residual. A separate scalar product inequality
reduces the normalized three-factor current estimate to fourth,
fourth, and second moments. The final integrated current estimate
C*r²*s^14 has not yet been assembled in Lean.

All 18 public declarations in these two modules have registered
signature and axiom audits. None is yet certified. The full stationary
weighted extension, the first-line mean/rate identities of qmom,
the integrated current bound, the full arbitrary-radius celmax and
the changing-cell comparisons remain open.


**Integrated currents and weighted edge extension (submitted, not yet
certified).** `NativeO3PotentialMoments.lean` now defines the sum of the
two squared current norms with the canonical centred residual and the
literal inverse-s normalization on the second. Its pointwise majorant
is a universal constant times r²*s^14 times one plus the fourth powers
of (1+H²)/s^6 and (1+V²)/(r²*s^6), plus the squared normalized energy
(E/s²)^2. Here V² is the maximum of the sum of the squared potentials.
The submitted integrated theorem uses the prior common-law eighth
height and potential moments and second energy moment, with no
independence assumption. The scalar majorant was independently checked
on 1,296 rational parameter combinations; this is not Lean certification.

`NativeO3EdgeExtension.lean` reuses the existing positive horizontal
and vertical gluing, the fair-phase incidence formulas and fixed-offset
integral identity. It applies to arbitrary functions of the finite cell
face data. The two directional second moments sum to at most the
original normalized edge energy, with no extra factor on shared
edges. Translation covariance uses the original augmented joint
translation. The application to both canonical currents submits the
stationary squared norm estimate C*r²*s^14 at every lattice point.

The earlier weak current identities in `CellLocalCurrent.lean` were
also revised: the edge-average multiplier is explicitly moved across
the real inner product in the two product tests; the residual identity
is combined algebraically rather than using a rewrite of a noncontiguous
subexpression. This corrects concrete source-proof defects found by
inspection. The revised proofs and all 13 new public declarations are
still awaiting Lean elaboration and axiom certification.

The remaining qlocal tasks are the weighted *vertex* incidence and
moment transfer, the full-lattice adjoint identity (including corners),
the qrate mean inputs, and the fixed-phase/offset local-arrow
dependence. The arbitrary-radius celmax and the changing-cell
comparisons remain open.


**Current cross-obligation batch (submitted, not certified).** Three new
modules and two general-coefficient energy estimates add 40 public
declarations; each is registered for declaration and axiom inspection.

- `NativeO3VertexExtension.lean` (16 declarations) uses the original
  offset residue identity and vertex weights to identify the incident
  cell sum, including all four quarter-weight copies at a corner.
  Pointwise Jensen, translation covariance and exact offset averaging
  transfer the combined base-density second moment to the stationary
  lattice observable with bound C*s^8 under the existing native
  moment hypotheses. The exact energy-density mean is the original
  coarse quadratic response; the normalized difference-density mean
  satisfies s*E[g] = E[d] - 2*<p,q>. At q=s*p, a coarse response
  error bounded by s*delta gives E[g] <= delta and
  |E[d]-2*s*|p|^2| <= s*delta. The coarse rate itself remains a
  hypothesis, not a conclusion of this transfer.
- `NativeO3AdjointExtension.lean` (15 declarations) interchanges
  finite vertex and edge incidence sums at each full-lattice point.
  The horizontal and vertical anchor sums are identified with the
  same physical edge extension used for the current moment bound.
  Both normalized local density identities are then transferred to
  the full-lattice divergence identities, retaining the inverse
  normalization of the second current. No boundary term is dropped.
  Independent exact-rational tests of total vertex weights, both
  edge extensions and the adjoint equality passed at all offsets
  of rectangles with sides 1 through 6 (2,646 point/offset cases).
- `O3FiniteSetMaximum.lean` (7 declarations) submits the general
  even-order finite-set maximum estimate for the literal arbitrary
  radius interval on the original environment section. The moment
  order p=k+ceil(log_2(2+|V|)) absorbs cardinality; the bound is
  A*(B*bandJ(R,L))^k*(k+1+log_2(2+|V|))^(2*k).
  The comparison of bandJ to 1+log(L/R) is explicit. This does not
  yet discharge every phase, real moment order, or cumulative-cutoff
  version of celmax.
- `CellLocalEnergyMoments.lean` now also submits the constant
  competitor bound at arbitrary nu>0:
  Q(P) <= (nu+8*nu^(-1)*mean(g^2))*|p|^2+2*nu^(-1)*|q|^2.
  For 1<=nu<=s and normalized data, the resulting rough bound is
  3*s+8*s^(-1)*mean(g^2). This is a deterministic input for
  exceptional-event control, not a changing-cutoff comparison.

The adjacent-face increment proof in NativeO3LocalMoments was revised
to pass the translated adjacency and translated environment in the
actual theorem's argument order. Other proof scripts received explicit
algebraic normalization fixes. The registered audits and rational
checks do not establish elaboration.

**Outstanding after this batch:** (i) certify the submitted O3 modules
and fix any Lean errors; (ii) prove the finite spatial arrow dependence
at fixed phase and offset (finite range of values alone is insufficient),
the remaining maximum variants and the actual qrate mean input;
(iii) connect the common-law protective geometry to the failure
probability, and assemble the rough-response exceptional-event bound,
regularization and coarse-block mixing. The audited
`ComponentNormalized.ProtectiveTail.integral_sq_le_sqrt_integral_four_mul_sqrt_measureReal_compl`
can be reused at its stated fourth-moment and vanishing hypotheses;
it does not supply the protective probability. The fixed-cutoff celdec
contraction, actual wide-interval variance and trial/corrector
insertion, and the complete celshort/celwide/celall scale iteration
remain open. Recent O2 spectral developments must be used only once
verified with the literal hypotheses. O3 is not closed.


**Spatial dependence, harmonic mean and rough comparison batch
(submitted, not certified).** Nineteen public declarations are registered
in this batch.

- `O3LocalDependence.lean` (9 declarations): actual arrow agreement on
  a fixed finite box determines normalized height observations, then the
  full active component, its potential, radius, spin and multiplicity.
  The converse interchanges the two environments, so no unconditional
  finite-component hypothesis is used. The observation box for the
  original cumulative fixed-phase cell has radius max(m,n)+2^N+2
  and its center is at distance at most one from the cell anchor.
  This supplies deterministic local determination, not yet the
  coarse-block mixing estimate.
- `O3HarmonicMean.lean` (4 declarations): actual free-cell duality and
  the residual-space Cauchy-Schwarz inequality give celmean with constant
  2*C0*nu under the original coarse Loewner bound. The localized
  adjoint-harmonic energy inequality uses the product test chi*z with
  chi zero on the boundary. No boundary condition is imposed on z.
- `CellLocalCurrent.lean` (2 declarations): the pairing with a test
  bounded by L is at most 4*H*L*||A||_U^2. Applied with the gradient
  of the cutoff this controls the localized skew term without assuming
  a bound on the maximum of A.
- `NativeO3LocalMoments.lean` (2 declarations): for normalized data
  and 1 <= nu <= s, the quadratic response Q satisfies
  E Q^2 <= 18*s^2 + 128*s^(-2)*C4 if every face fourth moment is
  at most C4. On the actual fixed-phase/offset cumulative field,
  N+1 <= L*s^2 yields E Q^2 <= C*s^2 under the same original
  common-law sign/crossing inputs. This is a directional quadratic
  estimate, not yet a full matrix-norm mixing theorem.
- `O3ProtectedCutoffComparison.lean` (2 declarations): Cauchy-Schwarz
  gives E[1_G Q] <= sqrt(E Q^2)*sqrt(P(G)) for nonnegative Q in L².
  With the rough bound the error is at most sqrt(C)*s*sqrt(P(G)).
  The probability of the exceptional event is not proved here.

Independent arithmetic tests: 2,000 exact rational plaquette bounds
and 209,952 phase-centered face containment checks passed.
These tests do not establish Lean elaboration. All 19 declarations
have registered signature and axiom inspection commands.

**Remaining:** verify this and the earlier O3 submissions. Establish
the actual protective-event bound (the seed union bound is not a
substitute for the scale-ratio probability at arbitrary positive
crossing exponent); the O1 protective geometry and uniform conditional
probability remain explicit inputs. Prove the reflected Neumann
oscillation estimate in celpoin, restriction/gluing and coarse flux
comparison, coarse-block mixing, and the telescoping contraction
in celdec. Complete the changing-cutoff regularization and celshort,
the actual spectral variance and trial/corrector insertion for celwide,
then the celall iteration and qrate. The earlier mean-density
transfer continues to require that rate. O2 developments are not
assumed verified merely by their presence in development files.
O3 remains open; no certified completion of the new code is claimed.



**Weighted Neumann and fixed-cutoff contraction batch (submitted,
not certified).** Thirty-five public declarations in three modules.

- `O3CellNeumann.lean` (13 declarations) constructs the exact finite
  gradient adjoint as a linear map, proves its full pairing against
  arbitrary vertex functions, and constructs the positive Neumann
  operator on the weighted mean-zero space. Finite-dimensional
  injectivity gives existence and uniqueness on squares. The solution
  satisfies ||grad phi||_U^2 <= r^2 <f,f>_U for the original right-hand side.
- `O3CellNeumannHessian.lean` (18 declarations) separates the two
  directional Neumann operators, using summation by parts on the
  weighted one-dimensional intervals. The cross pairing is exactly
  the normalized sum of squared mixed differences, and the two pure
  terms include the reflected endpoint differences. For L phi=f,
  ||f||_U^2=||L_1 phi||_U^2+||L_2 phi||_U^2+
  2 mean_{faces} |D_2 D_1 phi|^2. The pure interior second differences
  are exactly directional Neumann values. This is a direct finite
  alternative to the Fourier calculation in celpoin.
- `O3ContractionAssembly.lean` (4 declarations) proves the improved
  Poincare estimate on the actual square conditional on the two
  block-projection bounds and the orthogonal splitting of edge energy,
  namely ||w-mean w||_U <= (a*r+b)||grad w||_U. The literal nested
  subcell mean operator and the summed subcell oscillation estimate
  are still to be supplied; the proposition is not celpoin itself.
  The adjoint-harmonic flux comparison keeps the exact constant
  4*C0*nu multiplying the gradient difference squared and twice
  the normalized reference flux square. The final scalar Young
  absorption in celdec has contraction factor
  (B+A^2/2)/(B+A^2/2+1/2) < 1, retaining the full error.

Independent exact-rational tests passed on 512 rectangular fields
(sides 1 through 8), including the directional identity, the original
summation-by-parts pairing, mean-zero equation, and pure interior
difference estimates. The first derivative inequality was checked
on the 64 square fields. The tests are not Lean elaboration. All
35 public declarations have signature and axiom audits registered.
No successful compiler run is established.

**Remaining after this batch:** literal nested rectangular partition
maps, weighted restriction/gluing and the summed subcell oscillation
estimate (needed to instantiate the conditional improved Poincare
theorem); boundary flux comparison and telescoping estimate for
celdec; actual protective probability and separated-region mixing
on the intended law; lattice regularization and celshort; actual
spectral variance and comparison field insertion for celwide; and
the complete celall induction and qrate. Earlier source submissions
also remain to be certified. No changes to O1/O2, external
hypotheses or pinned dependencies are made by this batch.



**Actual finite partition, celpoin and dual comparison batch (submitted,
not certified).** Five new modules plus the local edge-component variance
estimate, 63 public declarations in total.

- `O3RectPartition.lean` (27 declarations) constructs the literal
  square of side N*r from N-by-N side-r cells using the finite-index
  translations a*r+i. Ordinary and trapezoidal one-dimensional sum
  decompositions give exact face, edge, vertex, edge-pairing,
  vertex-pairing and plaquette-stream identities. Shared edges have
  two half-weight copies, and shared corners have four quarter-weight
  copies. No global piecewise constant projection is assumed.
- `O3RectRestriction.lean` (9 declarations) proves the shared-vertex
  and global-boundary geometry, zero extension of actual Dirichlet
  tests, the partition identity for the adjoint pairing, and the
  literal adjoint-harmonic restriction in eq:cell.restriction.harmonicity.
- `CellMeanZeroPoincare.lean` (2 new public declarations) proves the
  variance bound for the uniform-by-trapezoidal edge component,
  including r=1. The longitudinal forward difference is zero at
  the final index, with no additional endpoint energy.
- `O3TileOscillation.lean` (10 declarations) proves the true
  one-cell mean-centred splitting and uses the actual large-cell
  pure and mixed Neumann differences to bound the sum of local
  gradient oscillations by r^2 times the squared right-hand side
  norm. This is the missing geometric estimate from celpoin.
- `O3ActualCellPoincare.lean` (2 declarations) submits the actual
  celpoin proof:
  ||w-mean(w)||_U <= (sqrt(2*C0*nu/s)*(N*r)+r)||grad w||_U.
  It retains the original local coarse quadratic upper bound.
  The previously submitted abstract global projection lemma is not
  used: neighbouring local means can differ on shared edges, so
  there is in general no such projection on the global edge space.
  The correct proof splits the pairings separately in each local
  edge space and sums them with the area weights.
- `O3TileDualComparison.lean` (13 declarations) uses the already
  audited dual pairing and peak-value identities, the exact weighted
  restriction of constant data and the local adjoint-harmonic
  equation to establish the exact dual-gradient gap. Writing W_U
  = R_U-F_U and W_Q = R_Q-F_Q at the same datum P, the submitted
  identity is
  sum_Q mass(Q)*P.A(Q)P - P.A(U)P =
  nu*sum_Q mass(Q)*||W_U|_Q-W_Q||_Q^2.
  This gives the local-to-global coarse quadratic order and the
  gradient-comparison estimate used by celdec (with constant one,
  rather than two). The original separate primal F/R identity
  celstr is not asserted by this new dual proof.

Independent exact-rational testing in this session: 96 global
partition/Hessian/oscillation tests, 720 local-cell tests, and
96 zero-extension tests passed. Separately, 15 exact symbolic
rational finite-cell minimizer tests verified the stronger dual
gap for side lengths up to six. These are mathematical consistency
checks, not compiler or axiom certification.

**Remaining:** actual Lean elaboration of this and the earlier
O3 submissions, the separate primal gluing identity where required,
the boundary-flux comparison celbd and weighted telescoping
estimate celtel, full expectation/exceptional-event assembly in
celdec, the actual protective probability and separated-region
mixing, lattice regularization and celshort, the physical spectral
variance and comparison field insertion for celwide, and the
celall scale induction and qrate. No completion of these results
is claimed. The new celpoin and coarse-gap scripts no longer take
the partition or oscillation estimates as assumptions, but remain
uncertified. The pinned toolchain and parallel O1/O2 source files
are unchanged by this batch.



**Boundary comparison, spatial averaging and rate return batch (submitted,
not certified).** Seven new modules and one previously private theorem
exposed for reuse: 33 registered public declarations.

- `O3BoundaryFlux.lean`: exact interior-edge agreement for the two
  restricted stream operators, followed by the weighted boundary mean
  estimate. The summed squared mean discrepancy is bounded by
  16 H²/r times the global squared edge norm. This proves the summed
  version of celbd required by the contraction, without introducing
  enlarged cells. Independent exact-rational tests passed on 96 global
  fields and 720 subcells; these are not Lean checks.
- `O3CutoffOscillation.lean`: actual endpoint averaging, constant
  approximation in each local edge space, restriction of the product
  field, and summed oscillation bound 4 L² B + 4 D² times the global
  vertex energy (with the first term 4 L² B, not multiplied by that
  energy). The local Poincare sum B and cutoff-gradient variation D
  remain explicit inputs.
- `O3TelescopingPairing.lean`: exact one-level child-parent mean-pairing
  increment, squared mean increment estimate, and replacement of the
  globally restricted adjoint flux by the actual local adjoint flux.
  The error in the weighted pairing is at most
  4 H r^(-1/2) times the global gradient norm and the weighted norm
  of the local mean test vectors. A complete multi-level chain and
  the actual smooth cutoff estimates are still needed for celtel.
- `O3TileFluxMoment.lean`: deterministic summed celfm estimate using
  the actual dual-gradient gap and the local coarse response, with no
  independence assumption. The expectation and good-event estimates
  remain to be assembled.
- `O3CellMixingAverage.lean`: exact covariance summation for an N-by-N
  family on a general measure; the count of neighbors at distance at
  most d is bounded by (2d+1)^2. Under near/far covariance hypotheses
  the squared average is bounded by A((2d+1)/N)^2+B. The choice
  d approximately sqrt(N*T) yields a scalar bound of
  26(T/N)^min(1,p/2) for the sum of the near and far contributions.
  Actual conditional spatial covariance bounds, integrability,
  checkerboard combination and identification with celav are not
  asserted by this deterministic/measure-theoretic reduction.
- `O3CycleError.lean`: direct power-difference summation replaces
  asymptotic integration. Under the coefficient growth condition,
  c times the sum of s_j^(3/2) is at most
  s_N^(7/4)-s_0^(7/4). The actual per-cycle identification estimate
  therefore telescopes without losing the exponent. The premise
  on the actual per-cycle error must still be established.
- `O3ArbitraryRateReturn.lean`: extends the already audited
  Joukowski--Hadamard return to any fixed interval [nu0,nu0+1],
  nu0>1. The ellipse has c=nu0+1/2, L=1/4, Q=4*nu0-1;
  its right-half-plane margin is 1/2 and its continuation exponent
  is strictly positive and independent of cell size. The expected
  native real-coarse entry is used on the interval, rather than a
  pointwise environment bound. The same normalized expected matrix
  must satisfy compact L1 dominance, rectangle Fubini integrability,
  a uniform outer-layer bound and the real-rate error estimate.

The root imports and all declaration/axiom audit entries are registered.
No successful Lean compilation of this batch has been established.
The full actual celdec, celshort, celwide, celall and qrate conclusions
remain open, in particular the protective probability, conditional
mixing, concrete regularization, actual spectral variance and insertion,
nested scale assembly and uniform complex envelope. The separate primal
celstr identity and the remaining qmom/common-law identifications are
not replaced by the dual-gradient comparison. The earlier O3 proof
scripts also remain subject to compiler verification. O1/O2 source files
and the pinned dependencies are unchanged.



**Single-scale contraction route (submitted, not certified).** See
[O3_SINGLE_SCALE_PROOF.md](O3_SINGLE_SCALE_PROOF.md) for the mathematical
argument. The exact adjoint pairing decomposition is applied to both
restricted fields at one partition level. In particular, it does not
identify the local adjoint flux with the restriction of the global flux.
This removes the multiscale telescoping and boundary-flux replacement from
the proof of contraction (the separate boundary estimates can remain useful
elsewhere).

- `O3PrimalGap.lean`: the primal difference-energy identity follows by
  applying the dual difference identity at the original and sign-reflected
  data, using the audited sign-reflection results and the parallelogram identity.
- `O3NormalizedFluxExpectation.lean`: the actual normalized coarse-operator
  error and the good-event local flux second-moment estimate.
- `O3SingleScaleContraction.lean`: the exact local mean/centered splitting of
  the global adjoint pairing at one scale.
- `O3PolynomialCutoff.lean`: an explicit boundary-zero cutoff with normalized
  vertex mean one, upper bound four, and local gradient oscillation bounds.
  The cutoff need not have support a positive fraction of the side length
  away from the boundary for this proof.
- `O3CutoffEnergyComparison.lean`, `O3SingleScaleLocalized.lean` and
  `O3LocalizedExpectation.lean`: localization and comparison of expected
  energies at the same partition level. The error in the mathematical
  contraction argument is proportional to the ratio of the two side
  lengths, without a separate boundary-flux error.

The seven modules contain 60 public declarations registered for declaration
and axiom audit; registration is not a successful compiler or axiom check.
Exact rational consistency tests passed for 120 tiled fields and the
polynomial cutoff on sides 2 through 80. The namespace of the residual-energy
identity in `CellLocalEnergyMoments.lean` was corrected to
`FiniteCell.Response.Grid`. No manuscript, O1/O2 source, or pinned dependency
was changed.

**Still open:** compile and repair the new and earlier O3 declarations;
instantiate the nested a/m partitions and both Poincare estimates on the
actual fields, supply the actual integrability/stationarity hypotheses, and
finish the final expectation and scalar absorption in Lean. For the
short/wide comparisons and the scale induction, the actual protective-event
and conditional mixing estimates, the spectral variance and trial-field
insertion, and the uniform complex envelope and real-rate conclusions
remain to be established or imported from genuinely verified results.
The single-scale proof replaces the earlier telescoping approach for
contraction; it does not constitute a certified proof of all O3.

Needed:

1. instantiate the real primal and dual source/boundary pairs with correct sign,
   centred offset/gauge data and bounded local coefficients. The weaker
   boundary-compatible pair setting must not be strengthened silently;
2. derive and normalize the true recursion. Keep coefficient 128, predecessor
   energy, mixed lower-order terms and baseline/boundary residual. Prove
   admissible graph/cutoff bounds and admissible time/power choices;
3. establish genuine Moser/Sobolev exponent improvement for both adjoints, then
   integrate in changing fields. Semi-algebraic solitary bounds are not a full
   `L∞` or changing-cell iteration;
4. instantiate the audited fair four-block `celiso` theorem on the intended
   law with all its explicit symmetry/finiteness hypotheses; retain the common
   fair normalization and check any additional coarse integrability premises;
5. derive `celshort`, `celwide` and `celall`, including exact scale ladders,
   any remaining focal-slit effects and real error rates.

**Completion test:** one changing-cell field with actual source equations,
proved iteration form and the expected cell-matrix/error normalization.
A finite zero-border source example or constant-stream mean is not enough.

### O4 — Physical response and logarithmic moment gate

**Status:** decisive physical input, still open. Finite-mass comparisons,
Green–Kubo identities and closed-form scalar dyadic budgets are available, but
not the small-mass two-sided physical logarithm.

The exact response gate `SmallMassMassiveResponseLogBounds D C lam0` requires,
for every sufficiently small positive `lambda`, both-sided bounds on

```text
2 + Σ i : Axis, D.massiveResponse hλ (D.phi i)
```

of order `sqrt(log(1/lambda))`. A fixed finite-mass estimate or positive
periodic witness is not this gate.

Near-term tasks:

1. finish the actual weighted phase N4: three omitted-face L4 amplitudes,
   exact weights, conservative geometric tail bound and shared dyadic choice.
   The native L4 tail is bounded by twice the native scalar bound, so any
   additional constant must be derived (the expected squared fourfold loss
   follows if it is used in the same way) rather than copied;
2. connect that coefficient to the real changing-cell omitted-current/covariance
   consumer, avoiding `phaseCelmass2N2xi`/N4 as a renamed scalar no-op;
3. establish nonperiodic spectral mass/distribution identification and the
   actual cumulative spectral/original-cell comparisons;
4. complete `celiso/celshort/celwide/celall` and their normalized physical
   return. Check decaying defects, radius/source growth and both one-/two-sided
   bounds at the desired log scale;
5. obtain a convergent scale sum of genuine physical remainder bounds through
   the mass ladder, keeping nonlinear Schur/minimizer defects. For comparison,
   the existing bounded-ratio Schur variation budgets control certain weighted
   sums (`4‖V‖²` and trace budget 8) but are not unweighted regularity,
   monotonicity or a logarithmic limit;
6. feed the response into the existing full-plane scaled or ordinary transfer.
   Do not put `SmallMassMassiveResponseLogBounds` into the external bundle as
   if the cited papers supplied it.

**Completion test:** proved response and a genuine convergent small-mass series
with the actual physical source and all cell statistics visible, at every
lambda in an interval, not only along an uncontrolled subsequence.

### O5 — Common continuous-natural covariation and convergence

**Status:** fixed-time projected compensation and grid identities are proved;
predictability/regularity/local BV and normalized convergence are still open.

For each coordinate pair, a true `CorrectedPredictableCovariationCondition`
needs

- pointwise-in-time integrability;
- strong predictability for the actual joint corrected-natural filtration;
- local bounded variation and a common càdlàg representative;
- initial value zero;
- a martingale for the actual product minus that same B.

Near-term tasks:

1. test actual diagonal `O_ii` increment signs and projected-B monotonicity,
   including current/holding contributions. Derive any local variation only
   from the real increasing representation, not by declaring one exists;
2. construct one common predictable/càdlàg representation or counterpart, and
   explain precisely how enlarged prefix and null-visibility information is
   obtained on the intended observation filtration. A separately selected
   `condExp` version at every fixed t does not meet this obligation;
3. prove the product-B martingale under its common representative without
   erasing current/unfinished residuals, and verify that its finite-grid
   identification coincides with the accumulated actual conditional occupation;
4. prove local moment/integrability conditions and normalized bracket error
   convergence, for all coordinate pairs, by the actual polarization/current
   algebra. Sums must be summable when required by `qbrsum`, not just converge
   under an arbitrarily supplied name;
5. use continuous B, if established, for `WhittContinuousBracketJump`, keeping
   the filtration, acceleration and ordinary-versus-augmented path data
   unchanged. Another mathematically valid covariance formula is not this
   covariation object.

**Completion test:** one B satisfying every covariation clause and its actual
normalized deterministic limit `t` on diagonals and `0` off-diagonals.

### O6 — qerr, qcur, qjump and changing-cell scale statistics

**Status:** several conditional annealed and Tonelli jump/error mechanisms are
available. The actual changing-cell scale, summable statistics, quenched
selection and terminal moment control remain open.

Tasks:

1. derive truncated current/drift error probabilities using the real
   forward/backward decomposition, with genuinely applicable bounded-jump or
   bracket assumptions, Freedman where permitted and explicit summability;
2. establish full corrected fourth-jump series estimates with the native
   `r_n²/T_n * sbar_n⁶` or exact corresponding physical normalization. Preserve
   all sparse/dry change times and the eventual-dyadic subsequence;
3. prove actual qsph/qh tail and changing-cell dominant potential moments rather
   than substituting a bounded-observable polynomial or finite-band
   counterexample;
4. derive size/control of remaining finite-time bracket/current residue from
   the same `celiso` and normalized coefficient recurrence. Different consumers
   of these cell statistics are not interchangeable;
5. pass annealed summability to a single AE quenched family covering all required
   dyadic shifts and times. If terminal UI is used rather than direct $L^2$
   residual removal, a bounded-observable or raw-count majorant cannot supply it.

**Completion test:** explicit per-index bounds with quantitative summability or
vanishing normalized limits at the physical scale, including all quenched/null
selection and source/exponent requirements.

### O7 — Whitt-internal tightness, optional Aldous alternative and J1 corrector conversion

**Status:** actual path measurability, knot representation and bounded-horizon
stopped/optional bounds exist. Whitt's own tightness argument, growing-
corrector maxima and its actual application inputs are not established.
On a cited Whitt 2.1(ii) route, tightness is proved inside the theorem from
local-martingale, bracket-jump, process-jump and covariation hypotheses; no
extra raw tightness field belongs in the application type. A native Whitt
re-proof or independent Aldous route instead needs the tightness proof below.

Needed:

1. normalized small-lag control for all required spatial/continuous stopping
   families at the actual scale. Complete versus unfinished clocks and future
   dependence must be treated explicitly;
2. a maximal continuous-path or directed-grid second/fourth-moment estimate
   that supports the whole time interval, not only finite stopping families or
   a terminal count upper bound;
3. a valid tightness criterion in the native J1 target space with a proved
   modulus and any necessary separability/compactness input;
4. a growing spatial-ball corrector maximum with correct cell/spatial-count
   normalization, and a real first-exit probability comparison. Existing exact
   raw-exit dictionary is not that probability;
5. endpoint/collision continuity and actual corrected-minus-raw J1 removal,
   under the physical growth rate and throughout every bounded horizon, rather
   than only at a fixed finite observation time.

**Completion test:** normalized stop time estimate tending to zero uniformly,
or a rigorous corrector-localization/tightness statement for the actual path
family. Finite-grid moments and weak envelope rates alone are not enough.

### O8 — Whitt, quenched/annealed QIP and exact covariance

**Status:** the conditional Whitt application schema and strong-measurability
transport exist. Its square-ice hypotheses are not yet established.

Use the existing `tendstoInDistribution_normalizedAcceleratedCorrectedBoundedPath_of_whitt`
with the same standard planar Brownian model, acceleration, U/H/T/a, N, B and
start as intended by the paper. It needs:

1. zero-initial and càdlàg normalized accelerated paths;
2. actual coordinate-martingale conditional local moments;
3. O5's complete predictable covariation and bracket limit, with a single B;
4. bracket-jump and process-jump bounds from O5/O6;
5. Whitt's own tightness proof if formalized natively, or actual tightness if
   using the alternative native martingale-FCLT/Aldous route; the cited
   `..._of_whitt` theorem has no additional raw tightness premise;
6. an adapter for the real augmented occupied-time compensator, not merely a
   deterministic `H n : ℝ → WithLp 2 (ℝ × ℝ)`, together with corrector-
   localization and completion in distribution on every bounded horizon to
   the specified planar Brownian law, with actual J1 machinery rather than
   an aliased expectation/covariance relation.

After quenched convergence, use `annealedLocalJ1Convergence_of_ae_quenched`
and actual path strong measurability. The removed old `hpath` obstruction
must not be reintroduced without necessity.

For covariance, prefer the paper's direct terminal $L^2$ residual removal:
prove corrected axis and $e_1+e_2$ moments and a vanishing normalized residual,
then generalize `normalizedIdentityCovariance_of_corrected_polarized_L2` (or
the full-product version `normalizedIdentityCovariance_of_corrected_L2`) from
its fixed bounded observable to the actual changing augmented corrector family.
Terminal-product UI is an optional alternative through
`normalizedIdentityCovariance_of_terminal_product_sq_bounds`, not an extra
premise of the direct proof. Raw Poisson count majorants diverge at the
physical scale and serve neither route. `NormalizedIdentityCovariance` is an
independent condition of QIP, not a substitute for it.

**Completion test:** the exact three-part quenched-J1/annealed-J1/identity
covariance theorem for the actual D and its physical slowly varying `sbar`,
without having qip as a premise or relabelling it in a structure.

### O9 — Exact main moment statement

**Status:** deterministic reductions are available; the physical small-mass
gate and source identification remain open. QIP and moment assembly are not
implicitly interchangeable.

Required:

1. use the actual `fullPlaneAnnealedSecondMoment D start`, matching normalized
   height and actual scale, not a raw clock-count upper bound;
2. identify the same plane model for `FullPlaneLaplaceGreenKuboIdentity`, all
   mass/complex/real factors and the source spectral measure;
3. supply both-sided `SmallMassMassiveResponseLogBounds` (or the proven scaled
   equivalent) with a single `C > 1` and `lam0 ∈ (0,1/2]` under the exact
   local definition;
4. prove needed moment finite-boundedness and time-integrability, then apply
   the deterministic Tauberian half-sums exactly, tracking positivity and rough
   a-priori bounds;
5. combine separate constants through `mainMomentStatement_of_separate_constants`
   and the current native response bridge. Keep eventual-time positivity,
   `C⁻¹*t*sqrt(log t)` below and `C*t*sqrt(log t)` above, not a type mismatch
   hidden in handmade scalar scaling.

Scalar Tauberian clients are useful only for constants. They do not prove the
probabilistic logarithm that services the actual moment statement.

## 5. External input package: what still must be checked explicitly

Use named propositions corresponding to source statements for any
explicit cited hypotheses, whether supplied individually or in
`CitedExternalInputs D sbar`. Prove the required applications in the
manuscript. Its `qip`, `MainMomentStatement`, tightness inputs,
normalized bracket and jump estimates, and physical response remain
native obligations.

- **E1, DKKLM Theorem 2.2 and associated limit/marginal bridge:** preserve
  the raw arbitrary-rectangle convergence separately from the ordered
  $\lim_L\lim_M$ balanced-cylinder statement and the full positive-even square
  `balancedProbability` limit. Fixed-$L$ slice floors yield accelerated
  diagonals only. A DLR-uniqueness alternative still has to construct the
  full infinite-volume DLR property and ergodic-decomposition input.
- **E2, DCHLRR Theorem 1.1 on both-zero-winding tori:** uniform logarithmic
  height moments must be transferred along a full `zeroWindingProbability`
  limit to the same E1 law, or proved separately on that law. Bounded local
  observables alone do not identify balanced/raw and both-zero-winding
  marginals. The log-algebra conversion tools do not discharge the analytic
  theorem or this same-law bridge.
- **Corrected E3 and actual geometry:** use `CoherentE3Input`; legacy
  `E3PhysicalComponentSignInput` is refuted on a nonzero charged torus client.
  Fixed-torus native-flip invariance is false in general. Restricted flat-
  family limiting results are useful only on their proved positive sectors.
- **One simultaneous AE event:** intersect actual component finiteness,
  conditional coherent signs, parent/external geometry, literal arm/crossing
  counters and their native radius/count comparisons on one `E.model`. Do not
  confuse a tail-record field with construction of its geometric interface.
- **Bounded-local colour versus separated-region coupling:** the anchored-
  colouring law identification and full nested-region coupling/exterior
  independence remain open. Bernoullicity and finite resampling factorizations
  do not furnish these inputs.
- **E3/E4/E5, DKKLM conditional signs, parent geometry, crossing/arm/circuit
  radius results:** exact bounded component and conditioning fields, pinned
  marginals, parent nesting, buffer/remote-conditioning hypotheses, exponent
  format and positive denominators. Not an arbitrary unconditional sign model.
- **E6, Ray–Spinka proper-colouring law and separated-region coupling:**
  genuine exploration, successive separated splices, common-interior coupling,
  two-step rates and limiting local-mixing power. Finite diamond computations
  are not the infinite nested coupling.
- **E7, discrete Mikhlin plus CCW:** exact measure-preserving augmented action,
  symbol order and strengthened conditions, with raw/phase LP norm transport.
  A one-dimensional toy example or Gaussian kernel is not a model-level transfer.
- **E8, standard arguments used by the paper:** conditional Khintchine (the
  verified native result is already available), appropriate Moser iteration,
  Wu forward/backward decomposition, bounded-jump Freedman and Whitt 2.1(ii).
  Whitt does not provide its actual bracket/jump/tightness inputs.

For every retained field, document the original theorem, hypotheses, native
counterpart, actual consumers and unfinished construction. A citation or a
scope record is not a Lean proof of the input.

## 6. Immediate implementation targets

The active next directions, which are not being claimed as completed, are:

1. realize one coherent intended model with common hfinite/sign/geometry,
   radius/crossing data and the normalized cumulative/current dictionary;
2. derive actual changing-cell error estimates with explicit mixed-scale terms
   and their proper hfinite/source/spectral inputs, aiming at small-mass
   response rather than more fixed-cell identities;
3. bound absolute band/omitted-tail and glued current/seam/transverse statistics,
   then join them to the normalized changing-cell and spectral response;
4. extend finite compensator and capped-lag identities to common natural-time
   predictive brackets and the Whitt/FCLT/jump/localization obligations;
5. use the existing Tauberian and QIP interfaces for the true physical scale,
   normalized covariance and final MainMomentStatement / thm:main.


Subsequent high-value targets, in dependency order:

5. intended E1/raw torus and exact diagonal convergence, with positive sector
   mass and DLR/limit transport at the same law;
6. generalized radius/parent and changing-cell statistical dictionaries,
   leading to `celshort/celwide/celall` and physical-scale decay of the defect;
7. nonperiodic source/spectral/cumulative comparisons and the actual physical
   small-mass response;
8. normalized qerr/qbrsum/qjump with a common physical normalization, and its
   interaction with the projected compensator;
9. the actual occupied-compensator/Whitt adapter, growing-corrector maximum
   with the $n$-then-$L$ escape localization, and direct terminal-$L^2$
   covariance generalization (UI only if the alternative route is chosen);
10. faithful singular phase approximants and multiplier transference, choosing
    specifically a route not refuted by the raw summable-norm obstruction.

Whenever a target proves too strong as encoded, retain a checked obstruction
and identify the precise extra geometric/statistical input. Do not weaken the
paper's normalization, replace a finite field with an auxiliary i.i.d. model,
or merely move the desired conclusion into a new hypothesis.

## 7. Acceptance, integration and reading rules

### Review of a member/result

- Read the complete argument and theorem statements, then its actual clients.
  Check carriers, quantifier order, witness sharing, signs, zero/default and
  AE contexts, cell conventions, physical normalization and which hypotheses
  remain external.
- Rerun `reproduce.sh` from the original package: clean source/client build,
  canonical full-`@` declarations, direct and current-root compatibility,
  all relevant `#print axioms` and genuine nonempty numerical or real-object
  clients. A tool's returning running state or a board registration is not proof.
- Accept only standard logical axioms: `propext`, `Classical.choice`,
  `Quot.sound`. No `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`,
  `opaque`, `constant` or `proof_wanted`. An axiom report does not repair an
  unelaborating module or establish source fidelity.
- Preserve negative results and unverified input boundaries. No acceptance
  should silently extend the scope from restricted sector to entire model,
  finite to asymptotic, scalar to phase, fixed time to common process, or
  mathematical input to computed conclusion.

### Root integration

1. Rewrite bare imports to canonical `SquareIce.*` names. Remove any root
  umbrella import from a source/client before adding that client to the root
  umbrella: otherwise root self-import obscures the dependency graph. Keep
  such imports only in private aggregate replay files.
2. Avoid overwriting a module or duplicating named instances. Use private
  helpers where practical. Add one independent audit in `tests/square_ice/`,
  register it once in `scripts/verify_square_ice_additions.py`, and retain
  original `SOLUTION.md`, reproduction source and manifest hashes.
3. Run the complete build and registry:

   ```bash
   export TMPDIR="$PWD/.scratch/tmp"
   python3 scripts/build_square_ice.py --incremental
   python3 scripts/verify_square_ice_additions.py --jobs 2
   ```

   Read actual exit codes and diagnostics; empty output alone is not success.
   Keep failed logs and identify fixes. An intermediate passing count must not
   be reported after a later integration failed.
4. Use only Lean 4.33.1 and pinned Mathlib
   `0df444a360eaa60ab8c11dca51a86af692955474`. Do not upgrade or use foreign
   OLEans. Every cached build is labelled cache-assisted, never from-empty.
5. For ported public source, record repository, immutable 40-character commit,
  exact source path, license and source/toolchain compatibility. Read the proof body and
  retain its hypotheses. For mathematical sources, inspect the original
  statement in the manuscript rather than introducing its label as an axiom.

### Start here

Read the current integration records listed above, then the declarations
named in this file and their actual clients in `SquareIce/` and
`SquareIce/Probability/`. The newest supplied manuscript is `paper/main.tex`,
byte-identical to the supplied `main-6.tex`; consult it before
claiming a native theorem covers the paper. Sections 4 and 6 contain substantive
changes, audited in [PAPER_SOURCE_MAIN6.md](PAPER_SOURCE_MAIN6.md). The older
`main-5.tex`, `main-4.tex` and `main.tex` are retained for comparison. In
particular, do not rely on the old file's absent `qresp` label.
For the next bounded task assigned to another agent, see also
[HANDOFF_ONE_HOUR.md](HANDOFF_ONE_HOUR.md). Use
`PUBLIC_REUSE_PLAYBOOK.md` only for previously reviewed source mechanisms; a
search result or repository completion label is never proof that its native
premises are available here.
