# Integration of `smx0s4rgd`: omitted tails, gauge limits and covariation versions

## Scope and review

Seven coordinator-reviewed packages, containing **83 declarations**, were accepted
from `smx0s4rgd`.  Each member's own reproduction was rerun successfully by the
coordinator.  The logs are `.scratch/review-smx0s4rgd/m{1,3,4,5,6,7,8}-replay.log`
(and `review-smx0s4rgd-m6-rerun.log`).  All declarations have individual full-`@`
signatures and axiom reports in the corresponding new audit files.  Only
`propext`, `Classical.choice` and `Quot.sound` were reported by the private
reproductions.

The accepted packages establish bounded mechanisms and two carefully scoped
obstructions.  They do **not** establish the complete intended realization,
changing-cell statistics, actual divergence-current `qcur`, physical small-mass
response, a normalized bracket limit, or `qip`, `MainMomentStatement` and
`thm:main`.  Acceptance was never based on a solved board or declaration count.

| Package | Declarations | Established content |
|---|---:|---|
| `CumulativeFairResponseComparison` | 6 | General full-minimizer defect and response comparison retaining both the trial skew energy and residual energy. |
| `TiledCorrectorQcurPersistenceObstruction` | 15 | A two-atom stationary/reversal-invariant, centred, bounded-arrow persistent occupation with exact quadratic terminal second moment. |
| `CumulativeChangingCellGaugeStatistics` | 14 | Reversal-invariant protective events, full interval measurement/oddness and exact protected cancellation against reversal-even statistics; exact mixed shear parity. |
| `CumulativeChangingCellMassiveIncrement` | 1 | Fixed-cutoff massive-primal comparison at two arbitrary cutoffs and two independently varying square-cell sizes. |
| `CorrectedNaturalCompletedRegularCovariation` | 6 | Completed-filtration literal occupation version, common continuous/local-BV/predictable real covariation and product compensation under reconstruction. |
| `CumulativeFairOmittedConvergence` | 33 | Fair phase-mean omitted coefficient identities, native-tail transfers and fixed-trial omitted forcing/stream/residual convergence. |
| `CorrectedNaturalCompletedProjectedBracket` | 8 | Projected conditional expectation and `t,t,2t` polarization, with literal bracket convergence explicitly requiring a probabilistic literal/projected defect. |

## 1. Response comparison with two retained error channels

For a dissipative/skew pair `P`, source `V`, positive mass `lambda` and trial
`u`, the full minimizer `x` satisfies the previously established exact residual
identity.  With the actual residual `R = P.minus lambda u - V` and trial skew
energy `T`, inverse-`H` parallelogram gives

$$g := P.\mathrm{responseMinimizerDefect}\;V \le 2\,T + 2\,R.$$

Consequently,
$$|2\,\mathrm{resolventQuadratic}\,V - 2\,a| \le 4\,T + 4\,R,$$
where `a` is `P.hMinusEnergy hlambda V`.  The proof uses nonnegativity of the
primal term and the real-scalar homogeneity of `hMinusEnergy`; it does not use
the withdrawn weighted-norm comparison.

On the actual cumulative-fair carrier, `hdecomp` is instantiated by
`cumulativeFairScaledStreamResidual_hdecomp_two_lambda`, preserving augmented
mass `2*lambda`.  The common-scale residual client then gives the explicit bound
`4*T + 2*K*(s*d + s⁻¹)` against twice the literal `D.driftXi` reversible source
energy.  Both `hw` and `T` remain inputs.  This is neither identification of the
actual residual with `fairOmittedResidual`, nor a bound on `T`, nor `celres` or a
small-mass asymptotic.

## 2. Two negative results kept distinct from the paper's targets

### Persistent occupation is not `qcur`

The balanced two-atom diagonal model is a genuine `StationaryModel`, is reversal
invariant, centres every arrow, has unit arrow norm bound and has exact spatial
covariance `if i=j then 1 else -1`.  Its deliberately persistent occupation has
zero mean and exact second moment `(max T 0)^2`.  No universal constant can put
that second moment below its displayed linear-horizon normalizer, even at
`m=1`.  Thus bounded density, centring and spatial correlation alone are not
sufficient for such a moment estimate.

The persistent observable is explicitly **not**
`tiledQuenchedDivergenceCurrentIntegral`.  This does not refute the actual tiled
current `qcur`, any intended ice model, QIP or the paper.  Actual
forward/time-reversed compensation, brackets, random count, unfinished holding
and prefix/offset correlations remain required.

### Global reversal is not added-sign conditioning

`CumulativeChangingCellGaugeStatistics` proves the complete protective event
is reversal invariant and the full `Finset.Ico (M+1) (N+1)` interval value is
reversal-odd.  Therefore, on a reversal-preserving measure,
$$\int 1_S\,g\,c\,d\mu=0$$
for every reversal-invariant set `S` and every reversal-even observable `g`.
The proof does not posit independent signs, positive event mass or extra
integrability hypotheses.  The old pure-potential diagonal response is a valid
even specialization, and the existing reversal-symmetric model is a client.

The old mixed flux/potential response is odd.  It follows that `-2*c*old_qp`,
including the exact potential-only `potentialShearDatum` cross term, is
reversal-even.  Hence global reversal does not cancel the actual mixed shear
term.  This is a parity obstruction, not a claim that the cross term is nonzero.
The remaining input is added-sign resampling which preserves geometry,
old-field signs/old mixed response and the protective event.  No changing-cell
contraction or tail estimate follows.

## 3. Two-cell massive-primal comparison

For independent `N₀,N₁` and positive, independently varying square side lengths,
the two actual cumulative normalized fields use their own fair aligned matrix,
scale, defect and offset law.  The theorem is exactly
$$
|(E_1-E_0)-(s_1-s_0)|
\le 4\lambda\nu^{-1}(N_{\mathrm{cell},0}^2s_0+N_{\mathrm{cell},1}^2s_1)
 + s_0\sqrt{d_0}+s_1\sqrt{d_1},
$$
with `nu>0`, `lambda>0`, unit `p`, original symmetries and `d₀,d₁≤1`.  The
proof applies the existing fixed-cutoff `celiso/celener` evaluations separately
and subtracts the common `s_i-v` terms. No identification is made between
the two offset spaces; native rectangle weights and half-boundary weights remain
inside the reused definitions. This scalar comparison does not establish
field convergence, contraction or changing-cell statistics.

## 4. Omitted coefficients and their fixed-trial limits

For each negative-`y`, negative-`x` and negative-diagonal face, the literal base
coefficient of `fairCutoffFace` is a conditional phase integral of the genuine
augmented omitted increment.  Jensen on the two-phase probability fibre,
Fubini and the existing native dictionaries retain the two-endpoint factor:
$$\|v_{N,e}\|_2\le2A_2(N),\qquad \|v_{N,e}\|_4\le2A_4(N).$$
Consequently,
$$\mathrm{fairOmittedN2}\le(2|\xi_0+\xi_1|+|\xi_0-\xi_1|)(2A_2),
\qquad \mathrm{fairOmittedN4}\le6A_4.$$
The native geometric majorants vanish under `10<beta` and `18<beta`
respectively, while retaining the original `ActualRadiusCircuitInterface` and
cumulative dictionary inputs.

Along actual `cumulativeAugmentedFaceField` cutoffs, these coefficient amplitudes,
the omitted forcing in `D.H`, the three base `L²/L⁴` coefficients and the fixed
trial's omitted stream/residual scaled dual energy all vanish.  The datum
forcing also converges to `fullForcing`.  These are genuine convergence results,
not a renamed finite-cutoff identity.

They do **not** prove
`fairActualMinusCutoffResidual = fairOmittedResidual`: the actual residual
marginalizes conditional phase/offset products, whereas the omitted residual
uses products of the relevant marginals.  The unfinished direction in the old
swarm explicitly identified this mismatch.  Nor do these results provide uniform
bounds for changing `fairMarginalTrialL4`, a common-scale response bound, a
stationary full-height representative or an independence/factorization claim.

## 5. Literal regular covariation after AE completion

On the completed joint corrected-natural past, the reconstructed mixed
occupation is measurable on the old prefix after lifting, while completion makes
its exceptional null event visible.  Therefore its conditional expectation
equals itself almost everywhere.  Combining this with the published completed
projection transport identifies projected and literal Hermitian occupation at
each fixed time under the original one-axis all-time reconstruction `R`, without
the impossible literal raw all-time `hnull` premise.

The resulting literal `normalizedRealCovariation` is integrable, completed-past
strongly predictable, continuous and locally bounded variation on every fibre,
initially zero and a fixed-time version of the projected real covariation.
`Martingale.congr` transports the actual normalized product compensation to
this same path.  The reality hypothesis `hreal` is retained exactly.

This is not an unconditional square-ice construction of `R`, not all-time
pointwise equality of conditional-expectation representatives, and not a
bracket limit, optional-sampling, tightness, J1 or QIP theorem.  It repairs the
completed version and regularity layer, not its remaining statistical limits.

## 6. Projected polarization and a kept probabilistic defect

For the projected symmetric real covariation, the diagonal sum is
`P00 + 2*P01 + P11`.  Exact polarization and pointwise symmetry convert three
almost-sure limits `t,t,2t` into every ordered projected axis-pair's identity
covariance distribution limit.  Independently, the completed conditional
expectation of literal real covariation equals the projected one, so their
expectations agree exactly.

Metric Slutsky transfers those projected limits to the literal covariation only
with an explicit `TendstoDistInMeasure` condition for the literal/projected
defect.  An identity of conditional expectations or expectations is not used as
if it implied closeness in probability.  `completed_map_id` then returns the
literal existing `CorrectedBracketConvergence` to the original law.

That defect and the three projected scalar limits remain explicit source
inputs in this package.  No normalized bracket limit, `qbrsum`, tightness,
FCLT/J1 or main theorem is inferred.

## Integration and canonical verification

Installation is from the published predecessor
`c3408089c69425bde2a473bde004b7e1413928e2`, after fetch/readback. The seven
byte-hashed reviewed source files and audits were added without overwriting
any canonical file. The umbrella and registry gained each import/name exactly
once. Frozen sources/configuration/audits were byte-identical before and after
the complete registry, with digest
`41865b36b9e672f996c60acbe1aa43c008d5c17e18633b21d8372352c483a849`.

The completed dependency-aware root build and serial registry verified
**1,598 local Lean sources** and **1,008 registered audits**, reporting
**26,007 permitted nonempty axiom groups** and **373 axiom-free reports**.
All 83 new declarations have individual full-`@` signature and axiom coverage;
only `propext`, `Classical.choice` and `Quot.sound` are printed. No Lean
warning or error occurred. The seven new modules and umbrella were elaborated
against the verified cache. Build plus registry took **2,540 seconds**,
cache-assisted and **not** from empty.

The exact records are `results/formalization/BUILD_1598_dependency_aware.log`,
`results/formalization/verification/run-1598.log`,
`results/formalization/verification/final-1598-gate.json`, and
`results/formalization/verification/source-1598-scan.txt`.
Their SHA-256 values are
```text
ea080fb8f2fa3755c9da76d93cbe75eddf5f86918e4db49cf35338363bf75693  BUILD_1598_dependency_aware.log
6335c90054ffeb4c079b9521c84dcd4490b5d33d53cbc4377b059d04811c9902  verification/run-1598.log
```

This checkpoint verifies the stated declarations only. It neither instantiates
the matching residual in the common-scale client nor supplies its changing-cell
statistics, physical response, projected bracket limits or main theorem.
