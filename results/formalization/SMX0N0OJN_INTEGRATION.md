# Integration of `smx0n0ojn`: base transport, scale comparisons and exact obstructions

## Status and scope

The eight coordinator-reviewed packages in this wave establish bounded
fragments and two exact interface obstructions. They do not prove the paper's
main theorem or its external statistical premises. A solved board label is not
used as mathematical evidence; each member's reproduction was rerun and the
umbrella gate is separately required.

| Package | Declarations | Mathematical scope |
|---|---:|---|
| `CumulativeFairBaseResponse` | 47 | Arrow-only fair conditional expectation, genuine `L²` potential/residual vectors, covariance and conditional base residual comparison. |
| `CumulativeFairPhaseScaleArithmetic` | 6 | Exact fair matrix/defect arithmetic, harmonic rather than arithmetic scale and actual aligned-response discrepancy. |
| `PhysicalSourceNonperiodicGapObstruction` | 8 | Exact fundamental physical nonzero eigenvalue, large-period small modes and absence of a uniform positive nonzero-mode cutoff. |
| `PhysicalFairScaleTransport` | 5 | Pointwise `qident + qadd` transport at nearby radii and on the actual fair matrix. |
| `TiledCorrectorQbrsumDivergenceProbability` | 12 | Literal divergence-current occupation and terminal annealed exceptional-probability summability under supplied second moments. |
| `NativeTorusEscapeFlatStarObstruction` | 4 | Flat periodic lifts always escape a native flip; vanishing escape forces zero limiting one-seed flat-star mass. |
| `CorrectedNaturalInitialNullObstruction` | 5 | A null nonempty proper bad-clock fibre is invisible to neither bottom initial filtration, refuting the literal all-time `hnull`. |
| `RealizedClockFourthOccupation` | 31 | Exact fourth moment of compensated rate-two holdings, quenched conditional transport, fourth-moment tails and exact real corrected-path bridge. |

The total is **118 new declarations**, all with registered full-`@` signatures
and individual axiom checks. The m6 package has 46 nonempty permitted axiom
groups and one axiom-free declaration; any further totals are computed from
the actual registry logs rather than guessed from declaration counts.

## 1. From fair augmented cells to the actual base Hilbert space

The arrow projection `((ω,σ),θ) ↦ ω` preserves the existing product
measure `(law D).prod (offsetLaw U)` onto `D.π`. Its `L²` inclusion is
isometric and its adjoint `fairEnvironmentMarginal` is the actual fair
conditional expectation. The marginal has operator norm at most one and is a
left inverse of that inclusion. Joint translation includes both the
checkerboard phase and subtraction of `offsetCast U z`; the induced unitary
represents inverse translation by `-z`, and adjoint commutation proves
covariance under the actual physical `D.translateL z`.

The direct augmented potential and both physical glued residual components
now have literal `L²` representatives on this carrier. Their squared norms
are exactly the original real second moments, with no factor from the complex
coercion. The marginalized base trial and residual vectors contract onto
those moments, and stationary covariance uses the actual potential translation
at its anchor, including the offset correction. There is no finite-range
whole-function replacement for the bounded augmented cumulative field.

For a base trial `u` and residuals `Z₀,Z₁`, the main theorem retains the
literal scaled-residual equation at augmented mass `2*lambda`:

```text
D.scaledStreamResidual (2*lambda) ν xi u =
  ((2*lambda : ℝ) : ℂ) • u + ((ν : ℂ) • D.forwardDivergence Z₀ Z₁ + w).
```

It then applies the already-proved actual forward-current estimate to
`Pν.hMinusEnergy (Pν.minus lambda u - D.driftXi xi)`, multiplying the result by
two and bounding the three contributions by

```text
4*lambda * ∫ augmentedTiledPotentialValue²
  + 8*nu * augmentedResidualCurrentSq
  + 4*scaledStreamDualEnergy w.
```

The cumulative specialization feeds these into the previously accepted full
fair residual budget **only after** the omitted dual premise `hw`, obtaining
`(4*(2*nu⁻¹)+8+4*C_nu(G)*B4+C2)*(s*d+s⁻¹)`. The present package supplies
neither `hdecomp` nor `hw`. Component finiteness, three symmetries,
`1 ≤ s`, `d ≤ 1`, the common scale `lambda*r²*s² = 1`, cell widths, unit datum
and N4/N2 also remain inputs. No absolute massive response, changing-cell
estimate, spectral gap, small-mass logarithm or main theorem is asserted.

## 2. Fair scale: average the matrix, then normalize

`fairPhaseMeanCellMatrix` is literally `(M₀+M₁)/2`. With `aσ=pp00(Mσ)` and
`bσ=qq00(Mσ)`,

$$d_f=\frac{d_0+d_1}{2}+\frac{(a_0-a_1)(b_1-b_0)}{2},
\qquad s_f=\frac{2s_0s_1}{s_0+s_1}.$$

Consequently the arithmetic-minus-harmonic discrepancy is
`(s₀-s₁)²/(2*(s₀+s₁))`. The actual paper normalization, checked against
`celiso`, also forms `b⁻¹` and `2(ab-1)` after averaging; this module keeps
that order. Two interface matrices with phase scales `1,2` and zero individual
defects produce fair scale `4/3` and defect `1/4`, not arithmetic averages
`3/2,0`. This is an interface countermodel, not a constructed square-ice law
or a proof that unequal phase scales occur in the intended model.

For the actual normalized cumulative field, the fair response at `(p,sf p)`
and each fixed-phase response at its own `(p,sσ p)` obey

$$R_f=\frac{R_0+R_1}{2}-\frac{(s_0-s_1)^2}{2(s_0+s_1)}.$$

The three data are not interchanged. Component finiteness and the three
measure symmetries are retained. This is not physical `qtnorm`,
changing-scale `celiso`, or a base-generator spectral identification.

At merely algebraic transport level, positive `s,v` with `u = sqrt v` and
`|s²-v| ≤ E` gives `|s/√v-1| ≤ E/v`, since
`|s-u|*(s+u)=|s²-v|`. Literal `qadd` increments for `2 ≤ r ≤ m ≤ 2r`,
endpoint cases included, supply separate `Cadd*(1+log 2)` errors on both
intervals. Inserting `|s²-V(m)| ≤ C0+C*s^(7/4)` and triangle gives the
corresponding estimates at `r` and `2r`; positivity at `2r` comes from the
nonnegative increment. The dyadic theorem first uses the proved exact identity
`sCell/sqrt V = paperDyadicNormalizationRatio`, and the actual fair-matrix
specialization retains the harmonic fair inverse flux. The `qident` estimate,
nonperiodic transverse-energy realization, positivity/interval inputs and
convergence of the displayed relative error are still required. It is **not**
a proof of qtnorm or qsize.

## 3. Actual divergence-current probability reduction

The changing trajectory uses
`currentDivergenceData (fun i => tiledArrowWeightedSquare ...)` on the realized
clock and its original outgoing choices. Completed holds and the unfinished
terminal hold are retained exactly. On `(ω,θ)`, the augmented clock/skeleton
kernel is exactly the established `independentQuenchedLaw ω start`, and the
cell grid offset is carried unchanged rather than resampled.

If a terminal second-moment integral `I_n²` is integrable and bounded by
`C*(2^n*m)*r_n²*s_n⁸`, Chebyshev at threshold `ε*T_n*s_n` yields

$$P(|I_n|/(T_ns_n)>\epsilon)
  \le (C*m/\epsilon^2)\,(r_n^2s_n^6/2^n).$$

Summability of that scalar sequence therefore gives summability of the
source-threshold exceptions. With the exact
`a_T² = T_n*sbar(sqrt(T_n))` formula,
`paperDyadicNormalizationRatio → 1` is eventually below two; a physical `ε`
exception is included in a source `ε/2` exception, then shifted by the finite
prefix. This is a terminal horizon bound. The `qcur` moment/integrability,
scalar series, changing-cell statistics and normalization remain inputs.
The forward/backward decomposition, running-supremum control, quenched
selection, centered-`d_r` contribution and full `qbrsum` are not proved.

## 4. Exact large-period nonzero frequencies

The exact physical Fourier symbol at fundamental `q=(1,0)` evaluates to
`1-cos(2*pi/n)`, with standard character `stdAddChar`; the other coordinate
contributes one. Its upper estimate is `2*pi²/n²`, and it is nonzero and
strictly positive at every period `n>1`. Archimedean choice at period `N+2`
thus produces nonzero frequencies with eigenvalue below any positive ε,
ruling out one positive cutoff uniformly below every nonzero frequency at
every period. `D.symmetricPart` on the corresponding projected mode has
exactly the corresponding negative eigenvalue.

The erased-zero low window therefore becomes nonempty at arbitrarily large
period for each positive lambda. **Window membership is not nonzero source
weight.** No nonperiodic spectral measure, source-resolvent lower bound,
three-halves estimate or changing-cell conclusion follows. Fixed-period zero-
mode extinction and its fixed-period positive cutoff are not contradicted;
only a uniform positive cutoff across all periods is excluded.

## 5. Two interface obstructions, not paper counterexamples

### Initial null visibility

The native independent quenched law has a nonempty proper null bad-clock fibre:
the all-zero gap sequence is bad and unit gaps are good, while the actual
independent probability of bad gaps is zero. At time zero
`correctedNaturalFiltration` and `jointCorrectedNaturalFiltration` are bottom,
whose only measurable sets are empty or universal. The fibre is consequently
not measurable in either, and the exact all-time `hnull` premises used by the
current corrected covariation interfaces are false for every axis, bounded
observable, environment and start. This is a refutation of those formal
inputs, not of the paper, every-fibre continuity/local-BV properties or the
probabilistic compensated identities. Any completed/enriched replacement must
re-establish adaptedness and the optional-time/common-AE arguments; none is
supplied here.

### Native flat-star escape

On a zero-winding periodic lift, a flat star flips only its centre, and
normalized height at that centre is `±1`. A translate by a nonzero period has
equal heights originally. If the flipped lift still belonged to the same
zero-winding range, the unchanged translate would force the centre to equal
both its original and negated value, a contradiction. Hence every flat-seed
periodic lift belongs to the literal native escape set. Normalized finite
averages give `flatFamily mass ≤ escape mass`. Along the actual common limit,
vanishing escape therefore forces the one-seed flat-star real mass to zero;
strictly positive limiting flat-star mass rules it out. Positivity is itself
an explicit premise, not constructed from any finite torus example or source
input. Positive sectors instead require periodized/orbit transport or another
restricted cylinder comparison; global flip invariance is not assumed.

## 6. Fourth-moment holding fluctuations on the actual path

For independent centred rate-two residual gaps `(g_k-1/2)` multiplied by
spatial weights `b_k`, the exact moment is

$$\mathbb E[S_s^4]
 = \frac{3}{16}(\sum b_k^2)^2+\frac38\sum b_k^4
 \le \frac{9}{16}(\sum b_k^2)^2.$$

This uses independence of clock coordinates—not Gaussian substitution or
bounded exponential jumps—and fourth Markov converts it to a strict/nonstrict
threshold-tail estimate as displayed in the signatures. The full outgoing
choice path may be arbitrary: after conditioning on it, the original gap law
is independent and Fubini integrates its formula over the genuine
`skeletonLaw`, preserving all spatial correlations. Bounded real Φ gives a
fixed-count `(N*B²)²` majorant; the corrected drift needs only
`BoundedObservable`, with `B=1+8F.bound` from the existing bound.

At arbitrary nonnegative time, occupied integration is exactly
`compensated completed holding + spatial compensator + unfinished holding`.
At `jumpTime n` the latter vanishes. For the actual real corrected process,
the continuous corrected path decomposes instead as

$$\Re X_T = M_{N(T)}
 -\operatorname{correctedRealClockCompensated}(N(T))
-\operatorname{Re}(\text{unfinished current drift}),$$

where the defect sign is from `(1/2-holding)`, and the literal count is not
replaced by `N`. The new compensated term controls only that clock
fluctuation. Deterministic/random-count subordination, changing-cell
`g/d` bounds and their observable scales, prefix-conditioned spatial
concentration, unfinished tails, optional running maxima, qgood tail and
normalized brackets remain open. It is not an annealed-mean-to-`qgood`
conversion or an assumption that all weights are independent.

## Explicit nonclaims and next work

None of these packages fabricates the intended coherent law, DLR/fair-sign
inputs or changing-cell statistics. No declaration proves the missing
`hdecomp/hw`, fair-to-transverse `qident` convergence, `qcur`, raw `g/d`
concentration, actual random-count running bound, nonperiodic spectral gap,
native/periodized flip invariance, corrected prefix reconstruction, a new
right version or usable enriched null visibility, tightness/FCLT/J1, physical
`SmallMassMassiveResponseLogBounds`, `qip`, `MainMomentStatement` or
`thm:main`.

The precise next obligations are the marginalized residual equation and its
omitted dual bound, actual transverse-energy identification and error
asymptotics, changing-cell statistics/contractive evolution, forward/backward
current moments, count/spatial/unfinished occupation control, source-specific
low-mode weights, a valid alternative to literal all-time `hnull`, and
periodized flip geometry. Fixed-cutoff progress and explicit obstructions are
not promoted beyond those statements.

## Completed canonical verification

The completed canonical check verified **1,583 local Lean source files** and
**993 registered audits**, reporting **25,761 permitted nonempty axiom groups**
and **373 axiom-free reports**. The 118 new declarations have registered
full-`@` signature and individual axiom coverage. Only `propext`,
`Classical.choice` and `Quot.sound` occur in the audited declarations. No Lean
warning or error was reported. Eight new library modules and the umbrella were
elaborated against the verified cache; the other modules reused it.
The dependency-aware build and serial registry took **2,383 seconds in total**,
cache-assisted and not from empty.

Frozen source, configuration and registered-audit hashes were identical before
and after the registry, with digest
```text
9d3e8eae09b69ee6581425b28eb085ce2121de5586b55dc3ccc00cd938cc6f4b
```
The exact records are `results/formalization/BUILD_1583_dependency_aware.log`,
`results/formalization/verification/run-1583.log`,
`results/formalization/verification/final-1583-gate.json`, and
`results/formalization/verification/source-1583-scan.txt`. The build and
registry SHA-256 values are
```text
e5c4338fccc70ad21c1cd295bceff9af7449bd495e7adc249949eb6eb3970e9c  BUILD_1583_dependency_aware.log
8c9c24582926385ffc130ad8b2dd39ae65e81e7399421134dbc1f7ad4b7643ec  verification/run-1583.log
```
This checkpoint is evidence for the bounded declarations above. It does not
establish any retained sourced statistical input or the attached paper's main
theorem.
