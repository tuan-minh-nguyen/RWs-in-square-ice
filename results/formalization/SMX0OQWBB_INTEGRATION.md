# Integration of `smx0oqwbb`: correlated residual, scale and covariation mechanisms

## Status and scope

This wave contains eight coordinator-reviewed packages with **163 declarations**.
Individual member reproductions were rerun. The packages strengthen the
conditional corrector/occupation infrastructure and construct a null-completed
covariation, but they do not establish the complete intended realization,
changing-cell statistics, physical-response asymptotics or QIP.

| Package | Declarations | Exact content |
|---|---:|---|
| `PhysicalFairScaleConvergence` | 1 | Logarithmic error rates and convergence of the dyadic physical normalization ratio from exact `qident`/`qadd` and logarithmic scale bounds. |
| `CumulativeChangingCellGauge` | 11 | Actual two-cutoff cumulative cell data on the native finite-component constant-cell event and the fully polarized real shear. |
| `TiledCorrectorQbrsumDivergenceTerminalIntegrability` | 8 | Joint terminal-current measurability, finite field bounds and square integrability on the original augmented changing path. |
| `RealizedClockRandomCountOccupation` | 23 | Spatial and unfinished random-count terms, exact Poisson fourth-moment budgets and combined probability tails. |
| `NativeFlatFamilyGoodSeedsFlip` | 9 | Restricted native-flip invariance on flat-family and marked-flat-family sectors, with cluster/full-sequence hypotheses explicit. |
| `CumulativeFairBaseCorrector` | 49 | Finite-cell corrector equation on the true augmented carrier, its joint `L²` form and actual marginalized base residual identity. |
| `CorrectedNaturalNullCompletedCovariation` | 35 | Explicit AE-completed law/filtrations, conditional-expectation/martingale transport and projected normalized real covariation. |
| `CumulativeFairOmittedDual` | 27 | Actual phase-mean cutoff, fair marginal `L⁴` estimates, omitted three-face/datum-forcing coefficients and the dual operator bound. |

Every new declaration has a recorded full-`@` signature and individual
axiom report. Counts below are machine-verified after integration, not claims
of paper completion by number of auxiliary results.

## 1. From pointwise scale transport to an actual convergence theorem

The earlier transport comparison only bounds
`|s/√V−1|` by `(C0+C*s^(7/4)+Cadd(1+log2))/V`. The new result supplies the
missing denominator/error-growth step. Let `r_n=sqrt(2^n)` and
`ell_n=log r_n`. Given exact `qadd`, exact
`|sCell_n²−V(m_n)|≤C0+C*sCell_n^(7/4)`, `1≤sCell_n`, ordered
`2≤r_n≤m_n≤2r_n`, and eventual

$$sCell_n^2\le Cupper\,ell_n,
\qquad c\,\ell_n\le V(r_n),$$

positivity of `V(r_n)` follows since `ell_n→∞`. Using nonnegative `sCell`,

$$sCell_n^{7/4}=(sCell_n^2)^{7/8}
 \le Cupper^{7/8}ell_n^{7/8},$$

with real powers throughout. The exact pointwise estimate consequently yields

$$|\rho_n-1|
 \le {C0+Cadd(1+\log2)\over c}\ell_n^{-1}
 +{C\,Cupper^{7/8}\over c}\ell_n^{-1/8},$$

where `ρ = paperDyadicNormalizationRatio sCell (transverseEnergyAmplitude V)`.
Both right-hand terms tend to zero, so `Tendsto ρ atTop (𝓝 1)`. No qtnorm or
vanishing-error hypothesis is introduced. `qident`, `qadd`, the ordered radii
and both logarithmic scale comparisons remain explicit inputs. The theorem
does not construct the nonperiodic energy, prove qsize, treat arbitrary
non-dyadic radii, or infer changing-cell statistics.

## 2. Actual changing-cutoff cell gauge

On one fixed phase, offset, cell and anchor, the event
`CumulativeCellConstantBetween` requires every added dyadic level between
`M+1` and `N` to satisfy the actual shell/component-potential equality at all
cell faces and at the anchor. Finite-intersection measurability is proved. It
is not packaged as a positive-probability or small-tail statement.

`cumulativeBandValue_eq_sum` then identifies exactly the interval of new
levels. On this event, the actual new cumulative phase cell data equals old
data plus one signed interval-anchor constant. The standard exact
`cellCoarse_add_const_quadratic` applies on the same `U`, `θ`, `x`, `σ`, `ν`
and physical ω. If `c` is that constant and `J = potentialShearDatum P`, the
code proves `shearDatum c P = P-c•J`, and the symmetric coarse operator gives

$$Q_N(P)=Q_M(P)-2c\,\langle J,A_MP\rangle+c^2\langle J,A_MJ\rangle.$$

Coarse-operator symmetry joins both mixed terms; no signed or nonlinear term
is omitted. This is a genuine two-cutoff geometric ingredient. It does not show
positive probability of the event, centred conditional signs or independence
from the old cutoff, cancellation of the linear term, moment smallness,
normalization stability or `celiso/celshort/celwide/celmass2`.

## 3. Actual base corrector, matching residual and dual estimate

### Marginalized finite-cell corrector

`CumulativeFairBaseCorrector` first establishes the tile identity from actual
full minimizing fields: the physical `fullStreamData` divergence and the
solenoidal-flux divergence cancel in the finite-cell residual equation. The
minimizing divergence equals the direct gradient divergence, leaving

$$m\,u+\nu\,\nabla^*{\nabla}u+\nabla^*(\text{cutoff stream})
 = m\,u+\nu\,\nabla^*R.$$

The literal full minimizing field is not replaced by a whole-field
`FiniteRangeFaceField`, and the constant datum remains included. Bounded joint
`L²` representatives of `fullStreamData` are constructed explicitly; a
phase-dependent product is not substituted for a product of marginals.
Dot-gradient/residual and phase/offset translations are preserved.

`fairJointBackwardDivergence` is transported to base `forwardDivergence` by
`fairEnvironmentMarginal_backwardDivergence`, using exact covariance and
adjoint translation. Marginalizing yields the required
`D.scaledStreamResidual` equation at arbitrary `m` and at `2*lambda` with

$$w=\texttt{fullStream}(\texttt{fairTiledTrial})+\texttt{fullForcing}(\xi)
 -\texttt{marginal cutoff stream divergence}.$$

The cumulative specialization uses the original `cumulativeFairTrial`, its two
fair residual vectors and its fair aligned datum. This discharges the actual
`hdecomp` carrier obligation. It does not assert coercivity or a response
bound without the remaining statistical inputs.

### Omitted-residual dual operator estimate

`CumulativeFairOmittedDual` represents `fairEnvironmentMarginal` by phase
integration followed by offset integration, by adjoint set integrals/Fubini.
It constructs `fairMarginalTrialL4` and proves its `fourToTwo` image is exactly
`fairTiledTrial`. Fourth-power Jensen on the two probability fibres and Fubini
give the sharp squared-`L⁴` comparison

$$\|\texttt{fairMarginalTrialL4}\|^2
 \le \|\texttt{augmentedTiledPotentialL4}\|^2,$$

with no section-selection factor or independence argument. The cutoff face is
the actual phase mean of `G` at the origin; its measurable bound derives from
`G.bound`, and uniform-phase reindexing proves checkerboard covariance.

The module then applies the established strong three-face operator estimate to
that cutoff and trial. If `N4 = omittedStreamFaceNorm(fairCutoffFace)` and
`N2` is the exact axis-forcing coefficient involving both `|ξ₀+ξ₁|` and
`|ξ₀−ξ₁|`, the conclusion at mass `2*lambda` is precisely

$$4\,\operatorname{scaledStreamDualEnergy}(w)
 \le 8\frac{(4\sqrt2\,N4\,\|u_4\|)^2}{\nu}
   +8(2\lambda)^{-1}N2^2.$$

Here `w = fairOmittedResidual` and `u₄ = augmentedTiledPotentialL4`. Its
operator form expands it as full stream minus cutoff stream, plus full forcing
minus cutoff forcing, rather than as an unspecified scalar. The residual's N4
and N2 are not proved small, and no identification with an arbitrary `w` is
made. In particular, the matching residual in a call of
`two_scaled_hMinusEnergy_cumulativeFairTrial_le_commonScale` must be shown to
be exactly this omitted residual. **The new two operator identities do not
silently assemble that final common-scale response estimate.**

## 4. Null-completed covariation, not a predictable bracket

The bad-clock element was a nonempty proper set of measure zero, while
coordinate and joint corrected-natural pasts are both bottom at time zero.
The literal all-time `hnull` was therefore unsatisfiable. The new
`completedSpace` is explicitly `eventuallyMeasurableSpace` of the AE filter,
and `completedMeasure` is the native measure completion. Identity is measurable
to the old ambient space and `completed_map_id` restores the original measure:
no new trajectory or probability model is introduced.

For an event of completed natural past, one has an old-past representative
agreeing almost everywhere. This makes the set-integral characterization of
conditional expectations transportable. The construction proves preservation
of integrability, set integrals, conditional expectations, strong adaptedness,
martingales and existing stopping times, using their original hypotheses.
Every original null set is visible in both completed coordinate and joint
bottom pasts, including the published bad-clock fibre, while good clocks retain
full measure. No filtration right-continuity or arbitrary new time class is
assumed.

Let `B_ij` be the existing projected Hermitian occupation. Conditional
expectation under the completed joint past has exactly its old projected
version. The new covariation is

$$C^a_{ij}=\tfrac12\left(
\operatorname{normalizedRealPartMap}a(B_{ij})
+\operatorname{normalizedRealPartMap}a(B_{ji})\right).$$

It is symmetric, strongly adapted, pointwise integrable and zero initially.
When real corrected coordinates satisfy the established `hreal`, the normalized
real product minus `C^a` is a martingale under the completed joint law. The
actual fixed-cutoff tiled-cell specialization derives `hreal` from its real
potential and needs neither prefix reconstruction nor `hnull`. One common
full-measure event also carries cadlag completed/holding residual
representatives and exact product decompositions for all ordered axes.

**`C^a` is projected covariation, not the literal occupation.** No common
continuous/predictable path, local BV, literal-occupation adaptedness, new
arbitrary stopping-time version, bracket limit, qbrsum/tightness/FCLT/J1 or
QIP is supplied. These regularity and limit questions remain separate.

## 5. Current integrability and random-count occupation

The current-current package proves joint measurability of the arrow-weighted
current density from the four actual backward/forward bonds and the ice arrow±1
rule. Its terminal holding-sum expression is jointly measurable for arbitrary
real horizons: natural-count strata are used for the completed holdings, with
the unfinished interval and literal count/completion of holding-start preserved.
The actual set-integral norm bound is
`‖I_T‖ ≤ B*max T 0`, which supplies square integrability under any finite path
measure and `∫I_T² ≤ (B*max T 0)²`. That is a quadratic horizon bound only.
The dyadic specialization discharges exactly `hInt`; it does not establish
`hcur = C*T*r_n²*s_n⁸`, scalar series, normalization or `qbrsum`.

The random-count package defines the realized spatial compensator and
unfinished term from `realizedCount T`. It also prefixes measurable random
natural-index evaluation through countable unions. Pathwise estimates are
completed by time-subordination facts: for a nonexplosive clock, holding start
is nonnegative and at most the actual time, so elapsed current holding time is
between zero and `T` on both good and fallback fibres.

For bounded measurable `Φ`, spatial compensation gives

$$\mathbb E S_T^4
 \le {B^4\over16}\left((2T)^4+6(2T)^3+7(2T)^2+2T\right),
\qquad \mathbb E R_T^4\le(TB)^4.$$

The first right side is the exact fourth moment of the original rate-two
Poisson count, not a power of its mean. The second is from the unfinished
current holding interval. Markov tails follow on the actual independent
quenched law. The combined `S_T+R_T` event is handled by two `x/2` subevents
and a direct union bound, so no independence of shared prefix/current state is
imported. These are not estimates for the distinct completed-clock fluctuation
of `tiledClockCompensated`, a deterministic-count cap for it, `qgood` exponents
or common high-probability normalized bracket.

## 6. Restricted native flips and the escape obstruction kept fixed

An earlier result proved that flat-star periodic lifts always escape a native
flip, so positive limiting flat-star mass precludes vanishing native escape.
The new package follows the alternative sector route rather than invoking
vanishing escape. The original weak-cluster
`map_nativeFlip_flatFamily_of_zeroWinding_cluster` maps the actual flat-family
subtype under the literal full-plane `boundedComponentFlip` to the cluster
restriction on the same sector.

Subtype map/comap restriction identifies this with
`MeasurePreserving` of the native flip from `π.restrict(FlatFamilyEvent seeds)`
to itself. Exact `GoodSeeds` selected-field invariance upgrades it to
`GoodSeeds s ∩ FlatFamilyEvent seeds`. On that restricted sector, for every
measurable `C`, original and flipped-preimage real measures are equal. The
full zero-winding limit sequence is a separate assumption; arbitrary cluster
navigation is not promoted to a particular intended law. Finiteness at the
launched flat seed is separately provided by `flatStar_finiteComponent`, not
confused with `GoodSeeds s` at all its marks.

This does not assert positivity or nonemptiness of the sector, and zero mass is
included. Nor is it a global `MeasurePreserving`, restricted-DLR or fair-sign
theorem off those expressly flat families. A complete intended realization is
not inferred from an arbitrary weak cluster.

## 7. Exact retained gaps and next obligations

The current package establishes no coherent DLR law, no actual `qident`, N4/N2
or changing-cell statistics, no full common-scale response, no common-square
`massiveResponse`/`fullMassiveResponse` asymptotic, no normalized predictable
bracket limit, no tightness/FCLT/J1, and no `qip`, `MainMomentStatement` or
`thm:main`.

The next work must match the omitted stream+forcing object used in the common
residual client exactly, then develop its infinite omitted-series convergence
and radius/statistical bounds. The changing-cutoff gauge requires its true
conditional sign covariance, protective tail and moment inputs. Current
moments need the genuine forward/backward `qcur` estimate, and the completed
covariation needs a regular/path-version and deterministic normalization limit
before any L¹-bracket conclusion can be used. Fixed-cell and fixed-number-of-
time formulae, however detailed, are not promoted to those assembly results.

The gate remains authoritative for canonical integration. Logical-assumption
hygiene and compiler success prove neither external source premises nor global
main-paper completion.

## Completed canonical verification

The completed canonical check verified **1,591 local Lean source files** and
**1001 registered audits**, reporting **25,924 permitted nonempty axiom groups**
and **373 axiom-free reports**. The 163 new declarations have registered
full-`@` signature and individual axiom coverage. Only `propext`,
`Classical.choice` and `Quot.sound` occur in the audited declarations. No Lean
warning or error was reported. Eight new library modules and the umbrella were
elaborated against the verified cache; the other modules reused it.
The dependency-aware build and serial registry took **2,342 seconds in total**,
cache-assisted and not from empty.

Frozen source, configuration and registered-audit hashes were identical before
and after the registry, with digest
```text
ce502c693599007501ec2061132c007ba529db796f960337c4e7c609e3edf665
```
The exact records are `results/formalization/BUILD_1591_dependency_aware.log`,
`results/formalization/verification/run-1591.log`,
`results/formalization/verification/final-1591-gate.json`, and
`results/formalization/verification/source-1591-scan.txt`. The build and
registry SHA-256 values are
```text
5025e7f5706dcb317497cc5588ba6b292010f91079193583852c9df0edd84df5  BUILD_1591_dependency_aware.log
c5fd07d5827e007d43a9ce241b9df915186d2533155c202cf656837ee689c46c  verification/run-1591.log
```
This checkpoint is evidence for the bounded declarations above. It does not
establish any retained sourced statistical input or the attached paper's main
theorem.

For publication hygiene, one trailing blank line was removed from the
49-declaration audit and trailing spaces were removed from two lines of the
build log. The audit replay reproduced its completed log byte-for-byte with all
49 allowed axiom reports unchanged. A nonfatal Lean `Try this` suggestion from
`linear_combination`/`ring` remains in the log, and a separate
`-DwarningAsError=true` recheck completed with exit status 0. These are
formatting-only changes; no statement or proof is modified. The revised digest
is `ce502c693599007501ec2061132c007ba529db796f960337c4e7c609e3edf665` and the revised build-log SHA-256 is `5025e7f5706dcb317497cc5588ba6b292010f91079193583852c9df0edd84df5`.
The original full gate's frozen-input comparison is retained separately.
