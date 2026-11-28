# `smwzp5srs`: physical càdlàg bridge, mixed band budgets, nonperiodic response windows and width-two transversals

## Scope

All four independently replayed submissions were bounded-accepted and are now
integrated as 14 library/client modules and four full-root audits. This covers
finite and conditional mechanisms on the actual square-ice carriers. It does
not prove the intended infinite-volume realization, changing-cell contraction,
small-mass logarithmic law, Whitt/FCLT or QIP, `MainMomentStatement`, or
`thm:main`.

## Literal physical next-choice coefficients and càdlàg assembly

`SquareIce.Probability.ObservedPhysicalCadlag` defines

```lean
observedNextChoiceValue ω F x =
  ((uniformizedObservable F).toFun (translate x ω)).re
```

and identifies it, on every original completed choice prefix, with the real
part of the `nextObservableSummand` integral under `nextChoiceKernel`. Its
measurable bound is the actual `F.bound`. The coefficient family is literally
unchanged by cutoff restriction and instantiates both the genuine finite
process and compensated-square martingales. Spatial choices retain the root
history-dependent kernel; no independence replacement is used.

On the common observed segment, the normalized joint profile is obtained by
applying the actual residual-arrival count to the full arrival-indexed process
and bracket. The bracket formula retains the rate-two factor `1/4` and the
amplitude square. The service clock marginal is exactly `rateTwoGapLaw`;
almost-sure positive and nonexploding arrivals follow from that marginal alone.
This gives an almost-everywhere càdlàg representation, zero initial profile,
nonnegative bracket, and exact arrival-endpoint recovery of the original finite
profile.

The genuine diagonal east-arrow client, at scale two and with unit gaps, gives
$(1,1)$ at real times $1$ and $3/2$, and $(2,2)$ at real time $2$. Hence an
unfinished second arrival is neither inserted nor does it freeze the second
completed arrival. The second bracket is positive. These are quenched finite
validation examples, not the intended stationary law, optional stopping,
identification with the paper's complete corrected walk, deterministic bracket
limit, tightness or FCLT. The full-root audit has 58 declaration reports.

## Unequal-scale absolute-band budgets and weighted residuals

`SquareIce.InfiniteVolume.NativeAbsoluteBandResponseRate` expands the old
cumulative datum into all $N+1$ literal normalized one-copy bands. It proves

$$A_N\le c_0\int S_{N+1}+c_1(N+1)\sum_{n\le N}\int S_nS_{N+1},$$

with $c_0=\lVert p\rVert^2+2\nu^{-2}\lVert q\rVert^2$ and
$c_1=8\nu^{-2}\lVert p\rVert^2$, on the actual augmented product
$(\mathrm{law}\ D).prod(\mathrm{offsetLaw}\ U)$. The old-minimizer conversion
is applied before expanding the old datum. This preserves its unscaled
residual and both positive datum components. It does not substitute an
isolated band minimizer, erase old/new mixed terms, or confuse raw multiplicity
and normalized one-copy multiplicities.

A level-uniform fourth-moment bound gives every cross term
$\int S_nS_{N+1}\le (U.mU.n)^2C_p$ by Young/Cauchy control. The separately
stated `cumulativeAbsoluteBandSecondMoment_le_of_levelMixedBudget` isolates
exactly the mixed-level improvement still required; the available bound grows
quadratically in $N$. Fully aligned `cell22` data saturate this mechanism at
$N=3$, with both sides 64. This does not assert saturation in the intended
square-ice law.

Under the actual E3/radius/same-scale-crossing inputs and the retained, cutoff-
quantified integrability premises, inverse-fourth-log-weighted summability is
proved for the complete forcing $B$, the old-potential $B_F$ channel, normalized
residuals, the literal local $F-R$ channel, and massive-primal increments. The
latter retains $(2\lambda U.m^2+\nu)\nu^{-2}(4U.mU.n)$. Complete-source and
normalized-residual weighted zero limits follow. This is not unweighted decay,
changing-cell contraction, a glued-current/seam/transverse estimate,
omitted-tail control or small-mass response. All 39 reports include the six
local probability instances needed for the real integrated library.

## Exact nonperiodic covariance and upper response windows

Six `SquareIce.Analysis.Nonperiodic*` modules work with the genuine augmented
Green resolvent. If $G_\mu$ is the actual `massiveWalkKernel`, they prove

$$W_\mu(V)=\sum_zG_\mu(z)\operatorname{re}\langle V,T_zV\rangle
  =\lVert\mathrm{phaseFaceMap}(R_\mu V)\rVert^2+\mu\lVert R_\mu V\rVert^2,$$

hence $W_\mu(V)\ge0$. No Bochner measure or periodic intended-law surrogate is
inserted.

Under the explicit finite-covariance-range hypothesis at radius $R$, the series
reduces to the exact $(2R+1)^2$ box. For the normalized cumulative cutoff it
applies at $R=2^N$ with the original E3 and almost-everywhere finite-component
premises retained. A Bessel-order bound and the explicit heat-time split at
$\mu^{-1}$ yield the displacement-uniform estimate

$$G_\mu(z)\le4\bigl(1+\log(1+\mu^{-1})\bigr).$$

On the phase-even lift, the physical reversible energy and actual response
satisfy $a_\lambda=2W_{2\lambda}$ and $R_\lambda\le4W_{2\lambda}$. Thus a
finite-covariance-range base observable has the **upper** response bound

$$D.\mathrm{massiveResponse}\ h_\lambda V
 \le16(2R+1)^2\bigl(1+\log(1+(2\lambda)^{-1})\bigr)\lVert V\rVert^2.$$

For $0<\lambda\le1/2$, the response-cap factor is at most
$1+2\log(\lambda^{-1})$. The normalized cumulative formula retains its quadratic
box factor and is not silently identified with a physical response of the
cumulative forcing. A nonconstant unit checkerboard client has exact spectrum
$W_\mu=(\mu+8)^{-1}$ and evaluates $W_1=1/9$.

This is not a lower response bound, square-root logarithm, reversible-minimizer
dual-skew three-halves estimate, scale-uniform rate or
`SmallMassMassiveResponseLogBounds`. The 44 full-root signatures and axiom
reports were also checked with explicit binder display. The coordinator made
only proof-level linter repairs to `NonperiodicFiniteRange`; before/after audit
output is byte-identical.

## Larger transverse balanced width-two enumerations

On the literal `RectIceEnvironment 2 L` carrier, the new width-two charge and
marked-transfer modules prove that vertical-column winding sums coincide.
Balancedness is therefore exactly total shifted horizontal charge $L$, selected
by the middle coefficient of the trace. The transfer matrix has diagonal
$D=1+X^2$, singleton off-diagonal $X$, and zero otherwise. Closed recurrence
gives

$$\operatorname{tr}(T^L)=2D^L+(D+X)^L+(D-X)^L.$$

For every $k$ this delivers

$$B_{2,2(k+1)}=2\binom{2(k+1)}{k+1}
 +2\sum_{j=0}^{k+1}\binom{2(k+1)}{2j}\binom{2j}{j}$$

and total cardinality $I_{2,l+1}=2\,2^{l+1}+3^{l+1}+1$. For every even
transverse size $2(k+2)\ge4$,

$$2B_{2,2(k+2)}\le I_{2,2(k+2)},\qquad
 \operatorname{rectBalancedProbability}(2,2(k+2))\le1/2.$$

Literal clients give $B_{2,2}=10$, $B_{2,4}=50$, $B_{2,6}=322$, with totals
$18,114,858$ and exact probabilities $5/9,25/57,161/429$. In particular the
correct `2 × 4` count is 50, not the 100 produced by naively stacking balanced
two-row blocks. An independent exact-integer Python implementation of the root
`Flux` recurrence reproduced those three count pairs as a consistency check;
the general transfer and inequality proofs are Lean results.

This is a genuine larger-transverse, fixed-horizontal-width computation and a
scale-explicit obstruction to deriving high probability merely by increasing
length. It does **not** establish probability tending to zero, refute a balanced
positive-even square limit, supply two-sided rectangle convergence, a uniform
slice floor, winding/mixing statistics or the intended plane realization. It is
not inferred from, and cannot replace, `NativeRectangularCoherentRealization`.
There are 73 reports, including one axiom-free declaration and two requiring
only `propext`.

## Gate and retained boundary

The completed gate checked **1,470 local Lean sources and 927 registered
audits**. It reports **24,202 permitted-axiom groups** and **355 axiom-free
declarations**, with only `propext`, `Classical.choice` and `Quot.sound`. The
four packages add 214 full-root signature reports and 213 nonempty permitted-
axiom groups; the remaining new report is axiom-free. There are no direct or
full-registry warnings and no forbidden constructs in the comment/string-
stripped complete source scan.

Build plus registry took **1,147 seconds**, using verified caches rather than
an empty rebuild. The final gate's successful build log has 1,467 cached
modules, two newly compiled library/client modules and the root aggregate.
Twelve other canonical modules had already been compiled in accepted
reproductions or earlier integration compilations, and their hash-authenticated
cache entries were reused; they are not miscounted as fresh final compilations.
The three preserved source-preservation comparisons for m1, m3 and m4 are
byte-identical to their final root audit transcripts. The coordinator replay of
m3, m4 and m1, together with m2's own 39-report full-root reproduction,
preceded acceptance.

The frozen input digest is
`d0bc9a0d412344cc5aefabd4eab44f3eb70623ff6dd59ee1c47ece195262bd5a`.
Evidence is `BUILD_1470_dependency_aware.log`, `verification/run-1470.log`,
`verification/final-1470-gate.json`, `verification/source-1470-scan.txt` and
`SMWZP5SRS_INTEGRATION.sha256`. The failed style-edit log is preserved outside
the selected publication manifest. The unrelated historical modified
`IntegratedAudit.log` and unrelated diagnostics remain outside that manifest.

Next work is still the common intended physical realization, actual statistical
mixed-scale and omitted-tail control, reversible-minimizer dual-skew and lower
response bounds, corrected-process natural filtration/bracket convergence and
bounded-horizon tightness. The finite mechanisms above must be applied to those
problems, not renamed as their solution.
