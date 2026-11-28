# First integration from `smwzrqhog`: exact finite and conditional mechanisms

## Boundary

Six independently reviewed and replayed submissions are integrated with twelve
canonical library/client modules and six full-root audits. Nothing in this file
says a pivotal gate or the paper is complete. The intended common realization,
changing-cell statistics, the reversible-minimizer dual-skew estimate,
small-mass logarithmic response, corrected-process convergence/FCLT, QIP,
`MainMomentStatement` and `thm:main` remain open.

## Lower Green estimate and the remaining covariance/dual-skew bounds

`SquareIce.Analysis.NonperiodicGreenLowerWindow` proves for $0<\mu\le1$

$$\frac{e^{-3}}{\pi^2}\log(\mu^{-1})\le\mathrm{massiveWalkKernel}(\mu,0).$$

The proof uses the explicit low-angle lower bound
$\operatorname{returnAmplitude}(s)\ge e^{-1}/(\pi\sqrt{s})$ for $s\ge1$,
products with the actual damping factor, and integration only over
$1\le s\le\mu^{-1}$. All omitted heat intervals are retained by nonnegativity.
It introduces no periodic spectral measure, alternative resolvent norm or
intended-model substitute.

The complete real covariance series dominates its diagonal term only under
the explicit hypothesis that every real covariance is nonnegative. At that
point the already integrated even-lift identity $a_\lambda=2W_{2\lambda}$
gives the corresponding reversible energy lower bound with the real mass
$2\lambda$ retained. The literal `massiveResponse`, including `D.phi`, has a
square-root logarithmic lower reduction only under the further reversible
mass ($a\ge1$) and dual-skew ($\le K a\sqrt a$) hypotheses. Those are not
proved here.

The constant unit observable gives a nonzero evaluated reversible client.
More importantly, the nonconstant checkerboard has nearest-neighbor covariance
minus one and a uniform bounded Green quadratic form. At $\mu=e^{-80}$ the
actual diagonal Green term exceeds its total resolvent energy strictly, a
nonempty computational obstruction to dropping unknown-sign displacement
covariances. It is not a `D.phi` counterexample or a refutation of the paper's
anticipated response.

## Exact bracket regularity, lag and mixed-square algebra

`SquareIce.Probability.ObservedPhysicalBracketVariation` proves that the real
next-choice bracket is càdlàg and monotone on good clock fibres, locally of
bounded variation, and has exact interval variation. The complete index formula

$$B_t-B_s=scale^2\sum_{i\in Ico(N_s,N_t)}b_i$$

preserves the literal arrival counts. The occupied-bracket integral is split
into completed holding intervals and the exact unfinished holding term. The
compensated-square increment telescopes with all previous-process mixed terms,
innovation squares and bracket increments.

At scale two on the genuine diagonal east-arrow example, `(B_1,B_{3/2},B_2)`
is `(1,1,2)`, variations are zero on $[1,3/2]$ and one on $[1,2]$, the occupied
bracket integral to $3/2$ is $1/2$, and the second mixed/residual/bracket term
is $2$. This is not optional stopping, continuous-time predictability,
identification with the complete corrected walk, a normalized bracket limit,
Whitt/FCLT, tightness or J1/QIP convergence. There are 36 full-`@` reports.

## Exact finite width-two probabilities and growth

The exact cardinal theorem from the preceding package now gives the literal
balanced probability on every `2 × (2m)` carrier. Retaining both the central
term and the terminal $j=m$ summand yields a scale-explicit positive lower
bound, not a common floor. At every even transverse length at least four this
is combined with the already proved $\le1/2$ upper bound. At `2 × 8`, the
actual balanced count is 2354, the total count is 7074, and

$$\frac{140}{3537}<\operatorname{rectBalancedProbability}(2,8)
 =\frac{1177}{3537}<\frac12.$$

The complete width-two torus count satisfies $3^L\le I_{2,L}\le4\,3^L$, exact
normalization $I_{2,L}/3^L=2(2/3)^L+1+(1/3)^L$, and
$I_{2,L}^{1/L}\to3$ by real exponentiation. Native nonempty carriers are
therefore proved at each positive length. These still are not square or
arbitrary-rectangle statements, a common plane construction, a balanced lower
floor, measure convergence, mixing or a general matrix spectral-radius theorem.

## Two exact negative tests

`NativeCommonPlaneRealizationObstruction` computes the optimal uniform defect
between the balanced and both-zero-winding positive-even laws. On the literal
horizontal-period event, the latter has mass one while the balanced mass is
$p_k$, so the sharp defect is $1-p_k$. The two laws are equal exactly when
$p_k=1$; existing maximal-winding sectors give $p_k<1$ at every scale. On the
actual two-torus the result is $p_0=3/5$, masses 1 and 3/5, and defect 2/5.
The separating event changes with scale, so this does not say weak limits
differ, refute a common plane limit or establish a variance/mixing estimate.

`ObservedArrivalCountStoppingObstruction` defines the full pre-arrival
filtration in agreement with the finite convention: gaps before the index and
states through that index. For every $t>0$, constant-gap paths with gaps $t$
and $t+1$ are positive and nonexploding but their actual arrival counts are
one and zero, respectively, with identical zero-stage history. The
zero-arrival event consequently is not measurable at stage zero. The stronger
version uses the pull-back of the actual finite `observedFiniteSigma n 0`
through `observedFullRestrict n`; the counterexample does not depend on a new
fabricated filtration. This does not invalidate legitimate optional sampling
with the necessary stopped-index shift. It explicitly forbids calling the
literal real-time arrival count itself an optional arrival index. There are 26
reports, 24 with permitted axioms and two axiom-free.

## Verification, cache provenance and remaining work

Each submission was independently replayed without placeholders or custom
axioms. Taken together, the six packages add 113 full-`@` signature and axiom
reports; 111 have only `propext`, `Classical.choice`, `Quot.sound`, and two are
axiom-free. There are also eight defining-source reports in the conditioning
obstruction library/client.

The final complete build and registry checked **1,482 local Lean sources and
933 audits**, with **24,313 permitted-axiom groups** and **357 axiom-free
declarations**, only the permitted axioms, zero warnings, and no forbidden
constructs in the comment/string-stripped source scan. It took **2,135 seconds**
using an incremental, cache-assisted build and one serial audit worker due to
shared VM memory. This is not a from-empty rebuild. Of the project total, 1,469
modules were cached; the twelve new library/client modules and the umbrella
were fresh compilations. The complete frozen-input digest is
`9e3ee62d8dbb934b55617060d3d28e36e818a0e55f968a5ed51fb83722b2ef8c`.

Evidence is `BUILD_1482_dependency_aware.log`, `verification/run-1482.log`,
`verification/final-1482-gate.json`, `verification/source-1482-scan.txt`, and
`SMWZRQHOG_FIRST_INTEGRATION.sha256`. Historical unrelated modified logs and
private member development trees are not part of that publication manifest.
M8's now-independently-reviewed and accepted band-rate result, and m5's still-
running dual-skew work, are not included; they are not quietly counted as
completed inputs.
