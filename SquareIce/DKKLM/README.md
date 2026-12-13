# Crossings and arms at square ice

We specialise the estimates of [Duminil-Copin, Kozlowski, Lammers and
Manolescu (DKKLM)](https://arxiv.org/abs/2603.06268v1) to
$\mathsf a=\mathsf b=\mathsf c=1$. For the [unpinned spin law](Plane/SpinLaw.lean#L25-L45),
we add an independent uniform element of $\lbrace 0,2\rbrace$ to the height
anchored at the origin. We write $\mathbf P$ for this law.

Using uniqueness of the stationary proper three-colouring law of maximal
entropy, we construct the arrow limit used for the unpinned spin law as both
torus side lengths tend independently to infinity. [Rectangular limit](../TorusLimit/RectangularLimit.lean)

## DKKLM inputs to Theorem 1.1 and Corollary 1.2

**Alternating crossings.** For a rectangle of full width $w$ and length $\ell$
with $2\le w\le\ell\le48w$, we assume that the probability of at least $2m$
[ordered alternating crossings](../Analysis/PlanarLocalLimit.lean#L33-L36)
is at most $(1-p^{\ell/w})^m$ for some uniform $0<p<1$. We start with a
positive crossing, as in [Definition 16.3, p. 67](https://arxiv.org/html/2603.06268v1#S16.counterEnvDefault3).
We take the whole
space as the conditioning event in [Lemma 19.1](https://arxiv.org/html/2603.06268v1#S19.counterEnvDefault1),
[(325)](https://arxiv.org/html/2603.06268v1#S19.E325), p. 76.
The width parameter in [(278)](https://arxiv.org/html/2603.06268v1#S16.E278), p. 65, is $w/2$.

**Alternating arms.** As in [(334)](https://arxiv.org/html/2603.06268v1#S19.E334),
p. 78, we define [the count](../Components/Annuli/ActualContinuousCircuitDefect.lean#L77-L80)
$K_{R,r,x}$ as the maximum of the alternating arm count between radii $r+1$
and $R-1$ about $x$ and the indicator that there is no pair of nested circuits
with a positive outer circuit and a negative inner circuit between radii $r$ and $R$. For $r\ge4$, $R\ge2r$ and
every event $E$ measurable with respect to the exterior even spins, we assume
[Theorem 19.7](https://arxiv.org/html/2603.06268v1#S19.counterEnvDefault7),
[(342)](https://arxiv.org/html/2603.06268v1#S19.E342), p. 79,
in [intersection form](../Analysis/PlanarLocalLimit.lean#L37-L43),

$$
\mathbf P(E\cap\lbrace K_{R,r,x}\ge m\rbrace)
\le (r/R)^{\beta m^2}\mathbf P(E).
$$

Here $\beta>0$ is uniform. In both estimates $m$ is a nonnegative integer.

## Proofs in Lean

Using the [symmetry under spin reversal](Plane/SpinFlip.lean#L30-L41), we
[derive the component estimates](../Probability/Section3ComponentEstimates.lean#L20-L59).
We [transfer both tails to the anchored height](../Probability/Section3CrossingArmTails.lean#L28-L49)
with a factor of two. For $1\le w\le\ell\le48w$ we bound the crossing
probability by $2q^m$ with $q=\max\lbrace 1-p^{48},47/48\rbrace$.
Taking $R=2r$ and $m=1$, we obtain a
[conditional lower bound](Annulus/CircuitTail.lean#L33-L47)
of $1-2^{-\beta}$ for a circuit of either prescribed sign. We apply this bound both to
[opposite circuits in Section 6](../Analysis/Normalization/RateLimit.lean#L56-L77)
and to [a surrounding loop for the zero-boundary height law](../RaySpinka/Estimates/FourCircuits.lean#L110)
in the proof of Proposition 3.12.

Using the torus limit and [uniqueness of the colouring law of maximal
entropy](../TorusLimit/CommonLimit/MaximalColoringEntropy.lean#L24-L35)
([Ray–Spinka, §1, p. 2](https://arxiv.org/html/2004.00028v1#S1.p5)), we
[identify the limiting spin law](Plane/SpinLimit.lean#L84-L97). By finite
energy we prove [crossing bounds for bounded widths](Plane/BoundedWidthCrossing.lean#L203)
and [circuit bounds for bounded radii](Plane/BoundedRadiusArms.lean#L176-L185).
The constants depend on the cutoffs.

Using the finite E8 association inequality, we prove positive association
for clopen events increasing in spins of one sign after fixing a finite
pattern of even spins. [Plane association](Plane/EvenSpinAssociation.lean)

Using the cited finite-volume height-circuit estimate, we prove the
exterior-conditional single-circuit bound for either sign and every inner
radius $r\ge4$. At large radii we fit the annulus strictly inside the flat
square, transfer the homogeneous-boundary estimate to the full E8 law, and
use association to remove the positive boundary condition. At bounded radii
we use finite energy. [Lean](Annulus/TailFromCircuits.lean#L409) ·
[DCKMO, Theorem 1.4](https://doi.org/10.4171/jems/1436) ·
[DKKLM, Corollary 16.6](https://arxiv.org/html/2603.06268v1#S16.counterEnvDefault6)

Using the single-circuit bound, we combine same-sign local circuits in an
annulus of radii $r$ and $5r/4$.
Using two such annuli, we bound the probability of a nested pair with
opposite signs between the two arm boundaries at $R=2r$.
[Same-sign circuits](Annulus/AnnularGluing.lean) · [Opposite signs](Annulus/CircuitTail.lean)

Using the cited DCKMO height estimate and [DKKLM, Lemma 19.1](https://arxiv.org/html/2603.06268v1#S19.counterEnvDefault1)
for rectangles of full width at least two and aspect ratio $48$, we derive
both unpinned tails. For a rectangle of full width $n$, we read the even
spins outside the wider buffer from those at distance at least $n/5$
from the rectangle. We use finite energy for the remaining width.
[Exterior comparison](Crossings/DoublingAnnulusRectangleTail.lean#L56) ·
[Unpinned tails](Annulus/TailFromCircuits.lean#L372)

The main rectangular-torus declarations still take the two unpinned tails
as premises. Applying the reduction to the inputs of Section 6 remains
to be done. [Section 6 inputs](../Analysis/Normalization/RateLimit.lean#L55)
