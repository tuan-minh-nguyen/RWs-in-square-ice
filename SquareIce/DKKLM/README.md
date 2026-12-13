# Crossings and arms at square ice

We specialise the estimates of [Duminil-Copin, Kozlowski, Lammers and
Manolescu (DKKLM)](https://arxiv.org/abs/2603.06268v1) to
$\mathsf a=\mathsf b=\mathsf c=1$. For the [unpinned spin law](Plane/SpinLaw.lean#L25-L45),
we add an independent uniform element of $\lbrace 0,2\rbrace$ to the height
anchored at the origin. We write $\mathbf P$ for this law.

## DKKLM inputs to Theorem 1.1 and Corollary 1.2

**Rectangular tori.** We assume [weak convergence of the unconditioned arrow
laws](../TorusLimit/RectangularTorus.lean#L476-L479) as both side lengths tend
to infinity independently. DKKLM state this limit [after (6)](https://arxiv.org/html/2603.06268v1#S2.SS1.p6.2),
p. 8, under the [convention that one side is even](https://arxiv.org/html/2603.06268v1#S2.SS1.p4).
We also assume the limit when both sides are odd.
[Theorem 2.2](https://arxiv.org/html/2603.06268v1#S2.counterEnvDefault2)
itself concerns the successive limits under conditioning on balance.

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

Under the torus limit and [uniqueness of the colouring law of maximal
entropy](../TorusLimit/CommonLimit/MaximalColoringEntropy.lean#L24-L35)
([Ray–Spinka, §1, p. 2](https://arxiv.org/html/2004.00028v1#S1.p5)), we
[identify the limiting spin law](Plane/SpinLimit.lean#L84-L97). By finite
energy we prove [crossing bounds for bounded widths](Plane/BoundedWidthCrossing.lean#L201-L211)
and [circuit bounds for bounded radii](Plane/BoundedRadiusArms.lean#L176-L185).
The constants depend on the cutoffs. In a [separate proof of the anchored
tails](Annulus/TailFromCircuits.lean#L144-L167) we assume exterior crossing
and circuit estimates above those cutoffs.
