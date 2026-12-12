# Local mixing of proper three-colourings

We prove [Proposition 3.12](../../paper/main.tex#L1503) from
[two annulus estimates for a single uniform height](Section3ColoringLimit.lean#L76-L89),
translation invariance of the diamond limit, uniqueness of the stationary
colouring law of maximal entropy and the rectangular torus limit.
We [construct one coupling satisfying both conditional estimates](Section3ColoringLimit.lean#L95-L102)
in the finite exploration of Ray and Spinka,
[*Proper 3-colorings of $\mathbb Z^2$ are Bernoulli*](https://arxiv.org/abs/2004.00028v1),
[§4.2](https://arxiv.org/html/2004.00028v1#S4.SS2).
The [manuscript check](../../tests/Manuscript.lean#L81-L82) covers
[the proof from the annulus estimates](Section3ColoringLimit.lean#L105-L113).

## The two annulus estimates

Write $Q_r=[-r,r]^2\cap\mathbb Z^2$. We consider a uniform height on a
finite simply connected domain $D$ with even internal boundary and
boundary height zero. Starting at level zero, we take the [outermost
simple diagonal loop](Geometry/OutermostDiagonal.lean#L78-L92) around
the origin in the current domain whose height differs by two in absolute
value from the preceding level. We then continue inside this loop.

For $A=Q_{2^a k}\setminus Q_k$, we
[count the loops](Geometry/OutermostDiagonal.lean#L221-L234) that meet
$A$ and those contained in $A$. We denote the two counts by $N'$ and
$N$, respectively. For constants $C,c>0$ we assume the following cases
of Ray–Spinka, Proposition 4.1.

* In [(4.1)](https://arxiv.org/html/2004.00028v1#S4.E1), for $k\ge200$,
  $a\ge1$, $n\ge Ca$, $Q_{k+1}\subseteq D$ and $Q_{2^a k}\nsubseteq D$,
  we assume $\mathbb P(N'\ge n)\le \exp\{-cn\log(\min(n/a,k))\}$.
* In [(4.2)](https://arxiv.org/html/2004.00028v1#S4.E2), for $k=2^q\ge200$,
  $a=u\ge1$ and $Q_{2^a k}\subseteq D$, we assume
  $\mathbb P(N\le cu)\le Ce^{-cu}$.

We start counting after the initial boundary of $D$. For (4.1) we can
only decrease the count by this convention. In (4.2) the boundary
cannot lie entirely in $Q_{2^a k}$. Indeed, otherwise $D=Q_{2^a k}$,
whose boundary contains odd vertices.

## From level loops to searches

We call a subdomain admissible if it is simply connected, contains the
origin and has even internal boundary. We [choose the largest admissible
subdomain](Estimates/AnnulusReflection.lean#L25-L31) with absolute height
difference two on its boundary at each step.

For (4.1), the internal boundary of such a domain can touch itself.
We [rotate the grid](Geometry/DiagonalCells.lean#L20-L52) and
[extract a simple cycle of exposed sides](../DCKMO/Geometry/BoundaryCycle.lean#L79)
around a cell adjacent to the origin. Using [connectivity of the cells
inside a simple cycle](../DCKMO/Geometry/CycleConnectivity.lean#L349),
we prove that the extracted loop [encloses every competing loop](Geometry/OutermostDiagonal.lean#L193)
at either possible height. We prove [uniqueness of the enclosure, level
and vertex set](Geometry/OutermostDiagonal.lean#L96). We [compare the successive choices](Estimates/AnnulusCount.lean#L71)
with the count $N'$.

For (4.2), we [fill the enclosures](Estimates/LoopDomain.lean#L127)
in a common ambient domain. Between successive counted loops we retain
the intervening essential loops. We preserve nesting, both box constraints
and the exact boundary levels.
Using [nesting at distinct levels](Estimates/BoundaryNesting.lean#L79),
we prove that $n+1$ such domains force [at least $n$ maximal choices](Estimates/AnnulusComparison.lean#L115)
between the boxes. By [reflection inside the penultimate domain](Estimates/AnnulusReflection.lean#L246)
we bound the probability that these $n$ choices exist and that their
levels all avoid $6\mathbb Z$ by $2^{1-n}$.

Let $A_{q,u}$ be the event that we find no admissible domain between
$Q_{2^q}$ and $Q_{2^{q+u}}$ with boundary height in $6\mathbb Z$.
For all $q,u\ge0$ with $Q_{2^{q+u}}\subseteq D$, we
[prove](Estimates/AnnulusLower.lean#L41) the dyadic estimate of
[Corollary 4.2](https://arxiv.org/html/2004.00028v1#S4.Thmthm2) with zero boundary data,

$$
\mathbb P(A_{q,u})\le B e^{-du},\quad d=c\log 2,\quad B=(C+4)e^{8d}.
$$

We fix $u$ so that $B e^{-du}\le1/4$. A boundary at level $6m$
enclosing $Q_{2^q}$ requires [at least $3|m|$ essential steps](Estimates/EnclosingBoundaries.lean#L190).
Using the upper estimate with $k=2^{q-1}$ and $a=3u+2$, we
[choose $M$](Estimates/AnnulusCount.lean#L92) so that the probability of
such a boundary with $|m|>M$ is at most $1/4$ whenever $q\ge9$,
$Q_{2^{q+u}}\subseteq D$ and $Q_{2^{q+3u+1}}\nsubseteq D$.
For each remaining $m$, we [reflect at level $3m$](Estimates/SelectedReflection.lean#L150).
We preserve the domain selected by the search at multiples of six and
send the selected level $6m$ to zero. We thus [bound the probability of
selecting zero](Estimates/SelectedZero.lean#L55) below by $1/(2(2M+1))$.

## Conditional estimates and the infinite-volume limit

We start with [diamonds](Finite/SourceDiamonds.lean#L17-L19) of radii
$2(t+n+2)$ and $2\lfloor t/8\rfloor$. We first search in the larger
height inside the smaller diamond. At each later iteration we alternate
the two heights in a pair of searches. We stop on failure or when the
two searches select the same domain. At each [restart](Coupling/RestartLaw.lean#L35)
we subtract the two selected multiples of six. We prove [uniformity of
both marginal laws](Coupling/IteratedExterior.lean#L30-L41) after this
translation and [agreement](Coupling/IteratedExterior.lean#L109) on the
common domain after success.

Let $\mathcal F_i$ record the [retained domains and success indicators](Coupling/ConditionalExploration.lean#L60)
through time $i$. Let $S_i$ be one plus the largest $j\ge0$ for which
the retained domain contains $Q_{2^j}$, with $S_i=0$ if no such $j$ exists.
Writing $\tau$ for the first success time, we prove the
[loss bound](Estimates/RestartLoss.lean#L126) for every $v\ge0$,

$$
\mathbb P(S_i-S_{i+1}\ge 2v+1\mid\mathcal F_i)\le 2B e^{-dv}.
$$

On $\{\tau>i,\ S_i\ge 9+3u+1\}$ we also prove the
[two-step success bound](Estimates/RestartSuccess.lean#L212),

$$
\mathbb P(\tau\le i+2\mid\mathcal F_i)\ge \frac{1}{4(2M+1)}.
$$

See Ray–Spinka, [(4.7)](https://arxiv.org/html/2004.00028v1#S4.E7)
and the argument following [(4.8)](https://arxiv.org/html/2004.00028v1#S4.E8).
Using the estimates on this [same finite coupling](Coupling/DiamondSearch.lean#L158),
we prove the [power bound for disagreement on a box](CitedLocalMixing.lean#L105)
and [weak convergence on diamonds](Limit/DiamondLimit.lean#L216).
Assuming [translation invariance](Section3ColoringLimit.lean#L32-L36),
we prove [maximal entropy](Limit/DiamondMass.lean#L187-L221).
Using [uniqueness](../TorusLimit/CommonLimit/MaximalColoringEntropy.lean#L24-L35),
we [identify the limiting colouring law](Section3ColoringLimit.lean#L40)
and deduce local mixing for the rectangular torus limit.
See Ray–Spinka, [§1](https://arxiv.org/html/2004.00028v1#S1.p5),
[Proposition 2.2](https://arxiv.org/html/2004.00028v1#S2.Thmthm2)
and the [paragraph after Theorem 3.1](https://arxiv.org/html/2004.00028v1#S3.p4).
