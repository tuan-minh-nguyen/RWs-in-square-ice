# Local mixing of proper three-colourings

We prove [Proposition 3.12](../../paper/main.tex#L1503) from the conditional
arm estimate of DKKLM, uniqueness of the stationary colouring law of
maximal entropy and the rectangular torus limit. We [construct one
coupling satisfying both conditional estimates](Section3ColoringLimit.lean#L126) in the finite
exploration of Ray and Spinka,
[*Proper 3-colorings of $\mathbb Z^2$ are Bernoulli*](https://arxiv.org/abs/2004.00028v1),
[§4.2](https://arxiv.org/html/2004.00028v1#S4.SS2).
The [manuscript check](../../tests/Manuscript.lean#L70) covers
[the local mixing proof](Section3ColoringLimit.lean#L153). We also check the
[loop estimates and the exploration](../../tests/Main.lean#L8-L13) used in
[Theorem 1.1 and Corollary 1.2](../Analysis/PlanarLocalLimit.lean#L29-L43).

## One surrounding loop

Write $Q_b(z)=z+([-b,b]^2\cap\mathbb Z^2)$ and $Q_b=Q_b(0)$.
We remove the odd vertices of the internal boundary of $Q_b$ and denote
the [remaining set](Estimates/SurroundingLoop.lean#L25) by $Q_b^e$.
We call a vertex $(x,y)$ even if $x+y$ is even and odd otherwise. In a domain with
even internal boundary we take a uniform integer height $h$ with zero
boundary data and absolute difference one between neighbours.

For $R=2^q\ge 200$, let $H_q$ be the event that a [simple diagonal
loop](Estimates/LoopDomain.lean#L173) in $Q_{2R}^e$ encloses $Q_R$,
avoids $Q_R$ and satisfies $|h|\ge 2$ at each of its vertices.
For the exponent $\beta>0$ in the conditional arm estimate of
[DKKLM, Theorem 19.7, (342)](https://arxiv.org/html/2603.06268v1#S19.E342),
we [prove](Estimates/FourCircuits.lean#L110)

$$
\mathbb P_{Q_{2R}^e}(H_q)\ge (1-2^{-\beta})^4.
$$

Taking $d=-\log(1-(1-2^{-\beta})^4)>0$, we recover the
[one-annulus bound](Estimates/SurroundingLoop.lean#L52-L56) used in
[Ray–Spinka, proof of Lemma 4.7](https://arxiv.org/html/2004.00028v1#S4.Thmthm7).

Write $R=2a$. We cover $Q_{2a}$ by the four squares $Q_a(z)$ with
$z\in\{-a,a\}^2$. For each $z$ we consider a negative spin circuit
surrounding $z$ between radii $a+1$ and $2(a+1)$. We denote by $E$ the
event that every spin on the internal boundary of $Q_{4a}^e$ is positive.
Since $3a+2\le 4a-2$, the event $E$ is
[measurable with respect to the spins outside each outer square](Finite/FlatBoundary.lean#L58).
Taking $m=1$ in (342), we [bound the conditional probability](../DKKLM/Annulus/CircuitTail.lean#L33)
of each negative circuit from below by $1-2^{-\beta}$.

On $E$ the [boundary height is constant](Finite/FlatBoundary.lean#L201).
We subtract this value. At every vertex of a negative circuit the resulting
height has absolute value at least two. Let $A_z$ be the event that there is a
[finite set enclosing $Q_a(z)$](Geometry/CoveringLoops.lean#L29) inside
$Q_{2(a+1)}(z)$ whose internal boundary consists of even vertices outside
$Q_a(z)$ with absolute height at least two. We
[construct such a set](Geometry/CoveringLoops.lean#L98) from the circuit.

Write $\mathbf P$ for the unpinned plane spin law and $C_z$ for the
negative circuit event. On a large torus of zero winding, we
[replace the interior height](Finite/TorusPatch.lean#L69) by an arbitrary
height with zero boundary data and retain the old centred height.
From the modified configuration and the old centred height we recover
the original configuration and the inserted height.
By counting, then [passing to the limit](Finite/FlatConditional.lean#L178), we obtain

$$
(1-2^{-\beta})\mathbf P(E)\le\mathbf P(E\cap C_z)
\le\mathbf P(E)\mathbb P_{Q_{4a}^e}(A_z).
$$

We [prove positivity of $\mathbf P(E)$](Finite/FlatBoundary.lean#L44) by finite energy.
Each $A_z$ is increasing in the absolute heights. Using
[positive association](Coupling/PinComparison.lean#L235) under the uniform
zero-boundary law, we [bound the joint probability](Estimates/FourCircuits.lean#L56)
from below by $(1-2^{-\beta})^4$. The boundary of the union of the
four sets avoids $Q_{2a}$. On this boundary we
[extract a simple diagonal loop](Geometry/CoveringLoops.lean#L48)
surrounding $Q_{2a}$.

## The two finite height estimates

* For [Corollary 4.8](https://arxiv.org/html/2004.00028v1#S4.Thmthm8),
  let $D$ be simply connected with even boundary and $Q_{2^{q+u}}\subseteq D$.
  We [condition on the exterior absolute heights](Coupling/PinComparison.lean#L493)
  and compare the next annulus with the zero boundary law on $Q_{2R}^e$.
  Iterating over $u$ annuli and [extracting a loop at level $2$ or $-2$](Estimates/LoopDomain.lean#L179),
  we [bound the probability of no such loop surrounding $Q_R$](Estimates/SurroundingLoop.lean#L93)
  by $e^{-du}$.
* For [Lemma 4.9](https://arxiv.org/html/2004.00028v1#S4.Thmthm9), we consider
  [one diagonal path at height two](Estimates/CloseLoop.lean#L112) in $D$
  from $Q_b(z)$ to the complement of $Q_{2^r b}(z)$. We [prove](Estimates/HeightTwoPath.lean#L101)
  an upper bound $e^{-c r}$ for some $c>0$, all $b\ge 100$, $r\ge 6$
  and all $z\in\mathbb Z^2$. We allow $z$ outside $D$.
  The proof of (4.1) [chooses $r\ge 6$](Estimates/UpperExponents.lean#L130-L135).
  We only need one path through the annuli. Ray and Spinka also allow
  different paths in successive annuli.

For the second estimate, we cut the path at the [first and last visits](Estimates/DiagonalPath.lean#L112-L144)
to the boundary of the even box. We keep the event of a path in the
exterior. For the path inside the box, we first [compare $|2-h|$](Coupling/PinComparison.lean#L454)
after prescribing height two at exterior even sites with no prescribed value.
We then [compare $|h|$](Coupling/PinComparison.lean#L264) after removing the
original zero boundary data and prescribing height two on the boundary
of the box. By [uniformity inside this boundary](Coupling/PinnedHeight.lean#L132),
we can work with a fresh height with zero boundary data.
See the [joint probability bound](Estimates/CrossingComparison.lean#L73).

Along a diagonal path with $|2-h|\ge 2$, successive heights differ by at
most two. Since $h=0$ at the outer boundary, we have $h\le 0$ throughout
any such path from the inner box to that boundary. A surrounding loop with $h\ge 2$ prevents
such a path. By [sign symmetry](Estimates/BlockingLoop.lean#L67) we bound
the probability by $(1+e^{-d})/2<1$. We [iterate](Estimates/HeightTwoPath.lean#L63)
at an even centre and then move the centre by at most one step and round
the radius. We lose at most three dyadic scales.

## The two annulus estimates

Starting at level zero, we take the [outermost simple diagonal
loop](Geometry/OutermostDiagonal.lean#L78) around the origin in the
current domain whose height differs by two in absolute value from the
preceding level. We then continue inside this loop. In
$A=Q_{2^a k}\setminus Q_k$, we [count the loops](Geometry/OutermostDiagonal.lean#L233)
that meet $A$ and those contained in $A$. We denote these counts by
$N'$ and $N$, respectively, starting after the initial boundary.

We prove [both estimates in Proposition 4.1](Estimates/Proposition41.lean#L85)
with the same constants $C,c>0$ for all integers $k\ge200$ and $a\ge1$.

* For [(4.1)](https://arxiv.org/html/2004.00028v1#S4.E1), for every $D$ and $n\ge Ca$,
  we prove $\mathbb P(N'+1\ge n)\le\exp\{-cn\log(\min(n/a,k))\}$.
* For [(4.2)](https://arxiv.org/html/2004.00028v1#S4.E2), if $Q_{2^a k}\subseteq D$,
  we prove $\mathbb P(N\le ca)\le Ce^{-ca}$.

In the upper bound we allow one additional loop for the initial
boundary. Counting that boundary can only decrease the probability
in the lower bound.

For (4.1), we [restart](Estimates/EssentialRestart.lean#L128) at the
[first domain missing part of the next dyadic box](Estimates/UpperSteps.lean#L213).
At a small decrease in the radius of the largest centred box, we
[locate a crossing](Estimates/CloseLoop.lean#L100) about an exterior
vertex fixed before the next step. By [sign symmetry](Estimates/CloseLoop.lean#L134)
we need only the estimate at height two. We [sum over successive
steps](Estimates/UpperTail.lean#L92) and [choose the radii](Estimates/UpperExponents.lean#L130).

For (4.2), we first [bound the probability of too few surrounding
boundaries](Estimates/EnclosingTail.lean#L60). To count only loops
contained in $A$, we [separate the loops extending beyond the outer
box](Estimates/FirstBelow.lean#L153), apply (4.1) over two dyadic
scales, and [sum over the possible entrance scales](Estimates/AnnulusTail.lean#L106).
We [pass to arbitrary integer radii](Estimates/AnnulusTail.lean#L154)
by decreasing the width by one dyadic scale.

## From level loops to searches

We call a subdomain admissible if it is simply connected, contains the
origin and has even internal boundary. We [choose the largest admissible
subdomain](Estimates/AnnulusReflection.lean#L25-L31) with absolute height
difference two on its boundary at each step.

For (4.1), the internal boundary of such a domain can touch itself.
We [rotate the grid](Geometry/DiagonalCells.lean#L19-L51) and
[extract a simple cycle of exposed sides](../DCKMO/Geometry/BoundaryCycle.lean#L79)
around a cell adjacent to the origin. Using [connectivity of the cells
inside a simple cycle](../DCKMO/Geometry/CycleConnectivity.lean#L349),
we prove that the extracted loop [encloses every competing loop](Geometry/OutermostDiagonal.lean#L220)
at either possible height. We prove [uniqueness of the enclosure, level
and vertex set](Geometry/OutermostDiagonal.lean#L96). We [compare the successive choices](Estimates/AnnulusCount.lean#L71)
with the count $N'$.

For (4.2), we [fill the enclosures](Estimates/LoopDomain.lean#L121)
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
enclosing $Q_{2^q}$ requires [at least $3|m|$ essential steps](Estimates/EnclosingBoundaries.lean#L197).
Using the upper estimate with $k=2^{q-1}$ and $a=3u+2$, we
[choose $M$](Estimates/AnnulusCount.lean#L92) so that the probability of
such a boundary with $|m|>M$ is at most $1/4$ whenever $q\ge9$,
$Q_{2^{q+u}}\subseteq D$ and $Q_{2^{q+3u+1}}\nsubseteq D$.
For each remaining $m$, we [reflect at level $3m$](Estimates/SelectedReflection.lean#L149).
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
both marginal laws](Coupling/IteratedExterior.lean#L29-L40) after this
translation and [agreement](Coupling/IteratedExterior.lean#L108) on the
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
Using the estimates on this [same finite coupling](Coupling/DiamondSearch.lean#L156),
we prove the [power bound for disagreement on a box](CitedLocalMixing.lean#L106)
and [weak convergence on diamonds](Limit/DiamondLimit.lean#L240).
For odd translations, we compare the uniform interior of an even
colour-zero boundary in the translated domain with the centred diamond law.
Using [translation invariance](Section3ColoringLimit.lean#L141), we prove
[maximal entropy](Limit/DiamondMass.lean#L187-L221).
Using [uniqueness](../TorusLimit/CommonLimit/MaximalColoringEntropy.lean#L24-L35),
we [identify the limiting colouring law](Section3ColoringLimit.lean#L40)
and deduce local mixing for the rectangular torus limit.
See Ray–Spinka, [§1](https://arxiv.org/html/2004.00028v1#S1.p5),
[Proposition 2.2](https://arxiv.org/html/2004.00028v1#S2.Thmthm2)
and the [paragraph after Theorem 3.1](https://arxiv.org/html/2004.00028v1#S3.p4).

## Related finite-volume arguments

For a separate approach to crossing probabilities, see
[Duminil-Copin, Harel, Laslier, Raoufi and Ray](https://arxiv.org/abs/1911.00092v2),
§§3–4. We prove a [crossing comparison under planar duality](Geometry/SymmetricQuadRSW.lean#L325),
[selection of an arc](Geometry/AbsoluteCrossingSelection.lean) and
[iteration of the renormalisation inequality](Estimates/RenormalizationIteration.lean).
The proof above uses the conditional arm bound directly.

For resampling after an adaptive exploration, see
[AdaptiveDomainMarkov.lean](Exploration/AdaptiveDomainMarkov.lean) and
[GenuineStoppingExploration.lean](Exploration/GenuineStoppingExploration.lean).
In [DiamondInteriorDLR.lean](Limit/DiamondInteriorDLR.lean) we study the
conditional law inside a finite set. We also study a separate entropy
comparison using [four reflected configurations](Limit/QuadMaxEntropy.lean).
We compute the [finite marginals](Limit/ActualQuadFiniteMarginal.lean),
[average over translations inside a cell](Coupling/DeepCellPhaseAveraging.lean)
and [combine the four marginals](Limit/QuadFullCellRecombination.lean).
