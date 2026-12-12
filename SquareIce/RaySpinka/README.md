# Local mixing of proper three-colourings

We [construct the repeated exploration](Coupling/DiamondSearch.lean#L125-L127)
on the two [diamonds](Finite/SourceDiamonds.lean#L17-L19) centred at the origin
with radii $2(t+n+2)$ and $2\lfloor t/8\rfloor$. We prove
[Proposition 3.12](Section3ColoringLimit.lean#L52) conditional on the two
probability estimates below, translation invariance of the limiting
colouring law and uniqueness of the translation-invariant law of maximal
entropy. We follow Ray and Spinka,
[*Proper 3-colorings of $\mathbb Z^2$ are Bernoulli*](https://arxiv.org/abs/2004.00028v1),
[Theorem 3.1, p. 5](https://arxiv.org/html/2004.00028v1#S3.Thmthm1).

## Repeated exploration

We sample uniform heights with zero boundary values and reduce them modulo
three. We call a domain admissible if it contains the origin, is simply
connected and has only even boundary vertices. At each search we select
the largest admissible domain inside the current domain on whose boundary
the specified height is constant and divisible by six.

1. In the larger height we [record the signed exterior](Coupling/SignedExteriorInitiation.lean#L28-L37)
   of the first domain inside the smaller diamond. We subtract its boundary
   height. We [keep the smaller colouring independent of the exterior](Coupling/IteratedExterior.lean#L40-L61)
   of the smaller diamond in the larger colouring.
2. With the roles of the heights exchanged, we [reveal absolute heights in
   order](Exploration/SixBoundarySearch.lean#L34) until we select a domain $G$.
   On its boundary the absolute value of the translated first height is at most
   that of the second height.
   Inside $G$ we search in the first height for a domain $H$.
3. If $H=G$, we sample one uniform interior. If $H$ is strictly contained
   in $G$, we subtract the two boundary levels and [restart](Coupling/NestedRestart.lean#L98)
   on $H$ and $G$. We stop if either search fails. At each restart the
   smaller domain loses at least one vertex. By [induction on its size](Coupling/IteratedCoupling.lean#L114),
   we prove both uniform height marginals.

We [record the smaller diamond at time zero](Exploration/NestedHistory.lean#L73-L80),
the first selected domain at time one and the result of each subsequent
pair of searches at the next time. We prove [nesting](Exploration/NestedHistory.lean#L131),
[measurability with respect to the history](Exploration/RetainedFiltration.lean#L23-L41)
and [agreement of the colourings throughout the common domain](Coupling/IteratedExterior.lean#L65).
We [put these properties on one finite probability space](Coupling/ExplorationHistory.lean#L44).
See Ray–Spinka, §4.2, [Step 1](https://arxiv.org/html/2004.00028v1#S4.SS2.p4),
[Step 2](https://arxiv.org/html/2004.00028v1#S4.SS2.p5),
[Step 3](https://arxiv.org/html/2004.00028v1#S4.SS2.p6), pp. 15–16,
and the [independence argument](https://arxiv.org/html/2004.00028v1#S4.SS2.p9), p. 17.

## Probability of success

For two independent uniform heights, let $p_{t,n}$ be the
[probability](Coupling/DiamondSearch.lean#L111-L121) that the initial search
and the search for $G$ both succeed and that the second height is zero on
the boundary of $G$. By the order of the absolute heights, the translated
first height also vanishes there. Hence $H=G$. For the repeated coupling
we [prove](Coupling/FirstPair.lean#L82-L84)

$$
\mathbb P(\text{success by time }2)\ge p_{t,n}.
$$

For a [single attempt](Coupling/DiamondSearch.lean#L84) we also prove a
[bound on disagreement](Coupling/DiamondSearch.lean#L42-L53) using any
admissible zero boundary enclosing the test set. In the repeated exploration
we need the first boundary selected at a multiple of six.

## From the conditional estimates to Proposition 3.12

We still assume the existence of [one law](Finite/ExplorationLaw.lean#L15-L43)
satisfying [both conditional estimates](CitedLocalMixing.lean#L27-L35) with
constants independent of $t,n$. We need an exponential upper bound on the
conditional tail of the loss of dyadic scale. Before success, at even times
when the retained domain contains a sufficiently large box, we also need
a uniform positive lower bound on the conditional probability of success
within two iterations.
The estimate at time two above concerns only the initial searches.
See Ray–Spinka, [Corollary 4.2, p. 9](https://arxiv.org/html/2004.00028v1#S4.Thmthm2),
[Corollary 4.3, p. 10](https://arxiv.org/html/2004.00028v1#S4.Thmthm3),
[(4.7), p. 17](https://arxiv.org/html/2004.00028v1#S4.E7) and the argument
around [(4.8), pp. 17–18](https://arxiv.org/html/2004.00028v1#S4.E8).

Using these hypotheses, we prove a [power bound for disagreement on a
box](CitedLocalMixing.lean#L105) and [weak convergence on diamonds](Limit/DiamondLimit.lean#L216).
Assuming [translation invariance](Section3ColoringLimit.lean#L28-L32), we
prove [maximal entropy](Limit/DiamondMass.lean#L187-L221). Using
[uniqueness](../TorusLimit/CommonLimit/MaximalColoringEntropy.lean#L24-L35),
we [identify the limit](Section3ColoringLimit.lean#L36) and prove
[local mixing for the rectangular torus limit](Section3ColoringLimit.lean#L52).
See Ray–Spinka, [§1, p. 2](https://arxiv.org/html/2004.00028v1#S1.p5),
[Proposition 2.2, p. 3](https://arxiv.org/html/2004.00028v1#S2.Thmthm2)
and the [paragraph after Theorem 3.1, p. 5](https://arxiv.org/html/2004.00028v1#S3.p4).
