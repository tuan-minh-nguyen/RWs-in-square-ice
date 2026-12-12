# Local mixing of proper three-colourings

We prove [Proposition 3.12](Section3ColoringLimit.lean#L52) conditional on the
[finite exploration](CitedLocalMixing.lean#L27-L62), translation invariance of
the limiting colouring law and uniqueness of the translation-invariant law of
maximal entropy. We follow Ray and Spinka,
[*Proper 3-colorings of $\mathbb Z^2$ are Bernoulli*](https://arxiv.org/abs/2004.00028v1),
[Theorem 3.1, p. 5](https://arxiv.org/html/2004.00028v1#S3.Thmthm1).

## One coupling attempt

We [construct a joint law](Coupling/DiamondSearch.lean#L70) on the two
[diamonds](Finite/SourceDiamonds.lean#L17-L19) centred at the origin with radii
$2(t+n+2)$ and $2\lfloor t/8\rfloor$. We take uniform height functions with
zero boundary values and reduce them modulo three. We prove both uniform
colouring marginals and [independence of the smaller colouring from the
exterior of its diamond in the larger colouring](Coupling/TwoSearchCoupling.lean#L50-L73).

1. In the larger height we [record the signed exterior](Coupling/SignedExteriorInitiation.lean#L28-L37)
   of the largest admissible domain $G$ inside the smaller diamond with
   boundary height divisible by six. The domain contains the origin, is
   simply connected and has only even boundary vertices. When it exists,
   we [subtract the boundary height](Coupling/SignedExteriorInitiation.lean#L109-L119)
   and sample a uniform height in $G$.
2. With the roles of the two heights exchanged, we [reveal their absolute
   values in order](Coupling/OrderedInteriorCoupling.lean#L107-L116). Inside
   $G$ we look for an even boundary on which the second height is zero.
   We [keep the strict interior unobserved](Exploration/FirstSearchProtection.lean#L50)
   and [sample one common interior](Coupling/TerminalCommonInterior.lean#L38-L49).
3. We [restore the signed exterior](Coupling/SignedSearchContinuation.lean#L35-L53).
   The smaller height has its original uniform law for every exterior record,
   including when the first search fails.

For deterministic sets $I\subseteq K$ in the smaller diamond, let $p$ be the
probability that $G$ exists and contains $K$. Let $q$ be the probability
that the smaller height has an admissible zero-boundary domain in $K$
containing $I$ and the origin. Writing $f$ and $g$ for the coupled colourings,
we [prove](Coupling/DiamondSearch.lean#L39-L50)

$$
\mathbb P\bigl(\exists v\in I,\ f(v)\ne g(v)\bigr)\le 1-pq.
$$

For the corresponding exploration see Ray–Spinka, §4.2,
[Step 1](https://arxiv.org/html/2004.00028v1#S4.SS2.p4),
[Step 2](https://arxiv.org/html/2004.00028v1#S4.SS2.p5),
[Step 3](https://arxiv.org/html/2004.00028v1#S4.SS2.p6), pp. 15–16,
and the [independence argument](https://arxiv.org/html/2004.00028v1#S4.SS2.p9), p. 17.

## From repeated attempts to Proposition 3.12

In the second search above we require height zero. In the full exploration
we also have to continue after a nonzero multiple of six, translate the
heights and repeat inside the retained domains. For this repeated procedure
we still assume the joint law with its history, exterior independence and
the [two conditional estimates](CitedLocalMixing.lean#L56-L62) on loss of
scale and success within two iterations. See Ray–Spinka,
[(4.7), p. 17](https://arxiv.org/html/2004.00028v1#S4.E7) and the argument
around [(4.8), pp. 17–18](https://arxiv.org/html/2004.00028v1#S4.E8).

Using these hypotheses, we prove a [power bound for disagreement on a
box](CitedLocalMixing.lean#L132) and [weak convergence on diamonds](Limit/DiamondLimit.lean#L216).
Assuming [translation invariance](Section3ColoringLimit.lean#L28-L32), we
prove [maximal entropy](Limit/DiamondMass.lean#L187-L221). Using
[uniqueness](../TorusLimit/CommonLimit/MaximalColoringEntropy.lean#L24-L35),
we [identify the limit](Section3ColoringLimit.lean#L36) and prove
[local mixing for the rectangular torus limit](Section3ColoringLimit.lean#L52).
See Ray–Spinka, [§1, p. 2](https://arxiv.org/html/2004.00028v1#S1.p5),
[Proposition 2.2, p. 3](https://arxiv.org/html/2004.00028v1#S2.Thmthm2)
and the [paragraph after Theorem 3.1, p. 5](https://arxiv.org/html/2004.00028v1#S3.p4).
