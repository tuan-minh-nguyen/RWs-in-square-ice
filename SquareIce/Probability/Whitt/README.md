# Planar martingale functional central limit theorem

We [prove in Lean](../../Analysis/Martingale/MartingaleFCLT.lean#L72-L88) the
[planar case](../../Analysis/Martingale/MartingaleFCLT.lean#L29-L57) of
W. Whitt, *Proofs of the martingale FCLT*, Probability Surveys **4** (2007),
§2, [Theorem 2.1(ii)](https://arxiv.org/html/0712.1929v2#S2.Thmtheorem1),
pp. 270–271, used in [Theorem 1.1](../../Analysis/PlanarLocalLimit.lean#L151-L171).

Let $M_n$ be square-integrable planar càdlàg martingales starting at zero
on a common probability space.
For each $n$ we take both coordinates and all four compensated products
with respect to the same filtration. We assume continuous predictable
covariations of locally bounded variation, starting at zero and integrable
at every time. In Whitt's
[jump conditions (4)–(5)](https://arxiv.org/html/0712.1929v2#S2.E4), p. 270,
the covariation jumps thus vanish. For every $n$ and positive integer $m$
we assume integrability of the supremum below and require

$$
\mathbb E\!\left[\sup_{0<t\le m}\lVert M_n(t)-M_n(t-)\rVert^2\right]\longrightarrow 0,
$$

where we take the Euclidean norm. In
[(6)](https://arxiv.org/html/0712.1929v2#S2.E6), p. 271, we assume that at
each $t>0$ the diagonal covariations converge in distribution to $t$ and the
off-diagonal covariations to zero. For each finite $H\ge 0$ we assume that the
paths on $[0,H]$ are strongly measurable as random elements and prove
[joint convergence to standard planar Brownian motion](Planar/Path.lean#L23-L43)
in the Skorokhod $J_1$ topology on $[0,H]$, as in
[(7)–(8)](https://arxiv.org/html/0712.1929v2#S2.E7), p. 271.

## Proof

1. We choose an integer $m\ge H$ with $m>0$ and consider $M_n(mt)/\sqrt m$
   for $0\le t\le 1$. From the four compensated products we obtain
   [predictable quadratic variations](Planar/Scaling.lean#L113-L129) with limits
   $t$, $t$ and $2t$ for the two coordinates and their sum, respectively.
2. Using the maximal jump bound, we verify the
   [conditional Lindeberg condition](Scalar/Endpoint.lean#L23-L44) for both
   coordinates on [common deterministic partitions](Planar/Sampling.lean#L24-L39).
3. By polarisation we determine the conditional covariances. We apply the
   [scalar martingale central limit theorem](Scalar/MartingaleCLT.lean#L1092-L1100)
   to linear combinations of both coordinates at finitely many times and obtain
   [joint finite-dimensional convergence](Planar/JointSums.lean#L170-L213).
4. Using [tightness of the linear interpolations](Planar/Polygon.lean#L74-L85)
   and the [approximation in probability](Planar/Approximation.lean#L56-L80),
   we [return to the original time interval](Planar/Path.lean#L51-L65).
   We [construct the limit](PlanarBrownian.lean#L212-L217) from two independent
   copies of a [real Brownian motion](Brownian/Existence.lean#L112).

## Application to Theorem 1.1

For almost every augmented environment we [verify the hypotheses for the
compensated walk](../../Analysis/InvariancePrinciple/InvariancePrinciple.lean#L35-L68).
We then [remove the corrector](../../Analysis/InvariancePrinciple/CorrectorRemoval.lean#L71-L103),
pass from [dyadic to arbitrary times](../../Analysis/InvariancePrinciple/DyadicTransfer.lean#L66-L78)
and prove the [quenched and annealed limits on the half-line](../../Analysis/InvariancePrinciple/InfiniteLimit.lean#L29-L51).

See the [axiom checks](../../../tests/Main.lean#L10-L12) and
[sources of the adapted Lean proofs](../../THIRD_PARTY_NOTICES.md#martingale-limit-theorems-and-brownian-motion).
