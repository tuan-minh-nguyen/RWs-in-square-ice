# Hypotheses of Theorem 1.1 and Corollary 1.2

We state both results in [PlanarLocalLimit.lean](../../SquareIce/Analysis/PlanarLocalLimit.lean).
We quantify over the same probability law and assume the following results.

| Assumption | Role in the proof |
| --- | --- |
| [Rectangular torus limit](../../SquareIce/TorusLimit/RectangularTorus.lean) | Following [DKKLM, discussion after (6)](https://arxiv.org/pdf/2603.06268#page=8), we assume convergence of the unrestricted rectangular torus laws as both sides tend to infinity. |
| [Proper three-colourings](../../SquareIce/Probability/Section3ColoringLimit.lean) | We assume uniqueness of the translation-invariant law of maximal entropy and convergence of the finite-domain colouring laws to a law of maximal entropy. |
| [Ray–Spinka](../../paper/main.tex#L4396) | We assume the finite exploration with its conditional estimates, uniformly in the scales. |
| [Duminil-Copin, Kozlowski, Lammers and Manolescu](../../paper/main.tex#L4379) | We assume the ordered crossing bound in [Lemma 19.1](https://arxiv.org/pdf/2603.06268#page=76) and the conditional quadratic arm bound in [Theorem 19.7](https://arxiv.org/pdf/2603.06268#page=79) for the unpinned spin law. |
| [Whitt, Theorem 2.1(ii)](https://doi.org/10.1214/07-PS122) | For Theorem 1.1 alone we assume the [planar martingale functional central limit theorem](../../SquareIce/Analysis/PlanarMartingaleFCLT.lean) with a standard Brownian motion as limit. |

We give the quantifiers of the first four assumptions in
[PlanarRateLimit.lean](../../SquareIce/Analysis/PlanarRateLimit.lean).
Using these assumptions, we prove the conditional component-sign law, the
mixing estimate and the required bounds on the cells of Section 6.
In [PlanarInvariancePrinciple.lean](../../SquareIce/Analysis/PlanarInvariancePrinciple.lean)
we verify the hypotheses of Whitt’s theorem for the compensated walk.
We prove Corollary 1.2 independently of Whitt's theorem.

## Application of the crossing and arm bounds

In [Proposition 3.4](../../SquareIce/Probability/Section3CrossingArmTails.lean)
we use the full width $w$ of a rectangle. In [DKKLM, (278)](https://arxiv.org/pdf/2603.06268#page=65)
the width parameter is $w/2$. We apply Lemma 19.1 for $w\ge2$.
For $1\le w<2$, we have at most $48$ starting vertices in an alternating
family of even length. Taking $q=\max\{1-c^{48},47/48\}$, we have
$2q^m\ge1$ for $m\le24$. For $m>24$ the event is empty.

We take the exterior event to be the entire space in (342) for the
unconditional arm estimate. For the [signed circuit estimate](../../SquareIce/Analysis/PlanarUnpinnedCircuit.lean)
we take $R=2r$ and $m=1$ in the same inequality. On the event $K_{2r,r,x}=0$
we have a positive outer circuit and a negative inner circuit. Hence, for
either sign and every event $E$ measurable with respect to the exterior even
spins, we have

$$
\mathbf P(E\cap\{\text{a circuit of the prescribed sign surrounds }x\})
\ge (1-2^{-\beta})\mathbf P(E).
$$

Both circuits lie in the annulus with radii $r$ and $2r$, where $r\ge4$.

## Deferred proofs

We record the [crossing and arm estimates](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/blob/d42de99b7d9b7a818c4437dadd746578165faafb/results/formalization/PROP34_COMPLETION_PLAN.md)
and the [cylinder calculations](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/blob/d42de99b7d9b7a818c4437dadd746578165faafb/results/formalization/PROP34_BETHE_NORMALIZATION_20261209.md)
for the later formalisation of the cited results.
The [drafts on crossings and the Ray–Spinka coupling](../../development/SquareIce)
are outside the verified proof of Theorem 1.1.
