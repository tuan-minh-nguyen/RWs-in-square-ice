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

## References in the earlier notes

We retain the following numbering for references in the
[notes on external results](EXTERNAL_DKKLM_DCHLRR_INPUTS.md).
Several of these results are now proved in the project. For their current
status see the [verification table](../../README.md#verification-status).

| ID | Result | Application |
|---|---|---|
| E1 | DKKLM Theorem 2.2 and discussion after (6): the full-plane square-ice state as a balanced-torus weak limit, with translation, lattice-isometry, and reversal symmetries | Definition of `pi`, drift centering, stationary environment, height variance limit |
| E2 | DCHLRR Theorem 1.1: uniform logarithmic height-variance bounds | `prop:height.variance`; later transverse-energy normalization |
| E3 | DKKLM Definitions 14.4--14.5, Theorem 17.1(i)--(ii), Lemmas 14.7 and 18.7(iii): bounded complementary components, conditional independent symmetric signs, and arrow-marginal identification | `prop:spin.rep` and all conditional cancellations |
| E4 | DKKLM Definition 20.1 and Lemma 20.4(iv), plus Theorem 17.1 convergence: nested external boundaries and alternating selected signs | `lem:nested.external.circuits`, same-scale counting |
| E5 | DKKLM Lemma 19.1 and Theorem 19.7: alternating rectangle-crossing and quadratic arm tails, including exponents `q_cr`, `beta` | `prop:DKKLM.crossing.arm.tails`, radius and count estimates |
| E6 | Ray--Spinka Section 3.1, Proposition 2.2, Theorem 3.1, and Section 4.2 (4.7)--(4.8): height/proper-3-colouring correspondence, infinite-volume identification, and two-region coupling/mixing | Local reconstruction and `celmix` inputs to cell comparisons |
| E7 | DKKLM Corollary 16.6 and Theorem 17.1(vi): opposite selected-spin circuit events with uniform positive probability | Lower comparison in `celwide` |
| E8 | Discrete Mikhlin multiplier theorem (Amri--Kerfaf Theorem 2.8) and Calderon--Coifman--Weiss transference for the augmented measure-preserving `Z^2` action | `lem:mult` (1p estimates), hence `celmass2` |
| E9 | Conditional Khintchine inequalities at finite moment order | `prop:band.moments` and later higher-moment/maximal bounds |
| E10 | Planar circuit/Jordan and dual-lattice facts invoked as “planar duality” | Component potentials, fills, nesting, and circuit comparisons |

We retain the [former proof plans and intermediate calculations](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/blob/ded8618dc45198e06041f66be0aa27cc015b6561/results/formalization/DEPENDENCIES.md)
with the corresponding revision.
