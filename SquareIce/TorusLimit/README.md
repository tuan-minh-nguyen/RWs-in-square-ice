# From finite tori to the square-ice law on the plane

We compare the uniform laws on unrestricted, balanced and zero-winding
tori. We also study the planar components of the agreement graph in
[Section 3](../../paper/main.tex#L663).

## The limit law and the height variance

1. In [RectangularTorus.lean](RectangularTorus.lean) we define the uniform
   arrow laws on rectangular tori. Their square specialisations agree with
   the [unrestricted all-size and even-size laws](TorusWeakLimit.lean).
   In [CylinderWeakConvergence.lean](CylinderWeakConvergence.lean) we prove
   that convergence of the probabilities of finite arrow cylinders determines
   the weak limit. We apply this criterion to the winding sectors in
   [CylinderUniquenessTransfer.lean](CylinderUniquenessTransfer.lean).
2. In [Entropy](Entropy/) we count proper three-colourings of finite boxes
   and torus configurations. We prove the equality of the three limiting
   logarithmic counts per site in [TorusEntropy.lean](Entropy/TorusEntropy.lean).
3. In [CommonLimit](CommonLimit/) we study the entropy of the restrictions
   of a probability law to finite boxes. We prove maximality for the
   limiting colouring laws. We assume
   [uniqueness among stationary laws of maximal entropy](CommonLimit/MaximalColoringEntropy.lean)
   as in [Ray and Spinka, p. 2](https://arxiv.org/html/2004.00028v1#S1.p5).
4. Using the rectangular counting bound and the entropy of square
   restrictions, we prove weak convergence for both side lengths tending
   independently to infinity. [Rectangular counting](Entropy/RectangularCounting.lean) ·
   [Rectangular limit](RectangularLimit.lean)
5. In [ConditionalCylinderMixing.lean](ConditionalCylinderMixing.lean) we
   compare the uniform laws before and after imposing winding constraints.
   In [CommonLimitConstruction.lean](CommonLimitConstruction.lean) we identify
   the common limit and transfer the zero-winding height bounds to the
   unrestricted law for [Proposition 2.1](../../paper/main.tex#L429).

## Component signs, potentials and nesting

| Manuscript | Where to read the proof |
| --- | --- |
| [Proposition 3.1](../../paper/main.tex#L825) | In [RectangularLimitOddComponentFiniteness.lean](RectangularLimitOddComponentFiniteness.lean) we prove almost-sure boundedness of the components and the conditional fair sign law. |
| [Proposition 3.2](../../paper/main.tex#L974) | In [PlanarComponentPotentials.lean](PlanarComponentPotentials.lean) we construct the finitely supported potential of a bounded component and recover the edge increments. |
| [Lemma 3.3](../../paper/main.tex#L1038) | In [O1PhysicalNestingAlternation.lean](O1PhysicalNestingAlternation.lean) we prove strict nesting and alternation of the signs. |

In [PlanarBoundary](PlanarBoundary/) we distinguish the exterior boundary
from the boundaries of holes. We [order the exterior edges](PlanarBoundary/Noncrossing.lean)
and [identify the region enclosed by the circuit](PlanarBoundary/Enclosure.lean).
We prove the winding argument once in [Reachability.lean](PlanarBoundary/Reachability.lean).

In [CommonLimit/PlanarComponents](CommonLimit/PlanarComponents/) we use
the common limit law to study component signs, radius intervals and exterior
circuits. In [CommonLawNativeRealization.lean](CommonLimit/PlanarComponents/CommonLawNativeRealization.lean)
we construct the sign law on the same probability space as the torus limit.
In [CommonLawDyadicExterior.lean](CommonLimit/PlanarComponents/CommonLawDyadicExterior.lean)
we combine the almost-sure statements for all dyadic radius intervals.

See also [DKKLM](../DKKLM/README.md) for the crossing estimates and
[Ray–Spinka](../RaySpinka/README.md) for local mixing.
