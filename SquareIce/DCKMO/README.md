# Square-ice crossings and circuits

We follow Duminil-Copin, Karrila, Manolescu and Oulamara (DCKMO),
[*Delocalization of the height function of the six-vertex model*](https://doi.org/10.4171/JEMS/1436),
J. Eur. Math. Soc. **26** (2024), 4131–4190. At square ice, each of the six vertex configurations has weight one.

For the finite cylinder, see the [transfer matrices and crossing estimates](../SixVertex/README.md).

## From a strip crossing to a circuit

1. Conditioning on the [boundary heights](Comparison/BoundaryTraceLaw.lean#L199-L203),
   we recover the uniform law inside the domain
   ([Proposition 2.1, p. 4141](https://ems.press/content/serial-article-files/48216?nt=1#page=11)).
   We compare nearest-neighbour crossings after [fixing more boundary values](Comparison/CrossingComparison.lean#L164-L170)
   or [restricting the domain](Comparison/DomainChange.lean#L279-L292)
   ([Proposition 2.6 and Corollary 2.7, p. 4144](https://ems.press/content/serial-article-files/48216?nt=1#page=14)).
2. We construct the [strip law](Strip/Limit.lean#L359-L377) by taking limits of finite rectangles.
   Using the [crossing estimate for symmetric quadrilaterals](Geometry/QuadProbability.lean#L252-L270),
   we bound the [probability of a high crossing between two boundary intervals](Slit/Bound.lean#L349-L358)
   ([Lemma 3.3, p. 4147](https://ems.press/content/serial-article-files/48216?nt=1#page=17),
   [Proposition 3.4, p. 4148](https://ems.press/content/serial-article-files/48216?nt=1#page=18)).
3. At even strip heights, we join [bridges](Bridge.lean#L406-L413) into a
   [long crossing](Comparison/UntrimmedCrossing.lean#L187-L193)
   ([Lemma 3.7 and Proposition 3.6, p. 4155](https://ems.press/content/serial-article-files/48216?nt=1#page=25)).
   We combine [four rectangle crossings](Circuit/FourRectangleCircuit.lean#L36-L49)
   into a [circuit around the centre](Circuit/FlatStripCircuit.lean#L246-L258)
   ([Theorem 3.1, (3.1), p. 4146](https://ems.press/content/serial-article-files/48216?nt=1#page=16),
   [§3.5, p. 4158](https://ems.press/content/serial-article-files/48216?nt=1#page=28)).

In a separate argument, we take as an **explicit hypothesis** the [special case for nonnegative heights prescribed on the full boundary](Circuit/GeneratedDomainApplication.lean#L90-L99)
of [Theorem 1.4, (1.1), p. 4137](https://ems.press/content/serial-article-files/48216?nt=1#page=7).
Under this hypothesis we prove uniform lower bounds at [height 102 on the flat square](Circuit/GeneratedDomainApplication.lean#L370-L375)
and [height 100 with zero heights on the even boundary](Circuit/GeneratedDomainApplication.lean#L449-L460).

## From the cylinder to the middle strip

We prove that [each lifted unrevealed component is the interior of a simple circuit](Circuit/ComponentBoundary.lean#L215).
In every compatible filling, [the circuit vertices in rows from the bottom up to the row below the top have height at most four](Circuit/ComponentBoundary.lean#L351).

We construct the [simple circuit of each rectangular clip](Circuit/SliceDomains.lean#L24).
The [clipped boundary inherits the height bound inside the rectangle](Circuit/ComponentBoundary.lean#L431).
A path crossing a triple [selects one component of that triple and one crossing component in each of its slices](Circuit/SliceDomains.lean#L116).
We prove [nesting for arbitrary middle and triple components](Circuit/SliceDomains.lean#L168) and
show that a [side arc continues along the clipped boundary](Circuit/SliceDomains.lean#L510)
if its first edge lies on that boundary. Between disjoint side paths, we
[find a row interval joining the sides](Circuit/SliceDomains.lean#L268) and prove that
[every bottom-to-top walk meets the interval](Circuit/SliceDomains.lean#L343).
We [count the triples with small row intersections](../SixVertex/Cylinder/ClusterSeparation.lean#L715) and
[fit each sufficiently short entrance interval and its end faces inside a slit](Circuit/CylinderComponentLaw.lean#L695).
[§4.2, pp. 4164–4168](https://ems.press/content/serial-article-files/48216?nt=1#page=34)

Using [separators across a row](Circuit/SliceSelection.lean#L169), we
[choose a single slice component crossed by every path between the two terminals](Circuit/SliceSelection.lean#L552).
The [top faces form an interval](Circuit/ComponentBoundary.lean#L285), so
[the same choice works for every top endpoint of a rooted crossing](Circuit/FixedCylinderSlice.lean#L132).
For [at least half the component and triple pairs](Circuit/MiddleSliceComparison.lean#L327),
we choose the middle domains from the revelation. In every compatible
filling with alternating crossings at height $K$, the chosen middle
domains have ordinary crossings at height at least $K-1$.

- We [determine the ridge event from the sublevel observations](Circuit/SliceObservation.lean#L384).
  In a middle quadrilateral, [absence of a low crossing between its sides gives a high crossing](Circuit/OuterSliceFences.lean#L238)
  from bottom to top at one unit below the threshold. For short outer-slice entrances,
  the [slit estimate with the exact observed trace](Comparison/CappedTraceComparison.lean#L267)
  bounds the probability of a high crossing by $1-1/7776$ under the stated boundary inequalities.
  [Lemma 4.4, pp. 4168–4170](https://ems.press/content/serial-article-files/48216?nt=1#page=38)
- If high paths cannot cross either outer slice of a selected triple domain,
  the [observation from the outer rows leaves its middle domain unobserved](Circuit/OuterSliceFences.lean#L148).
  Using positive association after the middle observations, we combine the
  [lower bounds for the two outer-slice events](Circuit/MiddleSliceComparison.lean#L588)
  for each selected pair.
- On the same lift, when the fences hold, each connected middle domain
  lies in a single component left unobserved. Different
  [pairs of a triple and an original component](Circuit/SliceObservation.lean#L313)
  give different components. Using the [capped planar laws](Circuit/CappedComponentLaw.lean#L383),
  we [multiply the high-crossing bounds and average over the observations](Circuit/MiddleSliceComparison.lean#L423).
  [Lemma 4.5, pp. 4170–4171](https://ems.press/content/serial-article-files/48216?nt=1#page=40)

Given a selection containing at least half of the pairs, we
[convert these estimates to the powers in the two count inequalities](Strip/FromCylinder.lean#L25).
Together with the free-energy bound, they give (4.8) and the
[reduction to the height-102 flat-square bound](Strip/FromCylinder.lean).
The flat-square bound supplies the [full-plane circuit bound](../DKKLM/Annulus/CircuitBoundFromDCKMO.lean#L250).

To apply the two count bounds to these domains, we still need to
identify the side arcs for the sublevel observations and fit the three
entrances in the counted row intervals on the same pairs. We must
also verify the two outer-slice bounds with the boundary traces after
the middle observations.
The cited case of [Theorem 1.4](https://doi.org/10.4171/JEMS/1436) remains an explicit hypothesis.

## Modules that directly import these results

| Importing module | Imported results and their use |
| --- | --- |
| [OutermostDiagonal](../RaySpinka/Geometry/OutermostDiagonal.lean#L220) and [DiagonalCells](../RaySpinka/Geometry/DiagonalCells.lean#L143) | We [extract a simple cycle of exposed sides](Geometry/BoundaryCycle.lean#L79) and prove [connectivity inside the cycle](Geometry/CycleConnectivity.lean#L415) for the loop count in [Ray–Spinka, Proposition 4.1](https://arxiv.org/html/2004.00028v1#S4.E1). |
| [Proposition41ClosePairGeometry](../RaySpinka/Geometry/Proposition41ClosePairGeometry.lean#L321-L341) | We [translate the height by an even integer](BoundaryPushing.lean#L203-L206) so that the inner loop has height two in the [close-pair argument of Ray and Spinka, proof of Proposition 4.1, p. 14](https://arxiv.org/pdf/2004.00028v1#page=14). |
| [Cylinder paths](../SixVertex/Cylinder/Paths.lean#L607-L613) | We [select two short upward paths](Circuit/HighHeightCombinatorics.lean#L188-L194) that divide the excess of upward crossings equally ([proof of Lemma 4.2, p. 4161](https://ems.press/content/serial-article-files/48216?nt=1#page=31)). |
| [DKKLM, square boundary trace](../DKKLM/Square/Trace.lean#L1-L3) | The imports cover [boundary traces](Comparison/BoundaryTraceLaw.lean#L283-L288), [domains generated by primal vertices](Geometry/PrimalDomains.lean#L25-L36) and [least height extensions](Comparison/LevelRaisedMinimum.lean#L310-L314). We prove the [perimeter bound on the absolute height](../DKKLM/Square/Trace.lean#L352-L358) in [Duminil-Copin, Kozlowski, Lammers and Manolescu, Lemma 16.5, (294), p. 69](https://arxiv.org/pdf/2603.06268v1#page=69). |
