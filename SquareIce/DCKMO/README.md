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

We lift the [unexplored cylinder components to planar domains](Circuit/CylinderComponentLaw.lean#L518)
and [count the triples of slices with small row intersections](../SixVertex/Cylinder/ClusterSeparation.lean#L715).
We construct the [simple circuit bounding each component cut out by a rectangle](Circuit/SliceDomains.lean#L23)
and prove that a [side arc crossing the slice follows its clipped boundary](Circuit/SliceDomains.lean#L382)
if its first edge lies on that boundary. Between disjoint side paths, we
[find a row interval joining the sides](Circuit/SliceDomains.lean#L157) and prove that
[every bottom-to-top walk meets such an interval](Circuit/SliceDomains.lean#L232).
These are steps in [§4.2, pp. 4164–4168](https://ems.press/content/serial-article-files/48216?nt=1#page=34).

- In a quadrilateral with short top and bottom arcs, we bound the probability of a low crossing
  below by $1/7776$ under the stated boundary inequalities. Using positive association and
  exact conditioning, we combine such bounds over the observations that determine the high crossings.
  [Single quadrilateral](Bridge/StripComparison.lean#L210) · [Lower count](Circuit/SliceObservation.lean#L61) ·
  [Lemma 4.4, pp. 4168–4170](https://ems.press/content/serial-article-files/48216?nt=1#page=38)
- We record paths above a height cap from the outer rows and also record their neighbours.
  Using the [exact conditional law](Circuit/SliceObservation.lean#L189), we lift the remaining
  components to [planar domains with capped traces](Circuit/CappedComponentLaw.lean#L383),
  each within one triple. We [bound the crossing probability of each component](Circuit/CappedComponentLaw.lean#L227)
  by twice the probability in the infinite strip. Distinct pairs of original components and triples
  give [distinct unobserved components](Circuit/SliceObservation.lean#L314) when they retain faces in
  their respective triples. We [multiply the conditional bounds](Circuit/SliceComparison.lean#L25)
  and [average over the exterior observations](Circuit/SliceComparison.lean#L157).
  [Lemma 4.5, pp. 4170–4171](https://ems.press/content/serial-article-files/48216?nt=1#page=40)

Using [the two count inequalities](Strip/FromCylinder.lean#L54) and the free-energy bound,
we prove the [calculation of (4.8)](Strip/FromCylinder.lean#L72) and the
[reduction to the height-102 flat-square bound](Strip/FromCylinder.lean#L94).
We then obtain the [full-plane circuit bound](../DKKLM/Annulus/CircuitBoundFromDCKMO.lean#L250).
We still need to select the three quadrilaterals together in each cylinder component
and prove that the low crossings in the outer slices isolate the required high crossings
in the middle slices. This selection must verify both counts on the same cylinder revelation.

## Modules that directly import these results

| Importing module | Imported results and their use |
| --- | --- |
| [OutermostDiagonal](../RaySpinka/Geometry/OutermostDiagonal.lean#L220) and [DiagonalCells](../RaySpinka/Geometry/DiagonalCells.lean#L143) | We [extract a simple cycle of exposed sides](Geometry/BoundaryCycle.lean#L79) and prove [connectivity inside the cycle](Geometry/CycleConnectivity.lean#L415) for the loop count in [Ray–Spinka, Proposition 4.1](https://arxiv.org/html/2004.00028v1#S4.E1). |
| [Proposition41ClosePairGeometry](../RaySpinka/Geometry/Proposition41ClosePairGeometry.lean#L321-L341) | We [translate the height by an even integer](BoundaryPushing.lean#L203-L206) so that the inner loop has height two in the [close-pair argument of Ray and Spinka, proof of Proposition 4.1, p. 14](https://arxiv.org/pdf/2004.00028v1#page=14). |
| [Cylinder paths](../SixVertex/Cylinder/Paths.lean#L607-L613) | We [select two short upward paths](Circuit/HighHeightCombinatorics.lean#L188-L194) that divide the excess of upward crossings equally ([proof of Lemma 4.2, p. 4161](https://ems.press/content/serial-article-files/48216?nt=1#page=31)). |
| [DKKLM, square boundary trace](../DKKLM/Square/Trace.lean#L1-L3) | The imports cover [boundary traces](Comparison/BoundaryTraceLaw.lean#L283-L288), [domains generated by primal vertices](Geometry/PrimalDomains.lean#L25-L36) and [least height extensions](Comparison/LevelRaisedMinimum.lean#L310-L314). We prove the [perimeter bound on the absolute height](../DKKLM/Square/Trace.lean#L352-L358) in [Duminil-Copin, Kozlowski, Lammers and Manolescu, Lemma 16.5, (294), p. 69](https://arxiv.org/pdf/2603.06268v1#page=69). |
