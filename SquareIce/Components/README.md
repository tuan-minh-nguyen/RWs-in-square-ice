# Component signs, potentials and height cutoffs

We follow [Section 2.1](../../paper/main.tex#L381) and the
[scale decomposition in Section 3](../../paper/main.tex#L663).
For the statements checked in Lean, see [tests/Manuscript.lean](../../tests/Manuscript.lean).

## From arrows to component potentials

1. In [Height.lean](../Height.lean) we reconstruct the height from the arrows
   and fix its value at the origin to be zero. We check [measurability of the
   height at each face](Heights/HeightCylinderMeasurability.lean). In [SpinSigns.lean](Signs/SpinSigns.lean)
   we prove `spin_height`. On an edge from an even face to an odd face,
   the height increment is the product of their spins.
2. In [AgreementComponents.lean](Geometry/AgreementComponents.lean) we join
   diagonally adjacent even faces with equal spins. We prove that the odd
   spin is constant on each component of the complementary graph.
3. In [Core.lean](Core.lean) and [Representation.lean](Representation.lean)
   we construct a finitely supported potential from the component one-form
   under the stated geometric hypotheses. For [Proposition 3.2](../../paper/main.tex#L974)
   we verify these properties for [bounded planar components](../TorusLimit/PlanarComponentPotentials.lean).
   We prove [nesting and alternation of the exterior signs](../TorusLimit/O1PhysicalNestingAlternation.lean)
   in Lemma 3.3.

## Which assumptions enter the proofs?

| Result | Hypotheses and proof |
| --- | --- |
| Finite sign law | In [SignLaw.lean](SignLaw.lean) we take a uniform finite ensemble closed under [component flips](Signs/Flip.lean). Given the even spins, we prove that the signs of distinct marked components are independent and symmetric. |
| [Proposition 3.1](../../paper/main.tex#L825) | Assuming the unrestricted rectangular torus limit and uniqueness of the stationary proper three-colouring law of maximal entropy, we prove almost sure boundedness of the planar components and the conditional sign law in [`paperComponentSigns`](../TorusLimit/RectangularLimitOddComponentFiniteness.lean). See [TorusLimit](../TorusLimit/README.md). |
| [Proposition 3.4](../../paper/main.tex#L1109) | We assume the [DKKLM crossing and arm estimates](../DKKLM/README.md) for the unpinned spin law. We [transfer the bounds to the anchored height](../Probability/Section3CrossingArmTails.lean) and specialise them to the [rectangles and annuli used below](../Probability/Section3ComponentEstimates.lean). |

## Radii, crossings and counts

We fill the holes of a bounded planar component. Its radius is one plus
the diameter of this filled region in the maximum norm. We prove in
[PlanarDualRadius.lean](../TorusLimit/PlanarDualRadius.lean) that the planar
radius exceeds the [lattice radius](Geometry/DualFill.lean) by exactly two.
We account for this shift when selecting [radius intervals](Radius/RealPlanarRadiusCutoff.lean).

* For [Lemma 3.5](../../paper/main.tex#L1131) we consider the annulus of radii
  $4$ and $L/8$ about an odd face. Using the arm estimate with exponent
  $\beta$, we bound the [probability that the planar radius exceeds $L$](Annuli/ContinuousArmSourceProbability.lean)
  by $2(32/L)^\beta$ for $L\ge64$.
* In [RealPlanarSameScaleCount.lean](RealPlanarSameScaleCount.lean) we count
  components whose potential is nonzero at a given face and whose radius
  belongs to $(t,2t]$. In [Lemma 3.6](../../paper/main.tex#L1157), for $t\ge32$,
  we bound this count by two plus the
  [ordered crossing count](Crossings/OrderedRectangleCrossings.lean) in one of
  four rectangles. Under the crossing estimate we prove the exponential tail
  and uniform moments for all $t\ge1$ in [Corollary 3.7](../../paper/main.tex#L1221).

## Bands and cutoffs

For $1\le R<L$ we sum the signed component potentials over a [band
of radii](../../paper/main.tex#L1248) $(R,L]$ or up to a cutoff $L$. We mark every odd face and [divide each summand](Bands/ComponentNormalizedSaturatedBand.lean)
by the number of odd faces in its component. In this way we count each
component once.

| Result | Where to read the proof |
| --- | --- |
| Corollaries 3.8 and 3.10 | Assuming convergence of the even-torus laws, we prove [independence and centring of disjoint bands conditional on the even spins](Radius/EvenTorusPlanarRadiusIndependence.lean). The cutoff covariance vanishes at distances greater than $L$. |
| Masked increments | Assume that every odd component is finite. In [`cylinder_sub_eq_masked_height`](Radius/RealPlanarRadiusMasking.lean) we retain the height increment precisely when the component at the odd endpoint has radius in the chosen set. |
| Proposition 3.9 | Using the [moment estimates](Moments/), the crossing and arm bounds and the conditional sign law, we prove [uniform bounds on the moments of order $2p$](Radius/RealPlanarRadiusMoments.lean) for every integer $p\ge1$. |
| Transverse energy | We compute the [transverse multiplier](Radius/Transverse.lean). For the spectral estimates see [Analysis](../Analysis/README.md). |

## Local reconstruction and mixing

For [Proposition 3.11](../../paper/main.tex#L1460) we look for two nested
circuits of opposite signs. We determine this event from the
[checkerboard phase and nearby arrows](PhaseLocalReconstruction.lean).
On this event we [reconstruct the components and their potentials](Locality/ActualLocalReconstruction.lean)
for odd faces in the central quarter-box.
Using the arm bound, we estimate the [failure probability at each phase](Annuli/ContinuousArmSourceProbability.lean).
For Proposition 3.12 and its additional hypotheses, see [Ray–Spinka](../RaySpinka/README.md).

## Finite tori and cell averages

In [GeneralNLocalFiniteEnergy.lean](FiniteEnergy/GeneralNLocalFiniteEnergy.lean)
we pair the two possible heights when the four neighbouring heights agree.
We count the [remaining configurations](Residuals/FrozenResidual.lean)
separately. In [CrossingFirstMoment.lean](Crossings/CrossingFirstMoment.lean)
we bound the probability of an event that excludes an all-plus left boundary,
assuming the stated finite-energy inequality. We apply this bound to both
alternating crossings and [ordered crossings](Crossings/ConditionalOrderedFirstPair.lean).

In the [four-by-four example](FiniteEnergy/ActualFiniteOrbitBand.lean) we
choose a uniform translate of a height with one defect. The second moment
of the band $(1/2,1]$ at $(1,0)$ is $3/4$. We prove reflection invariance
and exhibit a transposed environment outside the orbit.

In [NativeMeanCellDuality.lean](CellSymmetry/NativeMeanCellDuality.lean)
we prove the product bound for the two diagonal entries from Young's
inequality. We apply it [after averaging over both phases](SaturatedBands/FairNormalization.lean).
For the subsequent cell estimates, see [cutoff data](Radius/RadiusCutoffCellData.lean),
[phase averages](SaturatedBands/) and
[residual estimates](Residuals/).
