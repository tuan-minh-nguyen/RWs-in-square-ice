# Completion strategy for Proposition 3.4

The target is the joint proposition in Section 3 of `paper/main.tex` over the
square-ice law $\pi$ at $\mathsf c=1$. We need $q_{\rm cr}\in(0,1)$ and
$\beta>0$ before quantifying over rectangles, centres, scales and thresholds.
We retain the factor two, the aspect ratio range $[1,48]$, and the inner and
outer radius shifts in $K_{R,r,x}$. The manuscript references are
Duminil-Copin, Karrila, Manolescu and Oulamara (DCKMO), DOI
[10.4171/JEMS/1436](https://doi.org/10.4171/JEMS/1436), and Duminil-Copin,
Kozlowski, Lammers and Manolescu (DKKLM),
[arXiv:2603.06268v1](https://arxiv.org/pdf/2603.06268v1).

## 1. Strip measures and crossings in DCKMO Section 3

Work with face heights of fixed checkerboard parity and unit nearest-neighbour
increments. In each strip, fix the top and bottom rows. For the raised
boundary in DCKMO Proposition 3.4, prescribe heights $0,1$ off the two
slits and cap the whole boundary at $k$. For a prescribed set $B$ with
values $\xi$, and $d_1$ the lattice distance, use the following extension
when the prescribed values satisfy the pairwise lattice distance bounds
and the checkerboard parity condition.

$$
H_k(x)=\min\left\{ k-((k-x_1-x_2)\bmod 2),\
                    \min_{b\in B}\bigl(\xi(b)+d_1(x,b)\bigr)\right\}.
$$

The second minimum is attained because the set of integers is nonempty
and bounded below. Use the triangle inequality for the Lipschitz bound
and the common parity of the terms for unit increments. Comparing along
lattice paths of length $d_1(x,b)$ inside the strip proves maximality of
the capped boundary values. Also construct the uncapped extension with
the second minimum alone. We use these two results for fixed boundaries,
for bounded strip exhaustion and for the reference configurations in
the comparisons of domains.

**Strip exhaustion.** Let the prescribed row heights be bounded by $M$
in absolute value and let the strip have height $n$. Vertical paths bound
the absolute height by $M+n$ in any finite truncation. Prescribe a
column from one reference height with the same two row traces. Place it
at distance greater than $2(M+n)$ from the finite block's vertical sides.
The prescribed values on the sides and the reference column satisfy the
distance bounds by this separation. Bounds involving the two fixed rows
follow from the old and reference heights on the strip. Using the
uncapped extension, we can therefore realize the prescribed column
for every admissible side trace. Uniform counting bounds its probability
conditionally on the fixed rows and the block exterior below by

$$
\delta_{n,M}=(2(M+n)+1)^{-(4(M+n)+1)(n+1)} .
$$

Take two independent uniform heights with the same prescribed rows, each
with its own fixed side values. At each selected column, condition on the
exterior of its resampling block in both samples. The two exact height
sets in that conditioning event form a product. The conditional
probability that both heights agree with the reference column is at
least $\delta_{n,M}^2$. If the selected columns are separated by at least
$2(M+n)+1$, failure at every previously tested column is determined by
these two exteriors. Averaging over the realized exterior values and
iterating bounds the probability of no common reference trace at $j$
columns by $(1-\delta_{n,M}^2)^j$.

Select $j$ columns on either side of the observed rectangle. When there
is a common reference trace on each side, take the least such column
from each set and exchange the two heights between them. The exchange
fixes each prescribed trace and preserves the set of common reference
columns. It is an involution and exchanges the two restrictions to
the observed rectangle. The absolute difference of the probabilities
of any event on that rectangle is therefore at most
$2(1-\delta_{n,M}^2)^j$.

Using the uniform absolute height bound and the closed height constraints,
we obtain compactness of the space of admissible infinite strip heights.
The finite laws with the reference height fixed outside their rectangles
have a weakly convergent subsequence. Events on a fixed finite set are
clopen, so their probabilities converge along this subsequence. The
finite comparison estimate holds for this limit with the same error.
Letting $j$ tend to infinity proves uniqueness, since finite
restrictions determine a probability measure on the strip. The same
estimate applies to a larger induced domain by conditioning on the
exterior and full boundary of a rectangle containing the selected
columns. The conditional law is exactly the uniform law of its
admissible fillings. Use widths increasing to infinity for unbounded
crossing events in the slit argument.

**Planar comparison.** We work on the generated graph of a quad whose
four ordered arcs form a simple circuit of the singly incident sides.
In the absence of the ordinary high crossing, start with all faces
reachable from the first arc at height at least $k$. Add the faces of
height parity $k$ on the first arc. Each edge between this set and its
complement has a low endpoint of parity $k-1$. Within a square, all
such low endpoints therefore coincide or are joined by a diagonal.

To find a low crossing, consider the low diagonal paths from the second
arc. Count the edges whose low endpoint is reachable by one of these
paths. The count in each square is even, and interior edges occur
twice. If the fourth arc cannot be reached, the boundary count is odd.
Thus a low diagonal crossing reaches the fourth arc. Inserting a face
at each diagonal step gives an ordinary crossing at height at most $k$.
For Lemma 3.3 use $k=0$, transport the latter crossing by the symmetry
and height negation, and compare the two exact boundary traces. The
ordinary nonnegative crossing then has probability at least $1/2$.
In the subsequent slit construction, verify the simple boundary and
the separation by the selected paths on each generated domain.

**Slit bound and gluing.** In DCKMO Lemma 3.5, classify the path by its
excursion relative to the two specified vertical lines. Expose the
outermost low paths and restrict to the remaining domain, verifying
that the choice is determined by the exposed values. The reflection
and boundary comparison in (3.7)–(3.8) reduce the conditional
probability to Lemma 3.3. Association for the four translated low
crossings and the three excursion alternatives gives Proposition 3.4
for aligned slits. Use inclusion for nearby offsets and the disjoint
reflected crossing for distant offsets. Then follow Lemma 3.7 and
Proposition 3.6 to join high crossings. For Lemma 3.7, condition on
absolute heights at the leftmost and rightmost crossings and use
boundary pushing before the sign comparison. In Theorem 3.1, restrict
using the low paths beside the long rectangle, shift the flat
boundary, and use four rotated rectangle crossings to make the
circuit in $\Lambda_{12n}\setminus\Lambda_{6n}$.

Use `RaySpinkaSourceQuadPathNormalization` and `RaySpinkaPlanarDualityM2`
for path normalization and the local step comparisons.
`RaySpinkaSymmetricQuadRSW` supplies probability comparison after
blocking is proved. Reuse `DCKMOFixedExteriorRestriction`,
`DCKMOCrossingComparison` and `DCKMODomainChange` for the finite laws.
The restriction of a uniform height to a region will always be
proved by a bijection of the actual height sets in the corresponding
conditioning event.

## 2. Cylinder probabilities to a high circuit on a flat square

Using `exists_planar_component_laws` and
`exists_planar_ordinary_crossing_slice`, we obtain the uniform planar
law of an unrevealed component and an ordinary path between any two
prescribed rows in its high crossing. The intermediate face of each
corner step stays in the component and retains height at least $k-1$.
Using `cylinderClosedLowerCluster_corner_height`, we identify the
revealed faces incident at corners as height one or two. Using
`exists_planar_revealedWalks_bracketing`, we obtain ordinary vertical
walks of revealed height-one and height-two faces between each high
start and its adjacent zero starts on both sides. The lifts preserve
their order at the bottom, including across the seam.

For the remaining slice geometry we need the two boundary paths of
each corner-enlarged component. We need to lift the incident fixed
faces consistently, select the lowest traversing component in each
triple of slices, and construct its three subregions. Using the
boundary order and first and last hits, we must prove that a high
cylinder crossing visits the chosen middle region and that a path
from it to either extreme row crosses the corresponding outer region.

Prove that the filled comparison quadrilaterals have disjoint row
traces across different components as in Lemma 4.3. Apply the
width count to those traces on all six rows of a triple. Each row
has $N$ faces and the width cutoff is $12N/n$, where $n$ counts the
high components. At least $n/2$ triples in every horizontal group
pass the cutoff. The earlier count for the unrevealed faces gives
the required estimate once the geometry gives disjointness for
the filled traces.

In each good triple expose the height-$k$ exploration of Lemma 4.4.
The slit comparison of section 1 gives a uniform lower bound for a
low crossing in each outer slice after the explored values are
fixed. Apply association to impose all such crossings. In Lemma 4.5
use the chosen extremal low crossings as the new boundary. Reveal
both paths and the exterior. We must verify the product law and the
boundary cap on the resulting middle domains. The local upper bound
`cappedExactBoundary_crossing_le_two_mul_outer` already compares a
realized capped trace to the larger flat domain. After subtracting an
even cap and losing two units of height, its probability costs a
factor of two. We still need the actual domains and entrance intervals
to apply this bound in the reference strip.

Write $p$ for that strip probability, $a$ for the constant in the low
crossing bound and $A$ for the alternating cylinder event. For $m$
slices, with $3\mid m$, the two estimates and Bayes' rule give

$$
p \ge \frac{a^6}{2}\,\mathbb P(A)^{6/(nm)} .
$$

The normalization in (4.9) is proved in
`eventually_cylinder_alternating_exploration_power_lower`. For slice
height $r\ge39168k$ and even spacing $k\ge4$, we set
$B=4\lfloor r/39168\rfloor$. With $n$ high crossings and $t$ triples of
slices, the circumference is $nB$ and the vertical extent is $3rt$.
The entrance length cutoff satisfies $12B+1\le2\lfloor r/408\rfloor$.
For all sufficiently large $n$ and then for all sufficiently large
$t$, a realized exploration has conditional alternating-crossing
probability $P$ satisfying

$$
P^{2/(nt)}\ge\exp\left(-156672\bigl(\kappa k^2+1\bigr)\right),
$$

where $\kappa$ is the quadratic coefficient in the square-ice Bethe
bound. Using the strip probability estimate once it is available and
`flatSquareCircuitProbability_height102_ge_middleStrip`, we obtain the
flat-square circuit lower bound at every sufficiently large integer
radius. The latter theorem already includes the radius adjustment and
height shift. The spacing $k$ must give the required middle-strip
height after the low-path comparison.

The needed output is the exact flat-square estimate currently
produced by
`exists_pos_flatSquareCircuitProbability_height102_of_dckmo`.
Its caller only uses the flat square with boundary $0,1$. Prove the
estimate there directly, then apply
`flatSquareCircuitProbability_le_outer` and the existing height-$100$
circuit inclusions. The general generated-domain theorem in
`DCKMOGeneratedDomainApplication` gives a second route to the same
estimate if its wider domain comparison is needed elsewhere.

## 3. Circuits under the spin law and rectangle exploration

Apply the verified conversion from the height-$100$ event to the
ordered intermediate even levels in DKKLM Lemma 16.5. Count the
configurations in the square enclosing the annulus, with its
homogeneous boundary. Use the finite-energy construction on bounded
radii and the large-radius estimate in (295)–(298).
`DKKLMSquareIntermediateCircuits`,
`DKKLMHighHeightCircuitTransport` and `DKKLMSmallScaleCircuitLaw`
provide these steps. Transport the bound via the homogeneous
boundary spatial Markov property and conditional association as in
DKKLM Corollary 16.6.

For the law identification, follow DKKLM Theorem 17.1 and Lemma 18.7.
Compare finite even-domain laws of both boundary signs using the first
surrounding homogeneous circuit and its inner Markov law. The
conditional circuit lower bound at disjoint doubled annuli makes the
probability of failure tend to zero. The same comparison on the
periodic law yields equality of finite spin and edge marginals in the
limit. At $\mathsf c=1$ identify the open edges with spin agreement
edges. The unpinned lift is `planeSpinLaw π`, with uniform two-valued
gauge. Its first marginal must be the arrow law of the proposition.

For association, use DKKLM Proposition 15.4 on fixed observations of
even spins and edges, and Lemma 18.5 on the periodic law used for the
comparison. Identify the actual finite-law weights with the
conditional spin and edge factors in (261)–(269) before applying the
verified conditional tower. At $\mathsf c=1$ the equal-spin edge
indicators are deterministic and increasing for the positive sign
and decreasing for the negative sign in the spin order. Preserve the
joint law in the limit by multiplying the conditional inequalities by
the probabilities of the observed events. The four-point condition
for the projected both-zero torus law fails in the example in
`DKKLMCircuitConditionedFourPointObstruction`. Use the finite
even-domain law, or the full periodic E8 law with its stated spin
factors, for this argument. The equality of the projected
normalized weight with the factorized law requires a proof on the
carrier on which it is applied.

For Lemma 19.4 use the enclosing circuit and the family of explored
domains within it as distinct geometric data. Their inner exposed
boundaries have homogeneous sign. Compare to the opposite-sign outer
boundary using the domain comparison and association. Check
compatibility and positive mass of each conditioning event in
the comparison. Partition the observation into finite spin and edge
assignments. On each positive-mass assignment, apply the ordinary
and polar spatial Markov properties to remove the determined regions
as in (329). Association and the uniform circuit bound give
(330)–(331). The incompatible overlap in
`DKKLMCrossingScarObstruction` identifies the condition that the
support of the explored boundary must satisfy.

For Lemma 19.1 choose the highest positive crossing and then the
highest crossing of the opposite sign below it, continuing until no
crossing exists. Prove equality with the ordered start-side event
using endpoint order, including clipping segments to rectangles with
real sides. On observing the paths down to a positive crossing,
retain the spins and edges on and above it and the buffered exterior.
Verify that the choice is determined by this observation. For
$w\le 1000$ use the finite-energy estimate below the crossing. For
larger $w$ place the chain of overlapping annuli from Figure 17 and
apply Lemma 19.4 with the signs appropriate to the exposed boundary.
A connected crossing from this path to the bottom blocks the next
negative horizontal crossing. Association gives an exponential
lower bound for that connection in the aspect ratio. Average over
the retained observations and iterate (332). For $\rho\le48$, take
$q_{\rm cr}=1-c_{\rm lin}^{48}$. The two-valued gauge transfers the
bound to the normalized arrow height with the factor two.

## 4. Quadratic arm bound and assembly

Use the buffered rectangle estimate and the uniform signed circuit
estimate on nested annuli. The existing
`exists_actualContinuousK_quadratic_tail_of_crossings_and_single_circuits`
combines them. Verify both premises on the same `planeSpinLaw π`,
with exterior tests at the stated distances and with real centres.
This gives the local geometric bound (340) and the threshold-one
bound. The tiled annulus inclusion (343), the decomposition into
25 disjoint families, and the exponential moment bound in the
existing quadratic proof give the estimate at a doubled radius.
Iterate the bound on disjoint annuli and use the radius shifts
in `actualContinuousK`. Reuse the gauge comparison in
`DKKLMAnnulusQuadraticTail` to obtain the factor two. Assemble the
rectangle estimate with this result in the exact manuscript
statement.

## Verified strip results

- `existsUnique_maximal_height_extension` and
  `existsUnique_greatest_slit_boundary` prove the cone minimum and
  the capped strip boundary construction.
- `exists_strip_height_with_reference_column` preserves the two boundary
  rows and the exterior of the resampling block. The corresponding
  uniform count inequality is `stripBlock_reference_column_probability_lower`.
- `stripHeightEquiv_of_fixed_column` proves the exact product of the
  conditional height supports. `pushForward_l1Dist_le_of_common_atom`
  proves the single-step contraction for the common column mass.
- `exists_strip_exchange` exchanges the restrictions on the observed
  rectangle by an involution on the pairs with common left and right
  reference columns. `abs_sub_finiteUniformMass_strip_of_clearance`
  bounds the difference of the two probabilities.
- `existsUnique_stripProbability` proves existence and uniqueness of
  the limit with quantitative convergence on finite sets.
  `exists_stripProbability_finite_domain_approximation` gives the same
  estimate for induced domains containing the buffered rectangle.

## Verified quad results

- `generatedFaceDiagonalGraph_adj_iff` identifies the diagonal steps by
  distance two in the source graph and a shared corner.
- `generatedFaceQuad_low_diagonal_crossing` proves the existence direction
  of DCKMO Remark 3.2. `generatedFaceQuad_low_ordinary_crossing` inserts
  the intermediate faces with the required height bound.
- `generatedFaceQuad_one_half_le_nonnegative_crossing` proves the
  estimate of Lemma 3.3 at unit weights. The exact uniform law also
  satisfies `exactBoundaryHeight_cbc` and
  `exactBoundaryHeight_antitone_fkg`.
- `referenceStripProbability_limit_antitone_fkg_iUnion` transfers
  association to the strip law for decreasing events obtained as
  increasing unions of the finite-window events.

## Verified conditioning and reflection for the slit argument

- `heightTraceFibreEquiv` gives the exact restriction on a fixed exterior
  and boundary. The same bijection is used in the strip exhaustion.
- `referenceStripProbability_limit_spatialMarkov` gives the joint identity
  for any measurable observation of the exterior and retained boundary.
  After checking finite-window observations, we identify the two measures
  on the exterior values by their finite restrictions.
- `generatedFace_referenceStripProbability_limit_spatialMarkov` identifies
  the interior law on the generated face graph. The two endpoints of every
  absent induced edge lie in the prescribed trace.
- `generatedFaceVerticalReflection` acts on the generated graph across
  a vertical line of face centres and preserves its parity and boundary.
  `generatedFaceQuad_one_half_le_low_crossing` applies the symmetric
  estimate at an integer level. The reflected pair bound is proved for
  both losses in `slit_trace_pair_sum_le`.
- `latticeCycleInterior` constructs the finite primal set bounded by a
  lattice cycle by counting ray intersections modulo two.
  `exists_generatedFaceBoundaryCycle` lifts the same cycle to its
  generated face graph, with the order of the vertices and the exact
  boundary edge set. If the boundary edges are invariant under
  reflection, `latticeCycleInterior_verticalReflection` proves that the
  constructed primal set is invariant as well.

## Verified extremal strip crossings

- `latticeCycleInterior_preconnected` proves that the primal cells of a
  simple cycle are connected. A component has an even family of exposed
  sides contained in the original cycle, so a nonempty component has
  the entire boundary.
- `exists_boundaryCrossing_envelope` constructs a crossing along the
  exposed sides of the union of two enclosed regions. Its enclosed
  region contains both. Using this construction, we obtain the unique
  extremal path in `existsUnique_leftmostStripCrossing`. The two segments
  on the fixed rows are permitted separately from the steps into the
  strip. `stripLowCrossing_of_boundaryCrossing` recovers the ordinary low
  crossing with the prescribed endpoints.
- `exists_measurable_isLeftmostStripCrossing_exterior` identifies the event
  of a prescribed selection on the exterior and trace. In
  `generatedFace_stripProbability_leftmost_spatialMarkov` we condition
  on this event and a realised trace. The strip height bound supplies
  finiteness of the set of interior completions.
- `rectCrossings_intersect` proves that perpendicular ordinary crossings
  of a rectangle meet. `stripCrossings_disjoint_of_between` proves the
  order exclusion with an intervening clipped crossing.
  `innerStripCrossing_hits_line_of_outer_excursion` proves the comparison
  line hit from two successive disjoint crossing comparisons, and
  `exists_first_vertical_line_prefix` provides the stopped path.

- `stripBetweenCycle_isCycle` constructs the boundary formed by the two
  clipped paths and the two segments on the fixed rows.
  `stripBetweenCycleInterior_subset_leftmost` places the enclosed primal
  cells inside the region on the resampling side of the leftmost
  crossing. Using the sum of the two ray parities,
  `not_faceCorners_subset_stripBetweenCycleInterior_of_avoiding` shows
  that a walk starting on the same side of both paths and avoiding them
  is determined by exterior and boundary values.
- `reflectedSlitCycle_isCycle` constructs the four boundary arcs in
  DCKMO Figure 8 from the stopped path, its reflection and the two
  bottom segments. The exact generated graph has this boundary, and
  the primal interior is invariant under reflection.
  `reflectedSlit_one_half_le_low_crossing` proves the probability bound
  at level $\lfloor 3k/4\rfloor-5$ for traces at most $k$ with values at
  most $\lfloor k/4\rfloor$ on the stopped path and the opposite segment.
  `not_high_stripCrossing_of_low_reflectedSlit_crossing` proves the
  exclusion by joining the stopped path and the low crossing into a
  walk between bottom faces on opposite sides of the high starting face.

- `existsUnique_rightmostStripCrossing` selects the rightmost path by
  reflection. Using the reflected boundary edges, we prove that the
  region between the paths lies on its resampling side.
  `generatedFace_stripProbability_extrema_spatialMarkov` conditions on
  the two selections and a realised trace. Its interior law is the
  exact uniform height law.
- `stripWalk_support_between_outerCrossings` bounds the horizontal
  extent of a walk which starts between two outer crossings and avoids
  both. Together with the rectangle containment of the between-crossings
  region, this gives the geometric enclosure used in the bounded
  excursion case.

## Witnesses and boundary traces for Lemma 3.5

Using the order of the two high side crossings and the outer low
crossings, we prove that all four witnesses are supported on the
observed faces. The path families can retain the prescribed interval
and excursion restrictions. In
`SlitCrossingFamilies.spatialMarkov_with_extrema` we condition jointly
on the selected paths, a realised trace, and the four witnesses.
For the bound in (3.6), we can drop the excursion restrictions on
the two inner low crossings, whose existence is verified on the
selected paths.

Using the common first bottom edge and a common missing corner, we
propagate corner agreement along the stopped path.
`reflectedSlit_arcs_on_common_boundary` proves that the stopped path
and the opposite bottom segment remain on the boundary of the union
with the reflected domain. We also prove that an edge out of the
between-crossings domain that stays within the strip must start on
one of the two paths.

`exists_slit_raised_exactBoundaries` constructs the traces for the
square enlargement and the union enlargement in the normalization
with low paths at height at most one. We raise the inner height to the
two-valued floor at zero and paste this height to the same floor
outside. The two traces are admissible. Both agree on their common
boundary, the outer trace retains the cap, and the raised inner trace
is the least admissible nonnegative trace with the shared values.
In particular these traces meet the boundary hypotheses of the
comparison in Corollary 2.7.

## The three excursion comparisons in (3.8)

`exists_slit_pushed_high_comparison` compares the exact law on a
realised trace to the raised law and then to the enlarged law. A
crossing that starts on the bottom row touches the outer boundary,
so the latter comparison has factor one and costs two height units.
For `exists_slit_pulled_low_comparison` we reflect the heights about
an even cap. The clipped height configurations agreeing with the
common boundary form a nonempty finite sublattice, whose pointwise
infimum realises the least required trace. Applying the same
boundary comparison in the reflected heights costs two height units
in the low crossing level.

`slit_right_excursion_probability_le_half` proves the conditional
bound for the right excursion once the selected left path reaches
the comparison line. The stopped path and the opposite bottom
segment are low under the enlarged law. The reflected quad supplies
a low crossing with probability at least one half, which excludes
the high crossing in the enlarged law. We use the even translation
$2\lfloor k/8\rfloor$ and the least even cap above $k$ before the
translation. The margin holds for every integer $k\ge 44$, with
the high threshold $\lceil 3k/4\rceil$.

`mem_generatedFaceDomain_stripBetweenCycle_of_avoiding` places any
walk starting between the two low paths and avoiding them in the
generated faces between the paths. For the bounded excursion,
`slit_bounded_excursion_probability_le_half` applies when both low
paths stay strictly between the vertical sides of the comparison
square. Reflection in the descending diagonal preserves parity and
exchanges the vertical and horizontal sides. Using the low horizontal
crossing, we exclude the high vertical crossing under the enlarged
law. The square and reflected slit use the same boundary comparison
and the same even height translation.

`slit_left_excursion_probability_le_half` reflects the domain and
its exact height law to the right-excursion case. The four witnesses
give the required column hit or square containment, and an ambient
high path starting between the low paths stays in their generated
region. `strip_high_probability_on_trace_le_half` applies the finite
bound to the spatial Markov law. We obtain the boundary cap from the
fixed heights on the strip rows and the low heights on the two paths.
`strip_high_probability_given_selected_crossings_le_half` averages
over the countable set of realised traces for fixed selected paths.

## The uniform slit estimate

Using the two selected extremal paths, we choose their clipped portions
from their walks. The choices depend only on the paths. When the
central high crossing occurs, the two low crossings are disjoint.
Otherwise the two low crossings joined up to a common face would
connect opposite sides of the central crossing on the bottom row
without meeting it. We sum over the disjoint events of each extremal
pair in `slit_high_probability_on_six_witnesses_le_half`. We then send
the artificial left and right sides to infinity and obtain
`exists_slitHighEvent_le_one_sub_sixth`, the probability deficit for one of the
three high crossings in the clipped version of DCKMO (3.6).

Using the strip comparison for signed heights, horizontal translation
and height reflection, we compare each of the three high crossings
and each of the four low excursions to the single-slit law. Using
association for the four low events, we obtain
`aligned_even_slit_probability_le`. If the single-slit high event
has probability greater than $1/2$, some excursion has probability
greater than $1/6$, so the four low events in the auxiliary law have
joint probability at least $(1/6)^4$.

We obtain `offset_even_slit_probability_le` by comparing nearby slits
to an aligned slit of width $4w$. For distant slits we reflect the
strip horizontally and the heights about half the cap. The resulting
low crossing and the original high crossing have opposite endpoint
orders, so they cannot coexist. A bottom slit of width at most one
has height at most two at both endpoints. Using the next even cap
and the exclusion of off-slit row contacts from high crossings, we
obtain `highSlitCrossing_probability_le` with the constants
$\delta=1/68$ and $c=1/7776$. The integer threshold is
$\lceil(1-c)k\rceil$. In
`exists_greatestSlitProbability_high_crossing_le`, we construct
the greatest boundary and its strip law and prove the crossing
estimate directly for this law.

## From the slit estimate to long crossings

Using `absoluteTrace_probability_le_of_le`, we compare two ordered
exact observations of the absolute height on the same set of faces.
Using `signedMeasure_preimage_le_four_mul_positive_pair`, we control
the probability of the two positive path signs throughout an
absolute-height observation.

Let $A$ be the faces on the two clipped crossings, let $K$ be even,
and let $\varepsilon(x)$ be the checkerboard height in $\{0,1\}$.
Using the lattice distance $d_1$, we realise the least nonnegative
height consistent with the two crossings at level $K-1$.

$$
\zeta(x)=\max\left\{\varepsilon(x),
    \max_{a\in A}\bigl(K-\varepsilon(a)-d_1(x,a)\bigr)\right\}.
$$

On the positive sign event, the signed exterior with absolute
heights $\zeta$ is bounded below by $\zeta-2$. Using reflection and
the boundary comparison, we bound the probability of the complementary
vertical crossing by the slit estimate. In
`stripBetween_bridge_on_absoluteTrace_ge`, we obtain
$(1/31104)\mathbb P(O)\leq\mathbb P(O\cap G)$ for an exact exterior
observation $O$ with the two high paths and the absolute bridge $G$
between them. Using the two selected extremal paths and the partition
by their realised observations, we prove the finite rectangle estimate
`bridge_probability_ge_two_highWindowCrossings`.

Exhausting the width, we obtain
`middleStrip_bridge_probability_ge_two_crossings` under the flat
strip limit. Using absolute-height association and translation of
the two slits, and comparing absolute and signed bridge probabilities,
we obtain `middleStrip_bridge_at_divided_height`. The result is the
signed estimate of DCKMO Lemma 3.7 at even strip heights. We take
$K\geq124416$ and obtain the bridge at height
$\lfloor K/15552\rfloor$ with probability at least $1/62208$
times the square of the aligned slit-crossing probability at height
$K-1$.

Using ray parity, we prove that consecutive bridges with interlaced
bottom endpoints meet, including when two endpoints coincide.
Using the probability of each translated bridge and signed
association, we obtain `middleStrip_longCrossing_probability_ge`.
The resulting crossing lies inside its target rectangle.
Using row reflection and gluing pairs of clipped crossings with
opposite endpoint orders, we compare the aligned slit-crossing
probability with the probability of reaching the whole top row
by a clipped crossing. The verified lower bound is the square
of one third of the latter probability. In
`middleStrip_longCrossing_probability_ge_topRow`, let $p$ be the
probability of a clipped crossing at height at least $K-1$ from
$[0,w]$ on the bottom to the top row. For even $n,w,K$ with
$w>0$, $204w\leq n$ and
$124416\leq K\leq n$, and for $m\geq0$, we obtain

$$
\mathbb P\left(
  \text{horizontal crossing of }[w,(m+2)w]\times[0,n]
      \text{ at height at least }\lfloor K/15552\rfloor
\right)
\geq
\left(\frac{1}{62208}\left(\frac{p}{3}\right)^4\right)^{m+1}.
$$

In `middleStrip_longCrossing_probability_ge_vertical`, we allow
repeated contacts with both rows in the vertical event. If the clipped
portion starts outside $[-(m+1)w,(m+2)w]$, the original walk already
crosses a long rectangle to the left or to the right. Otherwise the
clipped portion starts in one of $2(m+2)$ slits of width $w$. Using
translation and the union bound, we compare the unrestricted vertical
probability to these two alternatives. Writing $p$ for the unrestricted
probability, we obtain the same horizontal estimate with lower bound

$$
\left(\frac{1}{62208}\left(\frac{p}{12(m+2)}\right)^4\right)^{m+1}.
$$

In `middleStrip_eighteen_crossing_probability_ge`, we take
$w=2\lfloor n/408\rfloor$ and $m=3999$, then restrict the translated
crossing to $[0,18n]\times[0,n]$. This is the long rectangle in
DCKMO Theorem 3.1. The next estimate is the joint probability of
that horizontal crossing and the two low vertical crossings in
its side squares.

## From the side squares to a high cycle

In `finite_strip_joint_side_crossings`, we explore the faces of
height at most $2m-1$ connected to the top row of the middle
rectangle, and expose those faces and their neighbours in the
rectangle. The revealed heights are at most $2m$. This observation
determines whether a low vertical crossing exists. The absence of
such a crossing is necessary for a horizontal crossing at level $2m$
and sufficient at level $2m-1$. Using reflection in the height cap,
the square comparison and association, we obtain both side crossings
at height at most $m+2$ on each realised observation with probability
at least $1/4$. We pass to the infinite strip using finite-window
convergence in `strip_joint_side_crossings`.

In `exists_flat_domain_crossing_ge_strip_joint`, we select the
extremal low paths using the two side squares. The primal cells of
the central rectangle lie between the paths by ray parity. After
fixing the two selections and the exact boundary values, we apply
the uniform spatial Markov law. We subtract the least even integer
$c$ with $c\ge m+2$ and compare the resulting boundary values to the
flat trace. Averaging the estimates and maximizing over the finitely
many generated domains gives a deterministic domain and a high
crossing at height $2m-1-c$. This proves the flat-domain comparison
of DCKMO (3.15).

In `flatSquareNorthCrossingProbability_ge_middleStrip`, we translate
the domain into the north of the flat square. We apply boundary
pushing with the factor two and two more units of height loss. At
even scales, for even $K$ with $186624\le K\le n$, put
$m=\lfloor K/31104\rfloor$ and $c=2\lfloor(m+3)/2\rfloor$. Write $p$
for the probability of the middle-strip vertical event in
`strip_eighteen_joint_side_crossings`. The probability of the north
crossing at height $2m-3-c$ is at least

$$
\frac{1}{8}\left(\frac{1}{62208}\left(\frac{p}{48012}\right)^4\right)^{4000}.
$$

We clip perpendicular walks inside each corner overlap. In
`exists_cycle_of_four_rectangle_crossings`, we concatenate portions
of the four paths and compute odd ray parity at the centre. We
remove closed portions of even parity and extract a simple cycle
of odd parity from the support of the four crossings. In
`flatStripSquareHighCircuitProbability_ge_middleStrip`, rotation
preserves the flat square law. Using association for the four
crossings, we obtain the fourth power of the displayed lower bound
for the event of a simple cycle at height $2m-3-c$ with odd ray parity
about the centre. The faces of the cycle have $\ell^\infty$ distance
between $6n$ and $9n$ from the centre in the integer face indices.

In `latticeWalkPolygon_winding_ne_zero_of_mem_interior`, we prove
that the integer winding number has the same parity as the
leftward ray count in `latticeCycleInterior`. The vertices of the
walk polygon are the face centres translated by $-(1/2,1/2)$. The
translated horizontal ray from a primal vertex misses every vertex
of this polygon. We compare the signed contributions on the right
with the unsigned contributions on the left by telescoping the
indicators that a vertex lies below the line. Then we transfer
nonzero winding to the bounded component of the face-centre trace.
Using the segment bounds and connectedness of the closed inner
square, `centredAnnulusCircuit_of_rayParity` places the whole square
in this component.

In `flatStripSquareHighAnnulusProbability_ge_middleStrip`, the same
probability lower bound holds for a real annulus circuit with inner
radius $6n-1$ and outer radius $9n+1$, centred at the centre of the
flat square. With $K=3359232$ we obtain a circuit at height at least
$102$ for every even $n\ge K$ with the lower bound expressed through
the middle-strip crossing probability at height $K-1$.

### Exact finite-square probability

Using one intermediate face for each diagonal step, we obtain an
ordinary walk inside the middle strip. The intermediate face is
adjacent to a face of the diagonal crossing, so its height is at
least the prescribed height minus one. Repeated successive faces
require no step. See `middleStripVerticalEvent_of_diagonalCrossing`.

Using the translation by $-(9n,12n)$ at even $n$, we preserve adjacency,
ray parity and the prescribed heights $0,1$. The bijection of compatible
heights preserves the normalized uniform probability. The circuit
then surrounds the origin on the centred square of radius $12n$.
See `flatStripSquareHighCircuitProbability_le_flatSquare`.

For the DKKLM square at radius $r$, take
$n=2\lfloor(r+12)/12\rfloor$. Then $r+1\le6n\le r+12$.
For $r\ge38$, the real annulus of radii $6n-1$ and $9n+1$ lies inside
the annulus of radii $r-1/2$ and $2r$, and the circuit surrounds the
smaller inner square. The DKKLM face domain is
`squareFaces (-2*r-1) (4*r+1)`. Every face on its perimeter is at
lattice distance at most $24$ from the perimeter of the centred
square of radius $12n$. Unit height increments therefore bound the
absolute value of the smaller perimeter trace by $25$.

Using the exact conditional law given the perimeter and the signed
boundary comparison with an even shift of $26$, we compare the two
flat laws. With $K=4167936$ in the strip estimate we obtain a circuit
at height $129$ on the larger square. The comparison then gives a
circuit at height $103$ on the DKKLM square, and hence the required
height-$102$ probability. See
`flatSquareCircuitProbability_le_of_nested_squares` and
`flatSquareCircuitProbability_height102_ge_middleStrip`.

### Remaining probability estimates

The cylinder estimate has a finite-width error and a quadratic Bethe
bound. For the uniform middle-strip estimate we still need the
traversing quads and the conditional comparisons in DCKMO Lemmas
4.3–4.5. On the plane we still need the uniform conditioned circuit
bound and the buffered rectangle exploration of DKKLM Lemma 19.1.
Using these two plane estimates, the existing theorem
`exists_rectangularLimit_crossing_and_arm_tails_of_large_scale_estimates`
proves the two manuscript bounds on the arrow law under the existing
torus-limit and colour-law inputs.
