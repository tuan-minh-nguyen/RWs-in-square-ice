# Same-domain comparison for high crossings

We work with the uniform square-ice law on a finite planar domain, with
admissible exact boundary values that are nonnegative. The signed values
are even on even faces. On each odd face, adjacency to an even face forces
an odd value by the unit-increment condition.

Let the enlarged boundary contain the original boundary. We prescribe the
absolute values of the level-raised minimum on the enlarged boundary.
The minimum itself gives a compatible configuration, so this conditioning
event has strictly positive probability. The absolute-profile law counts
all compatible signed completions, with the multiplicities from
`profileWeight`.

Adding two to each height in the conditioned signed family identifies it
with the compatible signed family for the interval boundary. The lower
endpoints are the raised minimum plus two. The upper endpoints are its
absolute values plus two. For an arbitrary absolute-profile event, we
transport two counts through this equivalence. The first is the number of
configurations in the event that also satisfy the conditioning restriction.
The second is the total number satisfying the restriction. Their ratio
equals the conditional probability under the original absolute-profile
law.

We then compare the exact raised boundary with the interval boundary by
signed boundary monotonicity. A translated positive crossing at level
`k + 2` gives an absolute crossing at level `k` on the same path in the
original heights. Absolute-height positive association bounds its
conditional probability by its unconditional probability. For an
ordinary path and `k > 0`, the sign comparison bounds the latter
probability by twice the positive crossing probability under the
original boundary data.

If every path from the initial set to the terminal set in the crossing
region meets the original boundary, any absolute crossing at positive
level has a positive vertex on that boundary. Its sign stays positive
along the path by the unit-increment condition. In this case the
absolute and positive crossing events agree and the factor is one.

For the restriction of a fixed-exterior law, we fix the exterior faces
and the separating boundary of the subdomain to a reference height.
Restriction sends each larger configuration to a compatible
configuration of the subdomain. Conversely, we extend a compatible inner
configuration by the reference height on the exterior. Every edge from
the subdomain to the exterior has its inner endpoint on the separating
boundary. Both heights there agree with the reference height, so the
extended function has unit increments across these edges. The two
operations are inverse, and the same equivalence transports both the
event count and the total count.

For nested domains we choose the exterior data from the outer raised
minimum shifted up by two. The enlarged boundary consists of the
exterior and the image of the inner boundary. The outer boundary
condition is included by the shared-boundary hypothesis. A path in
the image of the inner domain has a path in the inner domain with the
same successive faces, endpoints, and height inequalities. The
restriction equivalence therefore transports the crossing probability
at level `k + 2` exactly.

For the comparison with the least admissible inner boundary, restrict
the unshifted raised minimum to the inner domain and take its
pointwise maximum with the parity-compatible floor taking values zero
and one. At shared faces the prescribed outer values are nonnegative
and have the correct parity, so the maximum preserves them. The
resulting height is nonnegative and bounds the least inner boundary
from above. It lies below the shifted trace because the unshifted
minimum is at least minus one and the floor is at most one. Signed
boundary monotonicity now compares the inner crossing at level
`k + 2` with the shifted trace at that level. The same-domain estimate
then compares it with the original outer crossing at level `k`.

For the source face sets, adjacent squares share a primal corner.
If all corners of an inner square belong to the generating set, a
neighboring square sharing one of them also belongs to the generated
domain. This proves the separator property. Inclusion of the
generating sets gives the shared-boundary property. A square that has
a generating corner also has a neighbor across an edge incident to
that corner, giving the opposite parity. If an induced edge is
absent from the source graph, its two shared corners are absent
from the generating set, so both incident squares are boundary
faces. On those omitted edges the increment is determined by the
prescribed boundary values.

## Conditioning on a realized boundary trace

Fix a height in the outer signed law and prescribe its values on
the separating boundary of a subdomain. Any compatible inner
height can replace the restriction of an outer configuration on
that trace. Across an edge leaving the subdomain, its inner
endpoint lies on the separating boundary and retains its height.
The same agreement preserves every original outer constraint
whose face lies in the subdomain.

We map a configuration on the trace to its inner restriction and
to the configuration obtained by replacing that inner restriction
with the reference one. The latter records the exterior without
any choice of an extension. The inverse map pastes the chosen
inner height to that exterior. Counting pairs proves that the
normalized joint law is the product of the two uniform laws.
The reference configuration itself ensures that the conditioning
mass is positive. If an even translation makes the trace
nonnegative, the translated inner law is the existing exact
planar law with the translated trace values.

On a face with prescribed value zero the bound of one in
absolute value is immediate. At a neighboring face it follows
from the unit increment. We also sum the outer law over the
disjoint fibres of its trace map, whose range is finite and
whose realized fibres have positive mass.

## Explicit square perimeters

Let the inner face indices satisfy $a\le x,y\le a+m$. The enlarged
face set also contains the even faces one step beyond a side with
their other coordinate still between $a$ and $a+m$. Two such added
faces cannot be neighbors in the ordinary graph because both are
even. An added face has just one possible ordinary neighbor inside
the square, obtained by taking the inward step. Consequently it
cannot occur on a simple ordinary circuit. For a diagonal simple
circuit in the full outer square, an outer corner is excluded by the
same argument with diagonal steps.

The ordinary perimeter is enumerated at unit steps along the four
sides. When $m$ is odd, we also enumerate the even boundary. We
leave the even ordinary perimeter faces in place and move each
odd side face one step outward. At an odd corner both outward
neighbors occur. Consecutive points of the resulting list differ
by one in both coordinates. Both enumerations have distinct
vertices up to the closing endpoint and cover their respective
face sets exactly.

The generating primal vertices of the inner face domain have
coordinates from $a+1$ to $a+m$ in each direction. Every inner
face has a corner in this set. The faces missing a corner are
exactly those on the ordinary perimeter, and every ordinary
edge between two inner faces has an incident primal vertex in the
generating set.

We fix the height to zero on the even boundary. Each ordinary
perimeter face is either in that boundary or adjacent to it.
Thus the perimeter height is bounded by one in absolute value.
For a height anywhere inside the square, moving to its right
side bounds its absolute value by $2m+1$. The height taking zero on even
faces and one on odd faces gives a compatible configuration. The
coordinate bound proves finiteness of the signed support.

For the square of radius $2n+2$ in physical coordinates, take
$a=-2n-1$ and $m=4n+1$. The southwest-corner indexing adds
$(1/2,1/2)$ to obtain face centres. The outer face centres lie
in the square of radius $2n+2$, and the rectangle of the ordinary
perimeter contains the square of radius $2n$ strictly inside.

## Faces in the region of a diagonal circuit

We realize the enumerated even boundary as a simple cycle in the graph
of diagonal unit steps on the boundary faces. We embed each edge as the
closed line segment between its face centres. A unit diagonal segment
contains no face centre strictly between its endpoints because its first
coordinate ranges between consecutive half-integers. The face centres
on the embedded canonical cycle are therefore exactly the even boundary.

Consider any even diagonal simple cycle contained in the outer square.
If a face is outside the proposed domain, it is absent from the walk
and is on or beyond at least one of the four outer sides. In the
corresponding outward direction, the face centre has projection at
least as large as the projection of every endpoint of every edge.
Every interior point of an edge has projection strictly below the
larger endpoint projection because the edge changes both coordinates.
Consequently the outward ray from the face centre misses the trace.
This ray lies in a single unbounded complementary component. Since
the trace is closed, an open ball about the face centre is also in that
component, so the face centre is outside the closure of the bounded
complementary region. We obtain the upper inclusion for the physical
square in Lemma 16.5 by converting the half-integer centre bounds to
integer face-index bounds.

For the reverse inclusion, we translate the face centres by
$-(1/2,1/2)$ to compute the winding number on integer vertices.
The rightward horizontal ray from $(a+1/2,a+1/2)$ crosses just one
edge. This is the upward edge from $(a+m+1,a)$ to $(a+m,a+1)$.
The downward edge at the same height lies to the left of the ray,
and no other edge meets that horizontal line. Thus the winding
number is one. Winding is constant on each complementary component
and vanishes sufficiently far away, so the component containing
this point is bounded. Each edge lies in an exterior closed
half-plane of the inner square, so the inner open square shares this
component. Its closure contains every inner face centre.

Each outer even face has an inward odd neighbour in the inner square.
That neighbour is off the diagonal trace, so it belongs to the same
bounded component. The ordinary unit segment from the neighbour to
the outer face can meet the diagonal trace only at the outer endpoint.
Indeed, a diagonal unit segment meets a horizontal or vertical line
through face centres only at an endpoint, and the open ordinary unit
segment contains no face centre. The outer face centre is therefore
also in the closure of the bounded component. Together with the upper
inclusion, this proves the exact face set and its maximality among
the regions allowed by the outer square.

[DKKLM Definition 14.2 and Lemma 16.5](https://arxiv.org/html/2603.06268v1)

[Duminil-Copin, Karrila, Manolescu and Oulamara, Propositions 2.1 and 2.6](https://doi.org/10.4171/jems/1436)

## The conditional circuit comparison on the square

Let $D$ be the inner face set and $E$ the enlarged even domain.
For each of these face sets, the event at height $k$ is the
existence of an ordinary simple circuit whose face centres lie in
the specified annulus, whose bounded complementary region contains
the inner square, and whose vertices all have height at least $k$.
Every such circuit in $E$ stays in $D$, because each added face
has at most one ordinary neighbour. Restriction therefore preserves
the event with the same embedded circuit.

Write $\mu_E$ for the outer uniform law with zero even boundary.
Let $T$ be a realized perimeter trace and $A_k$ the circuit event in
$E$. On the perimeter we have $|T|\leq 1$.
After adding two to the height, the boundary values $T+2$ dominate
the exact flat values $0$ on even faces and $1$ on odd faces. Adding
two also raises the circuit threshold by two and preserves the
height parity. The exact spatial Markov law and signed boundary
monotonicity give
$$
\mathbb P_D^{0,1}(A_{k+2})\leq
\frac{\mu_E(A_k\cap\{h|_{\partial D}=T\})}
     {\mu_E(h|_{\partial D}=T)}.
$$
Here the event inside $\mathbb P_D^{0,1}$ is the same circuit
event with support in $D$. The denominator is positive for each
realized trace. Summing with the trace probabilities gives
$\mathbb P_D^{0,1}(A_{k+2})\leq\mu_E(A_k)$.

[DKKLM Lemma 16.5](https://arxiv.org/html/2603.06268v1) ·
[DCKMO Proposition 2.1 and Section 4.3](https://doi.org/10.4171/jems/1436)

## The cylinder partition function at fixed width

At an ice-rule vertex, the change between the lower and upper
vertical arrows is the difference between the incoming and outgoing
horizontal arrow variables. Summing around a row cancels the
horizontal differences, so the number of up arrows is the same
on every row. Using the existing row decomposition with the
indicator of this count gives the trace of the restricted transfer
matrix.

Let $N$ be the width, $M$ the positive periodic length and $j$
the prescribed up-arrow count. Let $V$ be that block, $d$ its
dimension and $\rho$ its largest absolute eigenvalue. The matrix
is real symmetric, entrywise nonnegative and has diagonal entries
equal to two. The spectral theorem gives
$$
2\rho^{M-1}\leq\operatorname{tr}(V^M)\leq d\rho^M.
$$
For even $M$, one eigenvalue contributes $\rho^M$, and
$\operatorname{tr}(V)=2d$ gives $\rho\geq 2$. For odd $M$,
we retain the terms with equal row states in the multiplication
$V^{M-1}V$, giving $\operatorname{tr}(V^M)\geq
2\operatorname{tr}(V^{M-1})$. Taking logarithms and dividing by
$NM$ gives the limit $N^{-1}\log\rho$ as $M\to\infty$. Subtracting
two such limits gives the normalized log ratio. The largest eigenvalue
is positive since the trace is positive. The lower bound for odd powers
forces it to equal the largest absolute eigenvalue. If it were smaller,
the odd trace would be bounded by $d$ times its odd power, which
contradicts the lower bound as $M$ grows.

[DCKMO Theorem 1.6](https://doi.org/10.4171/jems/1436) ·
[On the six-vertex model's free energy](https://arxiv.org/abs/2012.11675)
