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

[Duminil-Copin, Karrila, Manolescu and Oulamara, Propositions 2.1 and 2.6](https://doi.org/10.4171/jems/1436)
