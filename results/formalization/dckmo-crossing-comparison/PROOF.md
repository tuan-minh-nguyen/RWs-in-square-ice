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

[Duminil-Copin, Karrila, Manolescu and Oulamara, Proposition 2.6](https://doi.org/10.4171/jems/1436)
