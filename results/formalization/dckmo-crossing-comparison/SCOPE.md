# Scope of the Lean crossing comparison

[The Lean module](../../../SquareIce/Probability/DCKMOCrossingComparison.lean)
uses the existing finite planar uniform signed law and its absolute-profile
probability. The reference level is zero, and the boundary on the enlarged
set is the restriction of the canonical raised minimum. The domain
satisfies `OddParityPropagating`, and the original exact nonnegative boundary
data are admissible.

| Declaration | Result |
| --- | --- |
| `translatedMinimumAbsolute_probability` | Exact normalized transport for an arbitrary absolute-profile event through the translated interval-law equivalence. |
| `raisedBoundaryCrossingProbability_le_absolute` | Comparison with the original absolute-profile crossing probability for the same path region, endpoint sets, relation and threshold. |
| `raisedBoundaryAdjacentCrossingProbability_le_two_mul_pos` | Factor-two comparison with the original positive crossing probability for ordinary adjacent-face paths at positive threshold. |
| `raisedBoundaryAdjacentCrossingProbability_le_pos_of_boundary_contact` | Factor-one comparison when every path between the specified endpoint sets in the crossing region meets the original boundary. |

[`DCKMOFixedExteriorRestriction.lean`](../../../SquareIce/Probability/DCKMOFixedExteriorRestriction.lean)
proves that restriction is a bijection when the exterior and every
subdomain boundary face adjacent to the exterior are fixed to a
nonnegative reference height. The theorem `fixedExterior_real_preimage`
gives equality of normalized signed probabilities for every event on
the actual subdomain configurations. The finite nonempty large support
is explicit in this result.

[`DCKMODomainChange.lean`](../../../SquareIce/Probability/DCKMODomainChange.lean)
proves the ordinary-crossing comparison between induced planar
domains at reference level zero, with uniform weights. The inner
boundary is admissible, least among nonnegative admissible
boundaries agreeing on the shared faces, and contains every inner
face incident to an exterior face. Every original outer boundary
face that belongs to the inner domain lies on its boundary. For
`k > 0`, the inner probability at `k + 2` is at most twice the outer
probability at `k`. The factor is one when each crossing path meets
the original outer boundary.

[`DCKMOPrimalDomains.lean`](../../../SquareIce/Probability/DCKMOPrimalDomains.lean)
proves the separator, shared-boundary and parity implications for the
face sets in the paper. The paper's dual edge set can be smaller than
the induced edge set, even for a connected finite primal set. The
signed height constraints agree when the prescribed boundary values
have unit increments on the extra induced edges. Applications on the
source dual graph also need the corresponding crossing-event
identification. The general connected-set formulation, general
reference level and weighted six-vertex extension remain open.

[`DCKMOBoundaryTraceLaw.lean`](../../../SquareIce/Probability/DCKMOBoundaryTraceLaw.lean)
treats a realized signed trace on a separating boundary between
finite induced face domains. Every outer constrained face in the
inner domain must belong to the separating boundary. The trace
values may be negative. The theorem `boundaryTrace_joint_real`
identifies the normalized product law of the inner and exterior
completions. The theorem `boundaryTrace_shifted_inner_real`
identifies the actual shifted exact-boundary law. The total
probability identity sums over the realized traces of the
original outer law.

[`DKKLMSquareTrace.lean`](../../../SquareIce/Probability/DKKLMSquareTrace.lean)
constructs a finite enlarged square with a zero even boundary.
It gives explicit simple ordinary and even diagonal circuits,
identifies the inner square as a primal-generated domain with
all its induced edges, and proves the probability-one bound
on the ordinary perimeter. It also proves that any ordinary
simple circuit stays in the inner square, while any even
diagonal simple circuit in the full outer square avoids its
corners. The coordinates are matched to the two physical
radii in Lemma 16.5.

[DKKLMSquareRegion.lean](../../../SquareIce/Probability/DKKLMSquareRegion.lean)
realizes the even boundary as a simple diagonal graph cycle. It
identifies the face centres on its embedded trace and proves that the
face set in the closure of the bounded complementary region of any even
diagonal simple cycle in the square of radius $2n+2$ is contained in
the proposed domain.

[DKKLMSquareEnclosure.lean](../../../SquareIce/Probability/DKKLMSquareEnclosure.lean)
proves the reverse inclusion for the canonical diagonal cycle. The
theorem `faceCentre_mem_closed_boundedRegion_iff` identifies the faces
in the closure of a single bounded complementary component.
The theorem `exists_dkklmSquare_cycle_enclosing_domain` specializes the
result to the radii in DKKLM Lemma 16.5. The upper inclusion for every
competing even diagonal cycle then identifies the largest face set
and hence its induced ordinary graph.

[DKKLMSquareCircuitLaw.lean](../../../SquareIce/Probability/DKKLMSquareCircuitLaw.lean)
compares the actual conditional and averaged circuit probabilities to
the flat inner law with threshold raised by two. The event includes
the annular support and surrounding condition, and restriction
preserves its circuit in the same embedding.

[SixVertexSectorTrace.lean](../../../SquareIce/SixVertexSectorTrace.lean)
identifies each fixed-count partition function with a matrix trace
and proves the fixed-width limits as the periodic length grows.
The width limit and quadratic free-energy estimate in DCKMO Theorem
1.6 remain open, as does the probability comparison in Theorem 1.7.
The resulting scale-uniform high-height lower bound needed for
(295)–(296) is still unavailable. Equation (331), the uniform protective
fraction, the ordered-pair decrement, the quenched invariance principle
and the main theorem remain open.

[DKKLM Sections 16 and 19](https://arxiv.org/html/2603.06268v1) ·
[DCKMO Theorems 1.6 and 1.7](https://doi.org/10.4171/jems/1436)

The focused build used Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. The declaration
audits checked 24 declarations in the square circuit comparison and
32 in the fixed-count trace module, with warnings fatal.
Only `propext`, `Classical.choice`, and `Quot.sound` occurred.

[Proposition 2.6 and Corollary 2.7](https://doi.org/10.4171/jems/1436)
