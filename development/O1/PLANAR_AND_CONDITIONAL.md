# O1: remaining geometric and conditional-law obligations

Status: mathematical reduction and implementation plan; not a Lean certification.
The accompanying CommonLawBatch.lean is deliberately outside the certified import tree.

## External boundaries

Work on the square lattice obtained by rotating and rescaling the odd-face
lattice. Its cells in the dual tiling are centered at odd faces, with even
faces as vertices. An agreement edge blocks passage between the two adjacent
odd-face cells.

1. Prove the converse to the existing planar inclusion theorem: two odd
   centers are in the same component of the complement of the embedded
   agreement edges precisely when they are connected by open dual steps.
   For each dual component take the union of its cell interiors, the
   relative interiors of the unblocked sides incident to them, and the
   vertices not incident to any agreement edge. These sets partition the
   planar complement into relatively open sets. At a vertex in the
   complement, all four neighboring cells are connected by open steps.
   Each set is path connected by cell-center paths and local segments.
2. Let S be the finite, nonempty set of centers of a bounded component.
   Let T be the unique infinite component of the full odd-face lattice
   with S removed; this lattice uses all nearest-neighbor steps, not
   just the open ones. Set F = T complement. Both F and T are connected,
   and F is finite: outside any sufficiently large square the full
   lattice is connected, and each finite component of the complement
   of S has a neighbor in S.
3. Identify the unbounded planar component outside the closure of the
   original component with the cells of T, including the sides and
   vertices not incident to S. Use local tiling at side midpoints to
   identify the actual external agreement edges with the dual edges
   separating F and T. Every such edge separates S and T because no
   finite complementary component of S has a neighbor in T.
   In particular this is an identification of the actual edge set,
   not a choice of a surrounding circuit.
4. At each dual vertex the degree of this finite edge set is even,
   by counting changes of membership in F around its four cells.
   The edge set is nonempty, so it contains a simple cycle. By Jordan
   separation, the connected sets of centers F and T are on opposite
   sides of that cycle: a side of the cycle separates one F center
   from one T center. Paths joining centers in either set cannot cross
   a cycle edge. Every F--T edge must therefore cross the cycle,
   and it crosses only its own dual side. Thus the simple cycle
   consists of exactly the external edges. This also identifies the
   filled planar region with the closed Jordan interior.
5. For distinct finite open components S and D, their filled sets
   are disjoint or strictly nested. If D is in a finite complementary
   component of S, then S together with the infinite complementary
   component of S is connected, unbounded and avoids D. Consequently
   the fill of D is strictly contained in the fill of S. If each
   component lies in the infinite complement of the other, the
   connected fill of S avoids D and is in the infinite complement
   of D. This proves disjointness of the filled center sets.
   The passage to planar interiors needs the tiling identification
   from steps 1--4; boundaries can touch and must be handled separately.
6. Establish the exact support of the native potential relative to the
   exterior. At an external vertex choose an adjacent odd center in T.
   Connect this center to infinity in the full odd lattice within T.
   Along the corresponding nearest-neighbor face path the component
   increment vanishes, so finite support makes the potential zero
   there. Apply the same argument outside the filled region.
   Use the existing primitive uniqueness result for the normalization.

These steps still require Lean definitions and proofs for the tiling
identification, finite dual boundary cycle, and the relation between the
native potential and the filled region. Do not use a general assertion
that boundaries of planar connected sets are simple cycles.

## Parent order and signs

Use DKKLM, Definition 20.1 and Lemma 20.4(iv):
https://arxiv.org/html/2603.06268v1

Those results concern the finite-domain level-line tree. Before transferring
the sign alternation, identify the external circuit above with the circuit
in that tree, identify the parent relation, and establish locality in a
finite domain containing the bounded circuits and their relevant ancestors.
The deterministic local-agreement theorem in CommonLawBatch applies after
enclosure of both components is established. A finite-domain tree lemma
alone does not prove the infinite-volume parent statement.

## Conditional radius and changing-cell bounds

The two restriction lemmas in CommonLawBatch transfer the radius inequality
under a measurable arrow map to any measurable arrow event B. They do not
establish a source conditional estimate. To use DKKLM Theorem 19.7,
in particular (342), prove that the pullback of B satisfies the required
exterior selected-spin and edge measurability hypotheses. For every eligible
event, first transfer the multiplicative inequality; divide by its mass
only when the mass is positive. Do not assert this estimate for arbitrary
exterior arrow events or for arbitrary changing-cell events.

Pointwise invariance under equality of the selected field does not establish
measurability. Obtain countable descriptions of the relevant finite
component and circuit events and then establish selected-field
measurability, sector positivity, and the precise conditional/protective
estimates required by the manuscript. The Ray--Spinka coupling inputs and
their compatibility with the common law must be tracked explicitly.

## Verification

Check CommonLawBatch.lean with the pinned Lean and Mathlib versions in
the repository. Run all included declaration checks and axiom audits;
then integrate only successful declarations into the canonical import tree.
No claim of a certified O1 completion follows from the development file.
