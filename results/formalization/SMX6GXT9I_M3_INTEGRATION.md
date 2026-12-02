# SMX6GXT9I m3 integration — DCKMO application to native flat squares

Parent: `44076ccd30baa04676d69f8f4dd17b5f3beedb65`.
The sixth accepted package adds two canonical probability modules and one
registered dynamic audit. It applies DCKMO Theorem 1.4, as an explicit cited
input, to the native centred flat-square law and then to the existing outer
zero-even-boundary comparison. It does not supply the literal 44-level fibre
count or claim that event inclusion is itself a probability estimate.

## Cited source and model

The primary source read independently is Duminil-Copin–Karrila–Manolescu–
Oulamara, [arXiv:2012.13750v2](https://arxiv.org/pdf/2012.13750v2), JEMS 26
(2024), [Theorem 1.4](https://doi.org/10.4171/JEMS/1436). In its square-ice
case it gives a positive, scale/domain/boundary-uniform lower bound for the
height-$k$ circuit event in the open annulus $\Lambda_{2n}\setminus\Lambda_n$,
for flat boundary values bounded by $\ell$ and all sufficiently large scales.
The full source boundary and normalized configuration-count interpretation
must be applied correctly.

`DCKMOGeneratedDomainCircuitInput` exposes that proposition on a
primal-generated source domain, with source configuration finiteness and
nonemptiness explicit. The application uses unit six-vertex weights, $k=102$
and $\ell=1$. It does not provide a native free-energy, Bethe-ansatz or
Section 4.3 proof; the cited theorem remains its only additional statistical
input for these bounds.

## What is actually transferred

The source hom configurations are equivalent to the existing native
`SignedHom` configurations when generated and induced edges agree. Exact
boundary parity and trace are preserved. Native `SignedHom` configurations
also transport across lattice-face equivalences preserving adjacency, parity,
boundary and evaluation, so normalized cardinality is transferred genuinely
rather than replaced by a finite illustrative example.

On the actual centred square, with width $4n+1$ and lower-left coordinate
$-2n-1$, the proof supplies primal-domain finiteness, connectivity and
containment of the full open $2n$ square, full exact $0,1$ boundary data and
admissibility. The source `Nat.card` bound is then identified with the native
uniform probability.

Each source open-annulus circuit is proved to belong to the existing native
closed-square circuit event at inner radius $n-1/2$ and outer radius $2n$.
Projection across the boundary equivalence yields
`exists_pos_flatSquareCircuitProbability_height102_of_dckmo`, with one
positive constant and threshold at every sufficiently large $n$. The native
`exists_pos_square_height100_circuit_probability_of_dckmo` subsequently applies
the already-reviewed positive-denominator comparison from flat height 102 to
outer-law height 100. The two threshold clients specialize at the supplied
threshold, not at a substitute finite model.

## Exact bounded scope

No literal $\delta\,\mathrm{card}(\mathrm{PlanarHeightFibre})$ lower bound for
the 44-level `intermediateLevelFamilyEvent` is proved. Missing remain the
low-height boundary circuit, level-by-level ordinary-to-intermediate
construction, 44-level nested probability/counting assembly at general scales,
recentering/domain comparisons and normalized large-scale consumption. The
local height-100/102 applications do not solve those tasks, any parent or
highest-path problem, O1--O3, `qip`, `MainMomentStatement` or `thm:main`.

## Review and verification

The coordinator read both full sources, the existing trace comparison and
reproducer, checked the cited theorem against its primary source, and reran
the package independently. `SMX6GXT9I_M3_COORDINATOR_REPLAY.log` records the
exact BASE/pins/package checks, shared swarm lock, fail-closed scanner oracles,
absolute-source overlay, warning-fatal main/client/audit/aggregate elaboration
and before/after integrity of 6,039 tracked files and 2,106 cached OLEans.

All **95** compiler-attributed entries are covered: 92 main entries (64
public/generated, 28 canonical-private and 14 metadata-only) and 3 native
client entries. There are 81 full available `@` signatures and 95 individual
axiom collections, including explicit metadata entries. No axiom information
is unavailable and only `propext`, `Classical.choice` and `Quot.sound` occur.
The two modules and audit match the accepted package byte-for-byte. Cached
OLean totals are integrity receipts, not claimed source-module counts.

## Canonical targeted integration

`BUILD_SMX6GXT9I_M3_TARGETED.log` freshly elaborates both modules and the
aggregate, giving **2,115 modules**.
`verification/run-SMX6GXT9I-m3-targeted.log` checks this package's dynamic
audit and the preceding physical face-length audit: **2 of 1,321 unique
registered audits**, scanning all 2,115 local sources with permitted axioms
only. Individual reports are in
`verification/DCKMOGeneratedDomainApplicationAudit.log`.

This is a targeted cache-assisted checkpoint, not a native DCKMO proof,
full-registry gate or manuscript completion claim.
