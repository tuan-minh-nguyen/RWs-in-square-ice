# SMX6SSEOM m1 integration — literal agreement-polygon surrounds

Parent: `7d3ba961b1b0147802b14d30e444696ffbdba0ca` (m4/m8 packages).
Adds a 70-line additive extension to the existing `DKKLMSquareEnclosure.lean`,
two new low-circuit modules, and one registered dynamic audit. This closes the
face-centre/enclosure distinction explicitly left open by the preceding
square low-circuit package.

## Mathematical content

The private `bridge_polygon_eq` proves, on the same canonical support and
walk, that `agreementCircuitPolygon C` equals `diagonalWalkPolygon p`. The
`p.length = walk.dropLast.length` identity comes from finite cycle geometry;
heterogeneous function extensionality handles dependent `ZMod` indices and
identifies the actual vertices, not merely two abstract enclosing regions.

With `hp0 > 0`, the square's winding is one at the half-integer reference
`(a+1/2,a+1/2)`. The original open square avoids the polygon boundary and is
convex, hence preconnected. Therefore the same winding holds at every integer
seed strictly in `(a,a+m)^2`. Since the agreement polygon is simple, that
nonzero off-boundary winding yields literal
`Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon C)` in
`squareEvenBoundary_signedCircuit_surrounds_of_mem_openSquare`.

The wrappers `exactLowCircuit_surrounds_of_mem_openSquare` and
`exactLowCircuit_surrounds_add_one` apply this directly to the exact zero
boundary square circuit of `DKKLMSquareLowCircuit`. The canonical seed
`(a+1,a+1)` is included only under `1<m`. At `(-3,5)`, the native parity client
uses that exact low circuit and obtains `(-2,-2)` in the required interior,
without substituting the half-integer winding witness.

## Exact remaining boundary

This proves a deterministic geometric surrounds condition, not the ordinary
nearest-neighbour height-100 to exact even-circuit conversion, intermediate
IVT extraction, a 44-level family/count, annulus normalization, probability,
domain transport or scale estimate. No scale gate or gauge is changed. O1,
O2, O3, `qip`, `MainMomentStatement` and `thm:main` remain open.

## Review and verification

The coordinator compared the candidate to published BASE: **70 additions, no
changes to previous declarations or proofs**. The dependent-index polygon
identity and convexity/winding argument were checked against actual
`boundedComplementInterior` and `IntermediateLevelCircuitFamily.surrounds`,
not merely an endpoint set.

Independent `SMX6SSEOM_M1_COORDINATOR_REPLAY.log` passed in 28.74 seconds with
exact pins/shared lock/oracles/absolute-source overlay/real copied state,
all modified/new sources plus root warning-fatal elaboration, native OLEans
and before/after source/cache/package integrity. The complete **153-entry**
census has 150 available full `@` signatures and individual axiom checks on
every entry. It explicitly retains 133 private enclosure artifacts and three
metadata-only entries, with only permitted foundational axioms.

The replacement source and new modules match those reviewed files exactly.
`BUILD_SMX6SSEOM_M1_TARGETED.log` freshly elaborates the enclosure and ten
dependent/client/umbrella modules, giving **2,161 modules** in 32.46 seconds.
`verification/run-SMX6SSEOM-m1-targeted.log` selects the new audit among
**1,343 registered audits**, scans all 2,161 local sources and completes in
10.27 seconds. Targeted cache-assisted checks, not a successor full gate,
publication or completion of the paper.
