# SMX7BBGHI integration — fixed-ratio probability and logarithmic assembly

Parent: fully verified `main` `230544e2a42dc98c7e61fed4802ec0e37dce71a9`.
The m2/m3 packages were accepted after independent coordinator reproduction.
The m1 component-localization direction ended without a solution and is not
promoted.

## Fixed-ratio opposite-circuit probability (m2)

`Analysis/O2NativeCelwideFixedRatioProbability` proves the actual-law
intersection calculation behind `G_A` at main.tex 2708–2718. The explicit
represented DKKLM input is a literal conditional circuit estimate, not an
asserted existence theorem for an arbitrary stationary model. Two applications
on ratio-two annuli give the uniform `c²` lower bound and strict positivity,
with the outer circuit certified in the inner exterior selected-spin sigma
field. The manuscript annuli are obtained by monotonicity, without changing
the ensemble or using a cardinality bound.

The module proves opposite-trace disjointness and separated Jordan nesting,
source-representative and anchored variants, and even-reanchoring compatibility
of the two-orientation union. It carefully does not claim invariance of the
ordered orientation. The external full-plane DKKLM law and arrow-law
identification remain explicit represented inputs.

## Dyadic and logarithmic spectral assembly (m3)

`Analysis/O2NativeCelwideLogAssembly` treats seven consecutive native levels
as a ratio-128 block. Actual conditional-sign orthogonality gives squared-mass
additivity. Disjoint indexing and floor/remainder selection produce
`(c/log 128)*log(dyadicScale m/dyadicScale n)−c` on the unaveraged field, with
one constant lost for the incomplete terminal block.

A Young comparison retains the unaveraged-to-regularized squared defect. One
actual nonperiodic spectral measure supplies the covariance trace and both
transverse bounds. The logarithmic lower consequence retains the combined
regularization and Dirichlet errors, the original
`4‖V‖²−(∫λdν)/2 ≤ P`, and `P/2≤(2K/log 2)L`.
`Analysis/O2NativeCelwideLogAssemblyClient` derives the two-sided linear
estimate only once those error bounds and a sufficiently wide window are
explicitly supplied. No shell probability, regularization smallness, signed
Dirichlet nonnegativity or `celwide.variance` is manufactured.

## Independent reproduction and integrated checks

The m2 coordinator replay exits 0 in 11.50 s: fresh source/client, 214 source
entries (189 public/generated, 25 private, four reported metadata artifacts)
and 12 client entries, with only the three permitted axioms.

The m3 replay exits 0 in 16.80 s: fresh source/client/fullSquareIce aggregate,
60 public/generated entries with zero private and one separately reported
metadata artifact, and only `propext`, `Classical.choice` and `Quot.sound`.

`BUILD_SMX7BBGHI_TARGETED.log` freshly elaborates both packages and the
umbrella: **2,221 modules**, five fresh elaborations, exit 0 in 12.69 s and
7,506,316 KiB peak RSS with dependency-aware caches.

`verification/run-SMX7BBGHI-targeted.log` passes **2 of 1,368 unique
registered audits**, scans all **2,221 sources**, and uses two independent
Lean invocations. This is a targeted cache-assisted check, not a new complete
1,368-audit gate or hosted CI.

Only the local bare imports and audit module identifiers were changed to full
`SquareIce.Analysis.*` paths; mathematical source and declarations are
unchanged. Component localization, its unaveraged shell second moment, the
regularization/Dirichlet budgets, full wide variance and later recursion
remain open.
