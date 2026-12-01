# Earlier-O1 review integration: planar, DCKMO and adaptive geometry

## Installed packages

### Planar components, finite records and radii (`smx4m3zba/m2`)

- New `SquareIce/TorusLimit/M2PlanarRadiusPaperClient.lean` and aggregate audit
  `tests/square_ice/M2PlanarAudit.lean` (registered).
- The audit's staging-only module reference was canonicalized to
  `SquareIce.TorusLimit.M2PlanarRadiusPaperClient` before checking.
- Exact proof-only warning repairs: one `mem_setOf_eq` to `mem_ofPred_eq` in
  `AgreementPlanarGeometry`, and four in `FilledPlanarRegion`. No theorem type
  changed.

The two new theorems preserve the source-tail factor 2 and integer-floor loss:
a source no-circuit bound with prefactor 2 implies
`2 * 64^β * L^(-β)` for planar radius tails, with the usual explicit map,
HeightRep/even-origin and no-circuit hypotheses. A countable all-odd-faces AE
argument gives bounded planar components throughout the agreement complement;
it makes no uncountable null intersection. Neither the cited tail nor a
real-scale `2 * 32^β` wrapper is manufactured.

**Open fidelity gap:** Lean `CircuitInAnnulus` includes points at the inner
radius, while the paper's annulus excludes the inner box boundary. The old
`AltCircuit₂`/`K` event identification is consequently not proved. This
package is conditional on the existing Lean no-circuit event and must not be
used as though that bridge were closed. Finite external edges are not yet the
ordered global parent circuit, nesting law or parent potential reconstruction.

Checked coverage: all nine assigned modules and the new client, 105 kernel
full signatures/recursive axiom results and one separately identified IR-only
`_boxed` entry (not an invented kernel signature). All only use permitted
axioms. No statement of global O1 completion follows.

### DCKMO domain comparison (`smx4m3zba/m3`)

New `SquareIce/Probability/DCKMODomainChangeClient.lean` and registered
`DCKMODomainChangeClientAudit.lean`.

The five-face chain client constructs actual finite admissible signed
configurations, a minimal one-valued odd separating boundary, and both
nonzero event masses. It gives the exact factor-two domain-change comparison
at levels 3 and 1, while another configuration is outside the inner event.
Finite types are proved by explicit bounded encodings rather than assumed.

The publisher's Corollary 2.7 was checked for the relevant shift and factors:
inner `k+2`, outer `k`, factor 2 generally and factor 1 under boundary
intersection. This conditional finite-uniform helper should not be confused
with DCKMO 1.6/1.7 or with proving O1. The 23 checked source/audit targets
account for 591 declarations (including definitions/generated names, not 591
independent paper theorems), with only permitted axioms. No general least
boundary existence, arbitrary-level weighted form or scale positivity is
inferred.

### Adaptive and highest-path geometry (`smx4m3zba/m6`)

New `SquareIce/TorusLimit/M6GeometricFidelityClient.lean` and registered
`M6AssignedDeclarationsAudit.lean`.

The eight new results identify the two projected both-zero laws, transport the
positive period-four four-point counterexample, and distinguish a genuinely
open non-surrounding circuit from the centre-surrounding event at period 32.
That non-surrounding preimage has positive mass from an explicit actual atom;
the support-only and open-surrounding events differ exactly. These are useful
fidelity counterexamples, not DKKLM (330)–(331), not positive surrounding mass,
not a highest upper envelope or an adaptive decrement.

Scoped audit: the eight clients and 283 explicitly named source declarations
(291 reports) have full signatures and permitted axioms. Compiler-internal
matcher/equation declarations were not separately enumerated by this custom
inventory; the later comprehensive dynamic registry remains necessary and no
complete-module-inventory claim is made by this package alone. Historical
resource options in the six old files were retained unchanged, not raised or
introduced by the new client.

## Post-installation checks

The promoted build at `O123_M3ZBA_PROMOTED_CHECKS_V3.log` compiled all 44
required source/client/audit modules in dependency order with
`-DwarningAsError=true`: the nine planar modules plus client/aggregate, the
DCKMO accepted stack and new client/aggregate, and the adaptive packages. It
produced regular private OLEans and no warnings/errors. Exact manifests are in
`O123_M3ZBA_M2_ACCEPTED.sha256`, `O123_M3ZBA_M3_ACCEPTED.sha256`, and
`O123_M3ZBA_M6_ACCEPTED.sha256`.

Earlier attempts lacked dependency OLEans and one initial overlay had an
incorrect whole-directory link. Those failures were preserved as harness
records and were not reported as proof failures. They motivated fresh private
exact-source rebuilds instead of stale-cache acceptance.

The complete HLFET and every registered audit/source scan have not yet passed.
No O1 completion, simultaneous AE model package, actual K tail, `qip`,
`MainMomentStatement` or `thm:main` is claimed. O4–O6 remain suspended.
