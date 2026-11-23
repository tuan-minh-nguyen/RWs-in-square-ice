# Wave 59: stopped L2, full-count increments and physical interfaces

The **609-module / 407-audit** checkpoint passes after integrating all eight
reviewed directions of `smwtos4rd`. Every submission was independently read and
reproduced. This is substantial bounded progress, not completion of `qip` or
`thm:main`; a solved direction board is not a proof of either target.

The build freshly elaborated the eight new modules and complete root aggregate,
using the verified cache for eligible unchanged modules. The full registered
audit list and local source scan were then rerun. The eight new audits cover
**220 declarations** and use only `propext`, `Classical.choice`, `Quot.sound`.

## Continuous-time increments and stopped brackets

`Probability/RealTimeCountDeconditioning.lean` constructs a genuine stratified
pre-jump sigma-algebra at each positive deterministic time. It is bottom on the
initial stratum and the literal `realTimePast` on successor strata, with global
ambient measurability and agreement on the good count stratum. The canonical
count is totalized on the measurable good clock fibre. Global L1 of the realized
raw increment and its nonzero age correction follows from explicit conditional
norm bounds and summable Poisson straddle masses. The result is an exact global
conditional increment given this constructed past. It is not yet identified
with the natural continuous-path past, and no two-real-time tower identity is
claimed.

`Probability/CompletedJumpStoppedBracket.lean` adds an exact initial innovation
energy to the history-dependent positive-prefix bracket. The compensated square
is a genuine completed-arrival martingale. A uniform explicit energy cap gives
stopped bracket tail bounds; almost-sure finiteness and a summable stopping tail
then prove terminal L2 membership and terminal bracket integrability. Optional
stopping through the literal min-tau-n stopped histories, conditional Jensen
and uniform integrability yield the unbounded zero compensated expectation and
`∫|M_tau|² = ∫A_tau`. The first-arrival specialization uses the already proved
finiteness and tail estimates rather than adding those as premises. The
completed-arrival sum is not renamed as a physical time occupation integral.
Its real-time unfinished self/cross residue is retained exactly.

## Counterpart mechanisms in topology, analysis and probability

* `Probability/QuenchedJ1Mapping.lean` proves uniform continuity of
  post-composition by a uniformly continuous state-space map for the actual
  bounded-horizon J1 pseudo-emetric, its arbitrary-filter convergence and Borel
  measurability, and continuous mapping in distribution with the original
  dependent measures. No original square-ice path measurability, global D,
  restriction, tightness or qip convergence follows.
* `Analysis/ReversibleResponseLowerWindow.lean` derives the explicit full-
  minimizer floor `lambda*||A x||^2/(lambda+||S||)^2 <= defect`, its physical
  response-amplitude form and strict positivity exactly when the full-minimizer
  skew field is nonzero. The floor can vanish; no lower statistical window or
  logarithmic asymptotic is asserted. The factor two from `R = 2q` is retained.
* `Probability/TiledCorrectorQmomMixedEnvelope.lean` proves weighted and
  integrated Cauchy–Schwarz for the exact mixed physical cell moments and an
  actual corrected fourth-jump envelope. The offset-marginalisation defect is
  kept explicitly, as are temporal/cell normalizations. The sharp scale-uniform
  C*r²*sbar^8 estimate and actual qjump asymptotics remain separate.
* `Probability/RealTimeCountDeconditioning.lean`, the stopped bracket and
  mapping components use substantive public Mathlib/CERW mechanism reviews,
  independently re-elaborated locally under the pinned environment; they do
  not import foreign toolchains or promote generic martingale theorems to the
  square-ice QIP.

## Exact profile, residual and cutoff structures

* `TorusLimit/BoundaryInsertionTower.lean` identifies larger-boundary fibres as
  insertion-event subtypes of old fixed-profile fibres. It proves insertion
  probability equals the fibre cardinality ratio, new weight equals old weight
  times that probability, multiplicativity along nested boundaries, full outer
  weighted sum transport and native conditional integrals. This does not align
  moments between differently normalized profile mixtures or produce a
  cross-profile CBC/FKG/variance theorem.
* `TorusLimit/WiredPivotalResidualRecurrence.lean` identifies the literal
  packing residual as `PivotalUncovered` on the next-level subtype. No key
  independence is needed for that pointwise identification. Canonical packings
  form a real adaptive budget and inherit its exact scaled recurrence, with the
  2*n*n geometric charge loss kept separately. There is no residual upper
  bound, coverage or arm decay result.
* `Components/PhysicalCutoffVariance.lean` constructs the actual product PMF of
  supplied geometry weights and independent component signs. Literal Mathlib
  variance equals existing finite geometry/sign second moment, disjoint-band
  cross terms vanish via the proved observable factorization, and cutoff
  variance decomposes into old cutoff plus the disjoint signed shell. The
  squared physicalSbar and nested-root `paperSpatialScale` normalization are
  exact on this finite law. Full-plane Gibbs/DKKLM geometry, limits,
  stationarity, integrability and DCHLRR logarithmic variance remain open.

## Remaining principal gates

The natural continuous-path past, two-real-time adapted/tower increments,
physical normalized bracket, residual second-moment control and true qjump/
tightness/corrector-removal/FCLT assembly remain unproved. Scale-uniform
response and full-field estimates, outer-profile moment comparison, residual
decay and full-plane cutoff/Gibbs/DCHLRR inputs also remain open. The faithful
qip proposition is unchanged and still unproved.

## Evidence

[BUILD_609.log](BUILD_609.log) builds all **609** local modules.
[verification/run-609.log](verification/run-609.log) reports **407** registered
audits and scans **609** local sources; only the three expected logical axioms
occur. The integrated logs contain no warnings or errors. All 220 new
full-signature/axiom reports were counted and independently rechecked in the
root run. Source and audit integrity is in
[verification/wave59-sources-and-audits.sha256](verification/wave59-sources-and-audits.sha256),
and checkpoint hashes in
[verification/run-609-checkpoint.sha256](verification/run-609-checkpoint.sha256).
Immutable public source mechanisms are catalogued in
[QIP_PUBLIC_SOURCES.md](QIP_PUBLIC_SOURCES.md).
