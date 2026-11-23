# Wave 55: clock path laws, finite-mass defects and deterministic-time centring

The complete **585-module / 383-audit** checkpoint passes. All eight
accepted directions of `smwsyfdsn` (two recorded in Wave 54 and six here) plus a
coordinator bridge are integrated. This is not an end-to-end proof of
`thm:main` or `qip`.

## Clock and path structure

* `CanonicalArbitraryIntervalLaw.lean` proves genuine mutual independence and
  exact cast-Poisson product laws for every finite pairwise-disjoint family of
  bounded `Ioc` intervals. Arbitrary ordering, gaps, reversed endpoints and
  empty intervals are handled through a pathwise common upper-empty transform,
  with the proved canonical independent-increment theorem consumed internally.
  There are no further distribution premises, but arbitrary Borel/extended
  intensity PPP still requires a distinct extension.
* `CanonicalNaturalFiltration.lean` proves deterministic-time independence
  of the entire past count path and shifted future increment path, identifies
  the future with the original canonical path law, constructs an actual natural
  `Filtration`, and transports these to realized/quenched clocks. The coupled
  past marginal is retained, not written as a coordinatewise product.
* `CompletedArrivalOptionalStopping.lean` constructs the genuine WithTop-Nat
  first-arrival stopping time, equal to `N_s+1` on good fibres, proves summable
  tail masses and uniform conditional increment bounds, and derives unbounded
  optional stopping and zero completed-arrival expectation through absolute
  stopped variation.
* `GlobalUnfinishedJumpDeconditioning.lean` proves total measurability,
  Poisson-stratum absolute integrability and unconditional mean zero of the
  count-varying unfinished correction for every nonnegative time, with the
  zero-time pathwise identity handled explicitly rather than by conditioning.

`DeterministicTimeCentering.lean` composes these empirically new pieces on the
literal `realizedJumpClock`. It proves that the continuous corrected process
is integrable and has zero quenched expectation at every deterministic
nonnegative time, for each bounded observable and original quenched
clock/skeleton law. Initial namespace/congruence-draft failures were corrected
before registration; only the independently compiled and audited bridge is
integrated. This is fixed-time centring, not a two-time martingale identity,
FCLT, J1 tightness argument or corrector removal.

## Finite response and pivotal charge inputs

`ReversibleFiniteMassDefect.lean` proves the exact two-mass resolvent equation
and increment formula with the genuine nonnegative transition defect, then
specializes to actual double-mass dual-skew and response lower bounds. It uses
only exact resolvent/self-adjoint equations, not the withdrawn Rλ² comparison
or any reversed mass estimate. It does not solve the physical low-energy
window or matching upper-response estimate.

`WiredPivotalMatching.lean` constructs maximum-weight old/new-key packings with
explicit conflict-degree loss, classifies all eligible cut-arm transitions,
and proves disjoint inserted-profile probability bounds with multiplicity
properly assigned. It supplies a normalized finite charge step, but no
next-level coverage, volume-uniform degree bound or iterative arm tail.

The finite row/trace and fixed tiled-corrector modules are recorded separately
in Wave 54. The complete root build and verifier establish only these bounded
components: general Borel PPP, a real-time spatial martingale, full scaling
limit, external DKKLM/DCHLRR inputs and the small-mass response/ladder remain
open.

## Verification

[BUILD_585.log](BUILD_585.log) builds all 585 local modules.
[verification/run-585.log](verification/run-585.log) reports `Verified 383
audits and scanned 585 local Lean source files`; only `propext`,
`Classical.choice` and `Quot.sound` appear. The accepted 55-parameter housing,
28-command pivotal audit, nine-command finite-mass audit, twelve-command
optional-stopping audit, independent 32-command global-remainder audit, and
coordinator centring full audit have been freshly compiled and checked.
Member submissions used read-only public source inspections at immutable
revision; no foreign toolchain or external theorem is silently imported or
asserted. Integrity files are
[verification/wave55-sources-and-audits.sha256](verification/wave55-sources-and-audits.sha256)
and [verification/run-585-checkpoint.sha256](verification/run-585-checkpoint.sha256).
