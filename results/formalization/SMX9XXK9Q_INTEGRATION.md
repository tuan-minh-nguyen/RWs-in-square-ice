# SMX9XXK9Q — bounded O1 formalisation checkpoint

## Scope and trust boundary

Base: `fffeaee8bafbe5aa3d9fc7b9c95b5199571261ed`. Lean 4.33.1 and pinned
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` are unchanged. The eight
accepted member packages from `smx9xxk9q` were read, compared with the actual
mathematical interfaces, and independently reproduced by the coordinator. The
eight coordinator replay logs are `SMX9XXK9Q_M[1-8]_COORDINATOR_REPLAY.log`.

This integrates **32 production development/client modules** and **eight new**
registered independent audits into one shared dependency closure, rather than
parallel models. The canonical totals are **2,389 modules** and **1,441 unique
registered audits**. Every imported source, including the umbrella, is named
with a dot-qualified Lean module. The 43-entry source manifest
`SMX9XXK9Q_ACCEPTED_SOURCES.sha256` covers all 32 mathematical/client files,
their eight audits, the umbrella, registry and development-check bookkeeping.

The combined canonical build passed with **33 fresh elaborations** (32 new
modules plus the umbrella) in **1:00.71**, using at most two scheduled workers.
All eight new independent audits passed in **2:42.72**, and every Lean call
acquired a shared lock. See `BUILD_SMX9XXK9Q.log` and
`verification/run-SMX9XXK9Q-new-audits.log`.

**Full O1, `qip`, `MainMomentStatement` and `thm:main` remain open.** A proof
closure is not a claim that its input model or external source estimates are
already realized. The corrected `CoherentE3Input` is used, not the defeated
unrestricted ambient-sign input.

## The eight accepted advances

### m1 — certified maximal-domain normalization

`Probability/RaySpinkaCertifiedEvenDomainClient.lean` adds nonempty finite
internal-boundary extraction, a constant boundary height divisible by six,
and a canonical `Height01` normalization from a genuine level-six
`CertifiedLevelLoop`. The returned filled admissible domain retains inclusion
of the protected set and disjointness from its boundary. The level and the
normalized `g : Height01 E` are outputs, not assumptions. This is not the
outside-in adaptive law, source certificate, or a conditional `Height01` PMF.

### m2 — deterministic outside-in maximal-domain search

`Probability/RaySpinkaMaximalDomainSearch.lean` now proves
`protected_subset_of_admissible` and `search_observations_disjoint`, including
when there is no admissible candidate. Queries are new boundary points and
cannot enter the strict interior of any genuine admissible domain; a protected
nearest-neighbour core is unobserved. The 13-vertex Manhattan diamond client
proves its maximum is the whole nonempty radius-two cap, observes its entire
boundary, and protects a five-point radius-one core. Finite kernel `decide` is
used, not `native_decide`. This is not a statistical/conditional search theorem.

### m3 — actual first-search terminality and common zero boundary

`Probability/RaySpinkaAdaptiveTerminalClient.lean` supplies cap-cardinality
termination and unpacks the real PMF bind/map support of `firstSearch`.
On a successful exact-zero selected domain, both charged terminal posterior
configurations are literally zero at every internal-boundary vertex. The
actual common-height-bound, observation, padded-law and domain premises are
retained. This is one finite history step, not a second-search recursion,
selected-index exterior splice, source estimate or whole-region coupling.
The observation/domains dependency copies common to this and m4's clients are
shared. m3's replay covered all 526 declarations in its 12-module causal
chain, including their private/generated recursive proof closures.

### m4 — exact absolute marginal and one-site quantile coupling

`Probability/RaySpinkaExactAbsoluteMarginalClient.lean` defines the genuine
absolute-observation PMF as the pushforward of the uniform law on
`ExactSignedFibre`, not a regenerated independent-sign model. Its expectation
and pointwise mass formulas retain `exactWeight`, charged-fibre normalization
and external positive-component connections. The client identifies the
one-site next-value marginal and reuses the validated ordered quantile
construction with both exact absolute posteriors as its marginals.
It does not construct a joint signed-height coupling or adaptive recursion.

### m5 — physical nesting, common rectangle, and band client

`TorusLimit/O1PhysicalNesting{,Jordan,Alternation,BandAssembly}.lean` proves
actual discrete-fill/Jordan nesting and finite-path sign alternation of the
normalized-height physical components. `Components/O1CommonRectangle.lean`
obtains an innermost component's far vertex, both progress extremes on its
actual exterior circuit, and the full transverse strip of `24*crossingN t`.
`Components/O1CommonRectangleClient.lean` specializes this to the deduplicated
one-copy saturated physical band, with its scale and finite-component inputs.
The band nonemptiness and odd-seed finiteness fields remain explicitly input.
It does not prove nonempty-band positivity, clean arc ordering, the source
count, crossing probability or source-law application.

### m6 — signed far-side return prefix

`Components/O1SignedReturnPrefix.lean` defines a clean prefix of the exact
return arc and converts it to a `SignedAgreementPath` whose vertices lie in
the original circuit. The winding argument constructs a genuine high-to-low
boundary excursion; the closing segment is used only for separation. The
client retains nonzero winding, trace disjointness, preconnectedness and all
progress/midpoint premises. It learns a literal prefix with high start,
unit-step-derived exact level-b endpoint, strict positive-index progress,
preconnected boundary trace and actual diagonal adjacency. It is not yet a
`CleanCrossing`, rectangle isometry instantiation or ordered-family count.

### m7 — actual-field count moments and small-exponent tails

`Components/O1AEPhysicalCountMoments.lean` uses a pointwise-bounded count
representative that equals the original measurable count AE at every fixed
x,t; it does not assert an all-environment count dictionary. This gives
uniform moments of the actual count and `sourceDyadicEnergy`, and coherent
uniform normalized-band moments at all dyadic levels.
`Components/O1SmallExponentIncrementTail.lean` uses one rooted carrier and
one actual two-orientation nested circuit—no per-seed radius moment or
observed-cardinality factor—plus uniform fourth/eighth increment moments.
It proves both fixed-x second-moment-series summability and absolute L4
increment summability for every real β>0. `ActualRadiusCircuitInterface`,
the explicit AE count interface, corrected `CoherentE3Input`, and the actual
two-orientation first-defect bound remain genuine premises. These conditional
analytic inputs are not a source-law or full cyclic-arm proof. Migration to
finite face lists and omitted-face changing-cell consumers is not included.

### m8 — factor-one continuous-arm high-threshold transfer

`Components/ContinuousArmHighThresholdTransfer.lean` gives either-source
identities for `actualContinuousK` when `2≤m`. Above this threshold, the
Boolean circuit-defect term cannot control the counter; source circuit
orientation therefore drops out. The actual and source thresholds agree
under the global-sign alternative induced by even height normalization.
Arrow marginal pushforward yields exact measure identities and, from either
one-orientation quadratic estimate, the same bound without a union-bound
factor two. The m=0/1 cases are deliberately not promoted. Source DKKLM law
applicability, exact continuous/source path equivalence at c=1 and E1/E3/E4/E5
remain outside its scope. Two private dependency copies required only
proof-elaboration changes, not theorem-statement weakening.

## Full production registry and archive

The full independent registry was run using
`verify_square_ice_additions_batched.py --jobs 2 --batch-size 32`, with two
Lean workers and per-invocation locks, and passed in **35:58.78**
with maximum recorded RSS **8,217,996 KiB**. It reports:

- **1441 registered audits / 2389 local sources** scanned;
- **1,029 safe audits in 33 bundles**, **412 independent**;
- **445 Lean invocations** and zero bundle fallbacks;
- only `propext`, `Classical.choice`, and `Quot.sound` in every audited closure.

All **1,441** per-file log hashes verify against
`SMX9XXK9Q_FULL_VERIFICATION.sha256`, with receipt
`verification/SMX9XXK9Q-sha256-check.log`. The full raw transcript is
**291,359,390 bytes / 3,794,397 lines**, saved privately
as `.scratch/run-SMX9XXK9Q-full.log`, with SHA-256
`f5deb189448eb144c1e11ee267704db5f59289150d984a22a8020deb5657d2e9`.
Its compressed form is `verification/run-SMX9XXK9Q-full.log.xz`
(**2,936,560 bytes**, SHA-256
`d423e55533337f5b6e68df7e50a990519b07b8ea8a1cad9696e55ce345e79a9d`). XZ integrity and exact
`xz -dc ... | cmp` decompression passed; `SMX9XXK9Q_ARCHIVE.json` records
these measurements.

This run deliberately used **no historical reference replay**. The coverage
needed for exact historical reference-log comparison was not available as a
complete indexed set here, so no claim of byte-identical comparison to old
logs or cold from-empty rebuilding of previous modules is made. Registry
elaboration independently checked declarations against the combined objects.
Source counts and hashes were computed afterward, not copied from reports.

## Remaining development and coupling obligations

The development checker omits **25** of the original **57** draft files because
those exact module names are now canonical. **32 distinct O1 draft modules**
remain in its inventory; this changed inventory does not certify those drafts
or silently validate older noncanonical statements.

The packages still leave the full two-search adaptive stochastic iteration,
exact exterior/selection fibre, exact second marginal at each retained history,
bounded annular attempts and uniform return/success estimates, a genuine second
resampling/full-plane realization and the intended whole-region coupling.
E1/E3/E4/E5 remain one common-model obligation rather than separate proxies.
There is no all-environment strengthened count law, no claimed source/legacy
counter identification, and no protected `τ<ζ` estimate. The returned
first-search terminal event may be empty: nonempty probability remains separate.
Complete source-law instantiation and the final O1 assembly remain open.

## Remaining mathematics

1. **Maximal-domain coupling:** join the deterministic search and exact
marginals to both conditional interior laws, exterior sign revelation and a
genuine second search, then apply source loop estimates on retained histories.
2. **Near/far crossings and parents:** lift the return prefix into complete
`CleanCrossing` arcs in the proved common rectangles, recover exact ordered
count/radius conventions, and assemble global parent compatibility.
3. **Source probability:** identify DKKLM's conditional arm/crossing records
at c=1, including exact square support and law. Do not silently substitute a
rounded/capped counter or desired conclusion as an input.
4. **Assembly:** prove nonempty finite-family probability and source coupling
with no observed-cardinality factor, transport it through the full-plane law,
and combine it with the common E1/E3 gates before returning to O2/O3 or `qip`.
