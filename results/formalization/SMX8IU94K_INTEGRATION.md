# SMX8IU94K — bounded O1/O2/O3 integrations

## Trust boundary and current verification status

Base: `b5f5230e506a617cf957d51be85ea87cee6cd50e`, confirmed with
`github_fetch main`. Lean 4.33.1 and pinned Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474` remain unchanged. O4 and the
root working tree were not modified.

All eight submissions were read and independently reproduced before staging.
Their coordinator logs are `SMX8IU94K_M[1-8]_COORDINATOR_REPLAY.log`. The
following package adds **16 production modules and eight independent audits**.
Discovery is **2,322 modules**, including the `SquareIce.lean` umbrella, and
the registry has **1,414 unique audits**. There are no unresolved local
`SquareIce`/`Carleson`/`PicksTheorem` imports.

The HLFET build passed with **17 fresh elaborations** (the new modules and the
umbrella) in **33.43 seconds**, using two workers and a 14,336 MiB memory
budget. The log is `BUILD_SMX8IU94K_HLFET.log`; maximum recorded RSS was
7,639,116 KiB. The eight new dynamic audits passed in **31.69 seconds**.
Only `propext`, `Classical.choice` and `Quot.sound` occur in these checked
proof closures.

The complete **1,414-audit registry** and the archive/hash checks below have
passed. This is a verified bounded package, not a main-theorem or
completed-O1/O2/O3 claim.

## Exact scopes and retained mathematical gaps

### O1: canonical actual exterior boundaries (m1)

`TorusLimit/CanonicalActualExternalBoundaries{,Client}.lean` and its audit
construct genuine external circuits with exactly the planar
external-boundary edges, native signs, component/Jordan containment and
strict opposite-sign nesting under a common nonzero-potential face. They
supply genuine finite-parent/common-model consumers and countable-AE
certificates on the actual finite-component indexing. The independent
finite-interface selections are not a measurable-selection theorem for the
whole classically chosen circuit.

Strict same-sign nesting, no-between/consecutive sign alternation, global or
infinite-family parent ordering/measurability, whole-cycle measurable
selection, full E1/E3/E4/E5, the radius/arm and positive-circuit statistical
inputs, and the intended coherent model all remain open. Existing rectangular
limit, maximal entropy, DKKLM, crossing-arm and positive-circuit inputs remain
explicit hypotheses. The audit covers 42 source and ten client entries, one
compiler metadata entry and one canonical-private lemma.

### O2: second scaled-scalar saturation (m2)

`Analysis/O2SecondScalar2MassMatchedSaturation{,Client}.lean` proves the exact
raw $\ell^2$ norm $1$ of the second-family scalar torus multiplier for every
$0<\mu\le4$, its literal kernel coefficient at $n-m$, and the precise
saturation frequency. Every positive mass sequence tending to zero eventually
has norm exactly one; at $\mu_n=1/(n+1)$, every raw operator has norm one, so
the operator sequence cannot tend uniformly to zero.

This is a moving-frequency obstruction in the raw topology, not an
approximation theorem or general singular nonperiodic transference. The client
places it alongside—not identifies it with—the established physical
fixed-vector strong zero limit on a different phase-augmented space. No
mass-zero summability, physical `eq:mul2` estimate, discrete Mikhlin verifier,
or operator-norm approximation follows. The dynamic audit covers 160 entries,
including 58 supplied/generated, 102 canonical-private and 99 explicitly
inventoried metadata-only entries.

### O1: annulus geometry and an explicit native counterexample (m3)

`Probability/RaySpinkaProposition41AnnulusGeometry{,Client}.lean` proves the
unconditional annulus-count≤outside-count comparison, the strict-member
obstruction to the reverse comparison, and loopwise/root-non-enclosure
sufficient conditions. It also gives the exact probability-tail event
inclusion on one finite unconditioned law. `AnnulusCrossingGeometry` retains
the required no-jump and box/complement-routing inputs; tested circuit-chain
clients do not manufacture those on arbitrary stopped traces.

For every $k>0$, the client constructs a genuine selected trace loop whose
domain is `diamond (4*k+2)` and whose circuit lies in
`repeatedCircuit (4*k+2)`. Taking inner `vertexBox 0 k` and outer
`vertexBox 0 (2*k)`, the outer box is contained in the loop domain but every
circuit point has Manhattan radius $4k+2>4k$. Thus `outsideCount = 1` and
`annulusIntersectionCount = 0`. For every $k\ge200$, this refutes the literal
all-scale `OutsideCountLeAnnulusIntersection` predicate on a one-point carrier,
with stop fuel one and $a=1$.

This does **not** refute the Ray–Spinka source proposition; it prohibits use
of the unrestricted comparison outside the valid root-non-enclosure and
crossing-geometry regime. Neither global loop-count statistics nor an actual
stopped applicability instance is thereby supplied. The audit covers 83
entries, zero private entries and two metadata-only boxed entries.

### O1: a genuine two-successor reference history (m4)

`Probability/RaySpinkaTwoStepDeepHistory{,Client}.lean` constructs two actual
successive raw/source-simple reference observations from the native six-cone
geometry, with normalized successor views and new anchors/strict separation.
The literal two-step source-simple stopped iterate survives and its terminal
domain is `diamond 2`; equality is of `CurrentView`, not an identification of
the proof-bearing structures.

No third successor, arbitrary-depth induction, general simplicity certificate,
positive paired survival or probability estimate is claimed. The native
raw/source-simple two-island obstruction remains exactly that obstruction.
The audit covers 43 entries, 37 available signatures and six explicitly
inventoried metadata-only entries, with no private declarations.

### O1: protected native exact-zero return (m5)

`Probability/RaySpinkaProtectedNativeReturn{,Client}.lean` proves the exact
equivalence of raw `protectedTau ≤ n` and
`HasExactZeroFirstInsideOnInterior`, exact-zero/common-zero enclosure, and
height/`ZMod 3` observation-box agreement under the separate strict
`protectedStopEvent` and absolute-domination hypotheses. The unconditioned
probability clients use `interiorUniformLaw` and the accepted empty-fibre
return disintegration. Nonempty corrected fibres alone carry reflection
geometry hypotheses; empty ones have zero projected history mass.

The exact complete-loop-count mass bound and required reflection geometry
remain inputs. Raw `tau≤n` does not prove strict `tau<zeta`; no scale-exit
bound, `StoppedStepSpec`, conditional two-attempt statistics or final coupled
law follows. The audit covers 19 source and three client entries.

### O3: nested finite-range moments and residual caps (m6)

`Analysis/O3CelnewNestedNativeMoments{,Client}.lean` supplies actual
finite-range/measurable observables and integrability on `law D`, literal
nested cutoff-height domination on the exact anchored square, and the stated
positive even height-moment bound on that common sample. The client bounds
the residual's second moment using the retained native oscillation fourth,
eighth and sixteenth moments, cutoff-height sixteenth moment and old-matrix
fourth moment caps. No independence or new statistical law is inserted.

These caps are not their desired decay rates. Actual oscillation and old-matrix
statistics, `CE*sbar⁻¹⁹⁸`, old-average `CA*sbar⁻⁴⁰⁰`, the logarithmic height
tail, simultaneous good-event control `C*sbar⁻¹²`, and `celnewl2`/`celnewgd`
remain open. The dynamic audit covers 25 source and three client declarations.
No simultaneous good-event instance is made unconditional.

### O3: field/stream energy replacement (m7)

`Analysis/O3CelwideEnergyReplacement{,Client}.lean` proves exact residual
transform decompositions, the negative stream-defect sign evaluated on the
new field, precise norm/cosine identities and both expanded factor-two
cross terms. The clients instantiate these identities on actual smooth
manuscript/native rectangular trials with the original finite-component
hypothesis and unchanged resolvent normalization.

Nothing makes the cross terms disappear automatically. Conditional
orthogonality, stationary/trial covariance and means, field/stream-defect
statistics, identification of the particular stationarity and streams,
finite-cell/stationary restriction and scale absorption to
$h^2/\bar s^4+\log(\bar s)/\bar s^2$ remain open. No completed `celref` or
energy comparison is claimed. The audit covers 30 entries: 28
public/generated and two private declarations.

### O3: native paired cells (m8)

`Analysis/O3WideCorrectorNativeCellPairing{,Client}.lean` proves actual
cumulative-matrix symmetry, the adjacent/fair average, the paired
half-difference discrepancy and its matrix-$L^2$ norm bound. The diagnostic
client independently evaluates the displayed finite paired block as $-3/4$;
it is not a stationary square-ice realization.

No bound on the adjacent matrix difference, datum oscillation or boundedness
is supplied. Expectations, actual adjacent-cell weighting, incident-edge and
unmatched-cell allocation, sharp `hscale`, $\bar s^{-30}$, and the final
old-cell/corrector energy comparison remain open. The audit covers 34
entries. This is not `celoldav`, `celwide.correctors`, `celwide` or `celall`.

## Independent reproduction and cache boundary

Every candidate's own `reproduce.sh` was rerun by the coordinator before
integration. The copied logs record fresh source/client/audit elaboration,
source/cluster-keyed cache checks, full declaration inventories and axiom
checks. No member-level full registry or root build is being presented as
such. The copied 16 production sources and eight audits were byte-compared
against accepted member artifacts. `SMX8IU94K_ACCEPTED_SOURCES.sha256` has
**26 entries**, adding the umbrella and registry files.

The staged cache came from the completed 2,306-module/1,406-audit SMX8DNPET
checkpoint; the staged source was checked against its exact base and the
cache had no dangling `.olean` links. Only the 16 new modules and the umbrella
were freshly built at this stage. An expanded independent comment/string
scan of all 2,322 sources found no `sorry`, `admit`, `axiom`, `native_decide`,
`opaque` or `unsafe` declaration. This inherited verified cache is not
represented as a cold rebuild of all previous sources.

The imported test clients `RaySpinkaWholeInteriorPowerClient` and
`O3ContiguousCellChangedMatrixClient` were checked for artifacts. The former
was explicitly rebuilt to its integrated object before running the census;
its output is `BUILD_SMX8IU94K_TEST_CLIENTS.log`.

## Protected namespace-reference correction

`RaySpinkaProtectedFinitePowerAudit.lean` enumerates the entire
`ProtectedIteration` namespace. The accepted native-return module enlarges
the previous 168-declaration output by the 22 declarations of
`ProtectedIteration.NativeReturn`, giving **190**. Two independent fresh
Lean outputs are byte-identical. Every one of the 168 old declaration blocks
is unchanged after excluding the old census line; all axioms in the new
blocks are confined to the permitted three. The reference was refreshed only
after those assertions passed. Names, signatures and hashes are recorded in
`.scratch/RaySpinkaProtectedFinitePowerAudit.namespace-expansion.json`. No
mathematical declaration was edited for this reference refresh.

## Complete registry, archive and evidence

The full run used `verify_square_ice_additions_batched.py --jobs 2
--batch-size 32 --reference-dir .scratch/base-reference/results/formalization/verification`
and completed successfully in **35:29.35**, with maximum RSS 8,029,816 KiB:

- **1,414 registered audits**, all **2,322 local sources** scanned;
- **1,029** safe audits in **33** bundles, **385** independent audits;
- **423** Lean invocations including reference replay, with no bundle replay;
- **1,406** reference-covered logs byte-identical, **8** new audits freshly
  elaborated, and **5** reference mismatches repaired by independent replay;
- only `propext`, `Classical.choice` and `Quot.sound` in audited declarations.

The compact summary is
`verification/run-SMX8IU94K-full-summary.log`. The complete raw transcript is
**264,720,537 bytes / 3,448,507 lines**, retained privately at
`.scratch/audit-attempts/run-SMX8IU94K-full-success.log`. Its SHA-256 is
`40025d96d1bc86cf0438ae2c0a5cef508079fdd0ad30d2682f53f31c363c4eca`.
The compressed archive is `verification/run-SMX8IU94K-full.log.xz` at
**2,734,592 bytes**, with SHA-256
`3a036b17077f12b648931baf8d6556b205edaaf055809d073d4ed0c87d3c82c6`.
XZ integrity passed, and streaming the complete decompressed file into `cmp`
against the raw transcript verified exact byte equality. `SMX8IU94K_ARCHIVE.json`
contains these measurements.

`SMX8IU94K_FULL_VERIFICATION.sha256` has exactly **1,414** entries, one for
every uniquely registered audit log. All 1,414 checks pass; the record is
`verification/SMX8IU94K-sha256-check.log`. Only the deliberately checked
protected-census log changed among tracked baseline audit logs. The accepted
source hashes pass separately.

This verifies the bounded declarations and the stated audits against the
verified base cache. It is not a cold rebuild and not a completed mathematical
proof of the paper. `qip`, `MainMomentStatement`, `thm:main`, an unconditional
coherent common model E1/E3/E4/E5, general singular nonperiodic multiplier
transference, unconditional RS statistics, final cell/scale rates, and the
`celref`/`celwide`/`celall` assembly remain open.
