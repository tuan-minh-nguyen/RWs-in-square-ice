# Fixed-endpoint small-exponent phase-tail integration

## Status

Integrated from base `ac5e2da48e858f8d9c81d75d322c99d36bbe7ba0` on the pinned
Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` toolchain.
This is a bounded conditional proof module, not a native realization of the
intended square-ice law and not a proof of O1, `qip`, `MainMomentStatement`, or
`thm:main`.

`Analysis/CumulativeSmallExponentPhaseTail.lean` has source SHA-256
`7dbdccd25a1814c037a71e333290c6506cbf60335d13d047a9a46314d3cc5a21`.
The complete registered dynamic audit at
`tests/square_ice/CumulativeSmallExponentPhaseTailAudit.lean` has SHA-256
`0aae062061a9df4d39b958faea578fa9622018462f13fd730bd6eff10d346486`.
The umbrella imports the production module and the registry includes this one
additional audit. There are 2,486 local modules and 1,493 registered audits.

## Proved mathematical scope

For positive arm exponent `β`, let `ρ = sqrt((2⁻¹)^β)`. The construction
chooses `0 < ρ < 1`. A rooted-carrier radius `q ≥ 4` is sharpened to
`K = Nat.clog 2 (2*q)`, with `2^K ≤ 4*q`. The returned late failure prefactor
is bounded by `2*(2⁻¹)^β`; only the delay and its carrier still depend on the
chosen endpoint/path. Shifted geometric bounds control the actual dyadic
second moments, phase-shell energies, and remaining phase series.

For every fixed endpoint `x`, under the actual radius, AE-crossing,
coherent-E3 and first-defect premises, the all-level tail bound is

`∃ C_x ≥ 0, ∀ level, phaseTailEnergy level x ≤ C_x ρ^(level+1)/(1-ρ)`.

This has quantifier order `∀ x, ∃ C_x`, **not** `∃ C, ∀ x`. Initial shells use
the uniform corrected physical second moments; shifted shells use the explicit
geometric estimate. Padding across a carrier shift costs a corresponding power
of `ρ⁻¹`. No large-exponent `β > 4`, `β > 10`, or `β > 18` premise is used.
No independence between checkerboard phases or between endpoints is assumed.

The normalized-input adapter consumes an existing `O1FirstDefect.Inputs`
structure. It does **not** construct a full-plane DKKLM `SourceInput`, physical
component-finiteness law, coherent sign law or legacy Parseval input. The old
zero-one first defect is not silently upgraded to a higher-arm estimate.
Uniform-in-endpoint phase-tail control, consistent physical `V`, original-height
`qheight`, later history/domain dynamics, large-diamond identification,
tentacles/N', and the complete O1/QIP/moment assembly remain later obligations.

## Independent member verification

The accepted member package was independently rerun under the corrected
`flock` protocol before integration. Fresh linked and regular-file dependency
replays both elaborated the production module and its complete audit. Both
checked 42 compiler-attributed entries: 21 public/generated and 21 private,
with 42 available signatures, zero metadata-only entries, and only `propext`,
`Classical.choice`, and `Quot.sound`. The submitted production and audit
source bytes are unchanged by integration.

## Integrated verification

The integrated build freshly elaborated the new module and the umbrella, using
an isolated hardlinked input cache with atomic publication, not an edit to the
published base tree or its source artifacts. The full registry then passed
all 1,493 audits and scanned all 2,486 local Lean sources. It used 1,029 safe
audits in 33 bundles and 464 independent audits, with zero bundle replays and
no reference replay. Only `propext`, `Classical.choice`, and `Quot.sound` occur
in the audited declarations.

The audit driver records 497 invocations, excluding two separately logged
fresh test-client builds and one separately prepared legacy-development build.
The registry took 39:38.81 and recorded maximum RSS 8,126,880 KiB. There are
13 accepted source/tool hashes and 1,511 verified manifest entries, including
the new production module, audit, umbrella and registry.

Raw transcript SHA-256:
`e9771caba3ad0bc462cc4458f4ec71ea1d1c20d353ccee7fbd89f5db667bb450`.
Compressed XZ SHA-256:
`5e9f54a71a568793fd53ca683e350753a4e8b333fc59af0a11095ca256baeb9e`.
XZ integrity and exact decompression passed. All manifest entries were checked
against current sources and outputs before publication.
