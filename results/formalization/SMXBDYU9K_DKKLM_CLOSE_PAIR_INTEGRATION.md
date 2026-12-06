# Conditional DKKLM and selected close-pair integration

## Scope

Base `49e931be1850cdf6f705c74d7b993b4121c53742`. Two production modules and
two audits bring the tree to 2,503 local modules and 1,507 registered audits.
This is a bounded extension: it does not construct the intended full-plane
DKKLM law, a full SourceInput realization, Proposition 4.1, or paper-main
results.

`Components/O1FullPlaneConditionalDKKLM` defines the exterior masked even-spin
sigma fields, their agreement-edge determination and their use in the published
conditional statistics. `ConditionalInput` retains `cLin∈(0,1)`,
`cArm∈(0,10^-9)`, positive short side `n≥1`, real `4≤r≤R/2`, the clipped
annulus and `cArm*m²`. `arm_plus_univ` and `rectangle_plus_univ` specialize only
from these exact conditional estimates to the whole-space event. The raw
`SourceInput.ofFullPlaneConditional` then consumes the arrow/height facts and
genuine measure-preserving spin flip. It does not make source-law statistics,
arrow marginal, AE height representation or conditional probabilities hold by
construction. The dynamic audit checks 51 entries: 48 public/generated, 3
private, zero metadata-only, and only standard axioms.

`Probability/RaySpinkaProposition41ClosePairGeometry` constructs actual padded
height-two tentacle crossings for selected close pairs. It uses
`selectedEastRadius_spec`, the child's complete diamond/circuit, positive
rightmost radius and exact normalization to level 2. The base radius is
`⌊closenessSlack r * ℓ_parent⌋₊`; its floor defect fits inner +10 padding,
while `2^r * base ≤ ℓ_parent` supplies outer bounds, including the actual
 conversion to `k≥100`. The complete range of crossings has the literal shape
needed by the conditional product-decay module. A separate static count
identity, conditional on the exact loopwise annulus-crossing hypothesis,
converts outside count into annulus-intersection count and `N'=n` equality.
These are geometric/counting bridges, not a uniform RSW/blocking result,
normalized-law invariance, MN-infinity construction, a close-pair probability
estimate, or a full paper theorem. Its complete audit has 37 signatures,
19 public/generated and 18 private, with no metadata-only entries and only the
three standard axioms.

## Verification

The full integrated build elaborated the new modules and umbrella. All 1,507
registered audits passed over all 2,503 local Lean sources: 1,030 safe audits in
33 bundles and 477 independent audits, with no fallback and no reference replay.
There were 510 audit invocations, excluding two separately logged test-client
builds and one legacy-development build. Elapsed: 41:06.14; maximum recorded
RSS: 8,208,772 KiB. All 15 accepted source/tool hashes and all 1,527 manifest
entries passed.

Raw transcript SHA-256:
`7c1b1988559a15f1b306995c126c8fa1b8a7552302ba1858d4f4fd10f21cebab`.
XZ SHA-256:
`6b61887b0a8e53eb8979f83ef1c08adf79f47f338ce1e612ac146e248cf161ce`.
Upstream `49e931b` was read back from remote `main`. This verification archive
is genuine, but subsequent verification should use dependency-checked
incremental reuse when possible instead of gratuitously repeating every audit.
