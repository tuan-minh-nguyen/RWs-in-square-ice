# `smx08tmg1`: exact stopped-walk-radius height transfer

## Accepted mathematical scope

The board ended after two accepted, independently replayed bounded directions.
They convert the existing same-law torus/DCHLRR height second-moment estimate
from the lattice Manhattan `logL1Distance` representation to the actual Euclidean
stopped-walk radius. No new full-plane law or log-height statistic is
constructed, no pivotal gate is closed, and the physical small-mass response,
`qip`, `MainMomentStatement`, and `thm:main` remain open.

The canonical statistics still require an actual
`E : TorusLimit.E1.BalancedPlaneLimit`, its explicit horizontal-period limit
`hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1)`, and
`hinput : PositiveLogTorusDCHLRRInput`. These are not inferred from transposition,
finite-orbit examples, or numerical bounds.

## Converting the logarithms

Write `m = (l1Distance z 0 : ℝ)` and
`r = stoppedWalkRadius z = Real.sqrt (sqNorm z)`. The library proves

$$0\le r\le m\le2r,$$

with the second metric inequality using the existing
`l1Distance_sq_le_two_sqNorm`, then the two regularized-log inequalities

$$\log(1+r)\le\log(1+m)\le2\log(1+r).$$

The second follows from `1 + m ≤ (1 + r)^2`, not from a false constant-one
identification. The original torus theorem supplies one positive `K` before all
pointwise estimates. Instantiating at `(z, 0)` gives the exact moment
`V E.model z = heightSecondMoment E.model.pi z 0`; with `c = K⁻¹` and
`C = 2K`, the existing two-sided bounds yield exactly

$$c\log(1+\mathsf{stoppedWalkRadius}\,z)\le V(E.model,z)
 \le C\log(1+\mathsf{stoppedWalkRadius}\,z).$$

The witnesses precede `∀ z`. No common source `K` is guessed, no scaling or
centering is silently introduced, and no further loss is placed on the lower
side. Four client theorems feed the converted bound to the already accepted
balanced-plane transpose layer, producing the corresponding two-axis
`hMinusEnergy` and `reversibleEnergy` windows. Mass quantifiers remain
`0 < lambda ≤ 1`; the growth version additionally has `lambda ≤ 1/2` and
`72 / c ≤ log lambda⁻¹`. These are reversible-energy bounds, not a proof of
`SmallMassMassiveResponseLogBounds`.

## Independent obstruction audit

The second member independently checked the exact moment anchoring and metric
normalization. Its three compiled counterexample declarations evaluate

- `stoppedWalkRadius (1,1) = Real.sqrt 2`;
- `log (1 + stoppedWalkRadius (1,1)) < logL1Distance (1,1) 0 = log 3`;
- failure of the proposed universal constant-one upper conversion.

This refutes only that unjustified metric shortcut, not the actual logarithmic
height estimate or possible optimal constants. Its finite numerical scan tests
40,401 points; the scan is explicitly supporting evidence, not a proof of a
universal ratio. It is retained as independent review, not redundantly
integrated as another general conversion library.

## Integrated sources and verification

The added source modules are

- `SquareIce/TorusLimit/StoppedWalkHeightVariance.lean`;
- `SquareIce/TorusLimit/StoppedWalkHeightVarianceClient.lean`;

with the single new registered audit
`tests/square_ice/StoppedWalkHeightVarianceAudit.lean`. It covers the five
pointwise metric/log lemmas, the actual height-variance conversion, and the
four conditional both-axis clients: ten full-`@` signature/individual-axiom
pairs. The umbrella imports the client, which imports the library.

The coordinator reran the member's complete reproduction script. Source and
client compilation, the full-root audit, canonical-root elaboration, ten
signature/axiom reports, forbidden-source scans, and supplied manuscript hashes
passed with no compiler diagnostics. Only `propext`, `Classical.choice`, and
`Quot.sound` occur. The independent audit's own three-declaration replay also
passed, including hashes of all canonical sources it used.

The canonical source/client bytes are unchanged from the accepted package, and
no previous file was overwritten. The sole new audit is inserted immediately
before the existing terminal `IntegratedAudit.lean` registration. The complete
post-integration build and registry have now succeeded; a passed member overlay
was not itself treated as the canonical checkpoint.

## Measured canonical checkpoint

The combined cache-assisted build and serial registry checked **1,518 local Lean
sources and all 950 registered audits**, in **2,271 seconds**. It reported
**24,917 nonempty permitted-axiom groups** and **364 axiom-free reports**;
only `propext`, `Classical.choice` and `Quot.sound` occur. The new audit
accounts for the ten added groups, while preservation of axiom-free reports
matches the replayed declarations.

The before/after source-and-registry snapshots are byte-identical, with frozen
input digest
`c8455c5986ef5689fd2d505a82d54f268037e5bf486ed43c1e60d585254769ea`.
This run was **cache-assisted, not from empty**. No failed historical log is
evidence for or against the result of this fresh completed run.

Selected evidence:

- `BUILD_1518_dependency_aware.log`, SHA-256
  `1c6badcfa47556b3110c4024efa6cb57d1549b0c08acdc061d8e07a880540d85`;
- `verification/run-1518.log`, SHA-256
  `d88000099f00c8954e7455d6f51ebb2a371b52e3ba12a4200f20ead607854d7b`;
- `verification/final-1518-gate.json`;
- `verification/source-1518-scan.txt`;
- `verification/StoppedWalkHeightVarianceAudit.log`;
- the independent coordinator replays under `.scratch/review-smx08tmg1/`.

The complete comment/string-stripped source scan covers all 1,518 module
sources and finds no `sorry`, `admit`, custom axiom, `native_decide`, `unsafe`,
`opaque`, declaration-level `constant`, or `proof_wanted`. The locally modified
pre-existing `verification/IntegratedAudit.log` is deliberately retained and
is not included in the publication set. See also
[SMX0991ZQ_WINDING_AUDIT.md](SMX0991ZQ_WINDING_AUDIT.md) for the separate
failed high-probability-winding shortcut; it closes no statistical input.

## Still open

The complete common intended realization, coherent component/sign and external
geometry requirements, high-probability winding inputs, DCHLRR estimate,
changing-cell/full-residual/omitted-tail statistics, direct three-halves skew
control, actual two-sided physical response, corrected-natural covariation,
normalized bracket convergence, FCLT/tightness/$J_1$, identity covariance,
physical scale identification, and final QIP/moment assembly all remain open.
In particular, this conditional full-plane log-height conversion is useful
only with its surviving assumptions and must not be reported as discharging
those assumptions.
