# SMX6SSEOM m5 integration — signed nonperiodic covariance budget

Parent: `e0171e0b4fa51745b5db71c955f18c24bb69943a` (exterior enclosure).
Adds two analysis modules and one registered dynamic audit.

## Mathematical content

`negativeCovarianceTerm D μ V z = max 0 (-realCovarianceTerm D μ V z)` and its
complete tsum are genuinely absolutely summable at every positive mass, using
the existing Green and translation bounds. The comparison series
`realCovarianceTerm + negativeCovarianceTerm` is then pointwise nonnegative
and has exact diagonal term `massiveWalkKernel μ 0 * ‖V‖²` at zero lag, since
the negative part vanishes there. Thus

$$G(0)\|V\|^2 - \text{negativeCovarianceMass}
  \leq \operatorname{walkDualEnergy}(\operatorname{evenLift} V).$$

No all-site covariance sign condition is assumed or negative off-diagonal
term discarded. The module preserves the augmented mass `2λ` and exact factor
two in the physical reversible-energy version.

`hMinusEnergy_lower_of_negativeCovarianceBudget` turns an upper budget on the
negative part into a lower reversible window, and
`sqrt_log_two_mass_le_massiveResponse_of_negativeCovarianceBudget` combines a
signed budget with the explicitly retained skew/Schur estimate. The horizontal
physical source remains `D.phi 0`; its coefficient, threshold, trace and log
normalization are unchanged. Those `hbudget` and `hskew` assumptions are not
proved here. When every covariance is nonnegative, the new negative part is
exactly zero, recovering the previous route; native `D.one` checks this case.

The literal period-four `rowModel.phi 0` and row orbit measure provide a
sharpness client: at `exp(-1024)` the diagonal Green term strictly exceeds the
complete even-lift energy, so the signed mass must be positive. The exact
negative covariance at lag two accompanies this strict cancellation. This
shows why the diagonal special case cannot simply be used without subtracting
the defined negative part, without identifying the row law with the intended
nonperiodic Gibbs law or supplying a small-mass response theorem.

## Exact remaining boundary

The missing negative-mass upper bound and dual-skew estimate on intended full
square ice, physical spectral-measure identification, upper response,
nonperiodic operator-norm limit, general `Lᵖ` transfer,
`SmallMassMassiveResponseLogBounds`, changing-cell statistics, O2, O1/O3,
`qip`, `MainMomentStatement` and `thm:main` remain open. No raw uniform-zero
replacement or operator-norm closure is claimed.

## Verification

The coordinator checked summability and nonnegativity pointwise, the exact
zero-energy diagonal, factor-two conversion, response argument's retained
inputs, and the row sharpness reversal at source. Independent
`SMX6SSEOM_M5_COORDINATOR_REPLAY.log` passed in 20.52 seconds with exact
pins/shared lock/oracles/absolute-source overlay/real state/four fresh native
builds and before/after integrity. The **31** entries, split 27 main/4 client,
all have full available `@` signatures and individual axiom checks; only
permitted foundational axioms are used.

The integrated files are identical to the accepted package.
`BUILD_SMX6SSEOM_M5_TARGETED.log` freshly elaborates both modules and root at
**2,167 modules** in 9.32 seconds.
`verification/run-SMX6SSEOM-m5-targeted.log` selects the new audit from 1,346
registrations, scans all 2,167 sources and completes in 8.70 seconds.
Targeted cache-assisted evidence, not a full successor gate, publication or
small-mass response proof on intended square ice.
