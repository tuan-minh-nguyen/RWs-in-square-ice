# O1/O2/O3 accepted integration (smx4z4gby)

## Bounded results

Three additive packages were replayed and accepted on frozen base
`1a0fcc1d3db077e65d7687e62c5983dd1bdcca73`.

### O1 arbitrary alternating even crossing families

`ActualCircuitRectangleAlternating` constructs an exact Fin(2*k) start sequence
`+, -, +, -, ...` from indexed actual positive/negative `CrossesFrom` arcs.
Strict start monotonicity is proved from the within-pair inequalities plus the
negative-to-next-positive inequalities, including k=0. The signedAgreementPaths
version retains every contiguous infix, endpoint/progress and rectangle
support premise. The corresponding `2*k ≤ orderedCrossingCount` and literal
`actualOrderedCrossingZ` bounds use the accepted findGreatest equivalence.

The charged native client adds two exact period-four signed diagonal paths,
assembles four starts with orders -3 < -1 < 1 < 3 and proves
`4 ≤ actualOrderedCrossingZ (periodicLift chargedState.1) 0 8 0`.
No arbitrary-component arc extraction, source-count-length family, full
hpaths, E.Z realization or statistical tail is constructed.

### O2 residual-current maximal second moment

`O2ActualLinearResidual` applies probability power mean to the accepted actual
qfb divergence-current eighth-moment estimate. It proves
`∫ sup_{t∈[0,T]} I(t)^2 ≤ (C*T^4*B8)^(1/4)` with the unchanged currentBudget
eighth moment and original clock/choice path. Measurability comes from path
continuity and a countable dense time set. The real-arithmetic conversion
gives the explicit linear-time form
`ofReal (C^(1/4)*T*B8^(1/4))` without dropping completed/unfinished drift or
changing the current. The tiled client proves the required budget
integrability using the existing finite current bound while keeping the
observable literal.

This is not full qcur: it leaves the sharper `T*E|V|^2` budget and the
forward/reversed maximal-L2 Doob/bracket comparison open, and asserts no
`v_R,c_n` drift-tail estimate. It is separate from the qlow8 occupation
corollaries and from physical-response work.

### O3 actual-cell translation covariance and periodic grid

`O3ActualCellSecondMomentTranslation` proves pointwise fixed-phase covariance
of the literal cumulative cell observable under even translation, with exact
sample-point `x-z` and grid-offset `θ-offsetCast U z` shifts. Stationarity
then transports arbitrary scalar functions, ordinary means, centered squares,
signed centered pair integrals and the complete second-moment budget.

For same-offset statements it additionally requires `offsetCast U z=0`. On the
explicit cell-period grid `c q=x₀+(2U.m*q.1,2U.n*q.2)`, parity and offset
periodicity give `A=N²*S₀` exactly. The accepted near/far grid estimate then
simplifies to `S₀*(2*d+1)^2+B`, retaining positive N, hB and only the genuine
signed far-covariance premise. Native clients use actualOddFiniteField and
cellCoarse literally. No bound on S₀, far covariance rate, celav or mean
identification is claimed.

## Installation and provenance

Installed six source/client modules, three independently registered audits
and six umbrella imports, with no changes to accepted declarations. Member
proof reports and all coordinator replay logs are preserved in
`O123_SMX4Z4GBY/`; file hashes are in `O123_SMX4Z4GBY_ACCEPTED.sha256`.

Coordinator fetched main before installation:
`40e4e3e0a4864861c85c0e4225175f1f7300ded0`, `up_to_date`. The
`o3-formalisation-repairs` fetch was at the frozen 1a0fcc1 parent. The
unrelated suspended root, pre-existing batched-verifier modification and
O4--O6 were untouched.

## Verification status

Coordinator reproductions passed all nine targeted fresh warning-fatal
source/client/audit builds. The dynamic checks cover m1's 30 declarations,
m2's seven declarations and m3's 21 declarations (including generated
helpers), all with only propext/Classical.choice/Quot.sound. All accepted
input/cache/status comparisons and forbidden scans passed.

The combined canonical gates then passed:

- `BUILD_O123_SMX4Z4GBY_HLFET.log`: the two-worker HLFET build covered 1,890
  local modules and exited 0;
- `verification/run-SMX4Z4GBY-summary.log`: the compact summary records
  1,197 passing audits and all 1,890 local Lean source files scanned. The
  three complete new audit logs are preserved. The registry independently
  elaborated 173 audits, batched the safe remainder, replayed every reference
  mismatch, and byte-compared 864 reference-covered recovered logs. Only
  propext/Classical.choice/Quot.sound occurred.

This is a completed local fragment-integration gate, not O1/O2/O3 completion,
qip, MainMomentStatement or thm:main.
