# SMX6LQBE7 m7 integration — finite-matrix polarization of cell mixing

Parent: `1f39db5c8864e34535a36c393f7519e2e25ac0d7`.
The second accepted package adds two canonical analysis modules (a source
and an example-only client) and one dynamic registered audit. It lifts the
accepted **scalar** small-mixing estimate to the actual averaged continuous
linear map at fixed cutoff. It is not the manuscript's changing-cell
`celnewl2` assembly.

## Mathematical scope

`normalizedCellCoarse_periodicGridAverage` is the scalar-weighted finite sum
of the actual normalized cell continuous linear maps, over the same explicit
cell-period grid used by the sharp scalar estimate. It is not replaced by a
scalar or a fixed conditional matrix.

Exact quadratic and unit-error identities identify the averaged matrix error
with the ordinary normalized scalar error. Its expectation at a unit datum is
the actual canonical scalar mean minus one, with no mean-zero or mean-one
convention inserted. Its centering at its own integral is exactly the scalar
average centered at that canonical mean. Finite-range cell data provide the
required integrability.

Under uniform, all-unit base second-moment bound $K$, far signed covariance
bound and canonical mean-defect bound $\eta$, the native operator-norm second
moment becomes

$$\int \|\overline A_N-I\|^2\,d\pi
  \le 256\left(26K(T/N)^{\min(1,p/2)}+\eta^2\right).$$

The factor $256=16^2$ is the fixed four-dimensional datum-basis polarization:
sum and difference directions handle off-diagonal entries of a real symmetric
matrix, and the existing unit-statistic bound sums the sixteen entries and
squares that count. It is not a new spectral or smallness factor.

`coherent_native_normalizedCellQuadratic_centeredAtMean_uniform_unit_bound`
obtains one corrected-coherent moment constant $C$ for every normalized unit
datum, using the bounded fourth-moment source rather than picking a separate
existential constant for every polarization direction. Diagonal scaling
preserves $t^2=s^{-1}$, $1\le\nu\le s$, and the original cutoff/scale
conditions. This supplies the uniform bound with
$K=(18+128CL^2)s^2$, but does not show that rough $K$ is small.

The corrected-coherent matrix instantiation then preserves actual radius,
crossing and `CoherentE3Input`. Uniform far covariance and canonical mean defect
remain explicit parts of its statement, not derived model statistics.

## Exact noncompletion

Still open are the far covariance and canonical mean defect at the actual
model; the changed-cutoff matrix, gauge/shear, `S_V`, `overline B`, `e_V`
and related products; good events and Loewner sandwich; the manuscript
rate `C*(d + (log s)^2/s)`; `hρθ`, `hAfine/hA`,
`celshort/celwide/celall`, the scale ladder and qrate. No $\varepsilon<1$ or
actual common-model smallness follows. O1--O3, `qip`, `MainMomentStatement`
and `thm:main` remain unproved.

## Review and verification

The coordinator read the mathematical source and its empty-client inventory,
the polarization helper and exact average definitions, and reran the package
independently. `SMX6LQBE7_M7_COORDINATOR_REPLAY.log` confirms exact BASE/pins,
literal shared `MEMBER_ROOT/../compile.lock`, fail-closed oracles, absolute
source links, fresh native main/client/audit/aggregate elaboration, new regular
candidate OLEans and bytewise preservation of the 6,118 tracked inputs. Its
cache snapshot has 2,316 objects, including nonmodule artifacts; that is not a
source-module count.

There are **20 source entries = 19 public/generated + 1 private**, all with
full available `@` signatures and individual axiom reports, with only
`propext`, `Classical.choice` and `Quot.sound`. The client has two checked
examples and zero declarations; that zero-entry census appears explicitly and
is not filtered out. Sources and audit match the accepted package byte-for-byte.

## Canonical targeted integration

`BUILD_SMX6LQBE7_M7_TARGETED.log` freshly elaborates both new modules and the
aggregate, giving **2,123 modules**.
`verification/run-SMX6LQBE7-m7-targeted.log` checks the matrix audit and the
preceding full-vector audit: **2 of 1,325 unique registered audits**, scanning
all 2,123 sources with permitted axioms only. The full dynamic report is
`verification/O3ChangingCellMatrixMixingAudit.log`.

This is a targeted cache-assisted checkpoint, not a full-registry gate or a
claim of `celnewl2`, spatial covariance or mean-defect statistics. The full
successor gate follows after all campaign packages are integrated.
