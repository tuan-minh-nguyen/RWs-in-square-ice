# O1/O2/O3 accepted integration (smx50l5q4)

## Bounded results

Three additive packages were independently replayed and accepted on frozen
base `eab1ec58986e19087f5f937598d69a1c69001ac3`.

### O1 canonical rectangle-arc extraction

`ActualCircuitRectangleExtraction` proves discrete intermediate value for
sequences changing by ±1 and for chains over AgreementDiagonal contacts. From
start index s≤end index e, Nat.find selects the first following end contact and
Nat.findGreatest selects the last preceding start. The explicit
`(take(j+1)).drop i` slice is a contiguous infix with exact head/last,
contact-minimality, derived progress support and literal `CrossesFrom`.
Transverse order containment remains a separate input hypothesis, not
silently derived or forgotten. End-before-start uses exact reverse indices and
the accepted signed-path reversal. No monotonicity/pre-existing arc is assumed.

The nondegenerate radius-four flat-positive diamond client proves that
canonical extraction from contacts 3 and14 discards the intervening excursion
and returns exactly `[(1,-3),(2,-2)]`, together with its circuit infix and
literal crossing. A reverse client also passes. Arbitrary-circuit transverse
separation, nested/source-count families, full hpaths and statistical tails
remain open.

### O3 exact variance and explicit native base-moment bound

`O3ActualCellSecondMomentBase` identifies the centered actual-cell square at
its own mean as raw second moment minus mean², hence no larger than the raw
moment. The canonical-mean client closes the mean premise by rfl and requires
no hstat/equal-energy premise.

For literal actualOddFiniteField/cellCoarse, the accepted fourth normalized
height moment and fixed-phase transport, actual finite-range map and
`integral_normalizedCoarse_sq_le` give a C>0 with
raw/centered moment ≤ `(18 + 128*C*L^2) * s^2`, under the exact stated
normalized-scale and datum hypotheses `(Ncut+1)≤L*s²`, `‖fst P‖²≤s⁻¹`,
`‖snd P‖²≤s`, `1≤ν≤s` and `0≤L`. The native periodic-grid estimate multiplies
only the near factor `(2*d+1)^2`; the original signed hfar and B are kept
literally. No far covariance bound, scale-uniform rate or operator/Young
identification beyond the accepted coarse estimate is claimed.

### O2 finite-skeleton Doob-L2 maximal bracket control

`O2ActualBracketMaximal` proves the real discrete martingale inequality
`∫ (max_{k≤N}|M_k|)^2 ≤ 4∫M_N²` from conditional norm-Jensen, Mathlib's weak
maximal inequality, positive-time layer cake, a withDensity terminal measure
and Cauchy--Schwarz. It handles the zero-moment branch directly.

For actual completed arrivals, the accepted compensated-square martingale
identifies terminal second moment with the literal cumulative qfb bracket,
yielding 4*bracket control. An arbitrary stopping-time form uses the accepted
stopped martingale at finite natural truncation. For the backward process the
package constructs an initial unconditional bracket term and predictable
increments, proves nonnegative/integrable brackets and the conditional moment
recursion with zero adapted-innovation cross term, then obtains the same
maximal bound. Tiled-current clients discharge boundedness/measurability from
the accepted common current estimate without changing the processes.

This is not real-time qcur: continuous-time reversed filtrations, unfinished
straddle maxima and whole-real-time assembly remain open. No hypothetical
32*T*S conclusion is promoted to a proved theorem.

## Installation and provenance

Installed six source/client modules, three independent registered audits and
six umbrella imports. Member proof reports and coordinator replays are kept in
`O123_SMX50L5Q4/`; accepted hashes are in
`O123_SMX50L5Q4_ACCEPTED.sha256`.

Coordinator fetched main before installation:
`40e4e3e0a4864861c85c0e4225175f1f7300ded0`, up_to_date. The
`o3-formalisation-repairs` fetch was at frozen parent eab1ec5. The suspended
root, pre-existing batched-verifier modification and O4--O6 were untouched.

## Verification status

All three reproductions passed fresh warning-fatal builds, protected hashes
and forbidden scans: m1's 33+2 declarations, m2's 51+9 declarations and m3's
5+1 declarations. Only propext/Classical.choice/Quot.sound occur.

The combined canonical gates then passed:

- `BUILD_O123_SMX50L5Q4_HLFET.log`: the two-worker HLFET build covered 1,896
  local modules and exited 0;
- `verification/run-SMX50L5Q4-summary.log`: the compact summary records
  1,200 passing audits and all 1,896 local Lean source files scanned. The
  three complete new audit logs are preserved. The registry independently
  elaborated 176 audits, batched the safe remainder, replayed every reference
  mismatch, and byte-compared 864 reference-covered recovered logs. Only
  propext/Classical.choice/Quot.sound occurred.

This is a completed local fragment-integration gate, not O1/O2/O3 completion,
qip, MainMomentStatement or thm:main.
