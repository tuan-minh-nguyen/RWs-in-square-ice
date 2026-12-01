# O2 actual occupation budget at the `qtnorm` logarithmic scale

proved and replayed on accepted `7b3e103cc1181231f215a4adb8facde306d8dee1`.
## Checked result

`SquareIce.Analysis.O2ActualManuscriptLogScale` adds one public theorem,
`exists_actual_summed_lowFrequency_manuscript_joint_occupation_bounds_scale`,
and one private helper. No accepted declaration or statement is changed.

Starting from the accepted existential whole-horizon estimate, the new theorem
returns the same `N₀` and `K` and a uniform nonnegative `C'`. For every
`N ≥ N₀`, direction `i`, horizon `T ≥ 1`, scale `s ≥ 1` and `start`, the
following additional inputs are retained exactly:
```lean
|Real.log (Real.sqrt T / (2 : ℝ) ^ N)| ≤ c * Real.log (2 + s)
(N : ℝ) ≤ c * s ^ 2
```
together with `0 ≤ c` and the accepted polynomial/logarithmic `T` threshold.
The source is definitionally unchanged:
```lean
f k = nativeForcing D i (regularizedNativeBandLp D hfinite a (N+k) 8)
v   = ∑' k, f k
w   = (2 : ℂ) • walkResolvent D 8 (2 / T) v
```
The conclusion retains `Summable f`, the exact massive/half-Dirichlet right
inverse, both original `manuscriptEll` norm bounds and the a.e. real-source
identity. Only the occupation majorant is specialized, to
```lean
ENNReal.ofReal (C' * (T ^ 4 * Real.log (2 + s) ^ 8)).
```
`C'` is outside the quantifiers over `N`, `i`, `T`, `s` and `start`.

## Arithmetic and constant

Let `E = manuscriptEll N T`, `L = Real.log (2+s)`, and let `C` be the
nonnegative constant returned by the accepted manuscript occupation theorem.
The existing theorem `manuscriptEll_le_qtnormLog`, applied with exactly the
hypotheses above, gives `E ≤ (7+9*c)*L`. The private helper proves `1 ≤ E`:
`max 0 (...) ≥ 0`, while `T ≥ 1` implies `3+T ≥ 4`; the accepted elementary
log estimate gives `1 ≤ log 4`, hence `1 ≤ log(3+T)` and
`0 ≤ log(log(3+T))`.

Monotonicity of the natural eighth power on nonnegative reals therefore gives
`E^8 ≤ ((7+9*c)*L)^8`. Multiplying by nonnegative `C*T^4` and normalizing by
`ring` yields
```text
C * (T^4 * E^8) ≤ (C * (7+9*c)^8) * (T^4 * L^8).
```
`ENNReal.ofReal_le_ofReal` transports this through the accepted `hocc` bound.
The Lean witness is literally
```lean
C * (7 + 9 * c) ^ 8
```
and `positivity` proves it nonnegative from `0 ≤ C` and `0 ≤ c`; in particular
`0 ≤ 7+9*c`. This is ordinary natural-power arithmetic, not an unproved real-
power monotonicity step. Constants are not claimed sharp.

## Literal client and dynamic audit

`audit/O2ActualManuscriptLogScaleClient.lean` restates the complete literal
existential and discharges it directly by the new theorem. It does not rename
it to a full `qtnorm` or `qlow8` theorem.

`audit/O2ActualManuscriptLogScaleAudit.lean` dynamically enumerates every
module-index declaration, including generated and canonical-private entries,
prints its full-@ type and individually calls `collectAxioms`. The successful
run covers exactly two entries: one public/generated and one canonical-private.
It also prints axioms explicitly for the public theorem. All three reports
contain only `propext`, `Classical.choice` and `Quot.sound`.

Run `./reproduce.sh <fresh-lowercase-label>`. The completed member replay is
`logs/member/summary.txt`. Three fresh direct-Lean `-DwarningAsError=true`
builds passed for source, literal client and audit. The scanner checked all
three Lean files after stripping comments and strings; no forbidden proof
shortcut, unsafe feature or linter suppression occurs. Fresh regular OLEans
and source hashes are recorded in the same log directory.

The script pins accepted `7b3e`, Lean 4.33.1 and the manifest's Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. It checks 22 accepted source/config
hashes, their protected status and all 2,075 accepted partial-cache files before
and after. It copies that cache to a fresh private regular-file overlay; neither
the accepted tree nor canonical/root sources are build targets. Protected
hashes/status and private source hashes were identical after the replay.
The pre-existing modification to `scripts/verify_square_ice_additions_batched.py`
was preserved, not reverted.

## Exact remaining premises and scope

The theorem does not discharge reversal invariance `hrev`, `S`, crossing tails
`E`/`hcross`, almost-everywhere component finiteness `hfinite`, the exponent
`a`, `N ≥ N₀`, `T ≥ 1`, the accepted large-time threshold, `s ≥ 1`, `c ≥ 0`,
`hscale` or `hN`. It does not prove that these scale relations hold in general.
No actual `qcur`, multiplier, changing-cell, physical-response, covariance-rate,
O1/O2/O3 completion, `qip`, `MainMomentStatement` or `thm:main` claim is made.
There is no canonical installation, registry edit or full-tree/registry gate
claim; the coordinator must fetch, integrate and run those gates.

## Provenance and external material

Accepted source commit: `7b3e103cc1181231f215a4adb8facde306d8dee1` on
`o3-formalisation-repairs`. The source imports exactly
`SquareIce.Analysis.O2ActualManuscriptBudget`; the client imports exactly
`SquareIce.Analysis.O2ActualManuscriptLogScale`; and the audit imports that new
module plus `Lean`. Accepted direct dependencies include
`SquareIce/Analysis/O2ActualManuscriptBudget.lean` (SHA-256
`1885d97dcd9c9e737f62925ae174277b7cb5819073f05e045eef2273be79169b`) and
`SquareIce/Analysis/O2QLowEight.lean` (SHA-256
`0ea608c54cc72c4fe9f09df3055f2d0e4da26cc594e346f426de1f36b2d1b308`).
The project license is the existing Apache-2.0 `LICENSE`. Lean executable is
4.33.1, executable commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
Manuscript SHA-256 is
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.

No web source, external proof/code or dependency installation was used. m1 has
no `github_fetch`; board finding `f3` requests coordinator freshness checks,
including before integration. Launch-supplied remote evidence remains GitHub
main `40e4e3e0a4864861c85c0e4225175f1f7300ded0`, `up_to_date`; local HEAD is
not represented as fresh remote evidence.
