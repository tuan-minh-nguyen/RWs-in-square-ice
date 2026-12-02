# SMX6GXT9I eight-package full verification

Verified mathematical source:
`edafc8162508ea96dfe28d8637be2a9f77de22e0`, a descendant of published `main`
`03309ea5eaa103748cc3e650805f206669c3a120`.

The evidence commit containing this record changes no Lean source, audit
source, verifier registration, dependency pin or manuscript. The exact bounded
package scopes are in `SMX6GXT9I_M7_INTEGRATION.md`,
`SMX6GXT9I_M6_INTEGRATION.md`, `SMX6GXT9I_M1_INTEGRATION.md`,
`SMX6GXT9I_M4_INTEGRATION.md`, `SMX6GXT9I_M8_INTEGRATION.md`,
`SMX6GXT9I_M3_INTEGRATION.md`, `SMX6GXT9I_M2_INTEGRATION.md`, and
`SMX6GXT9I_M5_INTEGRATION.md`.
Eight accepted packages contribute **16 modules and eight dynamic registered
audits**. This does not complete O1--O3, QIP, `MainMomentStatement`, `thm:main`
or the manuscript.

## Complete gate

`BUILD_SMX6GXT9I_FULL_HLFET.log` and
`verification/run-SMX6GXT9I-full.log.xz` record the gate at the mathematical
source above:

* **2,119 modules** are valid for exact dependency-aware cache keys;
* **1,323 unique registered audits** executed and passed, scanning every local
  Lean source;
* **335 Lean invocations**, including reference-repair replays;
* 1,026 safe audits in 33 bundles and 297 independent audits;
* 864 reference-covered logs byte-identical after five required independent
  mismatch replays;
* 459 additional freshly executed audits without supplied references;
* only `propext`, `Classical.choice`, `Quot.sound` in audited declarations;
* audit runtime **29m57.73s**, two workers, 14,336 MiB memory budget and
  maximum resident set 7,815,296 KiB;
* no Lean source, audit source, registration or pin changed during the gate.

The full build log says all 2,119 modules were already valid for the exact
dependency cache key after their individually checked targeted builds. This is
**exact-cache-assisted, not cold/cache-free**. Every accepted package had an
independently rerun native warning-fatal reproducer, exact base/pin/source
checks, correct shared swarm lock, fail-closed scanner tests, assigned-BASE
aggregate compatibility, and a complete dynamic compiler-attributed inventory
with full available @ signatures and individual axiom checks for every entry.
Private and metadata-only entries were retained, not filtered out.

`SMX6GXT9I_FULL_VERIFICATION.sha256` has exactly one entry per registered audit
log. Running `sha256sum -c` from this worktree passed all **1,323** entries.
`verification/SMX6GXT9I-sha256-check.log` retains the output.

### Full-log archive and integrity

| Field | Value |
|---|---|
| Raw path before archiving | `.scratch/smx6gxt9i-full-gate/run-SMX6GXT9I-full.log` |
| Raw bytes / lines | 198,545,885 / 2,605,632 |
| Raw SHA-256 | `847da17a76c33f8fc35b447fba14313f29a73fba2c7d8e251bee87b2ff56fa63` |
| Compressed path | `verification/run-SMX6GXT9I-full.log.xz` |
| Compressed bytes | 2,140,560 |
| Compressed SHA-256 | `6baf6fd2a9fa33d352812c8fa7273fb1d26d0f3c13230ad62a4f5f753f75c95f` |

`xz -t` passed and hashing a fresh decompression reproduced the raw SHA-256.
See `verification/run-SMX6GXT9I-full.sha256` and
`verification/run-SMX6GXT9I-full-summary.log`.

Lean remains 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Mathlib
remains `0df444a360eaa60ab8c11dca51a86af692955474`, and the manuscript,
`lean-toolchain` and `lake-manifest.json` hashes remain respectively
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`,
`3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71`,
and `13443a4f7f6cd5ff256ad0a3e064e3b153a0c55d7090777bba25d3c2de27cf56`.

## Integration and inventory

| Member | Integrated source revision | Dynamic inventory |
|---|---|---:|
| m7, changing physical occupation | `c1523da4adcce2ce00bc80ac8b6a28c43620735d` | 16, including 10 private |
| m6, backward endpoint channels | `469296c11a5698fb3ecc04a223db03ced31c38e2` | 13, including 2 private |
| m1, ordered exterior circuit reduction | `3aaa334474ad96da89b0cf65694ca0e65453ed4a` | 19, including 3 private and 5 metadata-only |
| m4, finite-component sign records | `ea3a28fdf64b6c25c9732cfa8e78bfe4ea6e5fc7` | 22, including 2 private |
| m8, physical face-length Lp limit | `44076ccd30baa04676d69f8f4dd17b5f3beedb65` | 9, including 1 private |
| m3, DCKMO native-square application | `cebcb3fd4d69a7b966a60cda70376a13eca1eed3` | 95, including 28 private and 14 source metadata-only |
| m2, backtracking exterior stability | `cf61fed23828c79723b99b5d92f9b3b56918c492` | 47, including 4 private and 18 metadata-only |
| m5, sharp periodic-grid mixing | `edafc8162508ea96dfe28d8637be2a9f77de22e0` | 18 source entries, including 1 private; client has zero declarations |

## Verified mechanisms and their precise limits

1. **Ordered exterior circuit reduction.** The external graph is exactly the
   literal planar external-edge set. Under explicit `IsCycles` (local
   two-regularity/degree-four interface) and root `Reachable` (global exterior
   connectivity), the finite root component is a simple cycle exhausting all
   undirected external edges. The dual-cycle conversion gives a closed,
   self-avoiding native `SignedAgreementCircuit` with the actual component
   potential sign. A NestedTent client discharges both inputs and obtains sign
   `-1`. General degree-four pairing, global exterior reachability, Jordan
   nesting, consecutive sign reversal and measurable circuit selection remain
   open.
2. **Finite-component sign-record law transport.** The optional record carries
   the exact component as a `Finset`, the measurable rightmost face and the
   native sign; `none` on an infinite component carries no geometry. The
   actual native flip preserves component/selector and reverses the sign. The
   joint pushforward law is therefore reversal-invariant on the common
   rectangular/balanced/both-zero limit carried by `H,U`. Equal fixed-record
   sign masses follow; conditional probability is 1/2 only with an explicitly
   positive unsigned-record mass. No positivity, conditional independence,
   all-component finite event or E4/E5 conclusion is added.
3. **Physical face-length finite-exponent response.** The literal raw
   first-corrector face length converges in $L^p$ for NNReal $1<p<r<\infty$
   when the input belongs to $L^2\cap L^r$. Product-$L^2$ matrix convergence
   gives the convergence direction; the exact positive-mass multiplier bound
   at fixed finite $r$ supplies uniform integrability through direct
   restricted-Hölder/Vitali arguments. The clients use the same nonzero
   checkerboard source on a `BalancedPlaneLimit`, including $p=4,r=8$. This is
   not vector `PiLp`/operator-norm convergence, general raw-$L^p$ or summable
   mass-zero transference, or the logarithmic response/primary moments.
4. **Changing physical occupation to diagonal corrected moments.** For a
   genuinely family-valued observable, the same `F T` occurs in occupation,
   current, unfinished residue and annealed mixture. Exact current and
   unfinished self/cross estimates, together with dominated convergence,
   produce the diagonal corrected moment limit from an AE quenched occupation
   limit, uniform energy/unfinished envelopes, `hM`, and an integrable
   environment dominant. The time-varying tiled client preserves field,
   rectangle, mass and datum. This supplies the stated `hdiag` reduction at
   $L=1$ only under those conditions, not the occupation statistic,
   predictable covariation, `hE`/`hplus`/corrector-drift convergence,
   tightness/FCLT or `qip`.
5. **Original backward endpoint channels.** Convexity of a real affine square
   reduces each holding-cell residual to full-age and age-zero endpoints,
   including the terminal clipped cell. Both finite endpoint suprema are
   jointly measurable; every positive-count stratum is retained and summed
   separately for both channels, and the actual tiled-current client is
   included. Neither channel has a proved moment budget here. In particular,
   this does not establish coefficient 8, original quenched `hpositive`,
   original `hback`, or QIP. The earlier coefficient-12 theorem remains a
   separate dependency, not a statistic proved by this decomposition.
6. **DCKMO application on native centred flat squares.** Under a precisely
   exposed DCKMO Theorem 1.4 input, primal-generated source heights are
   identified with native signed homs and normalized cardinalities. The
   application discharges square connectivity, containment, trace and
   admissibility, translates open-to-closed annulus events and invokes the
   accepted flat-height-102 to outer-height-100 comparison. Primary-source
   review used Duminil-Copin–Karrila–Manolescu–Oulamara,
   [arXiv:2012.13750v2](https://arxiv.org/pdf/2012.13750v2), Theorem 1.4.
   DCKMO itself remains a cited input: no native free-energy proof, literal
   44-level count, ordinary-to-intermediate construction, recentering or
   low-to-high assembly is claimed.
7. **Backtracking exterior stability.** A separated replacement excludes the
   entire removed lower arc. Arbitrary changes on that arc, with exterior
   agreement, therefore preserve exactly the same signed self-avoiding
   crossing without needing the original lower path to stay signed. Fixed and
   adaptive support statements use actual fibre agreement, not unrestricted
   raw lifts. A genuine full-plane perturbation changes the two lower signs
   while preserving the exact upper chord and its normalized crossing. No
   global maximizer, protective event identity/mass, positive delta or
   `AdaptiveOrderedPairDecrement` is proved.
8. **Sharp scalar periodic-grid mixing.** Translated base-cell variance gives
   the near bound $V_0((2d+1)/N)^2+B$, avoiding the old N²-losing aggregate
   budget. With an explicit power bound only for genuinely distant pairs and
   $d\asymp\sqrt{NT}$, optimization yields $26K(T/N)^{\min(1,p/2)}$. The
   coherent theorem uses `normalizedCellCoarse`, unit datum, $t^2=s^{-1}$ and
   `CoherentE3Input`; the actual mean defect contributes exactly $+\eta^2$.
   This is a conditional scalar spatial-mixing reduction: neither the far
   covariance nor its mean bound is supplied. Matrix polarization,
   changed-cutoff gauge/good-event terms, `hρθ`, full manuscript-rate
   `celnewl2` and the scale ladder remain open.

The solved `smx6gxt9i` board records only these eight bounded accepted
packages. Whole exterior parents, genuine highest/protective paths, common
intended-model statistics, the actual singular nonperiodic multiplier and
physical response, the remaining cell/changing-cell program, common
predictable covariation, tightness/FCLT/J1, `qip`, `MainMomentStatement` and
`thm:main` remain unproved. A completed registry gate is not completion of the
mathematical objective.

No hidden axiom, foreign OLean, intended-model weakening, obsolete unrestricted
legacy E3 substitution, dependency update or suspended O4 worktree edit is
used. GitHub-hosted CI is separate from this local gate and is not asserted
here.
