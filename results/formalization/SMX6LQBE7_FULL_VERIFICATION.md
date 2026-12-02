# SMX6LQBE7 eight-package full verification

Verified mathematical source:
`94439ecbc1c7aaf4f56aaa391024c1a4c2bc0fbb`, a descendant of published `main`
`69237acea29f116efc1b443c57d0a0fe0d8ea0e0`.

The evidence commit containing this record changes no Lean source, audit
source, verifier registration, dependency pin or manuscript. Exact bounded
package scopes are in `SMX6LQBE7_M5_INTEGRATION.md`,
`SMX6LQBE7_M7_INTEGRATION.md`, `SMX6LQBE7_M4_INTEGRATION.md`,
`SMX6LQBE7_M3_INTEGRATION.md`, `SMX6LQBE7_M8_INTEGRATION.md`,
`SMX6LQBE7_M6_INTEGRATION.md`, `SMX6LQBE7_M2_INTEGRATION.md`, and
`SMX6LQBE7_M1_INTEGRATION.md`.
Eight accepted packages contribute **18 modules and eight dynamic registered
audits**. This does not complete O1--O3, QIP, `MainMomentStatement`, `thm:main`
or the manuscript.

## Complete gate

`BUILD_SMX6LQBE7_FULL_HLFET.log` and
`verification/run-SMX6LQBE7-full.log.xz` record the gate at the mathematical
source above:

* **2,137 modules** are valid for exact dependency-aware cache keys;
* **1,331 unique registered audits** executed and passed, scanning every local
  Lean source;
* **343 Lean invocations**, including reference-repair replays;
* 1,026 safe audits in 33 bundles and 305 independent audits;
* 864 reference-covered logs byte-identical after five required independent
  mismatch replays;
* 467 additional freshly executed audits without supplied references;
* only `propext`, `Classical.choice`, `Quot.sound` in audited declarations;
* audit runtime **29m38.70s**, two workers, 14,336 MiB memory budget and
  maximum resident set 8,015,540 KiB;
* no Lean source, audit source, registration or pin changed during the gate.

The full build log says all 2,137 modules were already valid for the exact
dependency cache key after individually checked targeted builds. This is
**exact-cache-assisted, not cold/cache-free**. Every package had an
independently rerun native warning-fatal reproducer, exact base/pin/source
checks, correct shared swarm lock, fail-closed scanner/overlay oracles,
assigned-BASE aggregate compatibility and a complete dynamic compiler-attributed
inventory with full available @ signatures and individual axiom checks for
every public/generated/private/metadata entry. Private and metadata artifacts
were retained, never filtered out.

`SMX6LQBE7_FULL_VERIFICATION.sha256` has exactly one entry per registered audit
log. Running `sha256sum -c` from this worktree passed all **1,331** entries;
`verification/SMX6LQBE7-sha256-check.log` retains the output.

### Full-log archive and integrity

| Field | Value |
|---|---|
| Raw path before archiving | `.scratch/smx6lqbe7-full-gate/run-SMX6LQBE7-full.log` |
| Raw bytes / lines | 203,562,582 / 2,669,490 |
| Raw SHA-256 | `8839ed39082d9c7b720d26dd8483734ddcacc8d2c63af0bc78e70d8ea0c2fc62` |
| Compressed path | `verification/run-SMX6LQBE7-full.log.xz` |
| Compressed bytes | 2,187,832 |
| Compressed SHA-256 | `81bbda083abcc5bb6e9db7bdf60cd22da324407ff0cc69437a24f40d08451b6d` |

`xz -t` passed and hashing a fresh decompression reproduced the raw SHA-256.
See `verification/run-SMX6LQBE7-full.sha256` and
`verification/run-SMX6LQBE7-full-summary.log`.

Lean remains 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Mathlib
remains `0df444a360eaa60ab8c11dca51a86af692955474`, and manuscript,
`lean-toolchain` and `lake-manifest.json` respectively retain hashes
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`,
`3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71`,
and `13443a4f7f6cd5ff256ad0a3e064e3b153a0c55d7090777bba25d3c2de27cf56`.

## Integration and inventory

| Member | Integrated source revision | Dynamic inventory |
|---|---|---:|
| m5, both full vector corrector Lp limits | `1f39db5c8864e34535a36c393f7519e2e25ac0d7` | 13 |
| m7, fixed-cutoff matrix mixing | `21199e106667e11f16e7d598e4a3bc02d859c15c` | 20, including 1 private; client has zero declarations |
| m4, intermediate-family scale obstruction | `33a0adf691dad3edb374032172f92bd88758033d` | 34, including 2 private and 2 metadata-only |
| m3, non-frozen adaptive numerator | `b68734644744e2328df3c969c7e64bd4b89b0f88` | 14 |
| m8, coefficient-eight stopped oscillation | `1ceb91faafe12890e7c1dce80d7bacbef0ce1a67` | 54, including 9 private and 17 metadata-only |
| m6, exterior-coupling cell covariance | `c74942a2697c0e4a5578f63c2e595fc207e409f6` | 60, including 1 private; client has zero declarations |
| m2, exterior reachability | `81a85520a8c80b82f55c561ad72156fa9cff1019` | 74 = 24 public/generated + 50 private |
| m1, local four-ray regularity reduction | `94439ecbc1c7aaf4f56aaa391024c1a4c2bc0fbb` | 52 = 50 main + 2 client |

## Verified mechanisms and their precise limits

1. **Full vector Bochner-Lp limits.** Both literal first and second four-row
   corrector convolution matrices converge in the physical Bochner
   $L^p(\Omega;\ell^2(\mathbb C^4))$ norm for NNReal $1<p<r<\infty$, with one
   input in $L^2\cap L^r$. The actual four-vector difference, exact row
   representatives and a common higher $L^r$ bound feed restricted-Hölder/
   Vitali. Separate `MemLp.toLp` clients retain the distinct Hodge limits and a
   shared nonzero checkerboard source, including $p=4,r=8$. This is not
   operator-norm convergence, general raw-$L^p$ transfer, or a proof of the
   small-mass logarithmic response/primary moments.
2. **Fixed-cutoff matrix polarization.** The literal grid average of normalized
   cell continuous linear maps has exact quadratic, unit-error and canonical
   mean identities. Under uniform all-unit base/far/mean hypotheses, its
   operator-norm squared error is bounded by
   $256(26K(T/N)^{\min(1,p/2)}+\eta^2)$, using the 16-entry polarization of a
   four-dimensional datum space. One corrected-coherent moment constant works
   uniformly over unit data, preserving $t^2=s^{-1}$ and corrected sign input.
   Far covariance, canonical mean defect, changing-cutoff/good-event/Loewner
   assembly and manuscript-rate `celnewl2` remain unproved.
3. **Intermediate-family scale obstruction.** Nonzero winding edge geometry
   makes every surrounding circuit meet the seed's horizontal coordinate.
   At such a witness the exact-level bound is $|dkklmIntermediateLevel i -
   h(seed)|\le R$; at zero seed this forces $98\le R$. Small outer radii
   therefore empty the literal family event and force $\delta=0$ under the
   finite nonempty fibre counting premise, with false/true gauge thresholds
   98/96. The actual radial threshold is exactly $R\ge98$. This is a necessary
   scale obstruction and nonvacuous counterexample to small-radius family
   choices, not a contradiction to DKKLM or a positive 44-level count.
4. **Non-frozen adaptive numerator.** An included atom gives a division-free
   numerator inequality `(μ η).toReal * μ.real(O) ≤ μ.real(B)` and its exact
   inverse adaptive-fibre cardinality coefficient. The actual period-64 shared
   fibre has flat and two-defect states, supplied native first start-side
   protection, and a frozen top-path nontrivial slot with strictly positive
   numerator and actual relatedness. Its next event is not exterior stable.
   This is one fibre/volume/first pair only, not a highest/exterior-stable
   selector, all-fibre bound, equal delta for all volumes, or global ordered
   decrement.
5. **Stopped two-sided oscillation.** Positive/negative parts of an L2 real
   discrete martingale receive separate one-sided Doob bounds. Their exact
   terminal-square identity gives the coefficient 8 for the two-sided running
   envelope and uncapped stopped analogue. Exact terminal cancellation on the
   reversed completed prefix transports it to every original positive-count
   **arrival-left pair oscillation**, retaining all count strata and an actual
   current client with fixed-bond bound. No age-zero/right-channel absolute
   anchor, absolute interval maximum, original quenched Dynkin transport,
   `hpositive`, `hback` or FCLT follows.
6. **Exterior coupling to native covariance.** With actual common `D.π`
   marginals, exterior independence and per-arrow disagreement bounds,
   full-field coupling gives raw and signed-centered normalized cumulative-cell
   covariance bounds with fourth-root moments and square-root disagreement
   mass. If every coordinate has `r q≤ρ²`, the finite observation cardinal
   produces the explicit $\sqrt{|I|}\rho$ factor. No useful coupling is
   constructed, no power disagreement law or mean-defect bound is supplied,
   and full `celnewl2` remains open. Corrected coherent cell/phase data are
   unchanged, not replaced by a conditional independent model.
7. **Global exterior reachability.** Exact finite `IsCycles` root geometry,
   single-edge Jordan winding jump, and transverse midpoint uniqueness give
   `planarExternalBoundary_reachable_of_isCycles` without a separate
   connectivity hypothesis. Consequently `exists_ordered_planarExternalBoundary_of_isCycles`
   gives every external edge on one ordered cycle with correct signed support,
   rather than assuming that circuit. NestedTent is only an example client;
   arbitrary hole-enclosing cycles are not used. The local two-regularity
   premise itself, parent nesting/consecutive signs, measurable circuit
   selection and later protective statistics remain open.
8. **Local regularity dichotomy.** All-orientation midpoint uniqueness, finite
   diamond-cover and filled-neighbourhood arguments give exact side formats and
   compatibility of outside statuses. The native external neighbour set is the
   filtered four-ray finset: every even vertex has 0, 2 or 4 external
   neighbours, while nonempty has exactly 2 or 4. Cardinality 4 is precisely
   all four external diagonal rays. Hence graph `IsCycles` is equivalent to
   excluding the four-ray cross, not proved to be absent in general. The
   alternating component/exterior noncrossing argument remains necessary,
   and NestedTent alone is not a global substitute.

The solved `smx6lqbe7` board covers only these eight bounded packages. Its
classification does not complete mathematical objectives O1/O2/O3, the ordered
and nondegenerate parent statistics, singular nonperiodic multipliers,
changing-cell/FCLT/QIP assembly, `qip`, `MainMomentStatement`, or `thm:main`.
No hidden axiom, foreign OLean, intended-model weakening, outdated unrestricted
legacy E3 substitution, dependency update or suspended O4 worktree edit is used.
GitHub-hosted CI is separate from this local gate and is not asserted here.
