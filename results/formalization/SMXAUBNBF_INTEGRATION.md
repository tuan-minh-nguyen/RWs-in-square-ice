# SMXA UBNBF — bounded integration of four accepted packages

## Status — bounded packages integrated; full registry and archive verified

**This is not a proof of O1, `qip`, `MainMomentStatement` or `thm:main`.**

Base commit: `deb47d7be6fa07eda0ed5e5cd474539b3cce96c0`, Lean 4.33.1,
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

Four packages were reviewed, accepted and integrated. The current integration
worktree has **2,485 local modules** and **1,492 unique registered audits**, up
from 2,476 modules and 1,488 audits on the base. The last targeted incremental
build, `BUILD_SMXAUBNBF_FIRST_DEFECT.log`, freshly elaborated the three
first-defect modules and the umbrella, reaching 2,485 modules. Each of the four
new dynamic audits has subsequently been freshly elaborated in the integrated
worktree. The full current registry and archive gate then completed successfully:
all 1,492 current audits passed and all 2,485 local Lean sources passed the
placeholder scan. Only `propext`, `Classical.choice`, and `Quot.sound` occur in
the audited declarations. This is a full current-wave verification receipt,
not an inherited base receipt.

The canonical published worktree at
`.scratch/o1-limit-identification-integration` was left clean at its base
commit while the members worked and during integration.

## Accepted scope

### Arbitrary positive source-simple cone paths (m4)

`Probability/RaySpinkaSourceSimpleConePath` and its client use raw cone forcing
and the ordered simple source diamond to realize the exact selected-path
geometry for every `fuel` with `2 * fuel + 2 ≤ r` and even `r`. The selected
selector's domain and exact `+2` level are obtained uniformly in every selector,
not by choosing a convenient eligible raw child. Full traces use the literal
inward diamonds, positive signs and exact length. Stage-one reflection has
levels `2 :: replicate fuel (-2)` and signs `true :: replicate fuel false`.
The radius-ten client witnesses four genuine transitions at `8,6,4,2`.

This is deterministic source-simple geometry on this model. It is not a
probability invariance result, an arbitrary stopped-history realization or an
unrestricted raw-envelope/raw-to-simple conversion.

### Balanced-E1 target-law identification (m8)

`Probability/RaySpinkaQuadTargetLawIdentification` and its client prove that,
under a supplied rectangular limit `H`, maximal-entropy uniqueness input `U`
and balanced E1 limit `E`, the four-source maximal-entropy approximants tend
to `shiftedColoringLaw E.law`. Maximal entropy is obtained from the genuine
finite four-source cardinality bound, then compared using `U` to the shifted
rectangular law and `balancedLaw_eq_rectangularLaw H U E`.

Native anchored-arrow convergence to `E.law`, joint convergence to
`E.law.prod uniformShiftProbability`, and convergence of the uniform origin
colour marginal are proved using finite primitive-sum continuity on the actual
cylinder topology. This does **not** identify the actual large-diamond limit,
show Gibbs/local-mixing uniqueness for it, or make entropy equality alone a
variational law-identification argument.

### Nonperiodic finite-cutoff spectral sandwich (m3)

`Analysis/CumulativeNonperiodicQhcomp` and its client construct the exact
cumulative one-copy-cutoff covariance measure via zero averaging, prove the
nonperiodic Dirichlet integral at most two using forward/backward unit-step
norms, and prove its zero atom and the corrected-coherent transverse sandwich

```
4 * ‖V_ℓ‖² - 1 ≤ ∫ transverseSymbol dν ≤ 4 * ‖V_ℓ‖².
```

The original-height comparison separately retains legacy
`E3PhysicalComponentSignInput` for Parseval, summable increments, and the
literal phase tail, with error `1 + 2 * phaseTailEnergy`. The optional explicit
majorant requires `10 < β`; no intended model with that exponent is supplied.
The balanced-limit spectral client uses the AE ordered-crossing moment bound,
not the previously invalid pointwise crossing premise.

This is a finite-cutoff comparison, not a uniform full-radius `qheight` bound,
coherent-to-legacy Parseval removal, full QIP or O1.

### Normalized first defect and fixed-fair-phase conditioning (m6)

`Components/O1FirstDefect`, `O1UnpinnedFirstDefectClient` and
`O1UnpinnedConditionalFirstDefect` compile the zero-one first-defect
interface, construct `SourceInput.toFirstDefectInputs S` from a genuine
existing `UnpinnedDKKLM.SourceInput S`, and supply radius/rooted-protection
and small-exponent moment clients. The accepted continuous-to-normalized
theorem preserves both sign orientations and inside `floor r + 1` / outer
`floor R` support.

The new conditional theorem applies to the actual
`D.π.prod phaseLaw` measure. It transports an explicitly defined translated
two-orientation event through stationarity, computes each phase fibre by
Fubini, and cancels an exact fair-phase atom `1/2` in the numerator and
denominator. No conditional source record or phase-independence hypothesis is
needed for this fixed-phase ratio.

No `SourceInput` inhabitant is constructed. The zero-one
`circuitFailure` is not full `actualContinuousK`; its levels at least two are
vacuous and provide no higher-arm bound. Arbitrary exterior conditioning,
protected history dynamics and the intended DKKLM law are not established.

## Audit and replay evidence

Each package was independently replayed from linked and independent
regular-file dependency caches, with fresh warning-as-error elaboration of all
new modules and complete module-index recursive axiom audits. Only `propext`,
`Classical.choice` and `Quot.sound` are permitted.

| Package | Attributed dynamic entries | Full signatures | Metadata-only entries |
|---|---:|---:|---:|
| Cone path | 63 (27 + 36) | 59 | 4, each with actual `[]` |
| Balanced-E1 identification | 23 (18 + 5) | 23 | 0 |
| Nonperiodic spectral comparison | 17 (11 + 6) | 17 | 0 |
| First defect | 66 (42 + 13 + 11) | 66 | 0 |
| **Totals** | **169** | **165** | **4** |

The cone audit's four metadata-only entries are not silently omitted or
fabricated as signatures. Twelve private generated declarations are included
across the four audits. The combined spectral and first-defect audits are
registered under `CumulativeNonperiodicQhcompAudit.lean` and
`O1FirstDefectAudit.lean`; their integrated fresh logs record the same complete
censuses.

The four package audits, `SquareIce.lean` and
`scripts/verify_square_ice_additions.py` are kept synchronized. Added source
files are copied without overwriting existing modules, and instance conflicts
are checked by fresh umbrella builds, not only isolated package compilation.

## Campaign boundary and remaining obligations

Two early registrations were abandoned with wrong direction labels. Their
presence caused later D/E/F proposals to fail semantic duplicate checks,
while the accepted B and G objects also attracted restatements. The remaining
four members made no registered research direction or mathematical artifacts.
The coordinator terminated that registration/orchestration stall after four
genuine submissions; this is not a mathematical refutation of the unfinished
work and no accepted paper-level result is inferred from it.

Still open:

1. Actual large-diamond target identification and any correct conversion from
   zero-slope gradient-Gibbs or maximal-entropy characterizations to the
   represented Ray--Spinka law.
2. Real later history-varying current/domain bridge, conditional source laws,
   exterior factorization and adapted protected iteration.
3. Finite-source tentacles probabilities and exact selected-rightmost,
   close-pair and `N' = n` realization.
4. Native DKKLM `SourceInput` on an intended non-flat law, including its two
   arm orientations, ordered crossings and exterior/source-law conversions.
5. Arbitrary-history prefix saturation and unconditioned Proposition-4.1
   probability statistics on the actual dynamic model.
6. Small-exponent phase-tail control, legacy Parseval removal or explicit
   scoped alternatives, uniform `qheight`, finite-cell/moment assembly and the
   final `qip`/`MainMomentStatement`/`thm:main` chain.

Primary-source checks used `paper/main.tex`; DKKLM source arXiv:2603.06268;
Ray--Spinka v1; and the public Hexagon preprint
`https://hexagonmath.org/2611.00291v1`. The latter identifier is **not** an
arXiv number: arXiv:2611.00291 is a different, unrelated work. The Hexagon
preprint offers a zero-slope gradient-Gibbs uniqueness lead and a
nearest-neighbour square-ice observation, not an automatic proof of the
formal maximal-entropy or Ray--Spinka identification. Public source archive
hashes are recorded in `.scratch/research/PUBLIC_SOURCE_HASHES.sha256`.

## Current verification receipts

Targeted build logs:
`BUILD_SMXAUBNBF_CONE_PATH.log`, `BUILD_SMXAUBNBF_TARGET_LAW.log`,
`BUILD_SMXAUBNBF_QHCOMP.log`, and `BUILD_SMXAUBNBF_FIRST_DEFECT.log`.
The first m3 incremental-build launch failed before executing Lean because the
coordinator wrapper path was wrong; its diagnostic is retained outside the
release at `.scratch/review-smxaubnbf-m3/integration-build-harness-path.log`.
The correctly invoked m3 build and later m6 build passed.

Full-registry measured receipts were read from the actual completed run. There
were 1,029 safe audits in 33 bundles and 463 independent audits, with zero
bundle replays and no reference-directory replay. The 496 invocations counted
by the audit driver exclude one legacy-development build and two freshly built
local test-client modules, which have separate command/artifact logs. The
registry took 39:25.11 and recorded a maximum RSS of 8,124,208 KiB. The raw
transcript has 4,085,193 lines and SHA-256
`c250a4d4ea55ccc18c26c8d1887d1501a3db8a49cf111c5a18f958ed2de0116c`;
its XZ archive has SHA-256
`f7c40469dfa756bde036805637aeebef574c99634f918e75c7b3d84add6f731f`.
XZ integrity and exact decompression passed. All 1,492 fresh audit-log hashes,
all 26 accepted source/tool hashes, and all 1,523 manifest entries passed.

The auxiliary-count receipt initially omitted the two client builds because
its parser looked in the wrong directory. A subsequent provenance check also
added the executable registry source to the accepted tool hashes. Both receipt
repairs were archive-only, with no Lean invocation. The raw and compressed
transcript hashes are unchanged. Earlier archives are retained locally under
`results/formalization/receipt-backups/`; the newest receipt covers all 26
accepted source/tool hashes and all 1,523 manifest entries.

The full registry succeeded after repairing fresh production-cache recovery
and explicit test-client preparation. These infrastructure checks do not
promote any conditional result to a paper theorem, and no new commit or remote
SHA is recorded here unless its actual read-back is available.
