# Next proof work after the synchronized 1,715/1,087 checkpoint

## Current manuscript

Use the tracked `paper/main.tex`, byte-identical to attachment `main-6.tex`,
SHA-256 `84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.
Its compiled counterpart is `paper/main.pdf`; every later paper version must
synchronize both files as explained in `paper/README.md`.
Sections 4 and 6 changed materially relative to `main-5.tex`; read
[PAPER_SOURCE_MAIN6.md](PAPER_SOURCE_MAIN6.md) before using the earlier
massive-response and finite-cell formulas. Older versions remain for
provenance. This updates the source audit, not any theorem's proof status.

## Authoritative verified scope

The current main-6 synchronization, after fast-forwarding through ChatGPT's
E8 exterior-fibre commit `41b72369`, covers **1,715 local modules and 1,087
unique audits**. All 1,715 local sources were scanned, with only `propext`,
`Classical.choice` and `Quot.sound` in audited declarations. All 1,086 earlier
logs are byte-identical after the merge; the new E8 audit checks 204
declarations in seven modules. See `BUILD_MAIN6_SYNC.log`,
`verification/run-MAIN6-sync-summary.log`, and
`verification/E8WindowCircuitComparisonAudit.log`. The earlier Gate A
1,650/1,037 checkpoint and frozen digest remain valid historical provenance in
[GATE_A_BACKWARD_COMPARISON.md](GATE_A_BACKWARD_COMPARISON.md), not the current
module/audit totals. The base formal dependencies retain Lean 4.33.1 and the
established Mathlib pin.

## Completed Gate A: literal fixed-time backward comparison

`integral_qfbBackwardResidual_sq_eq_annealedOccupation` and its literal tiled specialization prove the exact fixed-time backward residual-square/bracket-occupation equality for every nonnegative horizon on the original augmented law. `integral_tiledDivergenceCurrent_sq_le_eight_backwardExact` and `dyadic_tiledDivergenceCurrent_hcur_coordinateDatum_backwardExact` supply the `8*T` and exact `400*(2^n*m)*(N n)^2*sCell n^8` bounds with the original arbitrary start and changing-square normalization.

The proof uses the actual adjoint finite-history marginal, choice-labelled real-time reversal, common start-zero no-jump encoding, and global adjoint optional stopping only after all count strata are reunited. It does not infer reversal invariance of the environment law or equate moments on fixed count strata. The 24-module/11-audit package checks 520 declarations (518 permitted groups and two axiom-free), all with full-@ signatures and individual permitted-only axiom reports.

This closes that fixed-time comparison, not general optional stopping, Doob, `qcur`, a coherent realization, changing-cell statistics, small-mass response, QIP, `MainMomentStatement`, or `thm:main`. Three implementations were independently replayed; the primary m2 zero/global assembly is integrated once.

The previously integrated restricted raw flip and `CoherentE3Input` remain valid. They do not supply simultaneous crossing/radius or sign statistics. The root README history advanced independently without changing any formal Lean inputs and was preserved.

## Highest-value remaining gates

1. **Common geometric realization:** construct the actual same-model crossing-arm and radius interfaces, PositiveLogTorusDCHLRRInput and nested/external parent statistics on the common law. Do not substitute finite or Dirac models, unconditional finite-volume DLR, or sign independence. The completed flip theorem does not construct `A` or `hradius`.
2. **Changing-cell and small-mass response:** obtain the actual defect/protective-tail/Moser normalization and changing-cell statistics needed for two-sided logarithmic response on a genuine bounded-ratio mass ladder. Prove `SmallMassMassiveResponseLogBounds` on the intended model, not another conditional secant or finite-cell theorem. Do not use withdrawn weighted-resolvent comparisons, naive spectral three-halves bounds or product factorization.
3. **Normalized brackets and QIP:** the projected almost-sure `hplus` still needs the original-quenched four-entry physical occupation-mean limit. The new Gate A moment computations are not that limit. Axis (`h0`, `h1`), changing-field/coherence, full `qcur`, tightness and all three clauses of `qip` remain separate.

Read [HANDOFF_CHATGPT_NEXT.md](HANDOFF_CHATGPT_NEXT.md) for the detailed work
orders and exact source/module pointers, and [REMAINING_OBLIGATIONS.md](REMAINING_OBLIGATIONS.md)
for the broader ledger. A conditional reduction is useful only with its still-open
premises stated; an accepted board or accumulating module count is not closure of
the paper.

## Verification constraints

Keep Lean 4.33.1/compiler 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 and
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Members use private overlays;
the coordinator alone integrates. Every declaration, including local/private
instances, gets a full-@ signature with full names/universes/explicit and an
individual axiom report. Only propext, Classical.choice and Quot.sound. No sorry,
admit, custom axioms, native_decide, unsafe, opaque, proof_wanted or unqualified
choice. Do not reuse withdrawn weighted-resolvent shortcuts, generic global
reversal, product factorization or finite substitute models.

Run the incremental dependency-aware build and serial registry, compare frozen
input hashes and source bytes, review explicit staged files and
`git diff --cached --check`, then commit, push and fetch/readback. Counts,
closed boards and conditional conclusions are never proof of the paper.
