# Next proof work after the completed 1,650/1,037 checkpoint

## Current manuscript

Use the tracked `paper/main.tex`, byte-identical to attachment `main-5.tex`,
SHA-256 `d463d5e3069da3b3218beb8cafdcd28d926fff2da280b761100ccfc85117b7b1`.
Its compiled counterpart is `paper/main.pdf`; every later paper version must
synchronize both files as explained in `paper/README.md`.
Sections 3 and 5 changed materially relative to `main-4.tex`; read
[PAPER_SOURCE_MAIN5.md](PAPER_SOURCE_MAIN5.md) before using the earlier
augmented-sign/local-mixing or finite-cell formulas. Older versions remain for
provenance. This updates the source audit, not any theorem's proof status.

## Authoritative verified scope

The dependency-aware incremental build and serial registry passed **1,650 local
modules and 1,037 audits**, with **26,980 permitted nonempty axiom groups and
376 axiom-free declarations**, in **2,877 seconds** (cache-assisted, not from
empty). The complete frozen-input digest is
`b6e25182e013920c4cbd8992940b0d1fa5e3500a641f997ba522786f9c8714e0`.
See `BUILD_1650_dependency_aware.log`, `verification/run-1650.log`,
`verification/final-1650-gate.json` and [GATE_A_BACKWARD_COMPARISON.md](GATE_A_BACKWARD_COMPARISON.md).
The base formal dependencies retain Lean 4.33.1 and the established Mathlib pin.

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
