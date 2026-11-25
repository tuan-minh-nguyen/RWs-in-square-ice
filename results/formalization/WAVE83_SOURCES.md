# Wave 83 pre-board source review (2026-11-25)

This is a source-inspection record, not a claim that another repository proves a
square-ice result. Ceramic searches for martingale covariation/cadlag
modification, square-ice/DKKLM, and continuous martingale modification returned
no results. Three broader Linkup searches located current stochastic-process
candidates but no new usable six-vertex limit formalization. Empty searches are
not negative existence evidence.

## formal-applied-math/formal-mathfin

- Exact commit read: `cbe842dda1e71fd7173f3325971796686dbf7feb`
  (`git ls-remote HEAD`, then a blob-filtered checkout at that revision).
- Lean 4.35.0; Mathlib `e91b128082cc221d6432a6a5aadcd3243af8e76c`;
  BrownianMotion `497e5e2a60450796f75ab920e6c33addae4d644d`.
- Licence: repository `LICENSE`, Apache 2.0; per-file header in the read drift
  file says Copyright (c) 2026 Raphael Coelho, all rights reserved, Apache 2.0.
- Retained byte copies under `wave83/files/`:
  - `MathFin/Probability/Brownian/Ito/DriftProcessModification.lean` (526
    lines), SHA-256
    `e2ddf5cee5d577540ece9d575a5bbe7cbfa883ddea17a9181d869067f6eb81b6`.
    Read its bounded-horizon pathwise Cauchy–Schwarz, running-supremum,
    Chebyshev and fast-subsequence mechanism and the main theorem list.
  - `MathFin/Probability/Brownian/Ito/ItoIntegralProcessContinuousModification.lean`
    (435 lines), SHA-256
    `5d6410f438ad7463ea6741759a62e576c8caabe3253e19d679ca6aadcd52df02`.
    Its finite-horizon running maxima and continuous modification are tied to
    MathFin's own StochasticIntegral/SimpleProcess interfaces.
  - `MathFin/Probability/Martingales/LevyQuadraticSums.lean` (534 lines), SHA-256
    `0a9351ab79b4f81a2a6c307267dd92d90097485b56c3c1aaf861f9391799539c`.
    The bounded-clock quadratic-sum estimates retain their own hypotheses.
- A declaration/token scan of these files found no active placeholder or
  custom axiom declaration in the named selected mechanism. One textual
  comment about an upstream file not having `sorry` is treated as a comment,
  not proof evidence. No claim is made that the entire 823-file repository is
  complete or sorry-free.
- Inspection only. No import, foreign `.olean`, dependency migration or theorem
  conclusion is adopted. It supplies possible bounded-horizon maximal and
  approximation mechanisms only; it supplies no normalized random bracket,
  spatial corrector, genuine changing-cell law, tightness or QIP.

## scottnarmstrong/MarkovProcess

- Exact commit read: `2486404169c10c774164626503aba4ed7c1f0da5`
  (`git ls-remote HEAD`, then a blob-filtered checkout).
- Lean 4.35.0; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
  Copyright (c) 2026 Scott Armstrong, Apache 2.0.
- Complete `MarkovProcess/Path/StoppingTimeDyadicCeiling.lean` read and
  retained under `wave83/files/StoppingTimeDyadicCeiling.lean`, SHA-256
  `1ee55d15f478dbb08e889aff0ba8311693438cbefb65b54dbf9217686511ad1f`.
- This file genuinely proves dyadic ceiling/floor order and grid-step bounds,
  antitonicity, convergence to the time, countability of ceiling values, and
  stopping-time preservation under a finite NNReal valuation. It does not
  assert a restart identity in this file. No unproved declaration or custom
  axiom occurs in this source.
- Inspection only for planning. The nearest faithful native target is optional
  countable approximation of a finite bounded stopping time. Any adapted
  bounded-time budget needs a separate càdlàg limit/moment bridge. It is not
  general class DL, all-stopping-times tightness, or a principal theorem.
- A checkout of the previously reviewed `chenle02/LeanLevy` still points at
  `7e73fd9b23ad52956ec2756a815889a783131ce4`, already source-reviewed in the
  Wave 78 receipt. No claim of new mechanism or new ready-made compensator is
  made from its README advertisement.

## Selection boundary

Do not start from m4's abandoned Wiener obstruction route. Do not infer any
actual physical bracket from a generic cadlag modification. Do not equate
vertical half-filling with balancedness or both-winding. No DKKLM/GFF theorem
or dependence pin was imported. Source bodies and licences above are checked
against exact revisions; every eventual source-level adaptation must carry
proper attribution and pass native full-`@` schemas, axioms and a complete
root build/audit.
