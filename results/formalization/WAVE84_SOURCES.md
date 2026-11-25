# Wave 84 fresh source review (2026-11-25)

## Working root

Verified baseline: `094358e8ce9d24c23b760bb8407ef523b7e104b3`,
801 local source modules / 596 registered audits / 730 aggregate imports /
993 cache artifacts. The previous `smwvsfu4z` board closed with eight accepted
bounded directions. Literal `thm:main`, `MainMomentStatement`, conditional QIP
and literal `qip` remain unproved.

## Search actually performed

Three fresh Ceramic searches addressed raw stopping/cadlag processes, finite
weighted-graph Moser/corrector arguments and countable-time path suprema.
The first and third returned nothing; the second mainly found non-Lean
material. Three focused Linkup searches found relevant TauCeti stopping PRs,
MarkovProcess and generic cadlag background, plus explicitly unverified
finite-graph issue candidates. Those issues do not supply proof evidence or a
weighted-Rect/Moser theorem for this project; none has been adopted.

## TauCeti PR 32193 — approximation of stopping times

- API: <https://api.github.com/repos/TauCetiProject/TauCeti/pulls/32193>,
  inspected as untrusted metadata. Its title says "Merged by Bors", but API
  data records `state: closed`, `merged: false`, `merged_at: null`.
- Exact public PR-ref head: `94ac3a4f16f080d638dee2403b3e347e22939c61`.
- API base SHA: `b07484254e06825ae8a9db97fa6454911fb0eb4b`.
- Head toolchain: Lean 4.36.0-rc2; Mathlib
  `1b1ccf4b088b32fa3f23f2de1127433254a81e1e`.
- Complete `TauCeti/Probability/Process/StoppingApproximation.lean`, SHA-256
  `df90c321f3ecddfecdee70fe2d4a286076195ec49ac0e0366e6e6c141c99446b`.
- Copyright (c) 2026 The Tau Ceti contributors, Apache 2.0; full LICENSE at
  `wave84/files/TAUCETI_LICENSE`, SHA-256
  `b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1`.

The complete 227-line file was read. It proves preservation of stopping time,
dyadic grid arithmetic/countability, zero/infinity and time-convergence, and
right-continuous stopped-value/process convergence on the actual evaluated
finite/capped time. Its proof explicitly does *not* claim a path limit at
infinity, a natural law/UI bound, a bracket or tightness. This is directly
related to our finite bounded time but must be re-elaborated under native
Lean 4.33.1 and our bounded `untopA` convention, not silently imported.

## TauCeti PR 36784 — raw-filtration optional stopping

- API: <https://api.github.com/repos/TauCetiProject/TauCeti/pulls/36784>.
  Its title also says "Merged by Bors"; actual data records
  `state: closed`, `merged: false`, `merged_at: null`.
- Exact public PR-ref head: `85cb88f567651e41d29f2ac3100d1b3d7ed92b58`.
- API base SHA: `5aae8c863e7296b4a684624805b0b575f8362e57`.
- Head toolchain Lean 4.36.0-rc2, same Mathlib pin as above.
- Complete `TauCeti/Probability/Martingale/ContinuousStopping.lean`, SHA-256
  `a87195f93a6e03b629447af90f042f977b463e55c46e6010fdc48b140c9bcbb9`.

All 175 lines were read. The main eLpNorm convergence gives genuine Uniform
Integrability from conditional expectations plus a.e. right-continuous stopped
limits. The full martingale/pair sampling forms require **strong progressivity
and a.e. right-continuity**, not raw path regularity alone. Only bounded or
capped times receive terminal-value conditioning, whereas full stopped
processes accommodate arbitrary/infinite stopping times. The source does not
supply my corrected natural process progressivity or normalized bracket.
Any source-level adaptation requires distinct native proofs/clients, exact
copyright retention and no foreign `.olean`/dependency substitution.

## Other candidates and non-selections

TauCeti PR 40715 (`9c720854c2414cc7a77af73203c418bc0d67563a`, head toolchain
4.37.0-rc1) advertises raw stopping of Brownian integrals but is not needed to
establish the selected finite-stopping targets. It is not counted as a reviewed
proof input. `scottnarmstrong/MarkovProcess` was reused search-wise only as a
current context pointer; its exact dyadic source was already reviewed and used
in Wave 83. `chenle02/LeanLevy` likewise is not a new completed bracket. The
finite-graph candidate issues explicitly say not run/not kernel-audited, so a
full local graph/source proof would have to be independent, not copied blindly.
No GitHub README or issue summary establishes a counterexample, a full proof,
or a rejected route for this project.

All retained files are under `.scratch/public-review/wave84/files/`. Exact
selected-source/toolchain hashes are in
`.scratch/public-review/wave84/SOURCE_HASHES.sha256`. These materials are
inspection evidence only until new native code and standard-axiom reports are
accepted by the coordinator and the combined root gate.
