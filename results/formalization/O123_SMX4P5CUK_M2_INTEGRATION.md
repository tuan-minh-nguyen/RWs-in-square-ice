# O3 localized expectation repair (smx4p5cuk / m2)

## Scope and accepted inputs

Accepted with bounded scope under `smx4p5cuk/m2/d1` after reading the exact
sources, diffs, literal clients, reproduction harness, statement checker,
and independently rerunning `reproduce.sh coordinator-resume`. The replay
compiled six fresh warning-fatal outputs and passed at current base
`ba1f9eff353f035ca7f42fbe3952c5d32af13704`.
Root-private replay log: `.scratch/review-smx4p5cuk/m2/coordinator-resume.log`.

Installed:

- `SquareIce/Analysis/O3SingleScaleLocalized.lean`;
- `SquareIce/Analysis/O3LocalizedExpectation.lean`;
- both new literal clients, now imported by `SquareIce.lean`;
- both strengthened audits, using the two already-registered audit names.

Coordinator fetched main before installation:
`40e4e3e0a4864861c85c0e4225175f1f7300ded0`, `up_to_date`.

## Statement and mathematical review

`polynomial_cutoff_oscillation` and
`polynomial_cutoff_localized_adjoint_le` retain their mathematical signatures;
the only source-text signature repair is required lexical spacing `ν≤s` ->
`ν ≤ s`. The statement checker passed this exact one-token normalization in
both signatures before installation. Every `O3LocalizedExpectation` theorem
and its `dualCellEnergy` definition is byte-identical to baseline.

The repaired second weighted oscillation term uses
`add_le_add le_rfl (...)`, preserving the first local term instead of
multiplying in the wrong order. Correct use of the existing `hC` premise keeps
`512 ≤ 200²` and `37888 ≤ 200²` explicit. No unreachable tactic or linter
waiver masks an unproved goal.

`polynomial_cutoff_dualEnergy_compare` retains the actual dual-cell energy,
`2 B + 8 D + (32r/L) S`, and exact tile-weighted/scaled equalities.
`integral_polynomial_cutoff_dualEnergy_compare` retains all local/global
integrability and identical-local-expectation hypotheses. Separate typed
finite-product and integral bounds derive `gn ≤ 4 ∫B + 16 (gm-gn)` from
`d ≤ 1/4`, the local pointwise comparison and nonnegative coarse gap. The
literal `16` factor is proved; it was not moved into a hypothesis.

No paper `L/4` support equivalence, changing-cutoff induction, full celdec,
celiso, or full changing-cell conclusion is claimed. The polynomial cutoff
uses its established alternate single-scale properties only.

## Verification boundary

Three member fresh reproductions (including one after ba1f9eff) and this
coordinator replay all passed with warning-fatal builds of source, client and
audit in both modules. The exact dynamic inventories are:

- `O3SingleScaleLocalized`: 16 declarations = 2 source theorems + 14 generated;
- `O3LocalizedExpectation`: 5 source declarations, 0 generated;
- compiler-private declarations: 0.

All 21 declarations have full explicit types and individual axiom prints;
only `propext`, `Classical.choice`, and `Quot.sound` occur. The
comment/string-stripped forbidden scan covers all six files. Two members had
no literal placeholder holes, native_decide, custom axioms, heartbeat/depth
overrides, or new conclusion-valued propositions. Canonical source/config
and relevant Git hashes were unchanged during replay.

The installed sources, clients and audits then compiled freshly in the exact
canonical worktree, concurrently with no whole-tree job. The two audit logs
in `O123_SMX4P5CUK_M2/` preserve their full signature/axiom reports.
`direct-build-summary.log` records all six source/client/audit outcomes.

The existing registry entries were verified; no registry script changed.
No full HLFET, full registry pass, development promotion, O1/O2/O3 or main
theorem completion is claimed. The actual common-law expectation and scalar
contraction assembly remains open, now assigned `smx4q4xpc/m1/d1`.
Changing-cell assignment and O1 directions are active separately in that
swarm. O4–O6 are untouched.
