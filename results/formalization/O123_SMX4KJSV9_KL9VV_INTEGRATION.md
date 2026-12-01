# O1/O3 previous-work integration and source-fidelity record

## Integrated accepted work

The following independently reproduced previous-work packages have been copied into
`.scratch/o123-current` as real project sources, not left only as swarm drafts:

- `SquareIce.Components.EnclosingCircuitProbability` and its registered audit.
- `SquareIce.TorusLimit.CommonLawBatch` and its registered audit.
- `SquareIce.Analysis.O3SingleScaleContraction`, strengthened registered audit,
  and literal downstream client `O3SingleScaleContractionClient`.
- `SquareIce.Analysis.O3PrimalGap`, strengthened registered audit, and literal
  downstream client `O3PrimalGapClient`.

`SquareIce.lean` imports all six source/client modules. The new circuit and
common-law audits are registered in `scripts/verify_square_ice_additions.py`; the
two O3 audits already had registry entries. Exact source hashes are in
`O123_SMX4KJSV9_M1_ACCEPTED.sha256`, `O123_SMX4KJSV9_M2_ACCEPTED.sha256`, and
`O123_SMX4KL9VV_ACCEPTED.sha256`.
No `development/` source was deleted by this integration.

The two O3 directions `smx4kl9vv/m1,m2` and both O1 directions
`smx4kjsv9/m1,m2` were accepted only after fresh coordinator reproduction.
Each acceptance concerned the actual Lean proof and its exact existing/draft
statement, not automatically its correspondence with the paper. The common-law
promotion changes only its introductory comment, audit import/module index,
and canonical-private audit names. On the final canonical-relative run, its 22
required declarations and all individual axiom guards passed with no warnings
or errors (`O123_SMX4KJSV9_M1_PROMOTION_AUDIT_FINAL.log`). Earlier absolute-path
and missing-output-directory failures are retained separately and are not
reported as green runs. O3 polynomial, localized and expectation modules, the
complete build/registry, and the remaining O1 model-wide obligations remain
separate work.

## Authoritative paper source

The comparison uses the isolated worktree's current `paper/main.tex`, SHA-256
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.
The history name `main-6` is not used to select statements. Existing Lean
signatures are checked against this paper, not treated as authoritative merely
because they were already present.

## Clause-by-clause scope

### `celstr` and `O3PrimalGap`

At `paper/main.tex:1967`, the paper states

`sum_Q mass(Q) P.A(Q)P - P.A(U)P =
  nu*sum_Q mass(Q)*(‖F_Q-F_U‖_Q^2 + ‖R_Q-R_U‖_Q^2)`.

The Lean conclusion uses `restrictTileEdge ... F - Fq` and the analogous residual,
i.e. the opposite difference inside a squared norm. This is sign-compatible, not
an algebraic weakening. `tileMass` is the project realization of `|Q|/|U|` and the
same datum `P` and `ν` are retained. The proof uses two exact dual-gap identities
under simultaneous stream/datum reflection and the real parallelogram law instead
of the paper's gluing presentation. No global glued flux is assumed. This checks
the named `celstr` identity; it does not prove later changing-cell clauses.

### `celpoin` and the previously accepted actual-cell proof

At `paper/main.tex:2010`, the paper has
`‖w-(w)_U‖ ≤ C(C0)(ell*sqrt(nu/sbar)+3^a)‖grad w‖`.
The Lean theorem proves the explicit square-root form
`sqrt(vertexInner U f f) ≤
  (sqrt(2*C0*nu/s)*U.m+r)*‖gradient U w‖`
for tiled side `N*r` and centered `f`, under the literal local coarse quadratic
upper bound. The latter is the pointwise action of `C0*diag(s,s⁻¹)` on `Datum2`.
No additional conclusion hypothesis is introduced. This is a concrete constant
choice for the paper estimate, not a claim that every abstract global projection
approach is valid; the proof uses separate per-cell mean/centered splittings.

### Signed enclosing circuits and `ShellConstantBetween`

The paper's event at `eq:def.protective.event` and local-reconstruction argument
are related material. The new O1 module proves that either actual nested signed
orientation implies literal `ShellConstantBetween`, under its explicit carrier,
rooted-path, inner/outer-box and scale hypotheses. It uses genuine signed circuits
and Jordan interiors to make high-radius component potentials constant on the
carrier. The measure inequalities and complements are on the actual stationary
arrow law.

This does **not** prove `prop:arrow.local.realization`, the failure-tail
`eq:protective.failure.tail`, or existence of `ActualUniformPositiveCircuitInput`.
Positive mass and its circuit lower bound remain explicit inputs, as do all band
and finite-component premises. No positional polynomial rate or simultaneous O1
realization is inferred.

### Single-scale contraction versus the paper's telescoping presentation

The accepted `O3SingleScaleContraction` theorems are valid auxiliary mathematical
estimates for the single-scale replacement documented in
`results/formalization/O3_SINGLE_SCALE_PROOF.md`. They are **not** literal
statements of the paper's labelled `celdec`, `celTel`, or its whole telescoping
proof. They preserve local flux means and prove the exact normalized
`C*δ*(1+2*H/ν)*ν*‖F‖²` term. The paper's current cutoff localization, boundary
comparison, expectation and scalar contraction clauses are a more general route
into Celdec that remains to be checked or rigorously replaced. A compiling helper
must not be promoted to a paper-labelled conclusion without that link.

### Common-law native flips and coherent E3

`simultaneous_nativeE1_DLR_coherentE3_of_commonLimit` and the corresponding strong
one-model package keep every native flip, the coherent-E3 interface, finite-component
AE event and marked-sign identity on the same intended E1 law. They use the native
boxed-flip limit argument, not an arbitrary stationary replacement. Only the cited
maximal-entropy input, source arrow marginal, height/parity and bounded-component
inputs remain external; the construction of common raw/balanced/both-zero limits is
therefore conditional on those inputs, not a native realization of all O1 geometry.
The separate height-variance statement keeps its additional DCHLRR inputs. Neither
this package nor the circuit bridge discharges parent/external geometry, actual
power tails, positive changing sectors or the simultaneous AE realization.

## Verification still required

All four accepted packages have focused source/audit checks after installation or
promotion, including the final canonical-common-law path. The complete integration
gate is still open. The latest full HLFET run rebuilt `O3SingleScaleContraction` but
stopped at `O3PolynomialCutoff`; it had not reached every other newly integrated
module, and no complete registered source/audit scan has passed. The coordinator
must rerun both on the integrated tree after each repair. There is no green
whole-tree claim and no completed O1, O2, O3, `qip`, `MainMomentStatement`, or
`thm:main` claim. O4 remains suspended and untouched.
