# Projected association and polar-probability integration record

## Baseline and final verification

The canonical local and GitHub `main` baseline was
`ec8ba5032b41d07f4ee33b0058542a3ac4ea3511`; `github_fetch` reported
`up_to_date`. Six accepted submissions from `smx22dvyc` were integrated as
six source modules and seven registered audit files.

The complete integrated checkout passed an incremental build of **1,700 local
modules** and the full serial registry of **1,078 audits**, scanning every
1,700 local Lean source files. Only `propext`, `Classical.choice`, and
`Quot.sound` occur in audited declarations. This is a cache-assisted build,
not a from-empty rebuild. The seven new audit logs contain no compiler error,
warning, or `sorryAx` report.

Evidence:

- `results/formalization/BUILD_SMX22DVYC_INTEGRATION.log`
- `results/formalization/verification/run-SMX22DVYC-serial.log`
- `results/formalization/SMX22DVYC_INTEGRATION.sha256`

Five candidate source files were copied byte-for-byte.
`AdaptiveProtectiveCriterion.lean` was divided exactly at its reviewed line
220: the library retains the declarations through the namespace ending, and
its ten unchanged full-`@` signature and individual axiom commands moved to
`AdaptiveProtectiveCriterionAudit.lean`. Besides moving those audit commands,
the split drops one resulting extra blank line at EOF; it changes no
definition, theorem, hypothesis, or proof.

## Accepted packages and exact scope

| Module | Integrated result | Exact nonclaims |
| --- | --- | --- |
| `ProjectedSignedAssociation.lean` | `map_filter_reveal_pmfExpectation_mul_le_of_evenSignedMonotone`: actual finite-volume ○-covariance for two ○-increasing observables on the reveal-filtered **projected signed law**. The proof uses the literal subtype weight, a reveal-fixed sublattice, canonical fibre FKG and exact PMF/normalized-moment identities. Five explicit reports and an eight-declaration whole-module scan pass. | No raw odd-spin substitution, both-zero conditioning, (330), (331), explored family, decrement, infinite-volume `qip`, or `thm:main`. Finite dimension makes boundedness hypotheses unnecessary; this is not an infinite-volume unbounded-observable result. |
| `ScarFreeHomogeneousPolar.lean` | Separates geometric polar labels from signed arcs; constructs the scar-free positive-circuit homogeneous branch, exterior measurability and open-edge rules, and a supported period-eight example with positive actual boundary mass. Also proves that the canonical highest-start index can have two distinct geometric paths. Thirty-six declarations pass individual audits. | No highest-geometric-path/adaptive family, DKKLM-scale annulus, association, positive circuit estimate, or uniform decrement. The two-path result is an identification obstruction, not a counterexample to DKKLM. |
| `HomogeneousCircuitEstimateObstruction.lean` | Actual interior negative signed-annular-circuit event, proved polar-interior measurable. On the positive-mass two-torus `Homogeneous.toyDomain`, empty interior forces ratio zero; hence no positive constant bounds every positive-mass two-torus homogeneous-boundary ratio. Seven declarations pass. | Only an empty-interior obstruction to an unqualified all-`PolarDomain` statement. It does not refute nondegenerate DKKLM annular (331), prove or refute a nondegenerate circuit estimate, or establish association. |
| `DKKLMCircuitBoundReduction.lean` | Ten exact ratio-algebra declarations reducing (329)--(331) polar, real-valued, division-free, full-exterior-fibre, and literal both-zero-E8 image bounds to the explicitly retained both-zero association and homogeneous lower-bound inputs. | No association, uniform or nonuniform positive circuit estimate, actual explored/adaptive identification, protective event, Lemma 19.4, `qip`, or main theorem. |
| `AdaptiveProtectiveCriterion.lean` | Ten support/counting declarations: on actual fixed/adaptive fibres, related odd/remote support with no related protective support forces `δ ≤ 0`; a positive local inequality therefore needs a protective witness. Exact uniform relation-fibre mass formulas reduce the canonical start-side local premise to its numerator counting inequality. | No proof of that counting inequality, positive `δ`, partial-circuit bound, uniform decrement, or main theorem. No finite-atom or inverse-cardinality positivity shortcut is used. |
| `FiniteModelConditionalAssociationObstruction.lean` | Thirty-five declarations compute the actual six-state two-torus law. For increasing `Q` and decreasing `U`,`B`, the heights give `μ(Q)=2/3`, `μ(Q∩U)=μ(Q∩B)=1/6`, and `μ(Q∩U∩B)=0`, so generic increasing conditioning followed by FKG cannot prove the desired decreasing association. | Not a counterexample to the particular geometric circuit/boundary association in (330), unconditioned FKG, a nondegenerate circuit estimate, Lemma 19.4, or a decrement. |

## Unaccepted work excluded

The directions assigned to m4 and m8 ended without submissions or accepted
solutions. Their private exploratory artifacts were not integrated. In
particular, m8's conditional projected both-zero reduction still retains a
four-point lattice-weight premise and is not a proof of the actual (330)
association. No late artifact is promoted here without a fresh review and
verdict.

## Remaining mathematical obligations

1. Prove the specific both-zero decreasing negative-circuit/negative-boundary
   association consumed by `zeroWindingPMF_polar_step_330`. The finite-model
   obstruction rules out only the generic increasing-conditioning shortcut;
   it does not decide this geometric statement.
2. Prove the nondegenerate homogeneous-boundary positive circuit estimate
   (331), uniformly in volume, centre, scale, direction, and remote event.
   The empty-interior counterexample requires the actual nondegenerate
   annular hypotheses, not their deletion.
3. Replace start-index exploration with the genuine geometric highest-path
   observation rule and instantiate the full scar-free and scarred adaptive
   explored family.
4. Establish the uniform protective numerator/counting bound on every actual
   adaptive fibre and assemble the resulting positive ordered-pair decrement.

The accepted projected association result discharges the previous actual
finite reveal-conditioned Lemma 18.5 transport obligation only. It does not
complete Lemma 19.4, `CrossingArmTails`, `qip`, or `thm:main`.
