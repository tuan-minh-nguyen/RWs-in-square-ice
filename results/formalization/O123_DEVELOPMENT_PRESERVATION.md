# O1/O2/O3 development preservation and superseded-draft audit

## Outcome

Every one of the 45 Lean files under `development/` now has a mapped canonical
or registered-test replacement. Thirty-six are byte-identical to their
replacements (34 ordinary source files and two verification files). The other
nine were checked individually. No development declaration is missing from its
canonical counterpart.

This does **not** mean every old development file compiles. Seven byte-different
old variants fail direct elaboration. They are stale drafts whose repaired
canonical replacements pass the complete 1935-module/1214-audit gate at
`a6f44758e36df3fe0ba772532d849952ec43311d`. They must not be described as
independently verified proofs.

## Important correction to the development verifier's meaning

`development/o2/verify.py` is deliberately canonical-first: when a canonical
module owns a development module's name, it marks the development copy as
superseded and does not elaborate its byte-different proof. Thus the passing
`O123_DEV_O2_VERIFIED.log.xz` is a valid canonical/pending development gate,
not an independent certification of every old development source.

The preservation audit therefore built each variant separately in a private
overlay and compared statements independently. The frozen base HEAD, clean
status, 2132 artifacts and their aggregate SHA-256 were unchanged before/after:
artifact count 2132 and digest
`285414d763aeb0c4055727b081d055a0c1044e78c0ea5fafe99356359072ffec`.

## Nine textual/repathed variants: 229 named declarations

| Development file | Named declarations | Independent development elaboration | Preservation evidence |
|---|---:|---|---|
| `O2ActualBandLowFrequency` | 19 | Failed: positivity at line 161, then typeclass instances | All 19 statement texts preserved; canonical file also owns four numerical/instance helpers. |
| `O2ActualCurrentMoments` | 117 | Failed: unused-binder lint, parsing and API/type errors | 98 statement texts identical; 19 semantic-preserving edits reviewed below. |
| `O2DiscreteEighthMoment` | 11 | Failed: positivity/no-goal/type mismatches and rewrites | All 11 statement texts preserved. |
| `O2DyadicPathMaximum` | 8 | Failed: application mismatch, invalid `.abs` projection, unknown `n` | All 8 statement texts preserved. |
| `O2ExplicitAveraging` | 11 | Failed: weights rewrite pattern at line 98 | All 11 statement texts preserved; canonical removes the wrong `.symm` directions. |
| `O2RegularizedHigherMoments` | 25 | **Passed** | **25 independent exact Lean type matches.** |
| `CoherentBandAndShear` | 15 | Failed: implicit synthesis and downstream proof/API errors | All 15 statement texts preserved in the canonical repaired module. |
| `CommonLawBatch` | 16 | Failed: type mismatch and deprecated lemma | All 16 statement texts preserved; canonical has three additional model/DLR declarations. |
| `EnclosingCircuitProtection` | 7 | **Passed** | **7 independent exact Lean type matches** against `EnclosingCircuitProbability`, which additionally owns the later probability results. |

Totals: **229** named declarations. There are **32** independent exact Lean type
matches. Among the other 197 declarations in the seven stale variants, **178**
have whitespace-normalized identical statement text. The remaining **19** were
inspected individually below. The complete comparison, including statement
text and failure statuses, is in `development-preservation/SOURCE_STATEMENT_COMPARISON.json`
and `development-preservation/SIGNATURE_COMPARISON.json`; the 32 exact types are
listed in `development-preservation/EXACT_TYPE_MATCHES.log`.

## The 19 reviewed changes in O2ActualCurrentMoments

No hypothesis or conclusion was weakened.

- Fourteen theorem signatures differ only by underscore-only binder renaming:
  `departure_eight_le_of_midpoint_bound`,
  `exists_adjoint_endpoint_eighth_moment_le`,
  `exists_backward_path_eighth_moment_le`,
  `exists_divergence_occupation_eighth_moment_le`,
  `exists_forward_path_eighth_moment_le`,
  `exists_integral_forwardMaxMajorant_le`,
  `exists_pathEndpoint_eighth_moment_le_integrable`,
  `lintegral_restrict_qfbBackwardResidual_eight_eq_adjoint`,
  `measurable_clipCurrent`, `measurable_endpointAtCount`,
  `measurable_finitePathEndpointMoment`, `measurable_pathEndpointMoment`,
  `pathEndpointMoment_le_signedPathSup`, and
  `signedPathSup_le_pathEndpointMoment`.
- `finite_holding_prefix_reverse_sum`, `finite_holding_prefix_reverse_sum'`, and
  `finite_jump_prefix_reverse_sum` merely display the finite-sum binder type
  explicitly in the canonical statement.
- `phaseRect` changes `def` to `abbrev` while retaining exactly the same
  rectangle fields. `phaseOffsetFiberEquiv` retains the same equivalence and
  changes only a proof step. Their statement/body diffs are included in the JSON
  comparison and were inspected directly.

## Failure logs and canonical resolutions

The seven full failure logs are under `development-preservation/logs/`:

- `O2ExplicitAveraging-development-failed.log`: incorrect symmetry orientation;
  canonical removes `.symm` on the two weight rewrites.
- `O2ActualBandLowFrequency-development-failed.log`: positivity and instance
  synthesis; canonical supplies the repaired positivity proof and named helper
  instances.
- `O2DiscreteEighthMoment-development-failed.log`: positivity/no-goal and type
  mismatches plus rewrites; canonical repairs those elaboration paths.
- `O2DyadicPathMaximum-development-failed.log`: application and field
  projection errors followed by an unknown index; canonical uses the corrected
  dyadic estimate proof.
- `O2ActualCurrentMoments-development-failed.log`: early binder/parsing errors
  followed by substantial API/type failures; canonical carries the repaired
  actual-current development with all 117 named declarations mapped above.
- `CoherentBandAndShear-development-failed.log`: implicit synthesis and proof
  API failures; canonical has the repaired coherent-moment/shear proofs.
- `CommonLawBatch-development-failed.log`: type mismatch and deprecation;
  canonical `SquareIce/TorusLimit/CommonLawBatch.lean` has the repaired and
  extended common-law package.

These logs are evidence about old drafts, not new canonical build failures.
No failed run is included in the green verification count.

## Cleanup boundary

The complete canonical build and registry remain the operative verification
standard. Formats, names and aliases alone were not used to assert preservation:
32 types were compared independently, all other statement headers were compared
textually, and the 19 nontrivial diffs were read explicitly.

Do not delete `development/` yet. The remaining O1/O2/O3 mathematical
obligations and final integration requirements in the active directive are
still open. Once they are complete, this table supplies the required removal
inventory: 36 byte-identical replacements, nine checked mappings, no
unrecovered declaration, and explicit stale-draft failure logs. The root O4
workspace was not read as a source to promote and remains untouched.

## Reproduction

Coordinator scripts and inputs are preserved under `development-preservation/`:

- `scripts/compare_signatures.py`: private overlay construction, independent
  variant elaboration, dynamic declaration-type extraction, base hash checks;
- `scripts/compare_source_statements.py`: normalized declaration statement and
  definition-body comparison;
- `logs/`: all seven failed and two successful development elaborations;
- `base-before.json` and `base-after.json`: unchanged base evidence;
- `EXACT_TYPE_MATCHES.log`: all 32 independent exact type matches.
