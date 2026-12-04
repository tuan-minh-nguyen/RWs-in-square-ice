# O1 physical-component correction and continuation batch

**Status: unelaborated candidate source, not a verified release.**

Base: `tuan-minh-nguyen/RWs-in-square-ice`, `bc0dfbf1d2df29e819774c4d5fb53a78b61bf43d`. Use the repository's existing Lean 4.33.1 and Mathlib pin `0df444a360eaa60ab8c11dca51a86af692955474`. Do not alter O4, change pins, add axioms, or use the contradictory seed-indexed `DKKLMFullPlaneInterface` as a premise for the intended law.

## Contents

- `O1PhysicalComponentIndex`: preceding batch's seed-indexed obstruction and physical indexing draft.
- `O1ExteriorComponentInvariance`: preceding batch's finite-component exterior edge invariance draft.
- `O1PhysicalNesting`: cross-potential constancy, transfer of zero-form paths, strict fill inclusion, cross-potential dichotomy.
- `O1PhysicalNestingJordan`: native enclosure trace disjointness and strict nesting, correct direction of the fill order, active-at-exterior equivalence.
- `O1PhysicalNestingAlternation`: finite-path reconstruction and consecutive sign alternation, physical `DKKLMInput` construction.
- `O1MeasurableExteriorCircuit`: finite-height persistence and least-code exterior selection, measurable canonical representatives and coded consecutive relation.
- `O1PhysicalBandAssembly`: actual finite physical band, count identification, interval closure, and almost-sure corrected E4.

`PROOF.md` contains the mathematical arguments, including parent existence, the local version of sign alternation, and ordered rectangle crossing extraction. The last three results are not implemented completely in the Lean drafts. `check_physical_nesting.py` and `finite_configuration_checks.json` are finite discrete sanity tests only, not formal verification or a test of the full-plane law.

## Verification and integration

1. Re-fetch `main` and reconcile any intervening changes. In an isolated local worktree based on the current main, copy the seven files under `SquareIce/TorusLimit/`. Check namespace/import names and elaborate them in dependency order. The files were reviewed against the pinned source but were not executed by Lean in the originating session. Fix all elaboration errors and warnings without weakening the statements. Add fresh declaration audits, including the index obstruction and the corrected physical nesting theorem; only the standard allowed axioms may occur.
2. Implement the local finite-path argument for sign alternation with a stopped path reaching the outer circuit, or use a proven all-finite event if the downstream statement is genuinely AE. Implement the finite parent interval and measurable parent selection, and identify the code-defined interior with the native enclosure interior. Use actual exterior edge equality, not an arbitrary list choice.
3. Migrate `CommonLawDyadicExterior.DyadicExteriorOrderEvent` and `CommonLawCanonicalE135` (and all other consumers of the old interface) to the physical geometry. Replace the old `hX` premise with the constructed physical statement; retain the old obstruction as a regression test. Reuse the existing interval enumeration theorem for the image band. Preserve the original normalized field and the exact duplicate-free count; do not modify a theorem statement merely to rename its unproved premise.
4. Formalize the bounding-rectangle and ordered crossing extraction in PROOF.md, including crosscut separation and transversal intersection parity. Use the actual counters and the actual `HasOrderedCrossings` predicate; retain the t>=32 constants. Prove the same-scale bridge at its stated quantifiers (or formally prove that an AE variant suffices and update its consumers consistently).
5. On the same intended full-plane law, finish the exact cited-result applicability for common law, arm and rectangle estimates, and positive/protected circuits. The existing E3 coherent sign law must remain the corrected one. Complete the actual Ray–Spinka adaptive conditional exploration, protected return and whole-interior coupling, not merely conditional wrappers. In particular do not reuse unrestricted `OutsideCountLeAnnulusIntersection` outside the source's valid regime. Preserve the complete coupling exponent and support requirements. These statistical obligations are not discharged by the present deterministic batch.
6. Add the modules to the appropriate umbrella and registered audit inventory after they pass. Run the repository's full build and audit procedures, including `python3 scripts/build_square_ice_parallel.py --jobs 2 --memory-mib 14336` and `python3 scripts/verify_square_ice_additions_batched.py --jobs 2 --batch-size 32`; check the final cache-free release gate. Record exact source SHA, audit output and remaining premises. Do not report full O1 completion or push these drafts until the requested final gate has been met. Preserve the single permanent main branch.

## Limitations

No Lean toolchain or direct clone access was available in the originating runtime. The previous integrated verification report does not certify these additions. The two preceding files are included for reproducibility; the five additional modules are new source drafts in this batch. No GitHub write was made. O4 was untouched.
