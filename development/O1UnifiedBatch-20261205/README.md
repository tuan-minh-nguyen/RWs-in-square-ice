# O1 unified development batch — 5 December 2026

Base revision: `32431323d0ccfac3a1f95d373f25a24847a5cd75`.
Lean 4.33.1; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

## Scope and mathematical correction

Read [COUPLING_REPAIR.md](COUPLING_REPAIR.md) for the explicit finite counterexamples, corrected common-domain absolute observation argument, signed initial exterior revelation, actual signed interior disintegration, and scale-loss calculation. The correction does not claim to disprove Ray–Spinka's published local-mixing theorem. It avoids two invalid replacements of actual conditional laws.

The archive retains the previous seven Lean modules and the quantile-coupling adapter, and adds six modules for the corrected coupling construction. This makes thirteen supplied modules (2,155 lines before the generated quantile adapter) and one module generated from the previously checked quantile proof. Alongside the 35 existing development candidates, the diagnostic inventory is 49 modules. All new modules are **unelaborated candidates** until a pinned Lean build and recursive axiom audit succeed. No production import, registered audit, manuscript statement, axiom or dependency is changed.

## New modules

- `RaySpinkaEvenDomainPadding.lean`: exact product equivalence between the smaller zero-boundary height carrier with free odd exterior signs and the prescribed absolute-observation fibre on the larger domain.
- `RaySpinkaCommonDomainObservation.lean`: literal identification of the two observed finite signed carriers with the common planar model; the alternating absolute heights are pointwise minimal.
- `RaySpinkaSignedExteriorSplice.lean`: exact uniform signed exterior fibre equivalence at a level circuit and simultaneous whole-interior colour agreement after multiples-of-six shifts.
- `RaySpinkaExteriorExploration.lean`: finite frontier determined by revealed absolute values; non-penetration of every separating zero-mod-six boundary. This does not establish that the frontier discovers the entire outermost simple circuit.
- `RaySpinkaInitialSignedExterior.lean`: first signed revelation followed by a continuation with the true conditional first law and unchanged second law; exact marginal identities and whole-exterior factorization.
- `RaySpinkaInitialLossPower.lean`: the additional initial scale-loss factor M, with the same power exponent as the established two-tail calculation.

The previous modules are retained unchanged except for packaging: `RaySpinkaActualInitialDomains`, `RaySpinkaMeasuredHistoryLaw`, `RaySpinkaActualSourcePowerClient`, `RaySpinkaExactAbsoluteObservation`, `RaySpinkaExactOrderedObservation`, `RaySpinkaExactObservationRecursion`, `RaySpinkaAbsoluteBoundaryLawBridge`. The previous power client has not yet been connected to the revised offset recursion. The generated `RaySpinkaObservationQuantile` uses the existing private quantile proof and the public PMF wrapper in `patches/public_quantile.lean.inc`.

## Reproduction

From the unpacked archive, using a clean checkout of the stated base revision:

```sh
python3 check_finite.py
python3 check_exterior.py
python3 prepare_batch.py /path/to/RWs-in-square-ice
cd /path/to/RWs-in-square-ice
lake env python3 scripts/check_o1_unified_batch.py --logs /tmp/o1-unified-plan --plan-only
lake env python3 scripts/check_o1_unified_batch.py --logs /tmp/o1-unified-audit --timeout 600
```

The staging script checks source markers and prior candidate inventory, extracts the existing quantile proof, copies the new development modules, and creates a separate 49-module checker. It refuses to overwrite an existing development batch. If the unified batch is already staged in the repository, use its current development checker instead of running the staging script again.

`finite-checks.log` records the prior 3,166 ordered next-value comparisons, 24 signed-profile counts and ten adaptive marginal checks. `exterior-checks.log` records the two actual lattice conditional-law counterexamples, 73,728 distinct padded configurations and exact constant multiplicity, all eighteen normalized interior splices at level six, and the non-penetration checks on those eighteen examples. These tests are not formal verification. No local Lean or Lake executable is available; direct network access for installing Lean is unavailable. The previous GitHub run 47429408981 was cancelled during the registered audit, before its development diagnostic.

## Remaining completion criteria

1. Elaborate all 49 candidates in dependency order; independently audit their declarations recursively. Do not promote a candidate merely because the main production build passes.
2. Instantiate the actual outermost-circuit discovery on the source domains, proving it is measurable in the revealed absolute values and leaves both selected strict interiors untouched. Connect the padding, one-site conditional updates and signed splice to the genuine changing-domain recursion, and prove its original marginals and signed exterior factorization.
3. Apply the source's loop estimates at the actual stopped histories, including the controlled-loop count and return implication for the non-square smaller domain. Verify the initial one-sided loss and offset two-step success process, then apply the new M-factor power calculation. Complete the intended full-plane identification and covariance client. The desired whole-box probability is a conclusion, not a permitted external premise.
4. Complete the remaining same-model E1/E3/E4/E5 physical component, parent, crossing-count, protective rate, sector positivity and injective finite-family obligations; close the full production gate. Nothing in this batch claims O1, Theorem 1.1, or Corollary 1.2 complete.
