# Scope and verification of the E8 completion package

## Established boundaries

The principal result applies to a realized admissible state `(a,B)`. It does
not assert existence or positivity for arbitrary prescribed even spins and
open sets. Both component counts use actual `ConnectedComponent` types;
the exponent has natural subtraction, and positivity of both counts makes
the single two-element quotient valid.

The following are retained independently:

- full E8 spin/auxiliary law versus actual both-zero-winding law;
- fixed-even-spin completion normalization versus exact reveal
  normalization;
- modulo-eight completion fibres versus graph component-sign products;
- deterministic protective-event geometry versus positive probability.

There is no inference that both-zero winding is measurable from even spins
or auxiliary edges. Earlier winding-measurability and frozen-cardinal
counterexamples remain constraints.

## Not established

- The complete equation (261) projected conditional law.
- `torusFactorizedEvenSpinWeight_lattice` applied to the actual projected
  law, `dualIsingWeight_fkg` applied to its signed edge law, or Lemma 18.5.
- Lemma 19.4's explored-region circuit comparison, positive uniform local
  mass bound, or a final ordered-pair decrement with its local premise
  discharged.
- Proposition 15.4's full conditional FKG conclusion, conditional Ising
  independence, or any circuit probability estimate.
- Circular-arm repair, `CrossingArmTails`, changing-cell statistics,
  small-mass response, `qip`, or `thm:main`.

The positive uniform bound in `AdaptiveOrderedPairDecrement` remains an
explicit hypothesis. An atomic positive example is not a uniform bound.

## Verification

Private source packages were independently replayed before acceptance:
57 forward-sign declarations, 77 inverse-reconstruction declarations,
102 completion/count declarations, 29 completion-normalization
declarations, 54 reveal declarations, and 38 adaptive-decrement
rechecks/new declarations. All have full-`@` signatures and individual
axiom reports.

After canonical integration and registration of
`DKKLMPolarAndIsingAudit.lean`, the complete merged checkout passed:

- incremental build: **1,679 local modules**;
- serial registry: **1,054 audits**, **1,679 scanned sources**;
- only `propext`, `Classical.choice`, and `Quot.sound`.

These are cache-assisted checks, not a from-empty rebuild. The evidence is
in `BUILD_E8_POLAR_integration.log` and
`verification/run-E8-polar-combined-serial.log`; hashes are in
`SMX1QRD38_INTEGRATION.sha256`.

The earlier E8-only checkpoint is also retained:
`9b0a1e28c586082f89866bec14ec0afa63020d9b`, with **1,674 modules and
1,053 audits**. It does not replace the final combined checkpoint.
