# E8 conditional-FKG and polar integration checkpoint

## Baseline and final verification

Start: `6efb501c4e65595e53c877b9c0571f539cc545fc`.

The complete checkout now passes an incremental build of **1,687 local
modules** and a serial registry of **1,063 audits**, scanning all 1,687
local sources. Only `propext`, `Classical.choice`, and `Quot.sound` occur.
The checks are cache-assisted, not a from-empty rebuild.

Evidence:

- `results/formalization/BUILD_E8_CONDITIONAL_integration.log`
- `results/formalization/verification/run-E8-conditional-serial.log`
- source hashes: `results/formalization/SMX1V7EAX_INTEGRATION.sha256`

## Accepted swarm packages

Five independently reviewed submissions were accepted before integration:

| Module | Result | Exact boundary |
| --- | --- | --- |
| `ProjectedFactorization.lean` | Actual fixed-reveal/fixed-spin fibre identity with source `1/2`, even-agreement power, reveal scalars and both dual-Ising weights; exact global-E8 and reveal-normalized masses. | Signed fields have not been summed into the projected `torusFactorizedEvenSpinWeight` law. |
| `PolarGeometry.lean` | Actual signed-circuit `PolarDomain` construction, exterior origin, signed boundary, literal boundary height, exact crossing-square/circuit-diagonal recovery and boundary-edge equivalence. | Parametric polar-window hypotheses; no identified DKKLM explored family, association, or positive circuit bound. |
| `DKKLMIsingPositivity.lean` | Strict support/denominator identities for the canonical dual-Ising and factorized weights. | Positivity of a canonical finite expression is not E8 realizability or positive association. |
| `FrozenFibreObstruction.lean` | Exterior stability of ordered events/blocker and pointwise `δ ≤ 0` on charged frozen fibres, including the adaptive kernel. | No charged-fibre construction, positive `δ`, or decrement. |
| `WindingNonMeasurability.lean` | Two actual 8-torus states with equal even spins, the same auxiliary open set and weight one, but distinct windings. | Strengthens the semantic conditioning obstruction only; not an FKG counterexample. |

## Coordinator-reviewed late artifacts

The three remaining directions ended without member submissions. Their late
files were independently read and replayed by the coordinator and are not
represented as accepted member verdicts:

- `DKKLMSignedEdgeLaws.lean`: extends the completion count to every
  `B ⊆ evenAgreements`; proves raw reveal-fibre identities and both signed
  dual-Ising comparisons. Its 42 explicit and 90 whole-module audits passed.
  It leaves the sum over auxiliary configurations/projected PMF open.
- `DKKLMConditionalTower.lean`: proves generic conditional FKG and the exact
  canonical `torusSignedJointWeight` covariance tower. Its 62 authored checks
  and 103 whole-module declarations passed. It does **not** identify that
  canonical weight with the actual reveal-conditioned E8 law.
- `DKKLMPartialCircuitComparison.lean`: combines the actual both-zero polar
  Markov step with conditional association in (330), including the real and
  full-exterior-fibre forms. All eight declarations passed. It leaves actual
  both-zero association and the homogeneous positive circuit estimate in
  (331) open.

## Integration repairs preserved

`torusSignedIsingPartition_inv_pos` aliases the specialized conditional-tower
lemma so it coexists with the generic positivity theorem without weakening
either statement. Two dynamic audit commands were changed to full canonical
module names. The polar dynamic module selector was changed from the private
short name to `SquareIce.TorusLimit.PolarGeometry`; without that change the
generated inventory would have scanned nothing. Targeted repaired checks are
in `DKKLMIsingPositivityAudit.repaired.log`,
`DKKLMSignedEdgeLawsAudit.repaired.log`, and
`PolarGeometryAudit.repaired.log`. The failed registry is preserved as
`run-E8-conditional-bookkeeping-failure.log`; the subsequent full rerun is
the passing log above.

## Remaining mathematical obligations

1. Sum the actual raw fixed-fibre identities over auxiliary configurations
   and identify the projected conditional E8 PMF with
   `torusSignedJointWeight`, retaining full normalization and reveal support.
   Then apply the conditional tower to obtain Lemma 18.5; the generic tower
   itself does not supply this equality.
2. Prove the actual both-zero association of the decreasing negative circuit
   and boundary events required by (330), rather than transferring
   full-plane association through invalid even-spin/open-edge conditioning.
3. Prove the homogeneous-boundary circuit estimate in (331) on actual
   explored regions and identify those regions with the polar-window
   geometry. Positive denominators and both windings remain explicit.
4. Supply the protective event and a genuinely volume-uniform positive
   every-fibre inequality to `AdaptiveOrderedPairDecrement`. The accepted
   frozen-fibre obstruction constrains where this estimate must reside, and
   no current package proves a uniform `δ`.

No completed projected-law equality, full Lemma 18.5, Lemma 19.4 uniform
lower bound, uniform decrement, `CrossingArmTails`, `qip`, or `thm:main` is
claimed by this checkpoint.
