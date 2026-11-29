# Projected signed-law and remaining polar integration record

## Final verification

From `7c4e2cff457a3607afc8e41bf4f05dc1fb5599c0`, the complete integration
now builds **1,694 local modules** and passes **1,071 serial audits**,
scanning every local source. Only `propext`, `Classical.choice`, and
`Quot.sound` are present. The checks use the verified cache, not a from-empty
rebuild.

- Build: `BUILD_E8_PROJECTED_integration.log`
- Registry: `verification/run-E8-projected-serial.log`
- Source list: `SMX1ZE0FC_INTEGRATION.sha256`

## Accepted submissions

- `ChargedFrozenFibre.lean`: actual zero-winding period-64 charged state in
  the next ordered crossing. The canonical blocker therefore has no positive
  every-fibre constant on the empty domain. It does not rule out positive
  estimates on genuinely resampled domains.
- `ZeroWindingProjectionObstruction.lean`: for every `c≥1`, the full-State-8
  zero-winding-filtered atoms cannot be written as a global scalar times an
  even-spin/open-edge projection. This is pointwise only, not a pushforward,
  marginal or association counterexample.
- `PartialCircuitExploredObstruction.lean`: a supported scar-free positive
  circuit/window has exterior origin but no nonempty negative arc. This
  obstructs only the two-signed-arc constructor in that branch. Interior,
  exterior and fixed-open-edge measurability are separately proved.
- `ProjectedSignedLaw.lean`: **actual normalized PMF equality** on the
  duplicate-free even-spin/signed-edge carrier. The reveal-filtered law mapped
  by `toProjectedSignedState` equals the normalized
  `spinRestrictWeight normalizedEvenSpinSublattice torusSignedJointWeight`
  law. Odd completions are summed by weighted fibres; K=(1/2)*reveal scalar
  and `revealNormalizer=K*totalMass` are derived from actual E8 support,
  including positivity and unsupported zero cases. The zero-padded full
  carrier theorem accounts for odd-coordinate duplication correctly.

## Coordinator-reviewed late artifacts

- `DKKLMLemma18_5Transport.lean`: normalized finite-pushforward and PMF
  transport for the canonical conditional FKG tower, including exact ○-order
  monotonicity and representative-collapse multiplicity. Its 47 authored
  declarations and 60 whole-module declarations passed with only permitted
  axioms. It supplies transport, not the actual conditional E8 law by itself.
- `HomogeneousCircuitMarkov.lean`: actual one-sign homogeneous-boundary
  exchange and Markov factorization on `ZeroWindingState`. It includes the
  exact one-level height/open-edge boundary, involution, conditional and fibre
  identities, and a version through the literal E8 filter. Its toy example
  failed initially on an implicit auxiliary-set rewrite; an explicit
  `toyState.2 = evenAgreements toyState.1.1.1` repair built and passed. The
  dynamic scan excludes inaccessible compiler-generated `_closed_*` entries
  but includes main/public declarations and their axiom reports.
- `BothZeroCircuitObstruction.lean`: proves a strict both-zero completion-count
  gap and strict canonical raw-mass gap. The full E8 conditional tower cannot
  be reused verbatim after zero-winding conditioning. It is not a
  counterexample to (330) or to another association/circuit argument.

All three late packages are coordinator-reviewed artifacts, not accepted
member verdicts. The FKG transport and homogeneous packages were independently
compiled and axiom-audited after selection/repair. The BothZero obstruction
freshly re-elaborated its ten declarations with only permitted axioms.

## Exact remaining obligations

1. Apply the FKG conditional tower through the new subtype PMF equality to
   obtain the actual reveal-conditioned Lemma 18.5 covariance for both signs
   and bounded increasing observables. The normalized PMF equality by itself
   does not transport them.
2. Prove the both-zero decreasing-circuit association for (330), and bound
   the homogeneous positive circuit probability in (331) below by one
   volume-uniform positive constant. The new Markov identity supplies the
   conditioning step, not the positive circuit estimate.
3. Instantiate the real explored polar family, including scar-free and scarred
   branches, then prove a volume-uniform protective local estimate and use
   `AdaptiveOrderedPairDecrement`. Frozen-domain and two-signed-arc
   obstructions remain constraints.

The previous `SMX1V7EAX_INTEGRATION.sha256` was refreshed after whitespace
normalization so its complete check also passes. No full Lemma 18.5,
Lemma 19.4, uniform decrement, `CrossingArmTails`, `qip` or `thm:main` is
asserted by this checkpoint.
