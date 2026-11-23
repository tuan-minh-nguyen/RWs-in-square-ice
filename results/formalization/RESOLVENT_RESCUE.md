# Contractive resolvent and large-mass response

This is a focused resolvent report. For the later global checkpoint, see
`WAVE22.md`, `BUILD_190.log`, and `verification/run.log` (190 modules and 93
audits).

Five rescued modules are integrated after independent statement review and
verification. Generic API code is adapted from
https://github.com/scottnarmstrong/MarkovProcess at
`666cda029098a1106914fc9fa7abd1727573284a`, Apache-2.0, with its attribution
retained. The scalar field is deliberately generalized to `RCLike`; real
specialization recovers the upstream statements.

- `Analysis/ContractiveResolvent.lean`: positive-shift and contractive-resolvent
  identity, norm/commutation and dense-core convergence.
- `Analysis/ContractiveResolventModel.lean`: scalar non-vacuity and sharpness of
  the `1/α` order, not square-ice existence.
- `InfiniteVolume/StationaryModelResolvent.lean`: the actual coercive project
  resolvent and its dense range, contraction and strong normalization.
- `InfiniteVolume/StationaryModelResponseAsymptotic.lean`: for **every** V in the
  full L² space, α*massiveResponse(α,V)→2‖V‖² as PositiveShift→∞.
- `InfiniteVolume/QuantitativeResolventRate.lean`: bounded-generator operator and
  family/trace O(1/α) rates, including the actual Green–Kubo trace rate.

Scope: this is only verified resolvent calculus and a **large-mass**
consistency result. No small-mass response bounds, stationary-law construction,
DCHLRR/DKKLM/Holley, component-radius convergence or thm:main is claimed.
The dedicated audit independently rebuilds the modules and checks 37 central
axiom reports, all restricted to propext, Classical.choice and Quot.sound.
