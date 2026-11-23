# Fifteenth-wave reviewed components

The `smwq89bh2` wave ended with eight accepted bounded submissions.  **Its
solved board is not a proof of `thm:main`.**  Every submission was reviewed
for statement fidelity, compiled independently against the active project,
and audited for nonstandard axioms before integration.

Integrated modules:

- `TorusLimit/BalancedWeakLimit.lean`: exact balanced-sector conditioning,
  stationary reversal-invariant weak clusters, and fixed-height moments.
  No uniqueness, full-limit/Gibbs identification, conditioning-limit
  interchange, or cross-sector variance transfer is claimed.
- `Analysis/FirstFamilyB1A2.lean` and `FirstFamilyB1A2Bounds.lean`: the literal
  `b₁A₂` symbol, exact pure and mixed coordinate derivatives through total
  order three, and mass-independent bounds on the punctured fundamental
  square. This does not complete `b₂A₁` or an operator multiplier theorem.
- `Probability/FullPlaneLaplaceResolvent.lean`: the genuine full-plane
  bounded-observable Poisson/Laplace response and coercive resolvent. It uses
  orbit bounds rather than asserting an arbitrary-L² contraction, and leaves
  the nonzero-tilt time-Hessian identification open.
- `InfiniteVolume/ActualMassiveResponse.lean`: actual Dirichlet/Schur massive
  response, variational formula, mass comparison, and true-drift Green--Kubo
  trace. The phase-gradient dictionary, cutoff strong limit, and cell
  estimates remain missing.
- `TorusLimit/BoundarySignedVariance.lean`: exact fixed-absolute-profile sign
  moment identities and strict wiring deficit.  The changing outer profile
  mixture and logarithmic variance estimate are not proved.
- `TorusLimit/WeightedAbsoluteHeightLocalLaw.lean`: the restricted one-site
  two-fiber probability `2^r/(2+2^r)` under explicit all-free-adjacent and
  no-new-boundary-contact hypotheses. General ordered exterior CBC/Holley is
  not claimed.
- `Analysis/SingularMikhlinL2.lean`: the Fourier-side bounded reciprocal
  operator, exact matrix entries, and finite-support/off-diagonal L² bounds.
  No weak-(1,1), Lp, arbitrary-L² pointwise tsum, or transference theorem is
  asserted.
- `Probability/FullPlaneContinuousMoments.lean`: actual delayed continuous-
  time increment moments, cylinder compatibility, step/block estimates,
  continuity, Laplace integrability, and scalar Tauberian inputs. No
  stationary-law construction, global chain identification, Green--Kubo
  trace, or final asymptotic bound follows by itself.

The integrated audit files check these central declarations. Only
`propext`, `Classical.choice`, and `Quot.sound` occurred in the independently
reviewed outputs. No `sorry`, `admit`, or custom axiom was accepted.

Detailed submitted handoffs and proof logs remain under
`.ultramath/smwq89bh2/m1/` through `m8/`. The complete-project verification
result is recorded separately in `README.md`, `BUILD_141.log`, and
`verification/run.log` after the integration run succeeds.
