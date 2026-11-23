# Wave 60: natural path filtration, real-time moments and restriction

The complete **617-module / 415-audit** checkpoint passes after integrating all
eight independently reviewed directions of `smwtqvjhp`. Sectional or full-board
'solved' status is not a completion of `qip` or `thm:main`. The eight new
independent audits cover **174 declarations**.

The root build freshly elaborated all eight new source modules and its complete
aggregate, using the previously verified cache for other modules. Every
registered audit and the full source placeholder scan passed without warnings
or errors. Audited declarations use only propext, Classical.choice and
Quot.sound.

## Corrected process and physical second-moment boundary

`Probability/ContinuousCorrectedNaturalFiltration.lean` constructs the genuine
path-indexed natural filtration of the actual continuous corrected trajectory
on good and regular-fallback clocks. It proves monotonicity, adaptedness and
one-way inclusion into the constructed stratified pre-jump past, without
asserting the reverse inclusion or equality. The raw finite-count expansion is
reconstructed from the literal strict prefix range(a+1)/Iic a on each
successor stratum. A separate literal initial case covers jump zero. The global
pre-stopping law consequently restricts to the natural path past and yields an
ordered two-natural-time tower retaining the full negative age drift. This is
not yet the conditional law for a difference of two corrected path values.

`Probability/RealTimeSecondMomentResidue.lean` proves global L2 for the actual
unfinished correction at every deterministic time. Positive-time bounds use
the actual conditional exponential overshoot, deterministic jump/drift
envelopes and Poisson strata; the zero-time case is the first completed
innovation. L2 Holder justifies the entire self/cross residue. Consequently
`∫|X_s|² = ∫K_s + ∫ρ_s`, where K_s is the literal first-arrival completed
bracket and rho_s remains explicit. A complex normSq normalization holds
exactly. This is not a physical occupation integral and does not identify the
continuous two-time increment or prove `qip`.

## Convergence, geometry, response and cell mechanisms

* `Probability/QuenchedJ1Restriction.lean` proves exact J1↔uniform convergence
  at globally continuous limits on a compact horizon. Literal cadlag horizon
  restriction preserves convergence at such limits and is projective for the
  square-ice and Brownian paths. It does not assert restriction continuity for
  discontinuous limits, derive restricted weak convergence from TID alone,
  or provide a global D law/tightness theorem.
* `Components/FullPlaneConditionalSigns.lean` uses Mathlib's projective
  infinite product to extend supplied geometry marginals with conditional fair
  signs over arbitrary component indices. It proves both full and nested joint
  projectivity, exact finite-cylinder expectation/cutoff variance and zero
  disjoint-band covariance. This is not DKKLM geometry/sign construction,
  local-finiteness/exhaustion, stationarity, variance convergence, or a DCHLRR
  logarithmic bound.
* `Analysis/ReversibleSourceResponseWindow.lean` converts the full-minimizer
  skew floor into a source/reversible-minimizer bound. If `|A v|²≤C*hEnergy`
  then `√λ||Ay||≤(λ+||S||+√C√λ)√g`. Literal four-arrow square ice supplies C=4.
  The physical λ² amplitude and uniform denominator on 0<λ≤1 retain the exact
  R=2q normalization and feed the weighted ladder. No nonzero lower source
  estimate for phi_i or logarithmic response asymptotic is supplied.
* `Probability/TiledCorrectorQjumpCellSummability.lean` uses the mixed C-S
  envelope to prove `e_n≤8m(A_n/w_n+B_n/w_n)` for the actual normalized
  corrected fourth-jump dyadic series. If both scalar ratios are summable,
  then the full series and each term tend to zero. Under separate scalar
  r²*sCell⁸ bounds and sCell²≤Cscale s², the total bound is
  16mK Cscale Σr²sCell⁶/2^n. The scalar and scale hypotheses remain explicit;
  quenched selection, tightness and FCLT remain open.
* `TorusLimit/WiredPivotalResidualMassBound.lean` proves candidate weight≥1
  from the actual signed-fibre 2^k weight. Canonical residual at level m is at
  most `p_(m+1) - |C_m|/((2n²-1)|Ω|)`, strictly smaller if candidates exist.
  The torus-dependent subtraction does not prove a scale-uniform residual
  ratio, coverage or arm decay.
* `TorusLimit/BoundaryInsertionOuterMoment.lean` derives the normalized outer
  numerator/denominator identities on the old carrier, giving new normalized
  averages ≤ tilted old-fibre averages with exactly w_old*p. Strictness follows
  from one positive-mass free/distinct compatible profile. This is not the
  original old-law comparison: an exact cross-multiplied equivalence records
  its remaining gate, and the abstract countermodel documents why different
  normalizations cannot be averaged blindly.

## Remaining obligations

The continuous two-time increment and the physical normalized bracket/residue
conversion remain unproved. The supplied scalar full-field, spectral source,
outer-law and residual controls still need their genuine scale-uniform and
probabilistic inputs; full-plane Gibbs/DKKLM/DCHLRR inputs and actual
corrector-removal/FCLT assembly are open. The faithful qip and thm:main
propositions remain unproved.

## Evidence

[BUILD_617.log](BUILD_617.log) builds all **617** local modules.
[verification/run-617.log](verification/run-617.log) verifies **415** registered
audits and scans **617** local Lean source files. Only propext,
Classical.choice and Quot.sound occur in audited declarations. All 174 new
full @-signature/axiom audits were checked independently in the root run.
Integrity records:
[verification/wave60-sources-and-audits.sha256](verification/wave60-sources-and-audits.sha256)
and [verification/run-617-checkpoint.sha256](verification/run-617-checkpoint.sha256).
The public-source references and limits are retained in
[QIP_PUBLIC_SOURCES.md](QIP_PUBLIC_SOURCES.md).
