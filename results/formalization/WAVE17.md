# Upstream-guided wave: accepted components

This ledger records the accepted components reviewed so far in the
`smwqb66lo` upstream-reuse wave. It is not a claim that the whole wave or
`thm:main` is complete. Exact repository commits, licensing and adaptation
constraints are recorded in [UPSTREAM.md](UPSTREAM.md).

- `TorusLimit/ConditionalCylinderMixing.lean`: exact conditioning formulas,
  fixed-cylinder covariance/positivity gates, and conditional common-limit
  height-moment transfer. Spatial mixing, nonzero winding probabilities, full
  DKKLM limit and DCHLRR bounds remain inputs, not asserted consequences.
- `Analysis/SmallMassResponseInterpolation.lean`: first-crossing bracket and
  genuine Schur-response mass sandwich turn discrete positive mass-ladder
  bounds into `SmallMassMassiveResponseLogBounds`. The discrete cell estimates
  and the path/Green--Kubo bridge remain explicit.
- `Analysis/CellResponse.lean`: weighted-grid coarse response and `celflux`,
  first variation, 4x4 symmetry/PSD, entry formula and scaled shear majorant.
  Uses the actual Rect boundary weights, not continuous cells. The affine
  first-variation method was checked against CoarseGraining commit
  `310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be`; no Lean 4.35 source was imported.
- `InfiniteVolume/PhaseSectorBridge.lean`: arrow-only full-stream lift,
  isometric odd/even phase sectors, translation character, and sharp ℓ¹
  convolution-cutoff convergence in continuous operator norm. This is not a
  component-radius cutoff limit or odd-sector MdM decomposition.
- `Analysis/MassiveB1A2Transference.lean`: smooth periodic literal `b₁A₂`,
  exact two-torus/Fubini kernel bridge, coefficient ℓ¹ summability, translated
  convolution series and all-Lp bounds on the actual checkerboard-phase law.
  One scalar member only; a mass-uniform C_p and full matrix lemma are not
  claimed. The regular positive-mass route does not need the inapplicable
  continuous CoarseGraining CZ bridge.
- `Analysis/SingularReciprocalDuality.lean`: the actual reciprocal Fourier
  operator is skew-adjoint on all ℓ², using basis coefficients and density,
  not an ℓ¹ sum or finite-support-only pairing.

Each accepted submission was independently compiled at its own path and had
its central declarations axiom-audited, with no placeholder or nonstandard
axiom. Three assigned directions (nonzero-tilt, ordered weighted exterior
comparison, and generic upstream extraction) ended without formal submissions;
their substantial compiled rescue artifacts are being audited separately in
`smwqc1t2l/`, not promoted or counted as accepted here. The integrated build
and audit counts are recorded in `README.md`, `BUILD_154.log`, and
`verification/run.log` after verification.
