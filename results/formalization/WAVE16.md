# Sixteenth-wave reviewed components

The `smwq8q4as` wave ended with six accepted bounded submissions and two
abandoned directions (the nonzero-tilt Hessian bridge and the ordered weighted
exterior comparison). Its solved board is **not** a proof of `thm:main`.

Integrated audited components:

- `InfiniteVolume/PhaseStreamDictionary.lean`: the actual phase-independent
  face-gradient, full-height stream and forcing, `D*D=-2S`, `B_h=-2A`,
  `F_h=-2Phi`, unique massive stream corrector, and real-resolvent response.
  Only bounded nearest-neighbour height increments are used. The other
  checkerboard sector and cutoff limit remain open.
- `Analysis/FirstFamilyB1A2ReverseDerivatives.lean` and
  `FirstFamilyB2A1.lean`: exact reverse mixed derivatives and the literal
  `b₂A₁` symbol through total order three, with mass-independent punctured-
  square bounds derived from `b₂A₁(x,y)=-b₁A₂(y,x)` without a false symmetry.
- `TorusLimit/CylinderUniquenessTransfer.lean`: finite arrow cylinders are
  clopen and generate the actual environment sigma-algebra; fixed-cylinder
  convergence gives weak convergence and measure uniqueness, including a
  rectangular product-filter interface. DKKLM convergence, rectangular
  measures, and changing-volume conditioning remain inputs.
- `Analysis/SingularReciprocalFarField.lean`: centered reciprocal-block
  far-field L¹ estimate, genuine summability/counting formulation, and a
  restricted exterior weak-(1,1) level-set estimate. No global CZ
  decomposition, general Lp bound, or transference is claimed.
- `Analysis/MassiveMultiplierL2.lean`: the literal two-dimensional `b₁A₂`
  Fourier multiplier on all lattice L², norm at most two, and exact matrix
  coefficients. General Lp and augmented-action transference remain open.
- `Probability/FullPlaneTauberianAssembly.lean`: the actual full-plane
  continuous-moment Tauberian assembly and conditional `MainMomentStatement`.
  The path/Laplace Green--Kubo identity and small-mass response logarithmic
  bounds are explicit unproved hypotheses, not discharged premises.

All six were independently compiled and axiom-audited before integration.
Only `propext`, `Classical.choice`, and `Quot.sound` occurred; no `sorry`,
`admit`, custom axiom, or unsafe shortcut was accepted. Submissions and their
handoffs remain under `.ultramath/smwq8q4as/m*/`.

The complete-project verification result is recorded separately in
`README.md`, `BUILD_148.log`, and `verification/run.log` after integration.
