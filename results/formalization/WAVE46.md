# Wave 46: process–cell moment bridge, quenched skeleton martingale, joined graph and reversible derivative

This wave integrates all eight accepted bounded components of `smwsl8sjb`.
It ended with **521 verified local modules and 319 passing audits**.
No board closure, source count or conditional interface is a proof of
`thm:main` or `qip`; both remain open.

## Verified checkpoints

Integration was performed in three blocks, each independently checked:

* [BUILD_515.log](BUILD_515.log) and
  [verification/run-515.log](verification/run-515.log): 515 modules, 313
  audits, with exterior-limit transfer and original-cell response defect;
* [BUILD_519.log](BUILD_519.log) and
  [verification/run-519.log](verification/run-519.log): 519 modules, 317
  audits, adding residual occupation, skeleton martingale, stopped scales and
  joined graph;
* [BUILD_521.log](BUILD_521.log) and
  [verification/run-521.log](verification/run-521.log):
  **521 modules, 319 audits**, adding the process/cell full-field moment
  comparison and the actual reversible resolvent derivative.

The final log states:

```text
Verified 319 audits and scanned 521 local Lean source files
Only propext, Classical.choice and Quot.sound occur in audited declarations.
```

The incremental root builds re-used nonempty newer `.olean` files after the
previously established complete build, and freshly elaborated every added
module and the root aggregate.

## Original exterior observables and finite-cell calibration

* `ZeroWindingExteriorIntegralLimit` proves
  `integral E_D[f] * g = integral f*g` for every frozen domain `D` when `g`
  is invariant on the original normalized-zero-winding exterior fibres. This
  follows from actual finite DLR resampling, not an asserted infinite-volume
  kernel. It passes exactly to any weak cluster for both fixed products
  `F*g` and `f*g` after the original `periodicLift`, assuming a common
  bounded-continuous full-plane `F` representing every finite `D`-exterior
  expectation. No general representative construction, cluster uniqueness or
  infinite-volume DLR is claimed.
* `OriginalCellResponseDefect` evaluates the original integral `pp/qq`
  contribution at source-shaped coordinate datum `(x,sx)`, with arbitrary
  directions `x`, but deliberately excludes `pq/qp`. Its exact defect against
  algebraic isotropic projection is
  `-(6481823/56664032)*x0*x1`. Axis evaluations agree whereas the inequalities
  reverse on the two diagonals. The sharp sum/difference bounds are retained.
  This falsifies both scalar one-sided transfers for this constrained finite
  model, not a physical full-plane celiso/celmass2 theorem. Exact fractions
  were independently recomputed from the root diagonalizations.

## Fourth moments and the symmetric bracket defect

* `TiledCorrectorFullFieldCellBridge` exactly expresses a process full-field
  jump as the offset integral of the literal signed joint minimizing field at
  coordinate primal data with arbitrary flux. Jensen gives
  `M_process <= M_joint`, with the nonnegative offset-marginalization defect
  `Delta=M_joint-M_process` retained. Joint stationarity, Euclidean
  fourth-power convexity and the actual `Rect.fourthEnergy` area and boundary
  weights yield
  `M_process <= 4*(E(P)+E(Q))`. The origin/backward evaluations themselves
  translate through actual joint stationarity. The original rate-two clock
  jumps then have annealed fourth energy at most `8*timeCut(t)*(E(P)+E(Q))`.
  No equality between process and joint fourth moments is invented, and the
  sharp `C r^2 sbar^8` bound remains an open cell input.
* `TiledCorrectorQbrsumResidualOccupation` proves general dominated Bochner
  Cauchy--Schwarz, then
  `|integral epsilon| <= sqrt(s*integral g)*sqrt(integral d/2)` for the
  literal `cellBracketError/G/D` over any occupation measure. Under two
  explicitly supplied good-event budgets, it derives
  `|integral epsilon|/a^2 <= C*T*s^(1-delta/2)/(sqrt(2)*a^2)`.
  The specialization uses literal `localGradient`, `localResidual`,
  `fieldCellFaceData` and augmented path data. The physical `qgood`
  probabilities, divergence-current and centered `d` defects, infinite sum,
  continuous-time martingale and FCLT remain unproved.

## Quenched process and finite stopped scales

* `TiledCorrectorSkeletonMartingale` proves actual
  `MeasureTheory.Martingale` for the corrected outgoing skeleton under the
  quenched full-plane Ionescu--Tulcea law. Time zero has trivial history and
  time `n+1` has the actual choices `0,...,n`. The proof uses the real
  `condDistrib_trajMeasure`, handles the first outgoing marginal explicitly,
  proves adaptedness/integrability and centers each conditional innovation at
  total outgoing rate two. The actual tiled-offset marginal corrector is a
  specialization. This is a discrete-skeleton result only: it does not supply
  continuous-time optional subordination, cadlag trajectories, Lebesgue
  compensator, predictable bracket, Lindeberg or path-space convergence.
* `RaySpinkaStoppedScaleFamily` makes the radius-six and radius-ten stopped
  mechanisms into a dependent family with distinct parent radii and second
  transitions. For each, it proves strictly positive **unconditioned** finite
  loss-event mass, exact stopped disintegration, probability-one positive
  second loss on the actual successful conditional fibre, two distinct
  extensions of the same stopped observation with explicit reciprocal fibre
  masses, and nonconstant stopping branches. The loss statistic is zero
  off-event by explicit convention. There is no scale-uniform lower bound,
  joint coupling, independence, arbitrary-length recursion or arm exponent.

## Joined cell operator and actual reversible resolvent derivative

* `CellJoinedGraph` constructs the boundary-identified cell with one common
  copy of every vertex and a second copy of its interior. Original
  vertex/edge weights are preserved, boundary masses are doubled and total
  mass is exactly twice the cell area. Boundary-compatible functions have a
  unique pair representation. Exact positive-bond conductances yield zero
  row sums, joined-mass column invariance and nonnegative off-diagonal rates.
  The complete matrix convex-test sum equals twice the two-copy bond sum,
  giving the actual even-power even-integer generator estimate. A `2 x 2`
  cell has ten joined vertices and distinct interior copies. This is the
  symmetric zero-stream graph component: nonzero `K_g` masked-gradient
  identities, Sobolev/absorption, Moser iteration and `qmax` remain open.
* `ActualDualSkewLowWeight` extends the dual resolvent to all real mass by
  `Ring.inverse`, identifies it with the existing coercive inverse at positive
  mass, and differentiates the bounded-operator family to prove exactly
  `R'=-R*R` and `a'(V)= -||(lambda-S)^(-1)V||^2`. The pairing uses the proved
  inverse self-adjoint identity, not a retracted weighted-resolvent argument.
  Thus an explicitly supplied differential window yields the actual skew
  bound and the existing two-axis Schur lower comparison. The physical window
  remains a hypothesis, as do its mass and lower-energy premises. No
  full-plane spectral low window, upper response, two-sided logarithm or
  `S <= K a^(3/2)` physical estimate is asserted.

## Independent checking and provenance

All eight new source files, their complete proofs and their reported hypotheses
were read before acceptance. Every member reproduction command was rerun and
returned exit status zero: fresh module elaboration, separate import, explicit
principal signatures, standard axiom reports, root-aggregate compatibility and
forbidden-construct scanning. All root sources match the accepted member
sources byte-for-byte. Worktrees and member artifacts were preserved; only
root copies, canonical audit imports and global registration lists were
changed by the coordinator.

Member `BACKGROUND.md` files record substantive immutable public-source
inspection at specific GitHub commits, complete source paths, exact
proof mechanisms, licenses and incompatible upstream toolchains. Public
implementations were not used as compiled dependencies, and no package or
other toolchain was installed.

The necessary commands were:

```bash
TMPDIR="$PWD/.scratch/tmp" python3 scripts/build_square_ice.py --incremental
python3 scripts/verify_square_ice_additions.py
```

Provenance: [wave46-sources-and-audits.sha256](verification/wave46-sources-and-audits.sha256).

The follow-up `smwsnbxjf` must not repackage these components. Its targets are
actual sharp cell moments, nonzero-stream `qjoin`, physical spectral windows,
continuous-time optional subordination, concrete frozen-domain
representatives, adaptive probability amplification, all three bracket error
terms and physical nonreversible response transfer. These, together with
complete `thm:main` and `qip`, remain unproved at this checkpoint.
