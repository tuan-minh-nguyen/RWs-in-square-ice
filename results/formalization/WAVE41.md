# Wave 41: finite-p action bounds and genuine L2 multiplier assembly

Baseline: [WAVE40](WAVE40.md), with **438 sources and 250 passed audits**.
This wave integrates all eight independently accepted `smwrqi63q` directions,
plus the audit/source dependencies they require that were not already present.
It adds **21 sources and 14 audit files**, yielding **459 sources and 264 audits**.
These are bounded verified components, not a completed `thm:main`, `celall`,
`celiso`, or `qip`.

## Analytic results

* `MassiveB1A2UntruncatedLp` proves the actual untruncated phase B1A2 bound
  for every finite 1<p<∞ at the explicit three-branch raw strong constants.
  The old cutoff Young/complementary-l1-tail argument is used genuinely: no
  mass-dependent surrogate constant survives the limit.
* `MassiveB2A1UntruncatedLp` proves the same finite-p result for the literal
  B2A1 smooth lattice kernel, preserving its negative coordinate swap without
  assuming that the supplied stationary law is swap invariant.
* Four finite-p budget/transference/row/vector modules prove a kernel-generic
  exact raw-to-phase bound and the true finite-p `PiLp` coefficient budget.
  All four B1A1/B2A2 rows and both complete corrector vectors, including
  continuous operator forms, therefore have actual bounds at every fixed
  positive mass. The B1A1/B2A2 constants remain the explicit 64/μ interpolation
  constants. This is NOT the mass-uniform eq:mul1 theorem.
* `StreamGradientPhaseCorrectorL2` and the other two B1A2/B2A1 phase modules
  establish the four remaining untruncated phase rows at 2*faceScale.
  `StreamGradientB1A1B2A2PhaseL2` supplies the constant-one rows.
  `MassiveCorrectorL2EnergyBudget`, `StreamGradientEqMul1L2Assembly`, and
  `StreamGradientEqMul1L2` assemble the complete genuine L2 whole-face bounds,
  with both budget sums equal to 10 times faceScale²=5, hence norm ≤√5.
  The independent resolvent-energy argument gives scalar and operator bounds
  `√μ * ‖u_i‖≤4‖ψ‖`, hence `‖u_i‖≤4 μ^(-1/2)‖ψ‖` in L2.
* `StreamGradientEqMul3` commutes the literal translations with the gradient
  convolutions and applies mul1 to each translated difference. It proves both
  actual four-direction L2 mul3 estimates with constant √5, using exactly the
  paper's nearest-neighbour input seminorm, not an entry-sum or cutoff device.

## Probability and cell-law results

* `ZeroWindingDihedralInvariance` closes the zero-winding sector under
  transposition (it exchanges the two winding equations), transports it to the
  periodic lift and weak cluster, and realizes a stationary model with global
  arrow reversal and coordinate transposition invariance. It also establishes
  the finite/full-plane horizontal and vertical squared normalized-height
  gradient identities. This is not Gibbs uniqueness or cell scalarity.
* `DihedralCellAveraging` adds exact transposition preservation to a retained
  eight-pushforward ensemble and obtains scalar pp/qq response blocks after
  the full response/offset average. `OriginalCellLawObstruction` proves that
  this augmentation is genuinely different: at the explicit witness the
  original finite-orbit law has mass zero, the transposed law has mass at least
  1/16 and the dihedral law at least 1/128. Thus the original model is NOT
  transpose invariant, and its original anisotropic cell cannot be silently
  identified with the averaged scalar block.
* `GenuineStoppingExploration` gives a nonconstant stopped compatibility rule
  and exact preservation of the genuine full and conditional diamond laws.
  `NestedConeScale` constructs a successful conditional event with full-plane
  unit-step height witnesses and true essential transitions [diamond 4,
  diamond 2,{0}]. Its observation loses zero, its actual parent-to-middle loss
  is one with probability one, and its singleton continuation loses zero.
  No outermost-selection theorem, general recurrence or exponential loss is
  claimed.
* `WiredEventualArmLimit` fixes the radius and allows the arm estimate only
  eventually in the volume index. The genuinely open full-radius analogue
  then passes to weak cluster points. It gives the exact 2*(32/L)^β wrapper
  and component-finiteness from vanishing eventually-index bounds. This does
  not manufacture the missing arm-rate, Gibbs law, or convergence witness.
* `FullPlaneFourthJumpMoments` proves the original fourth-jump energy of the
  actual nearest-neighbour skeleton is exactly the Poisson clock count;
  quenched and annealed means are 2*timeCut(t). Measurable scale-dependent
  correctors give genuine corrected-jump fourth-moment reductions with
  coefficient eight. The remaining normalized quenched corrector fourth-jump
  premise stays explicit: there is no invented cell corrector or FCLT claim.

## Verification and remaining gaps

`BUILD_459.log` reports all **459 local SquareIce/Carleson/JordanPick modules**
built successfully. `verification/run-459.log` reports **264 audits and 459
scanned sources**, with only `propext`, `Classical.choice`, and `Quot.sound`
in audited declarations. The placeholder and unsafe-declaration scans passed.
One audit failure was diagnostic only: `pp.universes` caused standard axioms to
print as `Classical.choice.{u}` and `Quot.sound.{u}`. The parser now removes
only that explicit suffix before applying the same whitelist; the failed log
is preserved as `run-459-universe-parser-failure.log`.

Still open: a mass-independent B1A1/B2A2 endpoint and mass-uniform general-p
multipliers, genuine DKKLM/Gibbs large-scale and cell-law inputs, radius decay,
outermost recursive coupling, the actual fourth-jump corrector and its bracket
estimate, the martingale/path-space assembly, and full `thm:main` and `qip`.
A solved member direction, unit example or conditional reduction is never a
substitute for those remaining dependencies.
