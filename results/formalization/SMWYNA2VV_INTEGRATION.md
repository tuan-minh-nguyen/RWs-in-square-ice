# `smwyna2vv`: direct phase increments, residual area gluing and natural grids

## Checked integration checkpoint

The cache-assisted dependency-aware build and full **855-audit** registry gate
passed for **1,315 local modules**, including the fourteen modules in
`PicksTheorem/`. The log reports **22,116 permitted axiom groups** and **348
axiom-free declarations**. Only `propext`, `Classical.choice` and `Quot.sound`
occur in audited declarations. The full source scan found no placeholders,
forbidden declarations or `native_decide`. The final root build reports
`Built 1315 local SquareIce/Carleson/PicksTheorem modules`; there are no
`error:` diagnostics or `declaration uses 'sorry'` sentinels.

The earlier broad dependency rebuild reported 284 style/deprecation/
unused-tactic warnings in older modules. A subsequent publication-time
recheck elaborated no changed module: all 1,315 were cache-eligible, so its
log does not re-emit those warnings. The current `BUILD_1315_dependency_aware.log`
is that **cache-assisted recheck**, not a warning-free broad rebuild; its
predecessor was replaced when the gate was repeated. This run also has no
`error:` or `declaration uses 'sorry'` diagnostics. The full fresh registered-
audit record is `verification/run-1315.log`.

Seven new source/client modules and three audit files are integrated. Their
full-signature and axiom reports contain 47, 33 and 6 declarations, respectively.
Direct and complete-root outputs agree for each accepted package. All accepted
submissions were read and independently replayed. One further member ended
without registering a direction or submitting a solution: no mathematical
refutation is inferred from that early unsuccessful run, and it is not an
additional accepted result.

These are local checked mechanisms, not proofs of `qip`, full O1,
`MainMomentStatement` or `thm:main`.

## Exact distinction between direct and old scalar coefficients

`SquareIce/InfiniteVolume/NativeCumulativePhaseOddRecovery[Client/BalancedClient].lean`;
`NativeCumulativePhaseOddRecoveryAudit.lean` (47 declarations).

`phaseZeroIncrementFace D F x` is the genuine bounded stationary observable
$F_0(x)-F_0(0)$, with bound `2 * F.bound` and no scalar covariance or
finite-range promoter. Direct south, west and diagonal faces subtract it from
the literal full-height increment. For every cutoff, their complex forms are
the original `phaseOmittedIncrement F x (ω,0)`, which specialize to original
unphased cumulative endpoint increments without requiring such a promoter.

There is an exact mean/odd-channel decomposition. The direct phase-zero face is
the fully covariant **mean** face plus `phaseOddResidualFace`, namely
$-(O(x)-O(0))$. The origin term and its parity signs are retained. The odd
residual itself satisfies $L^2$ and $L^4$ contraction against the full augmented
increment; its half difference is not treated as zero. This finite bound does
not imply that the residual tends to zero along the scale sequence.

For each direct face, the inherited scalar-sector comparison gives
$$\|\chi\|_2^2\le2\|v_{\rm phase}\|_2^2,
 \qquad \|\chi\|_4^4\le2\|v_{\rm phase}\|_4^4.$$
Thus the norm factors are $\sqrt2$ and $2$, respectively. Define the separate
observables `phaseZeroDirectN2xi` and `phaseZeroDirectN4` from these direct
faces, preserving $\lvert p_0+p_1\rvert$ on south+west and
$\lvert p_0-p_1\rvert$ on the diagonal. They obey

$$\mathrm{directN2xi}\le\sqrt2\,\mathrm{phaseCelmass2N2xi},
 \qquad \mathrm{directN4}\le2\,\mathrm{phaseCelmass2N4}.$$

Consequently the squared common-cutoff budgets incur precisely factors two and
four, giving `320F` and `4 * phaseNativeFourthBudgetConstant` for the direct
amplitudes rather than the earlier `160F` budget for the mean. The supplied
`BalancedPlaneLimit`, actual radius/circuit interface, `18 < E.beta`, unit
vector and scale hypotheses all remain explicit and are not constructed here.

When an actual `PhaseZeroScalarFaceAgreement` exists, the three new direct
faces recover the legacy omitted faces in every finite $L^p$. Without it, they
are not asserted to be omitted faces of a stationary stream or identical to
legacy `celmass2N2xi/celmass2N4`. A direct-increment operator/covariance
bridge or a vanishing odd residual is still required for the old response.

The nonzero client uses the reviewed canonical two-phase extension of the
finite normalized band, not the all-seed cumulative field. It proves the exact
normalized value `-1` at sample `(3,1)`, proves a nonzero residual at twice
`phaseOneAnchor` on the positive atom `(0,1)`, and retains the empty old
scalar-agreement interface. It is a genuine obstruction witness to treating
the odd residual as zero, not an intended plane law.

## Real two-cell residual gluing with the phase retained

`SquareIce/Components/AEChangingCellResidualAreaGluing[Client].lean`;
`AEChangingCellResidualAreaGluingAudit.lean` (33 declarations).

The joint phase/offset cell-data maps are finite range. Seed saturation and
`augTranslate` give exact cell covariance by subtracting the offset cast while
retaining `phaseIncrement z`. This avoids the false assertion that a fixed
phase is stationary under odd cell-anchor translations.

Horizontal and vertical incidence formulas retain selected and predecessor
cells, top/right weights and seam indicators. Both two-cell residual-square
bounds integrate to area-weighted expectations of the physical local
`localDifference`. Using the exact `tiledResidualZData_eq_gluedCellData`
identification proves that the left side is still the literal physical residual
including unspecified currents. Its square is proved with a measured finite-
range representative, not by replacing it with a simpler stream.

The main theorem is `augmentedResidualZ_sq_le_phaseOrbitMean`. For every
seed-saturated actual band, every axis, every datum and each lattice point,
provided `(16 : ENNReal)⁻¹ • D.π ≤ η`, it proves
$$\nu\int z_R^2 \le
 64\int_{\rm phase}O_\eta-2\langle p,q\rangle.
$$
The one-cell dictionary is applied at each phase. Fubini then gives the
fair-phase local difference, and the datum subtraction occurs exactly once
after phase averaging. There is no `celiso`, finite whole-lattice finite-range
field, hN2/hN4/hU4, or fixed-phase stationarity hypothesis.

The actual dyadic two-by-two unit client has strict coercive energy for its
nonzero unit datum and satisfies the measure inclusion directly using
$16^{-1}\le1$. It retains the supplied per-odd-seed finite-component premise.
It does **not** prove positivity of $z_R^2$, growing-cell statistics, full `celiso`
or a small-mass response. Nor does it show omitted-current/scale statistics.

## Exact continuous-natural-time grid on the diagonal-arrow segment

`SquareIce/Probability/DiagonalArrowNormalizedGrid[Client].lean`;
`DiagonalArrowNormalizedGridAudit.lean` (six declarations).

On the nonconstant diagonal-arrow environment,
`continuousWindowGridCovariation_diagonalEnvironment` gives, for every
$i,j,s,\delta,n$,
$$A_{i,j}(s,\delta,n)=L_{i,j}(q_n)-L_{i,j}(s)
$$
almost everywhere, where $L$ is the deterministic linear covariation and
$q_n=s+n\delta$. This uses the genuine continuous-time Doob grid, not a
substitute quadratic variation.

The proof starts from the existing all-count step. The all-time evaluation
identity of occupation makes each physical occupation increment almost surely a
constant difference. `condExp_congr_ae` and `condExp_const` then evaluate that
increment. Induction gives the grid formula; no prefix reconstruction or null
visibility is required. Inverse-square normalization and a common event for
all indices and all ordered coordinates follow.

For $T\ne0$ and $n\delta=s$, the accelerated terminal diagonal is exactly $s$
almost surely, without usable mesh error. The off-diagonal terminal is zero for
every $T$. The concrete `T=2`, four-block client proves the normalized diagonal
one and cross zero on a common full-measure event.

This is a qbrsum-shaped finite-grid intermediate result only. It does not prove
continuous-time uniform/summable `qbrsum`, a Whitt covariation condition,
jump/tightness/localization, terminal UI/FCLT/J1, or any intended E1/QIP/moment
theorem. The exact formula does not identify a variance normalization on the
intended Gibbs model or a changing-cell bracket.

## Picks theorem and licence consolidation

The fourteen geometry modules now live under the top-level `PicksTheorem/`.
The old `JordanPick/PicksTheorem` directory and its parent are absent. The module
and library prefix is correspondingly `PicksTheorem`, with the sole project
consumer now importing `PicksTheorem.Pick`. The upstream repo, immutable commit,
proof statements and geometric results are not changed by the packaging.

Both original licence files are preserved at
`PicksTheorem/JORDAN_PICK_LICENSE` and `PicksTheorem/JORDAN_PICK_NOTICE`.
The notice records source paths, pinned upstream revision and the namespace
packaging change. README's source guide now lists `PicksTheorem/` and links to
both notice and licence. `UPSTREAM.md` and `THIRD_PARTY_NOTICES.md` retain
attribution; no third-party content or attribution was deleted as obsolete.

The first relocation attempt was stopped by the one-hour foreground limit while
more than 930 modules were being re-elaborated because a dependency changed.
That log was preserved, then the resumed gate used the dependency cache and
finished both root compilation and all 855 audits. A resumed total of 2,330s
was measured: 1,265s for the build and 1,065s for the audit stage with
`--jobs 2`.

## What remains open

The direct N2/N4 constructions are not replacements for old covariance-aware
coefficients. The two-cell/tiled residual supports but does not finish a
changing-cell `celiso` induction or the physical response. The diagonal-arrow
grid is not global tightness. Genuine E1/statistical model realization,
large-volume convergence, separation coupling, full resolvent response,
changing-cell scale recursions, finite-time natural bracket convergence,
continuous-time jump and drift errors, spatial corrector removal and terminal
UI/covariance remain separate obligations. The second-moment target in time is
as before unchanged as a mathematical goal.
