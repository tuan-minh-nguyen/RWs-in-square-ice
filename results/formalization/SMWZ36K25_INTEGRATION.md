# `smwz36k25`: evaluated residual defect and corrector consequences

## Results and proof boundary

Three independently reviewed packages are integrated. They supply five
source/client modules and three audits. The old conditional scalar residual
estimate is now evaluated for actual complete all-odd seed-saturated bands
with square symmetries, and the finite-cell `celener` estimate follows from
that same matched physical data. A separate exact seam/transverse
decomposition records every local contribution omitted by the residual bound.

For a complete all-odd `AEActualBandData B` on `D`, suppose `B` is
seed-saturated and that reflection, transposition and height reversal preserve
`D.π`. For any positive square size `N` and cell weight `ν`, with
$$s=\texttt{fairSbar},\qquad d=\texttt{fairDefect},$$
where $s$ is the inverse fair normalized flux trace and $d=2(ab-1)$, the
package proves for each native residual axis $i$ and every lattice point $x$:
$$\nu\int
  (\texttt{augmentedResidualZValue}\;B\;\ldots\;P_i\;i\;a\;x)^2
  \le \frac{sd}{2},\qquad P_i=(e_i,s e_i).$$
The integral uses the original square, actual band and joint datum, common
product law and uniform offsets. The notation above is only shorthand for the
literal theorem statement; it is not a replacement residual or an unstructured
whole-lattice sum. There is also the unweighted nonnegativity and the weighted
nonnegative/upper-bound sandwich.

These remain fixed-cell identities and inequalities. There is no numerical
$d$, no $d\to0$ or scale-uniform residual summability statement, no
changing-cell contraction, no E1/plane-law realization and no physical
small-mass response. The exact matched normalized flux trace is not
identified with the spectral variance. `qip`, `MainMomentStatement` and
`thm:main` remain unproved.

## The evaluation discharges the former premise

`AEChangingCellResidualDirectDefectScalar` previously required an exact
phase-averaged response $2s+sd/2$ as an input. The new proof applies
`fairLocalEnergy_pair_axis_fairSbar` from the actual matched normalized-cell
package to discharge it. The proof then independently checks the native unit
axis norm and invokes the existing direct residual theorem, without changing
the residual object or adding a replacement `celiso` evaluation premise.
The explicit $-2\langle p,q\rangle$ cancellation is retained, not hidden in
a coarse 64-fold cap.

The common $N=2$, unit-weight augmented-model client includes a nonempty
`OddFaceIndex`, the genuine all-odd AE finite-component witness, seed
saturation, positive matched fair local energy, nonnegative defect and both
residual bounds. It does not prove strict positivity of residual or defect.

## Exact fair `celener` corrector estimate

The new `integral_augmentedPhaseCellObservable_eq_phase_integral` applies
Fubini to the genuine augmented origin-cell observable. In particular,
`integral_augmentedPhaseCellCoarse_eq_fairCentreResponse` identifies the
common-law coarse quadratic with actual fair centre response. Consequently
the matched local-energy evaluation supplies exactly the cell input required
by the deterministic corrector dictionary.

`abs_fairCellGradientMoment_sub_celiso_le` proves, for each native axis:
$$\left|\nu\,\texttt{cellGradientMoment}(P_i)-(s-\nu)\right|
  \le s\sqrt d.$$
The gradient is that of the literal zero-boundary Dirichlet potential. The
original `datumConstant` and the vanishing mean-gradient remain in force.
The underlying map is the actual `augmentedPhaseJointCellDataMap` over
`(law D).prod(offsetLaw U)`, not a guessed `FiniteRangeFaceField`, a scalar
substitute or an alternative boundary convention.

The numerical condition **$d\le1$ is explicit and remains unproved for a
general cell or for the augmented client**. The client states the estimate as
an implication under $d\le1$, with independent strictly positive matched fair
local energy. Positive matched energy does not imply small $d$. No arbitrary
mass or spectral-scale replacement is allowed here.

## Exact seam and complementary-direction decomposition

`AESaturatedFairResidualSemantics` keeps every local term. Write $R_i$ for the
actual residual-square integral, $S_i$ for the seam mismatch and $T_i$ for the
complementary-direction energy. Then both axes satisfy
$$\nu(R_i+S_i+T_i)=\frac{sd}{2}.$$

The seam terms vanish away from their corresponding cell seams. On a seam,
they are one quarter of the squared difference between current and predecessor
cells' actual $F-R$ boundary components, using the original half-weight edge
construction. Horizontal omission uses normalized vertical energy and vertical
omission uses normalized horizontal energy. All direction choices, boundary
weights, offsets, current datum and common laws match the original residual
modules. Integrability and area normalization are proved rather than assumed.

The consequences `fairDefect_pos_of_residual_integral_pos_zero` and
`fairDefect_pos_of_residual_integral_pos_one` prove only this conditional
strictness criterion: a **strictly positive native residual integral** on one
matched axis forces $d>0$. They do **not** construct such a positive example.
The initial proposal for a strict positive-defect/nonzero-residual
counterexample is not proved, and the retained report states that explicitly.
Likewise, positive local $F+R$ energy must not be confused with positive
residual or with zero defect.

## Verification and integration

The coordinator reran all three reproduction scripts successfully. They
produced **6 + 8 + 23 = 37** full declaration checks and permitted axiom
reports. All use only `propext`, `Classical.choice` and `Quot.sound`; no
`choice` alias, `sorryAx`, custom axiom or prohibited declaration is present.
Complete-root aggregate recompiles and the strict source/axiom scans passed.

For `celener`, the original compiled package printed unqualified `choice`
instead of `Classical.choice`. That version was not accepted. Removing the two
redundant `open Classical` directives in an independent canonical overlay,
without changing statements, produced all eight permitted reports. The
full-root aggregate also passed. This packaging correction is retained in the
root. The other modules keep their reviewed proof content.

Canonical integration separated library code from audit-only root imports.
The semantic member's `import SquareIce` was replaced by explicit prerequisite
modules, preventing a root dependency cycle without changing declarations.
The `celener` audit imports the client; its library client imports the main
module. Audit reconstruction restores both the initial local-instance and the
final client `#print axioms` commands, then verifies 6, 8 and 23 reports
respectively. The earlier member/import split failures remain scratch-only
and are not passing artifacts.

The subsequent dependency-aware build reports **1348 modules**, with
**1347 cached modules** and the root aggregate compiled. The five new
sources were separately compiled in the preceding focused canonical integration
build; the final build trusted those verified cached artifacts, exactly as for
other cached modules. This is a cache-assisted build, not from-empty. The
subsequent **871 fresh audits** scanned **1348 sources** and
reported **22338 permitted axiom groups** and **348
axiom-free declarations. Build/audit elapsed time was **1107 seconds**.
The widened forbidden scan passed. Frozen pre/post input fingerprints are
identical: `0ef45b350508565d7c9f211001535d22ac5da6d2e98b792fbfbfd02ce6b8f05d`.

See `BUILD_1348_dependency_aware.log`, `verification/run-1348.log`,
`verification/final-1348-gate.json` and
`verification/source-1348-scan.txt`. The unrelated changed
`IntegratedAudit.log` is retained separately and is not in the manifest or
staging list. Member directories, failed wrappers and unrelated historic logs
are not committed wholesale.

## Remaining mathematical work

The fixed-cell bounds are now available, but they do not supply uniform
smallness in scale or a matched spectral variance identity. The next work is
actual phase-joint potential/primal/current massive-cell statistics with their
proper measure and data-map dictionaries. The independent $L^4$, `hN4`, `hN2`
and omitted-stream estimates remain separate analytic inputs, as are the
changing-cutoff contraction, source/physical response and all quenched process
constructions.
