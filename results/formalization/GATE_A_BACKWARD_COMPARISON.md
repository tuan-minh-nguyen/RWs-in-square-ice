# Literal fixed-time backward residual/bracket comparison

## Established declarations

For arbitrary `D : StationaryModel`, rectangle `U`, jointly measurable current
components `V`, uniform current and backward-bracket-density bounds, arbitrary
`start`, and every `T ≥ 0`,
`integral_qfbBackwardResidual_sq_eq_annealedOccupation` proves the **exact
second-moment equality**

$$\int (qfbBackwardResidual)^2 =
  \operatorname{Re}(tiledAnnealedOccupation(qfbBackwardBracketDensity)).$$

The literal tiled specialization
`integral_qfbBackwardResidual_sq_tiled_eq_annealedOccupation`
constructs those bounds from the existing deterministic current/bracket estimates
and adds no backward-comparison hypothesis. Its terminal consequences are:

- `integral_tiledDivergenceCurrent_sq_le_eight_backwardExact`, with coefficient
  `8 * T` against the actual annealed current squared norm;
- `dyadic_tiledDivergenceCurrent_hcur_coordinateDatum_backwardExact`, preserving
  arbitrary `start`, every `2^n*m` horizon, every square `N n`, the coordinate
  datum, and the exact factor
  `400 * (2^n*m) * (N n)^2 * sCell n^8`.

These declarations are in
`SquareIce/Probability/TiledCorrectorBackwardGlobalAssembly.lean`.

## What is actually proved at the measure level

The clock-prefix and realized-clock reversal modules establish the restricted
exponential-prefix product law, including both clipped endpoints. Finite choice
and finite state paths are retained throughout; state-only reversal alone would
lose distinct choices in a periodic environment.

The actual adjoint law is constructed from its explicit outgoing adjoint rates
and history-dependent adjoint kernel. `TiledCorrectorBackwardResidualAdjoint`
shows, pointwise on a frozen environment, that ordinary forward choices in the
reversed environment give these adjoint choices. This does **not** assume
invariance of the initial environment law under arrow reversal.

`TiledCorrectorBackwardResidualAdjointMeasure` proves that the actual adjoint
finite clock/state/choice data have the exact restricted product law obtained by
reversal. Its singleton finite-history weights are obtained from the adjoint
skeleton's finite marginals. `TiledCorrectorBackwardResidualAnnealedMoment` uses
that disintegration to identify the full annealed labelled family with the
terminal-state finite marginals; `TiledCorrectorBackwardResidualGateA` thereby
transfers the positive-count residual squares and bracket occupations to actual
adjoint fibres. None of these is an assertion of the target second-moment law as
a new wrapper or hypothesis.

The zero-count stratum is handled independently: no-jump residual and bracket
observables are put in common relative-zero coordinates, and only
`measurePreserving_jointTranslate` identifies their annealed integrals. No
zero-count residual-square/bracket equality is asserted.

Both observables are then split into a zero-count term and all positive-count
terms, and reunited before using the adjoint fixed-time global optional-stopping
identity. No generally false count-stratum second-moment/bracket cancellation is
used. The nonnegative `ENNReal.ofReal` conversions are justified by the proved
residual-square and bracket-occupation integrability and nonnegativity, yielding
real fixed-time and annealed equality.

## Integration and reproduction

The 24 production modules consist of:

- `FixedTimeClockReversal`, `RealizedClockFixedTimeReversal` and the eight forward
  residual-integrability/correction/completed-bracket/annealed/hcur modules;
- the adjoint kernel, completed process and trajectory modules, finite state/choice
  reversal, fixed-time path, and both real-time reversal modules;
- the adjoint residual and finite-prefix moment modules;
- the three actual adjoint projection modules;
- `TiledCorrectorBackwardZeroCountAssembly` and
  `TiledCorrectorBackwardGlobalAssembly`.

The 11 registered audit files cover **520 declarations**: **518 permitted
nonempty axiom groups and 2 axiom-free reports**. Every declaration has a full-`@`
signature with full names, universes and explicit binders, and an individual axiom
report. The ten private clock declarations are included through the existing
private-name elaboration audit. Only `propext`, `Classical.choice`, and
`Quot.sound` occur. Sources and audits were compiled with warnings fatal and
scanned after comment/string stripping.

Three independently written implementations in `smx1340ir` were read and replayed
before acceptance. The canonical installation uses m2's zero/global assembly and
the common projection exactly once; m1 and m3 remain independent proof/audit
cross-checks, rather than duplicate final comparison modules.

The zero-time theorem `qfbBackwardResidual_zero` independently occurs in the
fixed-time-path and real-time sources, which compile separately. The canonical
real-time duplicate is named `qfbBackwardResidual_zero_of_realizedClock` to make
their joint import legal. Its statement and proof are unchanged; the fixed-time
public name remains `qfbBackwardResidual_zero`. The four pre-existing residual
integrability compatibility aliases were preserved byte-for-byte.

## Completed root gate

The dependency-aware incremental build and serial registry passed **1650
modules and 1037 audits**, with **26980 permitted
nonempty axiom groups and 376 axiom-free reports**,
in **2877 seconds** (cache-assisted, not from
empty). The complete frozen digest is
`b6e25182e013920c4cbd8992940b0d1fa5e3500a641f997ba522786f9c8714e0`. Build time: 0 s;
registry time: 2876 s.

- `BUILD_1650_dependency_aware.log`: `49880f5f5f21188b1367dafbf9477fc0485eda626d8cfb24189724d313169687`;
- `verification/run-1650.log`: `36aef8ef653f5a27a8e1e842b2c6d5b75933874ab3fcd4b39171eec58bbcff1b`;
- exact machine totals: `verification/final-1650-gate.json`;
- production forbidden-construct scan: `verification/source-1650-scan.txt`.

The replay and publication assets are recorded in `GATE_A_BACKWARD_COMPARISON.sha256`.

## Explicit boundary

This is a fixed-time backward residual/bracket comparison and the listed terminal
and changing-square hcur estimates. It does **not** establish general real-time
optional sampling, backward Doob supremum bounds, full `qcur`, deterministic
normalized bracket limits, tightness, `qip`, `MainMomentStatement`, `thm:main`,
or `SmallMassMassiveResponseLogBounds`. It does not construct the coherent
crossing/radius/cell realization, its actual source statistics, or a genuine
four-entry physical occupation-mean limit. The remaining small-mass response,
geometric realization, normalized-process, and QIP gates are separate obligations.

The stale open-comparison handoff entry is superseded by the declarations above,
not by a renaming of the forward result or by any new equality hypothesis.
