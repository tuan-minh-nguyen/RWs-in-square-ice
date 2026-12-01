# O2: actual qfb finite-skeleton maximal \(L^2\) bracket comparison

## Checked results

The package proves the missing finite-skeleton Doob step on the actual forward
and adjoint completed-arrival processes.  It does **not** relabel a terminal
moment identity, repeat the power-mean \(L^8\to L^2\) argument, or assert full
`qcur`.

### Real discrete maximal inequality

For a real martingale \(M\) on a finite measure space, with a proved
`MemLp (M k) 2 μ` for every \(k\),
`integral_sq_partialSups_norm_le_four_of_martingale` gives

\[
 \int \Bigl(\partial{\mathrm{Sups}}_{0\le k\le N}|M_k|\Bigr)^2\,d\mu
 \le 4\int M_N^2\,d\mu .
\]

Its proof is independent of the accepted summation-by-parts development
helper.  First, conditional Jensen proves that \(|M|\) is a nonnegative
submartingale.  Mathlib's `maximal_ineq` is then integrated against the
positive-time layer-cake formula.  The weighted measure
\(\nu=\mu.\mathrm{withDensity}(\operatorname{ofReal}|M_N|)\)
converts the weighted tail integral exactly to \(\int |M_N|M^*\).  Cauchy–Schwarz
and cancellation of a nonnegative terminal-maximum second moment yield the
constant four.  The zero-moment branch is handled separately.  No external
proof code is used.

### Actual forward qfb process and its bracket

The accepted `martingale_qfbRawCompletedProcess` and
`martingale_qfbCompensatedSquare` apply to the original augmented skeleton,
independent clock gaps, and history-dependent outgoing choices.  The new
`integral_qfbRawCompletedProcess_sq_eq_cumulativeBracket` integrates the
compensated-square martingale and proves the finite-index identity

\[
 \mathbb E[(F_N)^2]=\mathbb E[Q_N^F],
 \qquad Q_N^F:=\texttt{qfbCumulativeBracket}\;N .
\]

Consequently
`integral_sq_partialSups_qfbRawCompletedProcess_le_four_bracket` proves

\[
 \mathbb E\Bigl[\max_{0\le k\le N}|F_k|^2\Bigr]
 \le4\,\mathbb E[Q_N^F].
\]

The bounded-current premise is exactly the accepted one,
\(\forall i\,a,\ \|V_i(a)\|\le B\).  It is used only to prove the existing
square-integrability/martingale inputs, not inserted into the conclusion.

There is also a genuine arbitrary-stopping-time version,
`integral_sq_partialSups_qfbStoppedRawProcess_le_four_stoppedBracket`:

\[
 \mathbb E\Bigl[\max_{0\le k\le N}|F_{\tau\wedge k}|^2\Bigr]
 \le4\,\mathbb E[Q_{\tau\wedge N}^F].
\]

It uses the accepted stopped martingale and finite truncated stopped
second-moment identity.  Since \(N\) is finite, no additional finite-tail or
unbounded optional-sampling premise is present.

### Actual adjoint backward process and its newly constructed bracket

For the backward process the package constructs
`qfbBackwardCompletedBracketDensity` and
`qfbBackwardCumulativeBracket` on the actual adjoint clock/choice space.
The zero density is the initial unconditional energy; the \((k+1)\)-density is
the literal `qfbBackwardBracketDensity` at the augmented prefix state, divided
by two.  The initial energy is separately identified with half the initial
backward bracket density using the initial adjoint holding/choice law.

Nonnegativity and integrability are proved.  More importantly,
`condExp_qfbBackwardRawProcess_sq_succ` expands the square of the next raw
process.  Adaptedness and `condExp_qfbBackwardRawInnovation_succ` kill the
cross term, while the accepted `condExp_qfbBackwardRawInnovation_sq_succ`
contributes exactly one new backward bracket increment.  Induction therefore
gives the new unconditional identity

\[
 \mathbb E[(B_N)^2]=\mathbb E[Q_N^B].
\]

The result `integral_sq_partialSups_qfbBackwardRawProcess_le_four_bracket`
then proves, on the literal `qfbAdjointClockSkeletonLaw`,

\[
 \mathbb E\Bigl[\max_{0\le k\le N}|B_k|^2\Bigr]
 \le4\,\mathbb E[Q_N^B].
\]

Here measurability of every current component and the accepted absolute-value
bound \(\forall i\,a,\ |V_i(a)|\le K\) are retained.  No stationarity or
measure-reversal premise is needed for this quenched adjoint-skeleton estimate.

### Literal tiled-current clients

`O2ActualBracketMaximalClient` applies both bounds to the unchanged
`tiledArrowWeightedOriginCurrent G U ν hν P`.  The accepted current bound and
measurability theorem discharge all boundedness/measurability premises inside
the proofs.  The client statements contain no bounded-current hypothesis and
retain arbitrary finite \(N\), coefficient \(4\), and the literal forward and
backward bracket sums.

## Exact remaining gap to whole-horizon `qcur`

The new suprema are over natural completed-arrival indices, not over
\(t\in[0,T]\).  In particular, the deterministic-time forward residual contains
an additional straddling/unfinished drift, and the continuous-time reversed
residual requires the actual reversal realization and filtration.  These
objects have not been turned into whole-real-time maximal processes here.
Thus the package is a finite-skeleton/stopping-time comparison, not a
continuous-time Doob theorem, not a straddle-maximum estimate, and not full
`qcur`, `qip`, `MainMomentStatement`, or `thm:main`.

The occupation link needed after that remaining step is explicit.  Put

\[
 S(V):=\int \texttt{qfbCurrentSquaredNorm}(V,a)\,d(\texttt{jointLaw}D U).
\]

The accepted `re_tiledAnnealedOccupation_qfbForwardBracket_le` and its backward
counterpart give, for \(T\ge0\),

\[
 Q_F(T)\le 2T S(V),\qquad Q_B(T)\le2T S(V).
\]

If genuine whole-real-time residual maxima are subsequently shown to be at
most \(4Q_F(T)\) and \(4Q_B(T)\), respectively, then each separate bound is at
most \(8T S(V)\).  With \((F_t+B_t)^2\le2\sup|F|^2+2\sup|B|^2\), their
combined residual-current bound is at most \(32T S(V)\).  The accepted terminal
`integral_tiledDivergenceCurrent_sq_le_eight_backwardExact` already gives the
separate fixed-terminal estimate \(8T S(V)\); the present work does not confuse
that terminal theorem with the whole-time maximal estimate still missing.

## Validation

Run `./reproduce.sh` from `.ultramath/smx50l5q4/m1/`.

The script pins accepted commit
`eab1ec58986e19087f5f937598d69a1c69001ac3`, reports Lean 4.33.1,
builds only the new source/client/audit with `-DwarningAsError=true`, and uses a
fresh private **regular-copy** dependency overlay.  The accepted cache itself is
not on `LEAN_PATH`.  Every one of the 1,842 accepted dependency OLEans is checked
to be a regular file and byte-identical to the accepted input.  Fresh SHA-256
manifests cover 3,684 accepted Lean sources/OLEans before and after; accepted
status and all private source hashes also compare equal.  The pre-existing
accepted status `M scripts/verify_square_ice_additions_batched.py` is unchanged.

The dynamic audit processes 33 source module-index entries (27 public/generated
and 6 private) and both client declarations individually with full-@ signatures
and `collectAxioms`.  Explicit `#print axioms` commands cover all 20 named
source/client declarations.  Only `propext`, `Classical.choice`, and
`Quot.sound` occur.  Comment/string-stripped scans pass for `sorry`, `admit`,
custom `axiom`, `native_decide`, `unsafe`, `opaque`, `constant`, `proof_wanted`,
and linter suppression.  Logs and manifests are under `results/reproduction/`.

## Provenance and boundaries

Mathematical proof code is native to this package and the pinned SquareIce base.
Base: `https://github.com/tuan-minh-nguyen/RWs-in-square-ice.git`, branch
`o3-formalisation-repairs`, commit
`eab1ec58986e19087f5f937598d69a1c69001ac3`, with repository `LICENSE`
(Apache 2.0).  Principal dependency paths are
`SquareIce/Probability/TiledCorrectorForwardCompletedBracket.lean` and
`SquareIce/Probability/TiledCorrectorBackwardTrajectory.lean`.  No external
proof code is required or used.

The coordinator-reported prelaunch GitHub main is
`40e4e3e0a4864861c85c0e4225175f1f7300ded0`.  This member has no `github_fetch`;
a regular/submission/integration coordinator fetch was requested on the board,
and no remote freshness is inferred from local HEAD.

No root/canonical installation, full-tree build, full-registry run, registry
edit, Git modification, or work on O1/O3/O4–O6 was performed.  No full O2,
continuous-time `qcur`, `qip`, `MainMomentStatement`, or `thm:main` claim is
made.
