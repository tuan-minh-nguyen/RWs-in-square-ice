# Wave 97: trace control, changing-cell bridges and sign/projection laws

**Verified scope.** Swarm `smwx0j8qy`, Lean 4.33.1 and pinned
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, developed from commit
`e0d4f459b7b3b514f9b3f06d26d9164d91f429f4`. Six bounded submissions are
accepted: H, C, D, B, F and E. Directions G and A ended abandoned; their useful
artifacts were completed and reviewed separately by the coordinator and are
**not** board acceptances. Literal `qip`, conditional QIP, `thm:main` and
`MainMomentStatement` remain unproved. The solved board is not a proof of the
paper.

The complete final gate passed at **1005 modules / 707 audits / 934 aggregate
imports / 1,197 artifacts**, with **2,640 unique integrated probes**, **13,845
permitted axiom groups**, and **49 axiom-free declarations reported by the full
run**. The two newly axiom-free declarations are `FlatFamilyAt` and
`pairFlatSeeds`. All other new axiom reports use only `propext`,
`Classical.choice` and `Quot.sound`; no custom axiom or placeholder is present.

## Accepted H — diagonal terminal trace control (`d1/m8`)

`QuenchedJ1DiagonalTerminalFourth` and client provide six declarations. On the
literal `annealedTerminalCross`, with `Pij = X_i X_j`, Young gives
`2 X_i² X_j² ≤ X_i⁴ + X_j⁴`. Fixed-time integrability was already available,
so a scalar trace bound `A00 + A11 ≤ S` bounds every entry by the same `S`.
The existential converse supplies trace at most `2S`. At horizon one, AE
quenched J1 plus the trace bound therefore yields the literal
`NormalizedIdentityCovariance`; the same bound yields entrywise L1 uniform
integrability with fixed-time integrability kept separate.

This is an exact reduction to one diagonal trace estimate. That physical
estimate, quenched convergence, maximal-path/tightness, corrector removal,
QIP and an unconditional moment theorem remain open. The divergent raw-count
majorant was not used. The coordinator independently reran the reproducer:
919+2 aggregate imports, six direct and six matching aggregate reports.

## Accepted C — finite-range/bounded-covariant cell interfaces (`d2/m1`)

`BoundedCovariantFiniteRangeBridge` and client provide seventeen declarations.
For a `FiniteRangeFaceField G` with a pointwise uniform source bound, the
constructed bounded-covariant companion has exactly the same cell data and
`rfl`-identical fourth cell moments. Under all stated bounded-covariant
positive-mass/amplitude, square-cell radius-decay, growth and scale premises,
both scalar moment-ratio series are summable. Their sum is at most

`100 * Cscale * ((Cradius / radiusC^k) * (π²/6))`, for `k ≥ 2`.

The literal normalized dyadic family retains its all-seeds AE component-
finiteness premise. The original-height/source/radius/growth conditions and
inverse-mass amplitude are not discharged. Crucially, this new scalar series
is not the changing-process fourth-jump/qjump theorem: the vertical-fold
square-ice client proves `eastArrowStreamPerturbation` has no finite-range
whole-function representative at all. Finite range would force a common
positive vertical period, contradicting values `-1` at the fold and `+1` above
it. No small-ν, process-jump, tightness or QIP conclusion follows. The replay
passed seventeen direct and seventeen aggregate reports.

## Accepted D — arbitrary finite actual flat-family sign laws (`d6/m4`)

The three modules `FlatFamilyComponentSigns`, `FlatFamilyRemoteSigns` and
`FlatFamilySignsClient` provide 61 declarations. Periodized
`negateAtOfFlatStar` reversals act on actual singleton complementary
components, not auxiliary independent sign variables. Pairwise distinct
residues let a generic finite Boolean sign action produce exactly `2^|ι|`
physical fibres of equal cardinality. On any supplied both-zero-winding weak
cluster, every prescribed sign vector on the explicit flat-singleton sector
has `2^(-|ι|)` of the unsigned sector mass. Finite-height-local clopen
conditioning with seed avoidance carries the same factorization through the
cluster, and `hpos` gives a normalized conditional form.

This is a genuine joint law of physical odd spins. The eight-torus/three-centre
client is nonempty and realizes all eight sign vectors, including the
alternating client, with factor `1/8`; the Bool specialization recovers the old
`1/4` law. The new `FlatFamilyAt` and `pairFlatSeeds` declarations are
axiom-free. All 61 direct and 61 matching aggregate schemas/reports passed,
with unchanged baseline inventories.

The theorem is not the full selected-spin law on arbitrary/nested components,
an exterior DLR specification, complete remote sigma-field conditioning,
DKKLM/Gibbs identification, π=ν, mixing, or sector positivity/limiting density.
Simultaneous component finiteness, radius/arm tails and actual changing-cell
statistics remain outstanding.

## Accepted B — all-count mixed pre-stopping projection (`d3/m7`)

`CorrectedNaturalMixedPreStopping` and client provide twelve declarations.
The literal mixed current/unfinished correction is proved integrable at every
positive deterministic time. Conditional remaining-current bounds use the
actual residual exponential law, completed Hermitian density cap and exact
rate-two Poisson stratum masses; both self/cross unfinished products remain
integrable by L2/Hölder. Native stratum-past representations and all zero- and
positive-count conditional identities then give
`condExp_hermitianCurrentResidueCorrection_preStopping =ᵐ 0` on the real
quenched pre-stopping law. The ordinary tower property supplies the positive-
time joint-natural projection. Time zero is treated separately using the fixed
index-one compensated Hermitian product and holding defect.

The resulting fixed-time joint-natural Hermitian projections are AE zero at
every deterministic time and form a martingale. A nonzero off-diagonal
zero-corrector raw-walk client has first product `1/4`, so the proof did not
erase distinct-axis products. This is not pathwise correction vanishing or a
common all-time representative. Predictable covariation, optional-time/common
versions, normalized convergence, Whitt/FCLT, tightness and QIP remain open.
The independent replay passed twelve direct and twelve aggregate reports.

## Accepted F — sharp raw Wiener/approximation obstruction (`d4/m2`)

`SingularSheetRawWienerObstruction` and client provide 27 declarations.
Restricting a summable two-index kernel to its zero row preserves summability.
An isometric zero-row embedding and contractive projection identify the full
raw defect with the one-dimensional Wiener defect. Hence for every summable
kernel `K`,

`π ≤ ‖rawConvolutionOperator 2 K − rawSingularGlobalSheetOperator‖`.

No sequence of absolutely summable raw kernels converges to the genuine raw
singular sheet in counting-measure raw L² operator norm. The conjugated
rowwise Fourier bound supplies the reverse estimate, proving the raw singular
operator has norm exactly `π`; the zero approximant attains distance `π`.
The literal unscaled sharp-cutoff client is nonzero and nonconvergent, and a
norm-one unit row verifies that the row embedding/projection is not vacuous.
The coordinator replay passed 27 direct and 27 aggregate standard-axiom groups.

This is not a refutation of strong/pointwise approximation on restricted input
classes and says nothing about approximants outside the summable Wiener class.
No phase approximation, augmented CCW/Mikhlin, matrix `mul1`/`mul2`/`mul3`,
small-mass response or QIP claim follows.

## Accepted E — zero-mode-aware finite spectral comparison (`d8/m5`)

`PhysicalCutoffZeroMode` and client provide 23 declarations. For finite
nonnegative spectra, let `Z` be the mass at zero-gradient modes, `M` total
mass and `G` gradient mass. Degenerate modes contribute no energy or gradient,
so the native pointwise sandwich yields

`4(M-Z) - G/2 ≤ V ≤ 4(M-Z)`.

Consequently `|V - 4(M-Z)| ≤ G/2`, and an uncorrected lower estimate
`4M-δ ≤ V` forces `4Z ≤ δ`. Energy nonnegativity and the exact
`transverseEnergyAmplitude² = V` identity are proved without a no-atom
premise. The `qhcomp`-shaped corollary substitutes an explicit corrected-mass
identification with `manuscriptHeightEnergy` and an explicit `G ≤ 2K` bound,
preserving original-height factor two and floor-r geometry. The literal
two-mode client has `M=1`, `Z=1/4`, `V=G=3` and forces `δ ≥ 1` when `Z` is
omitted. The replay passed 23 direct and 23 aggregate reports.

No full-plane cutoff spectral measure is constructed, and the corrected-mass
and gradient assumptions remain hypotheses. Geometric `qhcomp`, the no-zero-
atom argument, DCHLRR/DKKLM identification, small-mass response and QIP remain
open.

## Late independently reviewed G — conditional occupation grid (`d7/m3`)

`CorrectedNaturalNormalizedGridPredictableOccupation` proves the earlier-past
conditional cancellation, the normalized natural-grid recurrence and full
sum in terms of conditional increments of physical occupation, and the first
block formula at time zero. The actual `R` reconstruction and `hnull`
visibility assumptions remain explicit. No common continuous representative,
raw increment, mesh limit or normalized covariation/FCLT claim is promoted.

The original abandoned file failed only at its final cast step. The coordinator
preserved the source and failed log, reproduced that failure in a private
baseline, and changed only the final tactic to unfold the local `O,P` aliases.
Four direct and four independent aggregate reports pass at 919+1 imports.
This artifact is not a G board acceptance.

## Late independently reviewed A — deterministic arbitrary strict prefix (`d5/m6`)

`CorrectedNaturalJointPrefixVisibility` gives seventeen audited declarations.
Countable rational samples recover successive arrivals and every gap. Adjacent
sample blocks recover each directed choice, with an explicit terminal sample
for arrivals at the horizon. On the exact good `a+1` count stratum, the global
measurable `jointPastObservation` equals `realTimePast a`, and restricted
quenched pushforward laws agree for every prefix length.

This is a real arbitrary-prefix extension but **only for the diagonal-arrow
observable on the deterministic `exitVisibilityDiagonalEnvironment`, hence
zero corrector**. It does not resolve the general nonzero-corrector interface,
one-axis AE reconstruction, null completion or all-time visibility.

The original 844-line member file had an unfinished jump-injectivity proof and
following failures. The coordinator reproduced them, corrected the sample
upper-endpoint inequality (`hl1.le.trans hnextt`), introduced private integer
jump-vector coordinates to avoid complex normalisation/timeouts, and explicitly
typed `sampleTime (none : SamplePoint s)`. Elaboration then completed without
raising heartbeats, in about nine seconds in the later replay. All public
statements are unchanged; 17 direct and 17 aggregate reports pass. Deprecated
`Set.setOf_*` calls and one unused-variable warning remain reported. This is a
coordinator-repaired artifact, not an A board acceptance.

## Integrated gate and boundaries

All fifteen new modules and eight direct audits were co-staged privately before
integration. Their **146 accepted-probe declarations + 21 late declarations =
167** have matching direct/aggregate schemas and only permitted axioms. Each
set contains **165 permitted axiom groups** because the flat-family package

also has two axiom-free declarations; this is why the final total is 13,845
rather than 13,849. The unique axiom-free count in the full run is 49.

The complete root build and all 707 registered audits passed. Authoritative
outputs are [`BUILD_1005.log`](BUILD_1005.log) and
[`verification/run-1005.log`](verification/run-1005.log), with machine counts
in `verification/wave97-targeted-pass.json`, gate hashes in
`verification/run-1005-checkpoint.sha256` and source/audit hashes in
`verification/wave97-sources-and-audits.sha256`. Compilation was incremental,
not from empty. Earlier short foreground launch attempts were interrupted and
preserved in scratch; the final complete audit then ran successfully with an
1800-second deadline (about 14m47). No final check was skipped.

The next work is the physical terminal trace bound; a genuine changing-process
jump envelope rather than scalar moments; general nonzero-corrector/null-
visible reconstruction; global selected-sign/component laws and sector
positivity; the actual full-plane cutoff spectral measure, corrected-mass
identification and small-mass response; a non-summable or alternative singular
approximation route; and common normalized covariation, terminal UI, tightness
and corrector removal. None of the literal principal targets is promoted by
this wave. Wave 98 is the next scheduled five-wave GitHub synchronization
checkpoint, not an implicit claim that it is already synchronized.
