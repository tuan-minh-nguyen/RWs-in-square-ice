# Next handoff for ChatGPT: the remaining pivotal gates

The latest manuscript is `paper/main.tex`, byte-identical to the supplied
`main-5.tex`, with `paper/main.pdf`. Every later update must synchronize both
tracked files as required by `paper/README.md`. Sections 3 and 5 changed
substantively; see [PAPER_SOURCE_MAIN5.md](PAPER_SOURCE_MAIN5.md) for their
exact delta and the native obligations to recheck. No older statement is
silently treated as current, and no theorem is promoted by the update.

## Assignment

Continue the square-ice Lean formalization. The fixed-time backward residual/bracket comparison and its two hcur consequences are now canonically proved. Work on Gates B–D below rather than reproving that comparison; the small-mass response and coherent realization remain central. Keep all unrelated working files and older diagnostics intact.

Repository: <https://github.com/tuan-minh-nguyen/RWs-in-square-ice>. Branch: `main`. Fetch and verify the published tip before editing. The formal Lean base for this Gate A integration was `022957b340d5efb21f2eb1c6fc874d32da00dc20` (restricted native flips). Independent root-README-only history through `675e54e3fe96b721573de72ea4da43eb5a335076` was merged before publication; it does not change the Lean dependencies. Always check the current remote rather than inferring it from this older base.

This workspace may contain newer private work beyond the completed Gate A integration. It is not automatically on `main`: later accepted packages are not automatically canonical. Check `git log`, `git status`, `.ultramath/`, and the actual imports before reusing them.

## Verified starting point, not an assignment to reprove it

Lean 4.33.1, compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Do not migrate these versions.

The common law of `D := (commonLimitCertificate H U).balancedPlaneLimit.model` is definitionally `H.law`. Published `CommonLimitAperiodicity` proves `ae_no_translation_period_rectangularLimit H` and `ae_no_augmented_translation_period_rectangularLimit H`, including on this model and its checkerboard extension.

The following results are now installed canonically, except the explicitly private projected almost-sure package below. Gate A's proof was checked in three independently written implementations before the primary installation and full root gate:

- The exact restricted flip hypothesis is now proved with only `H,U`: `SquareIce/TorusLimit/RawNativeWitnessAssembly.lean` contains `commonLimit_boundedComponentFlips_restrict_goodSeeds_raw` and `commonLimit_coherentE3Input_raw`. The five production modules have 156 full signatures and permitted-axiom reports. The proof exchanges finite arrow patterns on raw uniform tori and exhausts bounded components by clopen local boxes. It uses neither periodic-range survival nor vanishing escape, and no additional winding, continuity, all-odd finiteness, flip or crossing/radius premise. Reuse this proof rather than starting the flip argument again. Its simultaneous sign derivative still needs actual same-model crossing/radius data.
- `SquareIce/Probability/TiledCorrectorForwardResidualAnnealed.lean` proves `integral_qfbForwardResidual_sq_tiled_eq_bracketOccupation`, the forward fixed-time residual-square/bracket equality. `TiledCorrectorForwardResidualOccupation.lean` contains the centered-holding martingale and its optional stopping; `TiledCorrectorForwardResidualHcur.lean` supplies the two terminal hcur interfaces used by Gate A. The eight-source replay and 41 declarations are now canonical.
- `SquareIce/Probability/TiledCorrectorBackwardFiniteReversal.lean` proves annealed finite-choice-prefix and finite-state-path reversal between original and adjoint skeleton laws, with 65 declarations (one axiom-free). Actual clock reversal, choice-labelled real-time transport and the adjoint finite-history marginal are supplied separately; see Gate A below.
- `.ultramath/smx0vr7mh/m7/overlay/SquareIce/Probability/CorrectedNaturalProjectedAlmostSure.lean` and `.ultramath/smx0xyl8a/m5/overlay/SquareIce/Probability/CorrectedNaturalProjectedDiagonalSumAlmostSure.lean` give almost-sure projected scalar/diagonal reductions. The latter has 16 new declarations and still requires the underlying four-entry physical occupation-mean limit.

Other, distinct accepted packages still need canonical integration: scale-error protected quadratic reduction, finite Moser trajectory and reversible-secant defect bounds, plus finite-pattern/raw-transport/conditional-sign packages. The Gate A backward chain and residual integrability are installed, with the four coordinator compatibility aliases preserved. Inspect other packages rather than declaring their premises proved.

The established checkpoints are the earlier **1,626-module / 1,026-audit** restricted-flip gate and then this Gate A **1,650-module / 1,037-audit** gate. Its frozen-input digest is
`b6e25182e013920c4cbd8992940b0d1fa5e3500a641f997ba522786f9c8714e0`.
See `BUILD_1650_dependency_aware.log`, `verification/run-1650.log`,
`verification/final-1650-gate.json` and `GATE_A_BACKWARD_COMPARISON.md`.

## Gate A — COMPLETED fixed-time backward residual/bracket comparison

### Canonical result and exact scope

`SquareIce/Probability/TiledCorrectorBackwardGlobalAssembly.lean` now proves, for
every nonnegative real `T`, arbitrary `start`, a stationary model and the stated
measurable/current/bracket bounds:

$$\int \mathcal B_T^2 =
  \operatorname{Re}\bigl(tiledAnnealedOccupation(qfbBackwardBracketDensity)\bigr),$$
where $\mathcal B_T=qfbBackwardResidual$ on the original augmented law. The main
declaration is `integral_qfbBackwardResidual_sq_eq_annealedOccupation`; its literal
current specialization is
`integral_qfbBackwardResidual_sq_tiled_eq_annealedOccupation` and needs no
backward-comparison premise. This is an exact equality, stronger than the old
requested inequality.

The two terminal declarations are fully discharged:
- `integral_tiledDivergenceCurrent_sq_le_eight_backwardExact`, with `8*T`;
- `dyadic_tiledDivergenceCurrent_hcur_coordinateDatum_backwardExact`, retaining
  arbitrary `start`, real `squareRect (N n) (hN n)`, `coordinateDatum`, the
  horizon `2^n*m`, and the exact `N_n^2*sCell_n^8` normalization.

### How it is proved

The actual count-restricted adjoint finite clock/state/choice marginal is
constructed from the adjoint skeleton's explicit finite-history weights and
restricted product maps; it is not a target product law declared under a new name.
Finite paths retain choices, terminal anchoring and clipped clock endpoints.
Only finite translation stationarity is used, not invariance of the initial law
under global arrow reversal.

The no-jump stratum is transported in common start-zero coordinates, separately
for residual square and bracket occupation. Count strata are reunited before the
global adjoint optional-stopping identity is used, so no false stratumwise
residual/bracket identity is assumed. Integrability and nonnegative
`ENNReal.ofReal` conversion are proved explicitly. The annealed occupation
identity is then instantiated with the literal backward bracket density.

The completed root gate is **1,650 modules / 1,037 audits**, with **26,980 permitted
nonempty axiom groups and 376 axiom-free reports**, in **2,877 seconds**. It is
cache-assisted, not from empty. The 24-module/11-audit package covers 520 new
declarations (518 permitted groups and two axiom-free). All sources and audits
passed with warnings fatal and permitted axioms only. The canonical real-time
endpoint helper is `qfbBackwardResidual_zero_of_realizedClock`, resolving the
separate fixed-time `qfbBackwardResidual_zero` duplicate without changing proofs.

**Do not redo this gate.** It does not supply arbitrary real-time optional
sampling, Doob supremum bounds, full `qcur`, normalized-bracket limits, tightness,
J1/QIP convergence, the coherent geometric realization, or a small-mass response.
Continue instead with the following remaining gates.

## Gate B — A same-model geometric realization and simultaneous sign law

### Remaining statistical inputs, not another flip proof

The restricted flip and `CoherentE3Input D` are now available canonically, and aperiodicity is available on `main`. Still open are the actual, simultaneous geometric statistics on the same common model. Nothing in `H,U` constructs them automatically.

Produce, on one exact `D`:

- `A : CrossingArmTails Environment Lattice Lattice D.π`, including its actual power/protective-tail estimates;
- `hradius : ActualRadiusCircuitInterface D A`, with the correct circuit/cut-arm dictionary;
- all odd-seed finite components under `A,hradius`, with the shared GoodSeeds witnesses;
- downstream parent/external-circuit and changing-cell observables as needed by the paper, on this same law with compatible scales and phases. `AEActualBandData.DKKLMFullPlaneInterface` is an interface, not evidence that it is inhabited;
- the separate positive-log `PositiveLogTorusDCHLRRInput` where the reversible/log-height work needs it. Do not conflate it with `A` or `hradius`.

Then apply `commonLimit_simultaneous_marked_sign_law_of_goodSeeds_native_flips H U A hradius` with the raw flip result. Its missing flip input is no longer unsolved. Check carefully that `Probability/ActualCutArmNonvacuous.actualRadiusCircuitInterface_of_K_eq` needs an already supplied crossing-tail record and an identification `E.K = actualCutArmK`: it is not a constructor of either from `H,U`.

Completion test: a single meaningful common-law AE realization of finite components, sign law, geometry and radius statistics, with every manifest premise visibly proven. The a posteriori application to `CoherentE3Input` is already available and does not need repetition. Do not substitute a finite orbit, a Dirac/tent example, an unconditional finite-DLR argument, or phase signs independent of geometry. Square ice is off the free-fermion slice; Gaussian/Wick shortcuts are invalid.

If this is blocked by a cited mathematical input, identify the exact statement and its actual hypotheses. Naming a theorem is not evidence that it applies to this model.

## Gate C — Changing-cell statistics and the physical small-mass response

### Central analytical keystone

The exact target is `SmallMassMassiveResponseLogBounds D C lambda0`: for all sufficiently small positive `lambda`,

$$C^{-1}\sqrt{\log\lambda^{-1}} \le 2+\sum_i D.massiveResponse\ hlambda\ (D.phi\ i) \le C\sqrt{\log\lambda^{-1}}.$$

A sequence of two-sided bounds on `massiveResponseTrace` on a null geometric ladder suffices through `SmallMassResponseInterpolation`; it is not enough to bound at favorite fixed masses or to derive weighted summability.

Useful but incomplete current pieces are:

- changing-cell linear cancellation and exact orthogonal interval second moments, with protected quadratic response and the literal complementary term preserved;
- actual-residual = omitted-residual + explicit covariance/cutoff defect, and scalar/Hodge bounds for that defect;
- bounded fair-trial normalization and omitted-tail estimates;
- Moser base/higher/finite residual envelopes with predecessor Dirichlet energy retained; the geometric $L^\infty$ envelope bound remains an explicit input, not established by the iteration;
- reversible/minimizer source, exact-source/defect decompositions and the finite-secant defect controls;
- Green/window and Green–Kubo transfer mechanisms.

Choose the narrowest genuine remaining analytical estimate. Possible completion routes require convergence of the actual defects and residuals at the intended scale, not another restatement with an extra premise. Establish `celiso/celshort/celwide/celall` and required source-current statistics rather than promoting finite-cell identities to contraction. Simultaneously control the protected quadratic term, its old-cell response factor, complement probability, normalization and Moser/source residuals. Supply the scalar/fibre covariance defect tail or Hodge current-defect tail and then instantiate the actual residual comparison before `hw`.

Prohibited shortcuts include the withdrawn weighted-resolvent norm comparison, product factorization at an arbitrary bounded probability law, generic global reversal for mixed shear, generic spectral three-halves examples such as $v_n=2^{-n}$, a fixed-period curvature gap that is uniform in period, zero-residual declarations and replacing the intended nonperiodic law by a symmetric toy.

Completion test: a proved uniform small-mass interval and convergent bounds with actual physical carriers and normalization, followed by `MainMomentStatement` through `mainMomentStatement_fullPlane_of_smallMassResponse_actual`. A finite telescope, bounded quotient, Moser one-step or corollary with the crucial smallness assumption still named is not this gate.

## Gate D — Normalized brackets, qcur, tightness and QIP

### What remains after the forward identity

The diagonal almost-sure package reduces projected `hplus` at inverse-fourth/dyadic scales to a genuine original-quenched four-entry mean:

$$a_n^{-2}\int \operatorname{Re}(H_{00}+H_{01}+H_{10}+H_{11}) \to 2t.$$

Prove this actual physical occupation-mean law and the separate axis (`h0`, `h1`) and changing-field/coherence inputs. Both ordered mixed entries belong in the statistic. The completed four-entry mean identity and the forward residual/bracket identity are not this physical mean limit and cannot be promoted into it.

Then continue, in dependency order:

1. full normalized projected and/or predictable brackets, their deterministic limits, changing cells and centred divergence/incident corrections;
2. divergence-current/supremum bounds and qbrsum/qjump budgets at the physical scale, using the completed fixed-time Gate A hcur interface without promoting it to Doob or qcur;
3. a common corrected-natural representative or completed occupation version with the required continuity/predictability and product martingales. Generic all-time prefix reconstruction is false on the native diagonal-arrow lost-gap model, so do not assume it;
4. tightness, Whitt/corrector removal and actual bounded-horizon Skorokhod J1 convergence;
5. the three clauses of `qip` in `SquareIce/Probability/QuenchedJ1Statement.lean`: AE quenched J1, annealed J1, and `NormalizedIdentityCovariance`, on one standard planar Brownian model.

Completion test: real pathwise and law-level convergence, not expectation convergence alone. Fixed-time means, integrability, finite-history reversal, raw count majorants or a cadlag candidate alone do not fulfill it.

## Working protocol and acceptance

1. Read `results/formalization/PIVOTAL_GATES.md`, `REMAINING_OBLIGATIONS.md`, the exact modules relevant to your chosen gate, and their audit outputs. Separate what compiles from what has the intended source meaning.
2. If working in this same workspace, check existing live runs with `ultramath_status`; do not duplicate them. Published `main` includes the flips and then this Gate A package; other private packages are not automatically canonical. Do not start a parallel root build while another root registry is active. The Gate A 1,650-module / 1,037-audit registry is complete; subsequent separate packages are independent future gates.
3. Keep new work in a private canonical-layout overlay unless you are the integration coordinator. Use Lean directly with `LEAN_PATH`; do not run unconfigured Lake imports or bare member-module compilation. The complete root gate is `python3 scripts/build_square_ice.py --incremental` then `python3 scripts/verify_square_ice_additions.py --jobs 1`, after your focused builds. Do not run competing roots, delete caches, run `lake clean`, or alter unrelated untracked files.
4. Every new declaration, including private/local instances, needs full-`@` #check under `pp.fullNames`, `pp.universes`, and `pp.explicit`, and individual `#print axioms`. Only `propext`, `Classical.choice`, and `Quot.sound` may occur. Source and audits use `-DwarningAsError=true`.
5. No `sorry`, `admit`, custom axioms, `native_decide`, `unsafe`, `opaque`, `proof_wanted`, declaration-level `constant`, unqualified `choice`, or trust bypasses such as `debug.skipKernelTC`. Use the repository comment/string-stripped scanner. Check hidden project-owned structures as well as theorem signatures.
6. Before integration, replay each member submission yourself, check declaration/name collisions and byte provenance, compare frozen inputs, and then run the full build and serial registry. Do not advertise a cache-assisted gate as an empty-cache rebuild. Review the exact staged set, `git diff --cached --check`, checksums, and fetch/readback if publication is authorized.

Return a Lean patch and a short report naming the exact declarations proved, assumptions remaining, checks run, diagnostics and hashes. A conditional reduction may be useful, but report its premises verbatim. A closed swarm or module count is not completion of `qip`, `MainMomentStatement`, or `thm:main`.
