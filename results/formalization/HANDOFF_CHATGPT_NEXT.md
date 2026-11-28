# Next handoff for ChatGPT: the remaining pivotal gates

## Assignment

Continue the square-ice Lean formalization. Do one of the four hard gates below, rather than adding another family of bounded corollaries. The most immediate is the backward residual/bracket comparison; the small-mass response is the central analysis problem. Keep all unrelated working files and older diagnostics intact.

Repository: <https://github.com/tuan-minh-nguyen/RWs-in-square-ice>. Branch: `main`. Fetch and verify the published tip before editing. At the last coordinator fetch it was `97416b047e46276c08aed97e2c99b809efeb04ad` (common-law aperiodicity). It is not necessarily the local HEAD.

This workspace may contain newer private work. It is not automatically on `main`: local `HEAD` was `5d91328ea98ddc1ee7fd3808db08f471e9cf54e6`, with the remote aperiodicity changes merged but awaiting a complete combined registry. Later accepted packages are also not automatically canonical. Check `git log`, `git status`, `.ultramath/`, and the actual imports before reusing them.

## Verified starting point, not an assignment to reprove it

Lean 4.33.1, compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Do not migrate these versions.

The common law of `D := (commonLimitCertificate H U).balancedPlaneLimit.model` is definitionally `H.law`. Published `CommonLimitAperiodicity` proves `ae_no_translation_period_rectangularLimit H` and `ae_no_augmented_translation_period_rectangularLimit H`, including on this model and its checkerboard extension.

The following newer results have fresh, independently reviewed private replays. They are **not claims that they are already imported on main**:

- The exact restricted flip hypothesis is now proved with only `H,U`: `SquareIce/TorusLimit/RawNativeWitnessAssembly.lean` contains `commonLimit_boundedComponentFlips_restrict_goodSeeds_raw` and `commonLimit_coherentE3Input_raw`. The five production modules have 156 full signatures and permitted-axiom reports. The proof exchanges finite arrow patterns on raw uniform tori and exhausts bounded components by clopen local boxes. It uses neither periodic-range survival nor vanishing escape, and no additional winding, continuity, all-odd finiteness, flip or crossing/radius premise. Reuse this proof rather than starting the flip argument again. Its simultaneous sign derivative still needs actual same-model crossing/radius data.
- `.ultramath/smx0xyl8a/m4/SquareIce/Probability/TiledCorrectorForwardResidualAnnealed.lean` proves `integral_qfbForwardResidual_sq_tiled_eq_bracketOccupation`: the forward residual square is the real fixed-time annealed forward-bracket occupation. `TiledCorrectorForwardResidualOccupation.lean` contains the centered-holding martingale and its optional stopping; `TiledCorrectorForwardResidualHcur.lean` retains only the genuine backward comparison in the 8T and changing-square hcur bounds. The eight-source replay and 41 declarations were checked.
- `.ultramath/smx0xyl8a/m2/SquareIce/Probability/TiledCorrectorBackwardFiniteReversal.lean` proves annealed finite-choice-prefix and finite-state-path reversal between the original and adjoint skeleton laws, with 65 declarations (one axiom-free). This is not clock-gap, deterministic-time, unfinished-endpoint, left-limit or optional-sampling reversal.
- `.ultramath/smx0vr7mh/m7/overlay/SquareIce/Probability/CorrectedNaturalProjectedAlmostSure.lean` and `.ultramath/smx0xyl8a/m5/overlay/SquareIce/Probability/CorrectedNaturalProjectedDiagonalSumAlmostSure.lean` give almost-sure projected scalar/diagonal reductions. The latter has 16 new declarations and still requires the underlying four-entry physical occupation-mean limit.

Other accepted packages still need canonical integration: the backward adjoint chain, residual integrability with the four coordinator compatibility aliases, scale-error protected quadratic reduction, finite Moser trajectory and reversible-secant defect bounds, plus the finite-pattern/raw-transport/conditional-sign packages. Inspect them rather than declaring their premises proved. In particular, preserve the aliases used by `.scratch/integrate-smx0vr7mh/compat-m3/`.

A completed third-wave gate reached 1,615 modules / 1,024 audits, followed by an EOF-only audit formatting cleanup. Its original full-gate frozen-input digest is retained; after removing exactly one newline, the digest is `bbb9ae8c1c9406487d02425111630665247b788ccb3fc945f4581b53bf30ddfb`. The combined 1,621-module / 1,025-audit registry has now passed, with 26,306 permitted nonempty axiom groups and 374 axiom-free reports, in 2,585 seconds (cache-assisted). Check `.scratch/integrate-aperiodicity-merge/gate-success.json`, `results/formalization/verification/run-1621.log` and `results/formalization/verification/final-1621-gate.json`. The restricted-flip package is now integrated and has passed its own 1,626-module / 1,026-audit registry, with 26,462 permitted nonempty axiom groups and 374 axiom-free reports. Its exact raw flip and CoherentE3Input declarations are available canonically. Gate A below remains separate and does not need that proof redone. See `results/formalization/RAW_NATIVE_FLIP_INTEGRATION.md`.

## Gate A — Backward real-time residual/bracket comparison

### Highest continuous-time priority

For the literal tiled current, prove the genuine backward comparison at every required fixed time and changing square cell:

$$\int \mathcal B_T^2 \le \operatorname{Re}\bigl(\operatorname{tiledAnnealedOccupation}(qfbBackwardBracketDensity)\bigr).$$

Here $\mathcal B_T=qfbBackwardResidual$ on the original augmented law; $qfbBackwardBracketDensity$ uses the actual outgoing/backward dictionary, not a renamed forward density. The already-proved forward equality supplies no symmetry for free. Both residual-square integrability inputs already exist, but the backward bracket law remains open.

Required next steps:

1. Use `TiledCorrectorBackwardAdjointKernel`, `...BackwardCompletedProcess`, `...BackwardTrajectory`, and the accepted `TiledCorrectorBackwardFiniteReversal`. Check every choice/rate, translation, flip and prefix anchor. The finite-state pushforward is supported by translation invariance and independently derived adjoint kernels, not by assuming the target law.
2. Extend that finite-choice law to real time: include clock gaps, first-arrival and `(T-t)-` left limits, fixed-time strata, random completed count, initial and terminal unfinished holding. Identify which original trajectory/law is compared with which adjoint trajectory/law. Do not silently identify an independently fresh adjoint clock with the original gaps.
3. Construct the actual backward compensated-holding/bracket argument with its summable-tail optional stopping and all initial/terminal boundary terms. The forward `qfbHoldingBracketDefect*` proof is a model, but require the exact backward density, filtration and unfinished-age version.
4. Apply `integral_tiledDivergenceCurrent_sq_le_eight_of_backwardResidualBracket` and `dyadic_tiledDivergenceCurrent_hcur_coordinateDatum_of_backwardResidualBracket`, retaining arbitrary start, all $T\ge0$, $2^n m$, literal `squareRect (N n) (hN n)` and the exact $N_n^2 sCell_n^8$ normalization.

Completion test: the backward comparison is proved, not assumed by a structure. Then full terminal and changing-square hcur follow from existing interfaces. Forward/backward endpoint densities, boundedness or finite-choice reversal alone are not hcur. Naive Freedman on unbounded exponential gaps is invalid, and crude count-fourth budgets do not supply bracket control or a Doob supremum bound.

## Gate B — A same-model geometric realization and simultaneous sign law

### Remaining statistical inputs, not another flip proof

The restricted flip and `CoherentE3Input D` are now available in the private raw package, and aperiodicity is available on `main`. Still open are the actual, simultaneous geometric statistics on the same common model. Nothing in `H,U` constructs them automatically.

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
2. remaining backward hcur (Gate A), divergence-current/supremum bounds and qbrsum/qjump budgets at the physical scale;
3. a common corrected-natural representative or completed occupation version with the required continuity/predictability and product martingales. Generic all-time prefix reconstruction is false on the native diagonal-arrow lost-gap model, so do not assume it;
4. tightness, Whitt/corrector removal and actual bounded-horizon Skorokhod J1 convergence;
5. the three clauses of `qip` in `SquareIce/Probability/QuenchedJ1Statement.lean`: AE quenched J1, annealed J1, and `NormalizedIdentityCovariance`, on one standard planar Brownian model.

Completion test: real pathwise and law-level convergence, not expectation convergence alone. Fixed-time means, integrability, finite-history reversal, raw count majorants or a cadlag candidate alone do not fulfill it.

## Working protocol and acceptance

1. Read `results/formalization/PIVOTAL_GATES.md`, `REMAINING_OBLIGATIONS.md`, the exact modules relevant to your chosen gate, and their audit outputs. Separate what compiles from what has the intended source meaning.
2. If working in this same workspace, check existing live runs with `ultramath_status`; do not duplicate them. Published `main` alone lacks the newer private proofs above. Do not start a parallel root build while another root registry is active. The 1,621-source predecessor registry is complete; a later restricted-flip gate may still be active.
3. Keep new work in a private canonical-layout overlay unless you are the integration coordinator. Use Lean directly with `LEAN_PATH`; do not run unconfigured Lake imports or bare member-module compilation. The complete root gate is `python3 scripts/build_square_ice.py --incremental` then `python3 scripts/verify_square_ice_additions.py --jobs 1`, after your focused builds. Do not run competing roots, delete caches, run `lake clean`, or alter unrelated untracked files.
4. Every new declaration, including private/local instances, needs full-`@` #check under `pp.fullNames`, `pp.universes`, and `pp.explicit`, and individual `#print axioms`. Only `propext`, `Classical.choice`, and `Quot.sound` may occur. Source and audits use `-DwarningAsError=true`.
5. No `sorry`, `admit`, custom axioms, `native_decide`, `unsafe`, `opaque`, `proof_wanted`, declaration-level `constant`, unqualified `choice`, or trust bypasses such as `debug.skipKernelTC`. Use the repository comment/string-stripped scanner. Check hidden project-owned structures as well as theorem signatures.
6. Before integration, replay each member submission yourself, check declaration/name collisions and byte provenance, compare frozen inputs, and then run the full build and serial registry. Do not advertise a cache-assisted gate as an empty-cache rebuild. Review the exact staged set, `git diff --cached --check`, checksums, and fetch/readback if publication is authorized.

Return a Lean patch and a short report naming the exact declarations proved, assumptions remaining, checks run, diagnostics and hashes. A conditional reduction may be useful, but report its premises verbatim. A closed swarm or module count is not completion of `qip`, `MainMomentStatement`, or `thm:main`.
