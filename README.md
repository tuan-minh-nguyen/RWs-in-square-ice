# Random walks in square ice — quenched invariance principle

This is a Lean 4 formalisation supporting Tuan-Minh Nguyen's *Superdiffusive
invariance principle for random walks in square ice*. The principal
mathematical target is the **quenched invariance principle `qip`**.
The paper's second-moment theorem **`thm:main` is its corollary**; it is not a
replacement target for the QIP.

## Statement of the quenched invariance principle

Let $\omega\sim\pi$ be an arrow environment sampled from the square-ice
translation-invariant zero-slope Gibbs law. Conditionally on $\omega$, let
$X=(X_t)_{t\ge0}$ be the continuous-time nearest-neighbour walk which crosses
each outgoing edge at rate one, started at the origin.

Set the deterministic normalization
$$a_T=\sqrt{T}\,\mathcal V(h_{\le\sqrt{T}})^{1/4}$$
as in the paper's equation `(qtime)`. Here $h_{\le r}$ is the component-radius
cutoff and $\mathcal V$ is its transverse energy. The principal goal is

- **Quenched:** for $\pi$-almost every $\omega$, under the quenched law
  $\mathbf P_\omega$,
$$\bigl(a_T^{-1}X_{Tt}\bigr)_{t\ge0}\ \Longrightarrow\ (B_t)_{t\ge0}
  \qquad(T\to\infty),$$
where $B$ is standard planar Brownian motion and convergence is in
$D([0,\infty),\mathbb{R}^2)$ with the Skorokhod $J_1$ topology.
- **Annealed:** the same path-convergence statement holds after sampling the
  environment from $\pi$.
- **Covariance:** additionally,
$$a_T^{-2}\mathbb E(X_TX_T^{\mathsf t})\longrightarrow I_2.$$

This is the paper's `qip`, lines 335–343 of the supplied
[`main.tex`](attachments/autoformalise-the-lean-code-rnuv/main.tex).

The exact Lean proposition is in
[`SquareIce/Probability/QuenchedJ1Statement.lean`](SquareIce/Probability/QuenchedJ1Statement.lean):

```lean
def qip (D : StationaryModel) (sbar : ℝ → ℝ) : Prop :=
  ∃ M : StandardPlanarBrownianModel,
    (∀ᵐ ω ∂D.π, QuenchedLocalJ1Convergence D sbar M ω 0) ∧
    AnnealedLocalJ1Convergence D sbar M 0 ∧
    NormalizedIdentityCovariance D sbar 0
```

`QuenchedLocalJ1Convergence` requires bounded-horizon $J_1$ convergence on
the original independent quenched law; `AnnealedLocalJ1Convergence` is the
corresponding full-path statement under the independent annealed law;
`NormalizedIdentityCovariance` gives entrywise limiting identity covariance.
The same Brownian model $M$ is used in all three parts. The implementation
uses `paperSpatialScale sbar`, which has the intended
$\sqrt T\,\mathcal V(h_{\le\sqrt T})^{1/4}$ form. The physical `sbar`
identification itself is still an open model-specific obligation.

### The corollary `thm:main`

The second-moment theorem asserts, for suitable constants,
$$C^{-1}\sqrt{\log(\lambda^{-1})}\le\lambda^2D(\lambda)
  \le C\sqrt{\log(\lambda^{-1})}$$
and eventually
$$C^{-1}t\sqrt{\log t}\le \mathbb E|X_t|^2\le Ct\sqrt{\log t}.$$
It is a **corollary of the QIP**, through the normalization/second-moment and
Tauberian arguments. Its interface is
[`SquareIce/MainMomentStatement.lean`](SquareIce/MainMomentStatement.lean).
No automatic `qip ⇒ thm:main` proof is currently claimed: product-UI or
alternative moment control and the remaining physical normalization still
have to be discharged.

## Current formalisation status

**The literal `qip` is not proved. Conditional QIP is not proved either, and
`thm:main` / `MainMomentStatement` is not proved.** The definition above is a
faithful target, not an asserted theorem. Compiling many supporting fragments
does not change that status.

### Verified integrated checkpoint: native O1 geometry and cumulative estimates

The current root has passed the complete build and axiom audit:

- **1,076 local modules / 744 registered audits / 1,005 aggregate imports**;
- **1,268 artifacts** (1,076 ordinary OLEans plus 192 retained Carleson sidecars);
- **3,546 unique integrated probes / 15,641 permitted axiom groups**;
- **57 axiom-free declarations reported by the full run**, no new ones;
- only `propext`, `Classical.choice`, and `Quot.sound`, with no scanned
  placeholders or `sorryAx`.

The authoritative outputs are
[`BUILD_1076.log`](results/formalization/BUILD_1076.log) and
[`verification/run-1076.log`](results/formalization/verification/run-1076.log),
with a complete machine checkpoint in
[`verification/o1-followup-pass.json`](results/formalization/verification/o1-followup-pass.json).
The gate is incremental against verified baseline caches, not from empty;
build plus all audits took 886 seconds. It adds 20 modules, 10 direct audits
and 156 public declarations from ten independently replayed accepted packages
in `smwx9lfml` and `smwxamiep`.
[`WAVE99.md`](results/formalization/WAVE99.md) and the older wave records
retain their historical scopes. The current ledger is
[`DEPENDENCIES.md`](results/formalization/DEPENDENCIES.md).

A subsequent Ray–Spinka integration has also passed **1,175 modules, 788
registered audits and 1,104 aggregate imports**, with **5,356 unique integrated
probes**, **19,151 permitted-axiom groups**, **249 axiom-free declarations** and
only the permitted logical axioms. Its complete logs are
[`BUILD_1175_dependency_aware.log`](results/formalization/BUILD_1175_dependency_aware.log)
and [`verification/run-1175.log`](results/formalization/verification/run-1175.log),
with [`verification/ray-spinka-selection-source-obstruction-pass.json`](results/formalization/verification/ray-spinka-selection-source-obstruction-pass.json).
It does not discharge the O1 model/statistical inputs below or either principal
target. The preceding 1,076-module O1 checkpoint is retained as historical
background, not as the latest file count.

Six initial directions and four follow-up directions are accepted with
bounded scopes. They establish translated/modal orthogonality and exact finite
spectral additivity, selected-field grouped same-scale moments, and the
physical/root quotient dictionary `componentMoment = rootedShellEnergy`.
Consequently native band $j+2$ corresponds to source $S_{j+1}$ and, under E3
and the explicit E5 interfaces, the original cumulative second moment satisfies
$0\le M_N\le(325+C_p)(1+\log_2(2^N))$. This is not an identification of
spectral energy with physical variance.

`CumulativeNormalizedQhtail` proves square-ice height reconstruction in
$L^2$. `CumulativeQhtailCorrectedMass` obtains the corresponding Parseval
identity for the original increment second moment and the conditional spectral
comparison $|V-H|\le K+2T+4Z$. `ActualCrossingArmIncrementTail` supplies actual
shell second-moment summability for crossing-arm exponent $\beta>10$.
`ActualPositiveCircuitRadius` and `ActualProtectiveCircuitOrientation` supply
measurable positive/two-orientation circuit events and bounded-radius
probability transport with only a $1-p$ estimate.
`CumulativePhysicalCovarianceRange` proves finite covariance range and exactly
period-squared times the level-zero atom equals cutoff second-moment mass.
In particular a nonzero level-zero observable has a **positive finite-period**
zero atom: it is not silently discarded.

Required external E1/E3/E4/E5 clauses remain hypotheses, not proved
instances. General band moments/all $2p$, the full logarithmic `qadd` bound,
large-period/nonperiodic Cesàro and gradient estimates, final `qhcomp`, actual
pinned E3, full conditional protective-phase probabilities, and simultaneous
discharge on the intended full-plane law remain open. Arrow reversal preserves
`evenSpin` rather than interchanging orientations; the strict quiet-cover
client does not establish a circuit-to-`ShellConstantAt` theorem.
O1, literal `qip`, conditional QIP and `thm:main`/`MainMomentStatement` remain
unproved.

Among the verified pieces are height/arrow and six-vertex dictionaries,
finite torus laws and balanced weak clusters, finite cell operators,
cell/residual energy estimates, bounded Fourier and coarse-response
computations, component/conditional moment laws, predictable finite-grid
covariation, path-law interfaces, and bounded optional-sampling/maximum
results. Every remaining model hypothesis and statistical premise stays
explicit. A finite client, a conditional theorem or an accepted wave fragment
is not the full QIP.

The rough native-effort estimate remains approximately 40%, with a broad
30–50% range **excluding** cited external results: it is a subjective work-
package estimate, not a measured fraction of the formal proof. Signed
cancellation of the current and unfinished correction advances covariation,
but it does not put the actual residual path, changing-cell statistics,
small-mass response or normalized QIP to zero. Late artifacts remain
explicitly distinct from board acceptances. Corrector-marked reconstruction
uses a genuinely enriched observation and does not remove the older collision
for the unenriched observation. Small-mass full-field control likewise does
not restore a general finite-range/bounded-covariant equivalence, and the
scaled phase defect does not represent the singular sheet on the phase side.

### Main outstanding native work

The decisive outstanding work includes actual changing-cell statistics;
two-sided physical small-mass logarithmic response; a continuous normalized
natural covariation, including the remaining projected-current residue;
conditional Gibbs/sign/radius packages consistent on one model; corrector
maxima and escape bounds; Aldous/maximal-path tightness and corrector removal;
and the final Whitt/FCLT and moment assembly.

The coordinated conditional target is `CitedExternalInputs → qip` from
**precisely scoped and source-audited** external mathematical results. These
cited inputs are not silently imported as Lean axioms. Their native
specializations and every paper-specific interface must still be proved.
The physical response, brackets and statistics are native work. See
[`REMAINING_OBLIGATIONS.md`](results/formalization/REMAINING_OBLIGATIONS.md),
[`QIP_CONDITIONAL_TARGET.md`](results/formalization/QIP_CONDITIONAL_TARGET.md),
[`QIP_EXTERNAL_REMAINING.md`](results/formalization/QIP_EXTERNAL_REMAINING.md)
and [`DEPENDENCIES.md`](results/formalization/DEPENDENCIES.md).

### External results: exact local proof status

The following inventory states what is actually conditioned on. Its status
concerns **this project's native Lean assertion for the cited statement and its
intended square-ice application**, not the truth or published proof of the
original external theorem.

- **Full proved:** the complete corresponding native assertion is proved with
  its explicit hypotheses and only the standard logical axioms. This does not
  claim formalisation of the whole external paper.
- **Partial proved:** faithful local fragments, conditional reductions or
  counterexamples are proved, but clauses needed for the intended result or
  application remain missing.
- **Not proved at all:** only background notation or inapplicable/special
  estimates exist; no faithful core reduction of the required statement has
  been proved.

Naming an external statement as a hypothesis is not a proof of that hypothesis
or of its intended instantiation. Conversely, an externally published theorem
is not thereby a formally proved theorem in this repository. All statuses
below refer to the verified native-O1 root described above. The detailed native ledger is
[`QIP_EXTERNAL_REMAINING.md`](results/formalization/QIP_EXTERNAL_REMAINING.md).

#### DKKLM: full-plane law, components, signs and arms

Source: Duminil-Copin, Kozlowski, Lammers and Manolescu,
[*Gaussian free field convergence of the six-vertex model with
$-1\leq\Delta\leq-\tfrac12$*, arXiv:2603.06268v1](https://arxiv.org/abs/2603.06268v1).

| Cited statement | Local status | Proved evidence and exact remaining clause |
|---|---|---|
| **Theorem 2.2 and discussion after (6):** intended full-plane square-ice Gibbs law and symmetries | **Partial proved** | Balanced/zero-winding weak-cluster constructions and translation/reversal transport exist. They do not identify the intended full-plane DKKLM law or prove the full balanced-torus convergence statement. |
| **Definitions 14.4–14.5, Theorem 17.1(i):** complementary components are bounded almost surely | **Partial proved** | `FiniteComponentAt`, simultaneous `AllFiniteAt`, and the implication radius-tail ⇒ almost-everywhere finiteness exist. The cited finiteness/radius law at the actual model is not discharged. |
| **Theorem 17.1(ii), Lemma 14.7:** independent symmetric conditional component signs and selected/pinned field | **Partial proved** | Finite sign-marginal and fibre computations exist, but not the full DKKLM conditional sign law, including pinning and selected-field conditioning. |
| **Lemma 18.7(iii):** identification of the arrow marginal | **Partial proved** | Local marginal descriptions exist; the requested pinned full-plane identification is missing. |
| **Definition 20.1, Lemma 20.4(iv):** nested external boundaries and alternating selected signs | **Partial proved** | Nested-tent/circuit geometric machinery exists; complete full-plane nesting and selected-sign alternation are missing. |
| **Lemma 19.1, Theorem 19.7:** rectangle-crossing and alternating-arm tails, with the derived per-seed radius tail | **Partial proved** | Local radius/moment machinery exists, including consequences conditional on the tail. The uniform crossing/arm exponents and literal DKKLM radius tail are not established. |
| **Corollary 16.6, Theorem 17.1(vi):** selected-spin circuits with uniformly positive probability | **Partial proved** | Finite wired/rooted/circuit and arm results exist; the uniform full-plane positive-probability statement is missing. |

No unrelated global DKKLM GFF theorem is assumed in place of these square-ice
specializations. `BalancedStripedRatioVanishing` proves that the earlier
striped lower-bound ratio tends to zero, by comparison with $2^{m^2}$ native
both-zero-winding configurations. It gives **no limit or floor for the full
complementary-winding sector** and changes none of the statuses above.
`FlatFamilyComponentSigns` and `FlatFamilyRemoteSigns` now prove arbitrary
finite joint physical sign laws on the explicit flat-singleton sector of any
supplied zero-winding weak cluster, including finite height-local remote
conditioning. Complete selected-spin/component laws, sector positivity and the
intended Gibbs identification are still missing. `FlatFamilyRadiusStatistics`
further proves marked singleton/radius-one geometry and strict marked-tail
exclusion, with nonuniform finite positivity only.
`NonSingletonActualComponentSigns` adds an exact four-point component and
constant physical sign on a clopen finite-height cylinder strictly charged by
one actual stationary orbit law. This is one deterministic local sector, not
a fair/independent or general selected-spin law. No status is promoted.

#### DCHLRR: logarithmic height variance

Source: Duminil-Copin, Harel, Laslier, Raoufi and Ray,
[*Logarithmic variance for the height function of square-ice*,
arXiv:1911.00092v2](https://arxiv.org/abs/1911.00092v2).

| Cited statement | Local status | Proved evidence and exact remaining clause |
|---|---|---|
| **Theorem 1.1:** uniform two-sided logarithmic height-variance bounds, transferred through tori/full-plane height limits | **Partial proved** | `log_height_variance_of_cluster` and `log_height_variance_of_finiteArrowCylinder_tendsto` transfer supplied finite-volume bounds through weak limits. `zeroWinding_log_height_variance_of_dchlrr_of_cluster` packages this through the explicit `PositiveLogTorusDCHLRRInput`. `PaperTransverseScaleBridge` derives the squared-scale comparison only after supplying that input and the separate `qhcomp` estimate $|V-H|\le K_0$. `PhysicalCutoffZeroMode` sharpens the finite spectral comparison to $|V-4(M-Z)|\le G/2$ and shows why dropping zero-gradient mass is not free, but its corrected-mass and gradient premises are explicit. The full-plane spectral measure, torus-uniform input and geometric `qhcomp` are not proved, nor is the Gibbs/model identification. `AugmentedCutoffSpectral` gives a genuine finite-period Fourier resolution on the literal augmented action and proves the corrected zero-atom multiplier sandwich, but not a nonperiodic spectral measure, original-height comparison or small-mass response. `CumulativeNonperiodicSpectral` constructs the one-copy cutoff, and `CumulativePhysicalOrthogonality` subsequently proves cumulative second-moment, modal-weight and transverse-energy additivity under E3 and each supplied periodic resolution. `CumulativeQhtailCorrectedMass` provides the actual Parseval and corrected-mass bridges, keeping $2M+T$ and the zero atom explicit. Neither a nonperiodic spectral measure nor full `qhcomp` is established. Exact zero/unit-distance calculations and distance-$\ge2$ normalization are handled separately; the false unshifted unit-distance upper bound is not silently assumed. |

#### Ray–Spinka: proper 3-colourings, height and mixing

Source: Ray and Spinka, [*Proper 3-colorings of $\mathbb Z^2$ are Bernoulli*](https://arxiv.org/abs/2004.00028),
Ergodic Theory Dynam. Systems **43**(6) (2023), 2002–2027, Section 3.1.

The dedicated [`HeightColoringVerification.lean`](tests/square_ice/HeightColoringVerification.lean)
and [`HeightColoringBridgeAudit.lean`](tests/square_ice/HeightColoringBridgeAudit.lean)
are now registered in the verifier. Their registration postdates the recorded
1,076-module/744-audit checkpoint; a fresh run of the enlarged registry has
not yet been recorded. No mathematical declaration was changed.

| Cited statement | Local status | Proved evidence and exact remaining clause |
|---|---|---|
| **Section 3.1:** deterministic proper-colouring/height correspondence on $\mathbb Z^2$ | **Full proved for the full-plane assertion** | [`HeightColoring.lean`](SquareIce/HeightColoring.lean) proves `existsUnique_height_of_properColoring` and `existsUnique_zero_height_of_properColoring` for a prescribed compatible integer at the origin, the exact signed increments, and `height_isProperColoring` for the converse. `isHeight_iff_oneLipschitz` and `environment_normalizedHeight_isProperColoring` connect this with the native ice height. The general simply connected finite-domain bijection and its uniform-law pushforward are separate assertions of Section 3.1; the full-plane theorem alone does not establish them. |
| **Proposition 2.2, Theorem 3.1:** full-plane proper-3-colouring law | **Partial proved** | Finite height/proper-colouring equivalences and weak-limit mechanisms exist; the intended infinite-volume Bernoulli law is not identified. |
| **Section 4.2, (4.7)–(4.8):** separated-region exploration/coupling, exponential decrement and two-step estimate | **Partial proved** | [`RaySpinkaAdaptiveExteriorIndependence.lean`](SquareIce/Probability/RaySpinkaAdaptiveExteriorIndependence.lean) proves adaptive exterior resampling/independence and exact product factorization. Nested exploration, the exponential estimate, two-step bound, common-interior successful coupling and global power law remain open. |

#### Analytic and pathwise inputs

| Cited statement | Local status | Proved evidence and exact remaining clause |
|---|---|---|
| **Amri–Kerfaf, *On the translation invariant operators on $\ell^p(\mathbb Z^d)$*, Theorem 2.8:** discrete Mikhlin multiplier theorem | **Not proved at all** in the required generality | Square-ice-specific symbol, derivative and multiplier fragments are not the full discrete Mikhlin theorem. Gaussian or free-cell estimates are not substitutes. |
| **Coifman–Weiss, *Transference Methods in Analysis* (1977):** augmented measure-preserving-action transference | **Partial proved** | [`PhaseNormClosureTransference.lean`](SquareIce/InfiniteVolume/PhaseNormClosureTransference.lean) proves exact summable-kernel raw-norm transfer and norm-closure extension, but not complete CCW. `SingularSheetNonSummableApproximation` constructs non-summable raw norm approximants with defects $\sqrt2/(N+1)\le\|A_N-S\|\le2/(N+1)$. `SingularSheetPhaseClosureObstruction` sharpens the boundary: every `S+T_K` for summable `K` has exact distance $\pi$ from the summable raw-convolution image, so the old closure wrapper cannot target it. The scaled cutoff-one defect has phase-norm control and limit zero, but there is no phase representation of the singular sheet or full `A_N`. The controlled summable defect does not contradict the independent six-periodic raw/phase mismatch or prove general transference. |
| **Ransford, *Potential Theory in the Complex Plane*:** log-subharmonic maximum principle on the disk/slit | **Partial proved** | [`JoukowskiTwoConstants.lean`](SquareIce/Analysis/JoukowskiTwoConstants.lean) proves an ellipse/focal-slit variant; native coarse-matrix/real continuation and sampled-cell Fubini refinements also exist. This is neither a general Ransford proof nor the normalized scale-uniform statistical response; residual outer/slit and scale estimates stay explicit. |
| **Moser (1960), *A new proof of De Giorgi's theorem…*:** finite-cell version with both adjoint equations | **Partial proved** | Finite-cell duality, source absorption, cutoffs and weighted moment/reflection results exist. `CellJoinedReflectedEnergy` proves the optional-seam nine-fibre weighted energy bound with factor 18, not merely the older vertex-moment bound. Complete adjoint Moser iteration and physical changing-cell bounds are not proved. |
| **Wu (1999):** forward/backward additive-functional decomposition in the required jump-current form | **Partial proved** | Genuine forward natural-filtration and completed-arrival martingales exist. `CorrectedNaturalMixedPreStopping` now combines all count strata through unconditional integrability and real conditional quenched laws, proving all-count pre-stopping cancellation and a fixed-time joint-natural projection martingale. This is not a common continuous representative or reversible forward/backward pair. Late completed-arrival UI and ordered first-arrival martingale mechanisms strengthen the stopped mixed covariation, but two-time predictable covariation on the full natural filtration, optional/common versions and full residual-current control remain open. |
| **Freedman (1975), *On tail probabilities for martingales*:** bounded-jump inequality with truncation | **Partial proved** | [`BoundedFreedmanExponential.lean`](SquareIce/Probability/BoundedFreedmanExponential.lean) and [`BoundedFreedmanRunningMaximum.lean`](SquareIce/Probability/BoundedFreedmanRunningMaximum.lean) prove discrete fixed-terminal and finite-prefix versions. They do not provide continuous-time/two-direction truncated-current control or physical jump/bracket bounds. |
| **Whitt (2007), *Proofs of the martingale FCLT*, Theorem 2.1(ii)** | **Partial proved** | Real-time jump and explicit conditional-application interfaces exist, including fourth-moment-based controls. A late artifact proves normalized finite-grid conditional-occupation formulas under explicit reconstruction and null-visibility premises. Completed-arrival stopped UI gives further first-arrival martingales, but does not supply common natural covariation. Normalized natural predictable brackets, common representatives, their convergence, tightness and the complete FCLT remain open. |

#### Fully proved local mechanisms, not remaining external hypotheses

- **Finite conditional Khintchine:** in
  [`Rademacher.lean`](SquareIce/Probability/Rademacher.lean),
  `ComponentSigns.expect_band_pow_two_mul_le` proves
  $$\mathbb E\Bigl[\Bigl(\sum_{i\in s}a_i\varepsilon_i\Bigr)^{2p}\Bigr]
   \le (2p-1)!!\,\Bigl(\sum_{i\in s}a_i^2\Bigr)^p$$
  for every finite band and natural $p$.
  `expect_disjoint_band_observable_mul` proves factorization for arbitrary
  observables of disjoint finite bands. This is a finite Boolean-sign result,
  not Gaussian/Wick structure or global field independence; the actual DKKLM
  square-ice conditional sign law remains a separate missing input.
- **The deterministic height/colouring dictionary:** the anchored unique lift
  above is fully proved and is used directly rather than re-assumed.

`qip`, `MainMomentStatement`, normalized predictable brackets, physical
small-mass response, maximal-path tightness, corrector removal and
terminal-product uniform integrability are principal targets or native work,
not external theorems to import by name. Generic Gaussian, independent-shell,
free-cube, free-field or i.i.d. models are not legitimate substitutes for the
actual square-ice geometry.

## Source reuse and workflow

Before every wave, inspect the existing immutable receipts and search narrowly
for applicable public Lean proof code. Compare exact statements, hypotheses,
carriers, licences and toolchains; then adapt the smallest compatible mechanism
and re-elaborate it under this project's pinned environment. Do not import
foreign compiled artifacts or treat repository titles as proof evidence.
Negative or inapplicability findings are recorded rather than repeatedly
restarted.

Wave integration and five-wave GitHub synchronization are governed by
[`FIVE_WAVE_CADENCE.md`](results/formalization/FIVE_WAVE_CADENCE.md).
The current source reuse guide is
[`ACCELERATION_PLAYBOOK.md`](results/formalization/ACCELERATION_PLAYBOOK.md),
supported by [`PUBLIC_REUSE_RECEIPTS.md`](results/formalization/PUBLIC_REUSE_RECEIPTS.md).
Actual member-local proof workspaces are not part of the compiled root.

## Dependencies, build and audit

The toolchain is pinned to **Lean 4.33.1** (`lean-toolchain`) and Mathlib
**v4.33.1**, commit
[`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
Python 3 is used for the deterministic drivers.

```sh
lake update
lake exe cache get
lake build
lake env python3 scripts/build_square_ice.py --incremental
lake env python3 scripts/verify_square_ice_additions.py
```

`lake update` resolves the pinned dependencies on a fresh checkout and
`lake exe cache get` retrieves compatible Mathlib artifacts when available.
The project scripts can also be used directly when a matching Mathlib is
already supplied on `LEAN_PATH`.

`build_square_ice.py` builds all three local source trees with import-cycle
checks. `verify_square_ice_additions.py` runs every registered axiom audit
and scans every local source for `sorry`, `admit`, `axiom`, and prohibited
unsafe declarations. Use `--jobs 1` for serial audit mode under memory
pressure. These scripts validate mathematical fragments and their assumptions;
they do not prove the QIP or its corollary.

## Licences and third-party code

Project code is covered by [`LICENSE`](LICENSE) unless a source header says
otherwise. All third-party attribution and full licence texts for recycled
code under `SquareIce/` are consolidated in the **single file**
[`SquareIce/THIRD_PARTY_NOTICES.md`](SquareIce/THIRD_PARTY_NOTICES.md).
That file also preserves the special Atlas ML-use notice and MarkovProcess
copyright footer, and carries the upstream Lattice-Probability notice.
Required copyright belongs to listed upstream authors.

New recycled code in `SquareIce/` must be recorded in that one notice file,
with exact source repository and revision, licence, toolchain, paths and
adapted scope. Do not add a new per-source licence file for each package.
Per-file source/copyright headers are retained where appropriate. Nothing
there imports a foreign OLean or licenses an unproved target.

The separately vendored geometry libraries retain their own notices at
[`Carleson/LICENSE`](Carleson/LICENSE) and
[`Vendor/JORDAN_PICK_NOTICE`](Vendor/JORDAN_PICK_NOTICE). Mathlib and its Lake
dependencies are external packages, not vendored build products.
Temporary swarm workspaces, superseded logs and generated OLean artifacts
are not required for this source release.
