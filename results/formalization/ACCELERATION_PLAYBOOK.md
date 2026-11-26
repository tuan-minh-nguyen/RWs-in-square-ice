# Detailed native-autoformalisation acceleration playbook

## 0. What this guide is for

This is the execution companion to
[PUBLIC_REUSE_PLAYBOOK.md](PUBLIC_REUSE_PLAYBOOK.md)
and the immutable source index in
[PUBLIC_REUSE_RECEIPTS.md](PUBLIC_REUSE_RECEIPTS.md).
The requested five-wave GitHub reporting cadence and source-scout rule are in
[FIVE_WAVE_CADENCE.md](FIVE_WAVE_CADENCE.md).
It maps the **remaining native proof obligations** to concrete proof
mechanisms, exact source versions, clients, and integration checks. It is not a
list of GitHub projects whose advertised theorem names can simply be imported.

Current verified checkpoint: **native O1 geometry and cumulative estimates**,
developed from mathematical commit
`fbc34a2eb5ebb301e2a501890b0ea5fe3df0e575`:
**1,076 modules / 744 audits / 1,005 aggregate imports / 1,268 artifacts**,
**3,546 unique integrated probes**, **15,641 permitted axiom groups** and
**57 axiom-free declarations in the full run** (no new ones). The complete gate
is `BUILD_1076.log` plus `verification/run-1076.log`, completed in 886 seconds
against verified caches, not from empty. Machine counts and all 156 new public
declarations are in `verification/o1-followup-pass.json`; source/registry
hashes are in `verification/o1-followup-sources-and-audits.sha256`.
[WAVE99.md](WAVE99.md) and older wave ledgers are historical.

New work must consume, not duplicate: the translated/modal E3 orthogonality and
finite cumulative additivity; grouped same-scale physical-component moments;
the quotient/multiplicity dictionary `componentMoment = rootedShellEnergy` and
native band $j+2$ ↔ source $S_{j+1}$; actual crossing-arm summability for
$\beta>10$; the $L^2$ qhtail generation and Parseval identities; the comparison
$|V-H|\le K+2T+4Z$; two-orientation circuit transport; and the finite covariance
range. The exact finite-period formula for the level-$0$ zero atom prevents
simply setting it to zero. Quiet events are strict subsets of
`ShellConstantAt`, and arrow reversal does not interchange circuit signs.

The following still remain open: general $2p$ and arbitrary-band moments, full
logarithmic transverse energy, large-period/nonperiodic Cesàro and gradient
bounds, true `qhcomp`, actual pinned E3, full protective-phase reconstruction
and its conditional tail, simultaneous native assembly on the intended law,
and the physical/covariation/tightness obligations outside O1. The cited E3,
E4 and E5 interfaces remain hypotheses, not proved instances. None of these
bounds is replaced by variance–spectral-energy equivalence.

Counterexamples remain statement-specific safeguards: the old unenriched
prefix reconstruction still fails; finite range is not generally bounded
covariance; the scaled summable phase defect is not a phase representation of
the singular sheet; a small-$\\nu$ bound is not a uniform small-$\\nu$ limit;
a cross-mode formula is not spectral orthogonality; and the vanishing old
striped ratio says nothing about the full complement. Keep those negative
results for their mathematical content, not as progress claims.

The next critical inputs are general band moments and the *quantitative*
`qadd` transverse bound, large-period/nonperiodic Cesàro and gradient control,
actual base-covariance and zero-mode work for `qhcomp`, actual pinned E3 and
its simultaneous conditional law, physical source/local-reconstruction
probabilities, the physical small-mass response, actual occupation and
residual-moment statistics, normalized natural covariation, visibility of
the additional state marks (or another valid observation), full singular phase
representation, and maximal-path/Aldous/$J_1$ tightness. Earlier finite
orthogonality, group-moment, shell-generation and covariance-range lemmas are
inputs, not completed versions of those stronger targets. Preserve the rough
40% native-effort estimate, broad 30–50% excluding cited external inputs, only
as subjective planning—not a measured proof fraction. The GitHub state of
each checkpoint must be confirmed by a fresh fetch and its recorded exact
commit, never inferred from a local branch display or a cadence nickname.

The following are explicitly unproved and must not be inferred from any source
package or closed-board status:

- literal `thm:main` and `MainMomentStatement`;
- literal `qip`, in particular its genuine quenched bounded-horizon $J_1$ law,
  annealed law, and normalized identity covariance;
- a conditional assembly `CitedExternalInputs → qip` satisfying its exact
  stated external-input division.

Even under the scoped allowed-use-of-citations, the remaining work is mostly
native: physical small-mass response, changing-cell estimates, conditional
geometric statistics on one compatible law, normalized predictable covariation,
actual normalized jump sums, spatial corrector control, tightness, and final
Whitt/FCLT/moment assembly.

## 1. Highest-leverage order of work

Do not optimize another generic semigroup wrapper before the missing physical
statements are built. A productive order is:

1. **One executable trial/residual-to-response conversion** which dominates
   the dual residual at physical scale, then a second applicable scale.
2. **One measurable physical candidate and its natural-grid covariation
   identity**, with unfinished current and same-block/cross terms preserved.
3. **One exact update of normalized changing-field quantities**, followed by
   the corresponding dyadic-series or probability-tail theorem.
4. **One spatial exit/corrector/localization mechanism**, then a usable Aldous
   or maximum-path bound, without inferring tightness from an expected jump sum.
5. **One balanced/AE consistent statistical package** on the intended actual
   model, with conditional signs, nonzero densities, and common countable AE
   events retained explicitly.
6. **The final Whitt and Green–Kubo/Tauberian bridges**, only once all their
   premises hold on the same `StationaryModel` and physical `sbar`.

This order maximizes reuse. A successful O3 finite-cell bound feeds O4 response
and O6 changing-scale statistics; a completed O4 response is already useful for
O9 moment bounds independently of the O8 invariance principle. Detailed plans
for these tracks follow in §3–§6. A headline theorem advertised upstream is
never a substitute for proving its missing square-ice instance.

### A useful rule about external hypotheses

There are two different allowed-looking positions which are easy to confuse:

- A theorem with **all actual source conditions proved** can be a native fact.
- A precisely transcribed **external-input hypothesis** can be recorded for the
  scoped conditional target, provided the original statement and applicability
  have been checked and no desired paper argument is hidden inside it.

Neither position permits inventing the physical response, corrector maximum,
normalized covariation, cell statistics, Gibbs law or tightness just because
another project uses the same words. Conditional hypotheses should be recorded
as preconditions on future theorem statements, not as constants in a namespace.

## 2. Begin with the complete native requirement, not a project README

For each work-in-parallel packet, write down:

- the target Lean proposition, with every premise and implicit typeclass;
- carriers and normalizations, for example actual `D.H`, `jointLaw D U`,
  `zeroWindingEnvironment n`, a balanced conditional PMF or `WithLp`;
- which axes, mass, time, radius, horizon and scale the statement needs;
- all simultaneous witnesses and AE quantification;
- exact same-block, unfinished-current, self/cross, offset-projection and
  boundary-defect terms which must survive;
- the source passage and immutable file/revision that motivates the proof.

Now read the actual formal statement in the current source. A correct source
proof of `A → Step → B` does not discharge `Step`. If the native target requires
`A → B`, integrate a smaller source-level lemma only after identifying what
`Step` becomes and how it is proved. If it does not fit, retain a named smaller
theorem or an explicit obstruction rather than weakening the native target.

### Checklist for a candidate freeze

Run these declarations in the existing environment before committing to a long
proof:

```lean
#check @SquareIce.FullPlaneWalk.SmallMassMassiveResponseLogBounds
#check @SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.axisResidualBudget
#check @SquareIce.FullPlaneWalk.NormalizedPlanarCurrentResidueBridge.quenchedNormalizedPlanarIntervalCurrentResidueControl
#check @SquareIce.FullPlaneWalk.CorrectedNaturalProjectedResidueVersion.ProjectedResidueRightVersion
```

If a name in this print-list has been renamed or differs in the live source,
inspect/import its actual file instead of forcing it to elaborate. Target
permissions and instances need to be confirmed against the active source rather
than a historical message. The fixed root is Lean 4.33.1. Do not upgrade the
toolchain or `/opt/mathlib` to match a foreign repository.

## 3. Critical path A: trial, residual and physical small-mass response

### Existing native leverage

Read complete bodies of:

- `ActualTiledAxisResidual.lean`, which already has a genuine environment-
  marginal `D.H` trial at rate one and datum `pair(e_i,s • e_i)`;
- `CellMassiveResidual.lean`, for `abs_massiveResponse_sub_cellResponse_le_sqrt`
  and the logarithmic sequence gate;
- `CellMassivePoincareBudget.lean`, for `hceliso`, the offset mass/cell
  comparison and common scale $\lambda r^2 s^2=1$;
- `ProjectedTrialEnergy.lean`, for the original local potential/gradient
  expression and orthogonal offset-fibre defect;
- `ActualOmittedStream.lean`, for the strong omitted stream and all three
  omitted-forcing coefficients.

The new residual dictionary is exactly a twice-scaled actual resolvent residual
for `D.phi i`. Its full inverse-$H$ energy estimate remains

$$4\lambda U + 8Z + 8R_{\rm stream} + 8(2\lambda)^{-1}N_{\rm forcing}^2.$$

The estimate $5-2\sqrt6$ in the half-error client is only the sharp critical
budget. It is not a changing-cell estimate, and no actual square-ice example is
asserted to have that budget.

### Native next target, with multiple workers

Split as follows:

1. derive the *complete* actual tiled-axis residual at common scale, including
   `hceliso`, `hdecomp`, `hscale`, omitted stream, omitted forcing and all
   nonlocal terms, not replacing the omitted residual by an omitted stream;
2. compute exact energy/source equations for that same minimizer with nonzero
   stream, in the correct solenoidal/interior convention;
3. prove all sufficient upper bounds for its locally averaged potential,
   residual current, gradient and projection defect;
4. separately formalize the lower/logarithmic moment input, whether it is an
   external result after an applicability audit or a new native computation;
5. apply either `two_scaled_hMinusEnergy_actualResidual_le_celiso_commonScale`
   with omitted stream recorded correctly, or a new variant retaining the full
   omitted stream *and* actual `N_forcing`. Record exactly which design is used;
6. instantiate the actual source `D.phi i` on one fixed mass and axis, then on
   both axes for a whole governing scale family with common $\rho,\eta,c,C$.
   No one-period proxy may be relabelled as the actual model.

**Exit from this track only when one of these holds:** implementation of the
actual changing-cell common-scale theorem and an honest client at a concrete
nonzero model, or a named mathematical obstruction identifying exactly which
hypothesis (for example offset mass, conditional sign, radius or energy decay)
remains indispensable. Avoid restarting the proof with irrelevant global
Markov-semigroup wrappers: they do not produce the physical norm.

For the nonzero-stream trial, never assume a constant cell matrix, scalar off-
diagonal block, isotropy or cell-uniform nondegeneracy. Compare the standard
one-copy weighted boundary convention with solenoidality at all vertices,
rather than “correcting” a matrix by hand. Each orthogonal offset defect must
remain subtracted in the energy identity until estimated.

### Wave 93 completed substeps

Read `SquareIce/Analysis/ActualTiledAxisCommonScale.lean` and
`SquareIce/Analysis/ConstantStreamCoarseResponse.lean` before assigning this
track again. The common-scale residual and primal budgets are now proved,
including all omitted-stream and omitted-forcing terms. The exact full
nonzero-stream coarse operator and corrector-flux/source equation are also
available, with mixed blocks and residual-transformed gap intact. They leave
the actual changing-cell/scaled statistics and small physical response open.
Do not repeat these calculations under a new name. The next assignment must
supply a new scale-dependent physical statistical estimate or a sharply
checked obstruction, not just another conditional budget cap.

## 4. Critical path B: natural covariation, optional sampling and brackets

### The common-event version, used correctly

`CorrectedNaturalProjectedResidueVersion.lean` is a conditional reduction with
three distinct statements which must not be conflated:

- fixed-time AE equality between `R_t=P_t` is enough for conditional-expectation
  and martingale congruence;
- **one common all-time AE event** is needed to compare sample values at
  arbitrary jointly optional bounded times;
- for the indicator construction, `Gᶜ` and all relevant null sets must be
  visible in every joint natural past so that `G.indicator P` is strongly
  adapted. Constant-on-exceptional-path right continuity is not adaptation.

The diagonal singleton spike proves that fixed-time measurable, integrable AE
representatives cannot simply be intersected over uncountably many times. At
time `1/3` its point value is one and right-limit zero. An actual physical
projection analogue is not asserted: this isolates a logical quantifier gap.

### Next exact goal

Pick one physical occupation candidate and prove:

1. its strong predictability/adaptedness, not only adaptedness at finite times;
2. local bounded variation, zero at the origin and a càdlàg version;
3. an equality on a finite natural grid with the relevant covariation, including
   both axes and same-block mixed terms; and
4. the normalized remainder for subsequent integral or
   `condExp` correction, keeping all unfinished self/cross terms.

Wave 93 proved the left-continuous-to-predictable theorem and the diagonal
finite-grid identity under explicit `R,hnull`. Wave 94 subsequently discharges
the projected-current residue almost surely at every deterministic time via
signed kernel cancellation, giving its martingale projection and the diagonal
occupation-only compensated square under those same explicit inputs.
Read `CorrectedNaturalNormalizedGridOccupation` and
`CorrectedNaturalProjectedCurrentMartingale`; do not repeat those proofs.

This cancellation is **not** the assertion that the residual path is zero.
`CorrectedNaturalPrefixLoss` and the explicit two-axis collision rule out their
respective unenriched nonzero-corrector decoders.
`CorrectedNaturalCorrectorMarkedVisibility` shows what an explicitly enriched
observation can recover on a good one-arrival stratum, but not why those marks
would be available in the old filtration. Thus it neither repairs `R,hnull`
nor produces arbitrary-prefix visibility. Use that contrast rather than
repeating the old counterexample or treating its alternative as a discharge.
Normalized planar refinement and common conditional covariation are still open.

Then and only then attempt the full typeclass
`CorrectedPredictableCovariationCondition` with one common measurable continuous
representative `B`. If the grid equality requires null-completion of a natural
filtered space, expose it as an explicit predecessor rather than hiding it in
`condExp` simplification. A conditional version like `hPcont`, `hRcont` or
`hAcont` is not a proof of that regularity. An every-path theorem is stronger
than an AE version, and fixed-horizon UI is not all-time UI.

## 5. Critical path C: changing-cell statistics, tightness, and spatial exit

### Where the budget enters

`NormalizedPlanarCurrentResidueBridge.lean` uses the positive raw horizon
`(T q).toNNReal`, inverse-square residue control and an annealed fourth-moment
penalty. Its common AE convergence requires:

- `hRint`: actual residue controls integrable for the environment;
- `hEint`: explicit envelopes integrable for the environment;
- `hRsum` or `hEsum`: the corresponding annealed summability.

These genuinely separate hypotheses allow one Tonelli event per quantity, with
one straightforward squeeze of the sharp planar term. They do **not** prove the
physical moments are summable or that residues are conditionally negligible.
The next lemma should be the actual evaluation/normalization
$\mathbb E[r_n^2 s_n^6/T_n]$ for the relevant field, not a further introduction
of a new surplus envelope with no input.

### Spatial exit before tightness

Use this sequence:

1. prove exact closed/boundary-adjusted escape-set definition, nesting and
   optional-time measurability for actual raw paths;
2. exhibit overshoot/at least one-step geometry and arrival indexing correctly;
3. use bounded continuous-path images to prove an integer radius exists;
   prove nested exit-horizon intersection is empty appropriately;
4. *deduce* the probability of unbounded escape only from supplied finite-hitting
   or finite-exit data, not by relabelling a topology identity as probability;
5. prove the finite-cell/order-$k$ maximum/cover estimate required to remove
   the corrector, then compare with finite-dimensional and $J_1$ limits.

Whitt's criterion needs the predictable covariation and actual jump conditions
together. A jump condition by itself does not imply Aldous control, tightness,
an FCLT, or a statement about the *sum of coordinate interval suprema*.

## 6. Critical path D: consistent conditional statistics

For external-package decisions, keep explicit:

- balanced torus measure versus zero-winding unit-weight measure;
- exact conditional quadrant/event density and its positivity in the limit;
- torus-to-balanced-torus and torus-to-cluster densities, not just a formal PMF;
- ordinary height increments versus phase-augmented component signs;
- zero-winding canonical normalized height versus unanchored environment
  representatives;
- all relevant AE sets for component finiteness and conditional sign laws,
  sampled representation rate and `sbar`.

`AEActualBandData` is the permissible carrier for the intended conditional-data
pack. A universal `ActualBandData` cannot be manufactured for every environment.
Wave 93's singleton actual-band height-edge formula and finite-orbit sign
computation are now integrated. That orbit has nonzero signed mean and is not
reversal preserving, so it is only a finite client and an applicability
obstruction—not the full-plane DKKLM law. Read `ActualSingletonBandSign`
before designing another sign client, and prefer the still-missing
nonsingleton/full-plane conditional geometry or a precise uniform-density
convergence theorem. A balanced lower comparison additionally needs the
density floor, while an upper comparison needs the entire complement.
If the conditional independent signs are not available in the complete native
model, use the external clause *explicitly*, or construct its consequence at a
small finite torus and identify what remains. Do not transpose the independent
nonconstant PMF constructed at one outer-east vertex into an independence of
whole spatial corrector fields.

## 7. Exact GitHub resources and adaptation routes

The pins below retain project-specific semantics. They are immutable versions,
not claims that upstream heads compile here. Unless stated otherwise, the review
precedent is **inspection only**; do not compile or import a foreign OLean.
Always reread the selected whole proof body before any adaptation.

| Source and exact revision | Useful mechanism, exact file(s) | What adaptation must add / must not claim |
|---|---|---|
| [`facebookresearch/atlas-lean`](https://github.com/facebookresearch/atlas-lean), `47c3de095f794cbbc4a749c1cacedb091bee7fe2`, Lean 4.36, Apache 2.0 **plus the complete preceding ML-use restriction notice** | `MathlibExt/Probability/Martingale/ConditionalVarianceCLT.lean`, `MartingaleTightness.lean`, `AldousD.lean`; also the underlying Lenglart proof | Use floor-conditional-quadratic variation, step-process/J1 packing decomposition, and the right Aldous truncation. The exposed `AldousD` proof explicitly assumes Aldous/Lindeberg/jump conditions; it does not verify SquareIce's conditional correction, bracket, or joint-count realization. Preserve the full licence on every expression-level port. |
| [`nitromannitol/IDLA-Cylinder-GFF`](https://github.com/nitromannitol/IDLA-Cylinder-GFF), `0fd17ded556a4b952453df7139a119a52d6a997d`, Lean 4.32, Apache 2.0; and [`nitromannitol/Lattice-Probability`](https://github.com/nitromannitol/Lattice-Probability), `fcfd4332bc9051cf5a6bbabe73e334df3bf28e76` | McLeish's conditional array truncation/proof assembly and Freedman bounded-increment inequality, with the relevant dependency files, not only the adapter | Turn into actual finite-grid predictable conditional variance, not a generic zero-current moment. Require source proof consistency and square-integrability before selecting a Brownian limit. Does not establish the actual joint bracket or changing scale. |
| [`nitromannitol/critical-long-range-conductance`](https://github.com/nitromannitol/critical-long-range-conductance), `a1c5ccd14a43495803355f49e532e898417b6dcb`, Lean 4.35-rc2, Apache 2.0 + NOTICE | `LongRange/Walk/KillingRemoval.lean`; `LongRange/Support/Prob/BrownianDirichlet/LargeBallExit.lean`; `LongRange/Support/Prob/Cadlag/HalfLine/AldousFinite.lean`; `LongRangeHeat/Aldous.lean` | Adapt killing/first-exit, nested closed-horizon, finite-cover, product moment/factor-correction and final escape bounds only. Statements retain compactness, ellipticity/conductance, Ethier–Kurtz/Nash–Davies or continuous-limit assumptions specific to those models, not square-ice statistics. |
| [`nitromannitol/Percolation-Cluster-Homogenization`](https://github.com/nitromannitol/Percolation-Cluster-Homogenization), `14d0d209af3261da9a24da0e3f41426c69237885`, Lean 4.32, Apache 2.0 | `PercolationClusterHomogenization/Proofs/Cluster/{SobolevFold,SobolevCube,SobolevMeanZero,SobolevZero}.lean` and relevant Caccioppoli/reverse-Hölder files | Adapt the reflected triple-cube/product-cutoff mechanism. The inspected `SobolevFold.lean` has fibre cardinal $3^d$, so the native planar bound is at most $3^2=9$ per original point. First instantiate exact weighted joined-grid moment/energy definitions including boundary bonds; no direct free integer-cube theorem. |
| `HighContrastHomogenization`, `7a13dbcd8d6609264a713373f5c69ceeac870472`, Lean 4.35-rc2, Apache 2.0 | Actual coarse-matrix averaging, source/parent transport and centred cancellation | Harness coefficient expansion only after obtaining nonzero-stream coarse entries and covariance residuals. Upstream's unit range, coarse ellipticity, independent-product bounds, positive normalizer and appropriate centre/zero property are unproved in square ice; do not assert them. |
| [`scottnarmstrong/elboim-sly`](https://github.com/scottnarmstrong/elboim-sly), `3191c5f9c55c0662ee0bc92b8c79ff27f22f7d46`, source Lean 4.35, Apache 2.0 | `ElboimSly.Paper.Heavy.Six.lean`: `greedy_separated` and `es6_six_of_blockprob` | Separate local finite-clique packing from countable global independence. Its real hypotheses are local blockwise bad probability and independence of separated events, not arbitrary clock increment independence. Re-elaborate pinning in the native finite model rather than carrying upstream OLeans. Do not use it as a substitute for spatial correctors. |
| [`TauCetiProject/TauCeti`](https://github.com/TauCetiProject/TauCeti), selected PR36784 revision `85cb88f567651e41d29f2ac3100d1b3d7ed92b58`, Apache 2.0 | `TauCeti/Probability/Martingale/ContinuousStopping.lean`, optional sampling and dyadic-ceiling convergence; different later Lean series than the project | Re-use CE-UI, raw-filtration right-continuity and set-integral identification. The actual theorem uses **strong progressivity plus almost-sure right-continuity**; an AE path restriction alone does not build a progressive modification. Its PR/closed status is provenance only, not proof admission. |
| [`cgarryZA/LevyStochCalc`](https://github.com/cgarryZA/LevyStochCalc), `59d2f3a8da3b6bb807e595b26721177099622dc3`, Lean 4.32, Apache 2.0 | `LevyStochCalc/Martingale/RightCont.lean`, `LevyStochCalc/Martingale/SquareCompensator.lean`; Brownian/Poisson-region support files as needed | Useful for conditional increment square based on past-event set-integrals and a right-L1 filtration change. No new actual compensator or raw clock independence is thereby supplied; issuance of that object remains native work. |
| [`Cimino10/FejerProject`](https://github.com/Cimino10/FejerProject), `339e782c23aa9e831d11036d601e945fed5e18f8`, Lean 4.34-rc2, Apache 2.0 | `FejerProject/Fejer.lean`, which has an independently successful native probe here | Use exact normalized nonnegative Fejér means, exact mass-one/off-origin decomposition and a $C^2$ one-periodic second-derivative coefficient bound. Then replace desired estimates by a raw-action norm-closure operator approximation. Does nothing for a discontinuous singular sawtooth, let alone augmented-action CCW. |
| [`TauCetiProject/TauCeti`](https://github.com/TauCetiProject/TauCeti), `781a1ed67b94206acb2f2305182fcfc924b33493`, Lean 4.37-rc1, Apache 2.0 | Exact continuous-torus Fourier-diagonal/multiplier results/actions relevant to an orthogonal-basis multiplier norm | Choose this route for the **one-dimensional Wiener theorem**, beginning with the actual diagonal operator norm; do not apply continuous Euclidean Mikhlin conditions to the raw augmented square-ice action. Corresponding higher-dimensional augmented CCW remains unproved. |
| [`zijie123123/PottsDiscontinuity-lean`](https://github.com/zijie123123/PottsDiscontinuity-lean), `435fb57856860eda7a65c8fec9e5fb29eff2b46b`, Lean 4.35-rc3, Apache 2.0 | `SixVertex/Defs.lean`, directly probeable definitions | Build only an `IceEnvironment`/`IceRule`, finite torus and winding dictionary. A vertical half-filling is horizontal zero winding; balancedness and both-zero-winding are separately derived. Perron support/exploration pieces do not imply DKKLM-balanced limits or component signs. |
| DKKLM/DCHLRR/Ray–Spinka original papers and the inspected `openai/math` six-vertex preprint material | Paper statements versus proof mechanisms | No reviewed DKKLM/DCHLRR proof package supplies the intended balanced/Gibbs, conditional independent sign, radius-tail or generalized augmented Mikhlin conclusions. A project with the right paper title is not evidence of the missing required native statement. Withhold new imports until exact source declarations have been inspected against current public pins. |

### Sources that are useful only with careful non-duplication

- **LightLike**, `a5544ed56670e2059e494b00ca39a1490e4ddf4e`:
  proper regular-variation Karamata power asymptotics apply to a different
  target. Do not strengthen the paper's two-sided $\sqrt{\log}$ bounds to a
  regular-variation conclusion solely to use it.
- **MarkovProcess**, `2486404169c10c774164626503aba4ed7c1f0da5`:
  semigroup/resolvent/integral constructions are useful patterns, but native
  tilt/resolvent/Hessian work already covers their main role here. Do not
  repeat generic C₀/Feller definitions and call this physical response.
- **SuperdiffusionCLT**, `86a3370af08834e804bbb307b6f10e9157036dbe`:
  finite telescoping and recurrence induction can help, but complete
  independent-shell/Gaussian/strong-moment `hRec` hypotheses are not square ice.
- **Riesz-Gases**, `5569eefb2686e745f3c425cd7635f30ef9e3d3f3`:
  torus/Parseval patterns can be retained, but that specific probe failed at
  `parseval_realCoeff_aux` unchanged. Do not report a drop-in theorem.
- **lean-spherical** at the already documented revision; and the existing
  `vltanh/lean4-harmonic-analysis` source: good Euclidean Fourier formalization
  structures, no augmented-lattice replacement. Restrict searches/ports to the
  smallest needed property, not continuous versions of entire Mikhlin packages.
- **Percolation-Rigidity**: its cell/potential/heat mechanisms are instructive
  only after checking percolation-to-square-ice source data and boundaries.

### Explicit exclusions and cautions

- `RemyDegenne/brownian-motion`: at the inspected revision, the Doob–Meyer
  definition/predicate and key `IsLocalSubmartingale.doob_meyer` body are
  sorry-backed. Do not admit such a proof or port its transitive dependency
  without an independent closure audit; other parts, including optional
  sampling, may also carry placeholders.
- **ErgodicAverages**: no licence found at the pinned ref; no adapter is used.
- **AHMADALIPARR/levy-characterization-lean**: AGPL licence and custom
  characteristic-function axioms behind cited statements; do not use as proof
  evidence for principal claims.
- **TrishenGunaratnam/sixvertex-formalization**: an overall licence for the new
  code was not resolved in the existing review. Do not copy statements merely
  because a nested package contains another directory's LICENSE.
- The **Colomo–Pronko** archived Lean code lacks a distinct ancillary-code
  licence in the existing review; an article's CC BY licence should not be
  silently reinterpreted as unrestricted code permission.

Licence notices are not paperwork to be discarded. Where source text or close
adaptations are retained, preserve attribution/version/file notices as part of
the new source header and provenance. Do not treat a public repository as
licensed by default merely because GitHub permits downloading it.

## 8. A route that is native mathematics, not agency laundering

### The one-dimensional Wiener/truncated-sawtooth route

The next obstacle is **not** another re-derivation of the one-dimensional
jump obstruction. `WienerSummableObstruction` is now integrated. A summable
kernel has a continuous trigonometric symbol, and the module proves the
necessary open-neighbourhood multiplier-norm estimate using an indicator on
circle $L^2$. At the two sides of the sawtooth jump it gives
$\operatorname{dist}(W_K,\operatorname{reciprocalOperator})\ge\pi$
for every summable $K$, rules out operator-norm approximant sequences, and
computes exact $\|\operatorname{reciprocalOperator}\|=\pi$. Do not substitute
an $L^2$-representative approximation: it does not repair this operator-norm
obstacle. Also do not turn the negative result into augmented transference.

For arbitrary singular sheets, subsequently prove:

1. exact raw/phase translation correspondence with the augmented action;
2. compatibility of this particular raw $L^2$ and phase Hilbert norms;
3. a summable approximant whose operator/norm convergence is genuine (or an
   explicit obstruction at that norm/interface, if the same argument applies);
4. only then use the norm-closure transference theorem.

Fejér solves the **globally regular** symbol problem, not this singular-
multiplier problem. A general Mikhlin/Amri–Kerfaf/CCW library cannot be
shoehorned into this route without checking the carrier or action.

## 9. How to accelerate one wave without degrading acceptance criteria

### Proportional swarm work

Use approximately 6–8 workers only for genuinely disjoint goals. A packet should
have exactly one mathematical proposition and source file family. Include its
native proposition, named inputs, allowed dependencies, private directory,
own declarations, nonzero or counterexample client, and interruption rule if
the statement cannot be established. If it rejects an approach, record the
obstruction instead of silently changing targets. Do not give another worker
the same direction under a fresh synonym.

Wave 93 used that partition and produced six accepted bounded submissions
plus two late reviewed artifacts. The common-scale budget, nonzero-stream
coarse response, normalized diagonal grid identity, exit topology,
balanced-density comparison, whole-fix-split clock law, singleton actual-band
signs and one-dimensional Wiener obstruction are all integrated. Do not
restart this packet or recreate its definitions under slightly different names.
See `WAVE93.md` for the exact 169 declarations and nonclaims.

A subsequent packet should select from **genuinely downstream** questions:
actual `R,hnull` construction and common projected-residue regularity;
the remaining product-correction martingale or normalized negligibility;
planar off-diagonal refinement; actual changing-cell scale statistics;
balanced cluster event-density convergence with the separate complement;
spatial exit probabilities/corrector cover (not topology again); and a new
raw/phase augmented norm compatibility statement (not the 1D jump bound again).
Do not have all eight members write independent cutoff enumerations. Each
assignment should own one proof mechanism, its actual remaining input and
a nontrivial applicability or obstruction client, rather than a renamed
conjunction of existing declarations.

### Lower-cost iteration

The full root should be built only after the candidate's cheap gates pass:

1. environment/source name check against the current import tree;
2. elaboration of the new declaration and a minimal dependency/client;
3. fresh candidate OLean in a member-private cache overlay;
4. exact pinned baseline plus candidate aggregate;
5. direct and aggregate full-`@` signatures together with independent axiom logs;
6. only after reading/solving any mathematical gaps, integration and complete
   root build/audits.

That preserves the benefits of a small warm build without using compiled output
as mathematical approval. Do not repeatedly delete caches, run `lake clean`, or
rebuild `/opt/mathlib` or dependency trees.

## 10. Reproduction pattern for workers

The following is a **pattern** rather than an executable drop-in script. Adjust
exact names and artifact inventory for the assigned module. Source revisions
are full 40-character commits. The root cache is private and linked, not edited.

```sh
set -euo pipefail
REV=fc45b0e8c2104a2bd45a65abc51e43d18d9609c5
ROOT=$(git rev-parse --show-toplevel)
W=.ultramath/NEW_SWARM/mN
mkdir -p "$W/.scratch/tmp" "$W/replay/cache-overlay" "$W/logs"
cd "$W"

# Verify the source graph and record pin/toolchain; don't write /opt/mathlib.
git -C "$ROOT" rev-parse HEAD
lean --version
python3 - "$ROOT/lake-manifest.json" <<'PY'
import json,sys
p=json.load(open(sys.argv[1]))
m=next(p for p in p['packages'] if p['name']=='mathlib')
assert m['rev']=='0df444a360eaa60ab8c11dca51a86af692955474'
PY

# Absolute symlinks to the baseline cache. No root source is an output path.
cp -as "$ROOT/.lake/build/lib/lean/." replay/cache-overlay/
export TMPDIR="$PWD/.scratch/tmp"
export LEAN_PATH="$PWD/replay/cache-overlay${LEAN_PATH:+:$LEAN_PATH}"
ROOT_OLEAN=replay/cache-overlay/SquareIce.olean
if [ -L "$ROOT_OLEAN" ]; then unlink "$ROOT_OLEAN"; fi
git -C "$ROOT" show "$REV:SquareIce.lean" > replay/SquareIce.lean
lean -o "$ROOT_OLEAN" replay/SquareIce.lean

# Principal/client are already in mN/SquareIce/... with complete native imports.
lean -o replay/cache-overlay/SquareIce/Category/Principal.olean \
  SquareIce/Category/Principal.lean
lean -o replay/cache-overlay/SquareIce/Category/Client.olean \
  SquareIce/Category/Client.lean
lean audits/WaveNPrincipalAudit.lean > logs/direct-audit.log 2>&1

# Append only the new imports to exact root source. Compile that aggregate.
{ cat replay/SquareIce.lean
  printf '\nimport SquareIce.Category.Principal\nimport SquareIce.Category.Client\n'
} > replay/WaveNAggregate.lean
lean -o replay/cache-overlay/WaveNAggregate.olean replay/WaveNAggregate.lean
lean audits/WaveNAggregateAudit.lean > logs/integrated-audit.log 2>&1
cmp logs/direct-audit.log logs/integrated-audit.log
```

Guard the replay:

- every public declaration has `#check` with a full-`@` schema and
  `#print axioms`;
- allowed axioms are exactly `propext`, `Classical.choice`, `Quot.sound`;
- reject `sorry`, `admit`, custom `axiom`/`constant`, `native_decide`, `unsafe`,
  `opaque`, and any foreign OLean or source-private assumption disguised as a
  proof;
- keep a failure log if an audit fails at any point;
- compare all pinned sources, artifacts, root status, and toolchain before and
  after. A changed manifest after legitimate package edits must be explicitly
  acknowledged, rather than overwriting old evidence silently.

For the final integration, do not copy the private candidate's umbrella. Only
the new sources and registered independent audit files are integrated into
`SquareIce.lean` and the verifier registry.

### Commands at full root

```sh
mkdir -p .scratch/tmp
TMPDIR="$PWD/.scratch/tmp" python3 scripts/build_square_ice.py --incremental \
  > results/formalization/BUILD_NEW_COUNT.log 2>&1
TMPDIR="$PWD/.scratch/tmp" python3 scripts/verify_square_ice_additions.py \
  > results/formalization/verification/run-NEW_COUNT.log 2>&1
```

The current `--jobs 2` audit parallelism is fine for most audits. For especially
large elaborations use sequential candidates or `--jobs 1`; competing member
compilations and the full root should not be scheduled while resources are tight.
Do not raise heartbeat limits just to fake an elaboration speedup. If it is
already 1,200,000–1,600,000 for a candidate, changing that requires a stated
reason rather than hiding new performance cost.

## 11. Statement and quantifier checks before integrating

For every candidate, reread the actual proof body *and strongest theorem
signature*, not just the theorem name:

- Is the intended stationary model actual zero-winding/balanced/DKKLM state or
  an arbitrary `StationaryModel`?
- Is `F.bound` being confused with a maximum of changing physical correctors?
- Is a raw clock's independent increment being misused as spatial corrector
  independence?
- Is the right time product $(Tq)$ and its `.toNNReal` shared across terms?
- Do annealed and quenched integrals include both the corresponding measures?
- Is the continuous-progressivity hypothesis pointwise, AE, or merely
  fixed-time AE? Does the statement assume null completion explicitly?
- Is a positive endpoint identification anchored from above, rather than
  invalid lower-mass continuity or mass-zero convergence?
- Do boundary rows/columns retain every endpoint factor one-half and genuine
  full row/column mass? Are both axes distinguished consistently?
- Do both omitted-stream and omitted-forcing terms remain?
- Are support positivity/probability densities nonzero at all requested weak
  cluster points? Are off-support conditional expectations excluded as desired?
- Are equalities between vectors, norms, second moments and first moments
  correctly distinguished?
- Is the desired log threshold uniform for **every** $\lambda$, not merely one
  positive nonincreasing sequence?
- Is the minimizer claimed a physical minimizer or only an absorption-function
  critical point? Does the generated optimization fact exclude nonattainment
  when needed?
- Is there a classic `ActualBandData_isEmpty` compatibility violation?
- Is `CitedExternalInputs` simultaneously understood at one model and `sbar`,
  not as three unrelated stationary models?

A theorem proved by introducing a new premise is **not** equivalent to the
principal missing theorem. Measurements such as direct probes, audits and counts
are supporting receipts, not clearance to describe an implication as complete.

## 12. Staging and integration discipline

- New work belongs to a unique member directory; one module per coherent API.
- Baseline-dependent helpers should normally be `private` unless intentionally
  exported, to prevent collision with another candidate or root serializer.
- Use a no-overwrite check before copying source/audit files into the root.
- Put new audit sources under `tests/square_ice` and add them exactly once to
  `AUDITS`, keeping `len(AUDITS)==len(set(AUDITS))` true.
- Add actual new imports to the umbrella, then copy public declarations from
  the direct audit with the **correct root namespace** into the merged wrapper.
  Validate uniqueness of all base/new wrapper probes.
- Do not keep an old sed/RG-generated wrapper which contains short identifiers
  learned from a namespace-local direct audit; qualify them from the outset.
- Hash new sources and direct audits before rebuilding. All baseline sources and
  cache artifacts outside the new overlay must be unchanged after replay.
- Generic command-runner or shared baseline hydra may snapshot changes beyond
  selected paths. When they detect a root change, preserve the receipts and
  deliberate staging commit rather than restoring by force. Future candidate
  overlays use the exact `git show REV:SquareIce.lean` baseline plus imports.
- Source-document edits after a replay affect manifest hashes; regenerate and
  remove the known mismatch explicitly. Do not substitute empty hashes or treat
  startup recovery after a changed live umbrella as a clean root pass.
- If there are diagnostics from old client modes/conventions, correct those in
  old definitions or patch instructions with proof-level disclosure. Do not hand
  reconcile alternative solenoidal/boundary matrices inside unrelated modules.

After integration and a complete gate, document actual counts by *freshly measured
module/import/artifact and audit log*. Keep first-failure logs even for packaging
errors. Commit only an explicit whitelist of source files, audits, receipts and
documentation; don't automatically add untracked histories, scratch, attachment
materials or `.ultramath` worker trees.

## 13. Short command for working on the main targets

Next native assignments should **not** be "formalize GFF/Whitt/Doob–Meyer/GRF
entire from package X." They should be formulated like these:

1. Beginning after `CorrectedNaturalNormalizedGridOccupation`, instantiate the
   actual square-ice `R` prefix reconstruction and `hnull` visibility or isolate
   a demonstrated incompatibility. Prove a common projected-residue right version
   and then the exact remaining correction-martingale/negligibility condition;
   do not just restart the finite-grid identity.
2. Expand the normalized Hermitian diagonal grid identity to genuine planar
   off-diagonal covariation with all same-block cross terms and terminal
   normalization. If the chosen polarizer creates an extra residue, retain and
   bound it explicitly.
3. Instantiate the common-scale dual/primal bound at one actual changing
   square-ice field, retaining the strong omitted stream and complete forcing.
   Prove a new scale-series/small-response fact or exhibit mathematically the
   needed missing height/gradient statistic. A renamed fixed-cell test is not
   that milestone.
4. Extend `RawSpatialEscapeTopology` by an actual probability/escape or
   finite-cover rate. Only then compare it with a weak limit and corrector
   localization. Another closedness identity is not progress.
5. Supply convergence/nonvanishing lower control of the actual balanced
   conditioning densities along a selected compatible cluster and still retain
   the complementary-winding upper piece. Supplying the new singleton orbit
   again, without torus-limit data, is not this target.

These specific pieces genuinely shorten the remaining proof. Extra wrappers
with unchanged missing inputs merely lengthen the root and obscure the status.
Whole-clock fixed-split independence and the one-dimensional Wiener distance
obstruction now exist as well; neither should be reformulated as a substitute
for one of these native statistical inputs.

## 14. Completion gates that cannot be skipped

To claim **conditional QIP**, every field of
`CitedExternalInputs → qip` must be an exact external-citation clause with
original applicability checked onto the actual square-ice law; all other gates
must be proved natively. Do not insert `qip`, physical $\sqrt{\log}$ response,
normalized predictable covariation, changing-cell Moser/spatial-maximum bounds,
conditional negligible defect, qerr/qbrsum statistics or tightness as new
external citations merely to shorten the remaining proof.

To claim **the main moment theorem**, the actual full-plane annealed second
moment and physical scale must be shown to satisfy the appropriate Laplace and
eventual-time logarithmic bounds, with the real resolvent and physical response
on the same model. A separate Karamata power result or a local positive response
on an unrelated periodic model is not this theorem. QIP does not automatically
give main-moment bounds by a theorem-name implication; they remain separate
assemblies.

To claim a new fragment, always require both:

- native elaboration, audited theorem prose, correct non-warning statement-level
  proof scope and permitted axiom reports; and
- exact named remaining assumptions, quantifiers and remaining gaps.

The distinction between proved fragments, conditional reductions and literal
paper completion is what permits accelerated work without sacrificing
correctness. More sources or higher module counts cannot substitute for that
division.
