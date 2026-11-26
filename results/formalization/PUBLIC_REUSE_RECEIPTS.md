# Immutable receipts for public Lean mechanism review

## 1. Purpose and scope

These are the source receipts behind the mechanism-level review in
[PUBLIC_REUSE_PLAYBOOK.md](PUBLIC_REUSE_PLAYBOOK.md). The corresponding
native obligations are in [REMAINING_OBLIGATIONS.md](REMAINING_OBLIGATIONS.md).
They record what was actually checked in the accepted `smwvpd50h` research:

- immutable revision, source paths and concrete theorem/proof mechanisms;
- actual `lean-toolchain` and the important dependency pin or mismatch;
- licences and relevant source hashes; and
- native probes, inspection-only results and proof/applicability failures.

**These receipts do not certify transplanted code, full upstream packages,
transitive axiom closure, or principal square-ice theorems.** Foreign
package/compiled artifacts never entered native imports. Root verification
currently passes 581 audits in 785 local source files with the standard three
axioms only. The proposed `CitedExternalInputs → qip` theorem and
`MainMomentStatement` remain open.

Inspection/search timestamp: 2026-11-25. Exact dates of snapshot revisions
should be obtained from those revisions. A CI success at a particular commit is
additional evidence about upstream, not a substitute for native Lean proof,
full axiom checks or a review of underlying pieces fetched via adapters.

## 2. Source review table: probabilistic / CLT / localization directions

### Atlas — conditional variance, Lenglart and step-FCLT

| Item | Evidence |
|---|---|
| Repository | `facebookresearch/atlas-lean` |
| Immutable revision | `47c3de095f794cbbc4a749c1cacedb091bee7fe2` |
| Toolchain | `leanprover/lean4:v4.36.0`; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`—different from native Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` |
| Licence/status | `LICENSE` begins with the extra sentence: “Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models”, followed by Apache-2.0. Full hash `fc78801eadec58b04e0d5cabe735eb6808e23f47b0cb92b89b55792019b54131`. Preserve this full notice on expression-level reuse. Here use is inspection-only. |
| Files and real declarations | `MathlibExt/Probability/Martingale/{McLeishCLT,ConditionalVarianceCLT,MartingaleTightness,AldousD,FunctionalCLT}.lean` plus Donsker, LindebergFeller, ContinuousPathConvergence, ContinuousTightness, DoobLpInequality and BestPredictor. Key results: `tendstoInDistribution_martingale_mcLeish`, `tendstoInDistribution_martingale_condVar`, `tendstoInDistribution_fdd_martingaleDifference_floor_condVar`, `aldousCondition_of_martingaleDifference`, `tendstoInDistribution_arrayStepProcess`. |
| Source hashes (principal) | McLeish `cae316387307aa85af34f934471afb56a832ee9165a4ae42020a3566eb73cdda` (64 hex digits); conditional-variance `3f4659a03acc3f1dd2d1922722a7a693f4540d72e61ec3385c5c74410e45908e`; tightness `5d055a6b71264ff2b39b51d45f0e89c5a685f0f00a44f8d0dbd27eb8269e7acb`; AldousD `7c09d48c144bafbb9f2d6f44938ceb9fed16d120feda5a32f661141e53bee727`; older `FunctionalCLT` `9d997af1692691e6aa0d1d6da490feaa64abc09511976ec256cb0723c09c5505`. |
| Proof status / limit | Selected bodies and directly relevant support files have no exact placeholder-marker hits; upstream exact-SHA successful build and native-updated-tree state recorded separately, but no native re-elaboration. Current declarations include dependent conditional-variance math older summaries miss. `FunctionalCLT` retains explicit separability, Billingsley completeness and Borel/projection gaps. |
| Actual use here | Lenglart proof decomposition, conditional-variance hQV/finite-floor step theorem, tightness and FDD--polygon gluing. Avoid whole-QIP claims; discrete predictable variation, exact stopping-field and Lindeberg/Brownian FDD remain inputs. |

The upstream own-CI record gave workflow `45553028262`, job `138998406440`;
another concurrent job was in progress. A completed named build was not conflated
with all concurrent jobs, and was not independently rebuilt.

### IDLA and its underlying Lattice-Probability dependency

| Item | Evidence |
|---|---|
| Repository | `nitromannitol/IDLA-Cylinder-GFF` |
| Commit / toolchain / licence | `0fd17ded556a4b952453df7139a119a52d6a997d`; Lean 4.32.0; Apache-2.0. Pin has zero listed check-runs, so don't imply a current CI pass from its README. |
| Adapters | `IdlaCyl/External/Discharge/McLeish.lean`, SHA `4519b295a2e150129fc0f3d259924fe8f0b5fa0ce25a00c8580b4cbb0f0164dc`. `Discharge/Freedman.lean`, SHA `cf9c5b32d7b49a09866ad4fc27d59551b806a800c71800aa7f9d5668b7a35b55`. These forward assumptions to a library rather than proving independent endpoints. |
| Dependency manifest | It requires `nitromannitol/Lattice-Probability` at `fcfd4332bc9051cf5a6bbabe73e334df3bf28e76`, Lean 4.32.0, same Apache licence. Its pinned Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997` is not the root's `0df444a3…`. |
| Actual underlying statements | `LatticeProb/Prob/McLeish/MartingaleCLT.lean` `tendstoInDistribution_martingale_clt`: a discrete martingale difference array with uniformly mean-bounded maximal square, max increment tending to 0 in probability, and realized square sum tending to `σsq`. Both the general-volume wrapper and Cauchy-evaluated characteristic product/truncation were inspected. `LatticeProb/Prob/Freedman.lean` supplies bounded discrete increments and conditional-QV domination, not the physical unbounded path-current. |
| Underlying hashes | McLeish `978be26a5cb1889d1f71e769ddf4ae5c0021a32b24089cda6f35b67a4b6c8788`; Freedman `e9fafaa818f323e503ef2f71e18238ebeaa363bdc6cf8c2874c26120c428a997`. Their complete selected code was locally inspected without external compilation here. |
| Native interpretation | It supports predictable truncation and characteristic-product multilinear cancellation, but does not identify SquareIce's predictable covariation, normalize a random stochastic integral bracket, or prove tightness. No extra licence hides in the adapters (the underlying dependency had to be fetched separately). |

### Critical-long-range-conductance and first-exit patterns

| Item | Evidence |
|---|---|
| Repository/revision | `nitromannitol/critical-long-range-conductance`, `a1c5ccd14a43495803355f49e532e898417b6dcb` |
| Toolchain/dependencies | Lean 4.35.0-rc2; Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`; Lattice-Probability `721505023bc12a20241c73449ec33339fcf4555f` |
| Licence | Apache-2.0 plus a NOTICE, which was inspected separately from location text. |
| Files and hashes | `LongRange/Walk/KillingRemoval.lean` `c3ce1af681fd846e81b02eafe5862ff3ce36d03a61919b34d696bb94f90b5f2b`; `LongRange/Support/Prob/BrownianDirichlet/LargeBallExit.lean` `7054eb890b923614debbfadb75cbe4d61d9f67d8b7bb4f2ea09b8dea33207b39`; `ScaledExit.lean` `87b0e261ac65ef0b5a7fae110cab07f8dc62604b30a1f2990e88bb8f6041e36d`; `Support/Prob/Cadlag/HalfLine/AldousFinite.lean` `e46e7d745ea219c641abf999b6df813a8dc4b84414e4e5400a9ede2877c97b55`; `LongRangeHeat/Aldous.lean` `33727545c01af495c1faf4c933f93392f19b58af7df1dc4868d0df1f0e1a04d7`; `LongRangeHeat/InvariancePrincipleProved.lean` `c14e0617a16e9600b2ad691482514230d5ab0e39943b99f5cca4d8a1aaea54cc`. |
| Native adaptation | Use finite-cover/dyadic stopping approximation, local expectation/tail product bounds, killing/error limits and compact continuous-path large-ball arguments. **Not** an unconditional imported quenched invariance theorem: statements keep model-specific ellipticity, dyadic/compactness, Ethier–Kurtz, Nash–Davies and/or conductance hypothesis scopes. |
| CI/status | Exact-SHA source returned successful `build` and `compare` job records `138719459117`, `138720022003`. Those upstream statuses do not imply native compatibility. |

### LevyStochCalc and Brownian-motion precursors

`cgarryZA/LevyStochCalc` at `59d2f3a8da3b6bb807e595b26721177099622dc3`,
Lean 4.32.0, Apache-2.0. The useful proof bodies are
`LevyStochCalc/Martingale/RightCont.lean`, right-L1 filtration change;
`LevyStochCalc/Martingale/SquareCompensator.lean`, event-integral
`M²-A` compensation; and the Poisson region/quad-variation files whose
independence does not transfer to square-ice corrector ensembles.
Archive SHA `0173c154d42dd6a37fa355dd723c01fdb5901c0d692b81c2d5da9047b30d5c76`.

The original project `RemyDegenne/brownian-motion` at
`8fd8dc52830cdd07cf9cc8eadd533e284425fa6f`, Lean 4.36.0-rc2, Apache-2.0,
was read separately. Its auxiliary class-DL proof work is useful for
understanding the Doob–Meyer mechanism. **`IsLocalSubmartingale.doob_meyer`
at `DoobMeyer.lean:2970` is literally `sorry`, and `predQuadVariation`/local
quadratic-variation wrappers cannot be used as unsorry-free proof evidence.**
The inspected import subtrees include other placeholders including optional
sampling. A separate dependency/axiom-closure review would be necessary before
any port. This limitation is not an assertion that there is no correct proof
elsewhere; it is a correct description of the selected source body.

## 3. Source review table: cells/homogenization and Sobolev mapping

### Percolation-Rigidity

- Revision `0b11e694aaa28b906f7006d3cfe6486bf8ab1828`, Lean 4.32.0,
  Apache-2.0, with Lattice-Probability pinned at
  `7512f4fbbc3e3d3ecf3e1af8a450ca7f4f082069` (the parent repo's library is
  `81a5d257c8e410db227a6665ed08f64fea08e997`).
- Complete bodies read include `Rigidity/Proofs/Corrector/DarioCellEnergy.lean`,
  `Rigidity/Proofs/Poincare/MultiscalePoincareHolds.lean`, `BoxMaximal.lean`,
  `RandomBallSums.lean`, and `DarioStepTwoCapped.lean`; actual selected hashes
  are stored in `smwvpd50h/m5,SOLUTION,SOURCE_HASHES`.
- Useful only after checking conditions: local cluster potential equations,
  finite maximal overrides, geometric reflections, heat/dual moments and
  energy-comparison mechanisms.
- Not a substitute for Balanced zero-winding data, varying-face statistics,
  nonzero stream/skew rate fields or a signed boundary-compatible joined graph.
  Upstream CI run `45524063902` is a scoped upstream check, not my build.

### Percolation-Cluster-Homogenization

| Item | Evidence |
|---|---|
| Revision/toolchain | `14d0d209af3261da9a24da0e3f41426c69237885`, Lean 4.32.0; same Lattice-Probability source-version as above, Apache-2.0. |
| Core files | `PercolationClusterHomogenization/Proofs/Cluster/SobolevFold.lean`, `SobolevCube.lean`, `SobolevMeanZero.lean`, `SobolevZero.lean`, plus `Caccioppoli.lean`, `ReverseHolder{,Sobolev,Cube,Planar}.lean` and vendored LHCH lattice Sobolev. |
| Mathematical scope actually read | Fold-coordinate fibre bound, triple-cube reflection, the product cutoff, lattice Sobolev, arbitrary-boundary Poincaré/caccioppoli/reverse-Hölder/moving-normalization principles; not a direct integer join-Rect instantiation. Vendored weight normalization and classes vary from native two-copy weighted Rect structures. |
| Verification state | Exact upstream `lake build` / production-hole / axiom checks reported in CI run `45546131154`; only local source-inspection/hashing performed here. No claim is made that our Lean version or the root's placeholders are a clone of that successful package. |
| Native source-conservation boundary | Keep at most $3^2=9$ fold points per source point (two dimensions), $1/2≤edgeWeight≤1$, $1/4≤joinedWeight≤2$, total doubled mass `2*area U`, including boundary bonds under a $w(e)$ identity. Do not simply apply the external `IntegerCube.exists_latticeSobolevOn`. |

### HighContrastHomogenization

Revision `7a13dbcd8d6609264a713373f5c69ceeac870472`, Lean 4.35.0-rc2,
Apache-2.0. The source also has a different direct CoarseGraining dependency
pin from the separately inspected old `310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be`.
Read its matrix averaging, parent/child transport, matrix moment sum,
centred independent-word cancellation, local coarse response and cutoff
proofs. It is useful for principle-level coarse-matrix comparison, but has
explicit unit-range/coarse-ellipticity/independent-range and positive-normalizer
assumptions—not prerequisites known for SquareIce. Do not silently posit a
centred coarse matrix or delete its mixed covariance residual.

### DeGiorgi and smooth-test limits

`scottnarmstrong/DeGiorgi` at `4c1b3077d3782b24065184df4ba59501b2e56fc7`,
Lean 4.29.0-rc6, Apache-2.0; upstream CI run `24159537690` successfully
ran `lake build` at that commit. The majority of the iteration package is
continuous; its role here is only the geometric/exponent-stopping scheme,
not a scalar bregman or lattice graph theorem. A separate unrelated historical
`action_required` run would be a different commit and is not misused.

## 4. Sources with mixed or negative applicability

### FejerProject — an actual successful native probe

- Repository: `Cimino10/FejerProject`.
- Exact revision: `339e782c23aa9e831d11036d601e945fed5e18f8`.
- Toolchain: Lean 4.34.0-rc2; upstream Mathlib
  `85e3a25e006c35636f0e53b0e9296caca2685bc0`.
- Licence: Apache-2.0, licence hash
  `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4`.
- Body/hash: `FejerProject/Fejer.lean`, SHA-256
  `e5adbba176e6d7bcf600bd145a82f3680720b1eacccd80fd413b15acd1e9058f`.
- Complete proof structure reviewed: normalized squared prefix kernel,
  positivity, mass one, off-origin concentration, integral convolution and
  uniform continuity.

**The complete file compiles under our native Lean 4.33.1**, and five appended
`#print axioms` declarations independently print only
`propext`, `Classical.choice` and `Quot.sound`. This establishes a source-level
native probe, not a SquareIce root import, plain-feasibility of every
transitive package, or uniform approximation to an $L^2$ sawtooth.
Use only for globally continuous/$C^2$ symbols, with the complete normalized
circle derivative and Fejér-weight dictionary. Attacker/placeholder scans give
no evidence without corresponding elaboration, which was actually done here.

### Other Fourier sources: finite applicability

- **TauCetiProject/TauCeti** `781a1ed67b94206acb2f2305182fcfc924b33493`,
  Lean 4.37.0-rc1, Apache-2.0: useful exact diagonal F_MULTIPLIERing normed
  continuous torus operator and finite-dim derivative conventions. Native
  operator/state has an augmented circle/product action with very different
  measure and coefficients. Not an augmented-lattice CCW library.
- **matthewrosenzweigwork-max/Riesz-Gases** `5569eefb2686e745f3c425cd7635f30ef9e3d3f3`,
  Lean 4.34.1. `HRS/lean/HRS/Torus/Basic.lean`, hash
  `19fe172c269b0ef6f268a685273477067a8f7cb826058ec43ca5c626064b0fa7`;
  code Apache-2.0, HRS prose CC-BY-4.0. Torus mode and Parseval procedures
  are reusable. Actual native probe found `parseval_realCoeff_aux` does not
  elaborate unchanged; don't call it a drop-in theorem. See actual failure log.
- **roos-j/lean-spherical** `f0dde64dcef87118c1d1dc9253e039da8f3f0482`,
  Lean 4.35.0-rc3, Apache-2.0: Euclidean Schwartz-Mikhlin, dyadic/Fatou and
  CZ generalizations have useful exact assumptions. Not periodic augmented
  square-ice lattices.
- **vltanh/lean4-harmonic-analysis** `c48172c3b93fabe0ba1042d157e7dacee17d1972`,
  Lean 4.36.0-rc2, Apache-2.0: continuous circle/torus transference and
  Riemann-summation architectures. Those are different from raw $\ell^p$ and
  `D.π.prod phaseLaw`. A native partial source probe stopped because its
  internal dependency olean wasn't built; this is an incomplete-build fact,
  not a claim of mathematics inapplicability.
- `roos-j/lean-spherical` and `TauCetiProject/TauCeti` use module-era Lean and
  multiple/different libraries, so no dropped-in compiled package will work.
  I did not recommend swapping our pinned math library or source format.
- The inspected TauCeti `Moser.lean` is **symplectic deformation**, not Moser
  iteration for cell moments. Do not reuse merely on a filename match.

### MarkovProcess and Lightlike: foundation duplicates but not response bounds

`scottnarmstrong/MarkovProcess` at
`2486404169c10c774164626503aba4ed7c1f0da5`, Lean 4.35.0, Apache-2.0:
resolvent, dense-domain closed generator, closed-interval integration and
Dynkin additive decomposition under conservative Feller conditions.
Their approximation architecture is great but is not needed as a green Kubo-
Hessian replacement and doesn't identify square-ice bracket/residues. An
older native port already records an independent attributed reuse from
`666cda029098a1106914fc9fa7abd1727573284a`.

`LightLikeProject/lightlike` at
`a5544ed56670e2059e494b00ca39a1490e4ddf4e`, Lean 4.35.0, Apache-2.0:
`Asymptotics/Karamata/Karamata.lean` and `RegularVariation.lean` provide
proper continuous polynomial/dense-function and cutoff-squeeze proofs after
Laplace power/regular variation assumptions. The native weaker
two-sided `$sqrt log` block Tauberian bound is not an application of those
power-Gamma theorems. Positing smooth regular variation would strengthen the
currently required statement rather than prove it.

`scottnarmstrong/SuperdiffusionCLT` at
`86a3370af08834e804bbb307b6f10e9157036dbe`, Lean 4.35.0-rc2, Apache-2.0:
`telescope_along_steps` is an optional finite-algebra mechanism. Its sharp
bounds retain explicitly independent/Gaussian shell J1--J5 assumptions,
nondegenerate energy, PDE normalizations and a key `hRec`. No proof of those
assumptions for SquareIce may be smuggled into the model as a conclusion.

### Six-vertex / conditional-geometric sources

`zijie123123/PottsDiscontinuity-lean` at
`435fb57856860eda7a65c8fec9e5fb29eff2b46b`, Lean 4.35.0-rc3, Apache-2.0,
was examined carefully. The `SixVertex/Defs.lean` direct elaboration under
4.33 passed. `Z6Vn 1 n n (n/2)` represents a vertical half-filling,
and therefore constrains only native `ZeroHorizontalWinding`. **Balanced and
ZeroWinding (both constraints) need their own dictionaries.** A trace/Perron
primitive continuation source or fixed-`n`, large-`m` Perron limit is not
DKKLM balanced torus convergence and not conditional sign/hairpin signs.
There is no FK or spectral posterity reuse of DKKLM here.

`zijie123123/PottsContinuity-lean` at
`f458b1980a1a41ef5d7febc670fd16bdaadb48bf`, Lean 4.35.0-rc3, different
Mathlib/TauCeti, Apache-2.0: FK reveal, freezing/complement and box-limit
schemas share a general able evacuation technique. These do not imply
square-ice conditional sign law, DLR/geodesic uniqueness or full-plane radius
tails. The stable-reveal--frozen fibre--boundary simplification ordering is
already better represented natively. Intentional `Challenge.lean` holes are
excluded explicitly; no direct inference is made from the challenge file.

`TrishenGunaratnam/sixvertex-formalization` at
`01c0f2502129e830030ff0a385fe682ed799c7db`, Lean 4.35 with source-specific
manifests. Local finite height/pos weights/column mechanisms pass a private
`Finite + Height` re-elaboration under 4.33, but no global path joint
independence, coupling, conditional components or full-plane result was found.
**New source has unresolved overall licence**: only a nested external package
`verified-project/sources/openai-math/LICENSE` was located, not a blanket
permission for the new files. No code was copied/adapted on this uncertain
status.

Colomo–Pronko archive `arXiv:2609.14351v1`, SHA-256
`205ec57d4313943ac70f058f3ebbfc0d90d7b2295c0cee732ecc40fe70b66461`, Lean
4.19.0: the article page is CC BY 4.0, but no distinct ancillary-code licence
was established. `CP/BlockElimination.lean` native source elaborates with an
unused-simp warning; don't extend that to the whole
CP/Polynomial package or copy without appropriate documentation.

## 5. Explicit exclusions and licence cautions

- **Atlas**: full ML-use restriction notice is preserved. Later mechanism
  copying/adaptation must respect this complete notice, not just the ordinary
  Apache tail. Research use here is inspection-only.
- **ErgodicAverages** `20194d4c8d396cf187f76f833ce818da46aa7732`: no
  repository licence located; no code adopted. It is an example of averages,
  not augmented CCW.
- **AHMADALIPARR/levy-characterization-lean** `84517561719046f6082bc93846584faf2f5dae8f`:
  AGPL-3.0-only and actual custom axioms such as
  `cond_charfun_of_levy_hypotheses` power principal results. Excluded as proof
  evidence for the project's principal claims.
- **Unlicensed ancillary/new sources**: article display CC-BY is not a newly
  invented code permission; it is recorded precisely as article metadata.
  New six-vertex code and CP ancillary are not copied where licensing is not
  established.
- **Generic theorem advertisements**: skeleton cube, QIP, homogenization,
  Doob–Meyer and normalized square process categories are not examined solely
  from their README. Source declarations and proof bodies determine their
  mathematical contents and missing inputs.
- Different Lean versions and syntax/module architectures are not rescaled
  silently. Foreign `.olean`s and toolchain substitutions are prohibited unless
  separately and deliberately accepted, which did not happen for this review.
- A standalone direct defs file compiling is not a promise that its dependent
  formalization, pulled module or all transitive pieces compile with ours.

## 6. What was independently re-elaborated or independently checked

| Product | Direct effect and limits |
|---|---|
| m2 / conditional variance and Lenglart | Clean-copy reproduction cloned exact sources and checked 29 source hashes. No native proof uses Atlas declarations as if already in the project. Atlas Lenglart/bracket structure was separately read at its actual declaration, not assumed from its README. |
| m3 / focal+unit-slit toy | Native 4.33 passage with only standard axioms. Formal focal slit = `$[5/3,11/3]$` and existing unit transport $[1/2,3/2]$ are disjoint. Toy explicitly not candidate focal bridge and is not a suggested integration artifact. |
| m4 / Fejér + Wiener/Fejér route | File compiles unchanged under native Lean and five full axiom outputs prove standard only. Other Riesz-Gases/Ergodic failures retained; no fake compatibility conversion. Wiener jump argument is a mathematical derivation, not yet a native theorem. |
| m5 / CandidateLocalization | Nativized generic probability-tail convergence with standard axioms and Apache attribution. It does not supply F1–F4 spatial supremum/cover/raw-exit or theta closedness results. |
| m6 / RightContClient & SquareCompensatorClient | Native right-cont joint corrected vector martingale and criterion-level generic M²-A compensation, with only standard axioms. No `A`, class DL, original-natural compensation or sampled predictability supplied. Deliberate Doob–Meyer wrapper sorry holes excluded. |
| m7 / Native Wave 81 joined vertex recursion | Re-elaboration/audit of existing accepted four-theorem module, standard axioms only. It is used as correct current base but does not alter graph weight/boundary requirements. No external source built. |
| m1 / OriginalDiamondCoupledClient | Native stitched+second-donor law, exact first/second marginals and interior a.e. agreement tested standard-only. There is no claimed theorem that those height marginals are identical or coupled with the required Ray–Spinka mixing law. |
| m8 / response source receipts | Hash-checked actual source state and confirmed native `fullPlaneLaplaceGreenKuboIdentity_proved`. No new root compilation or external PDE import claimed. |

Private reports live in `.ultramath/smwvpd50h/m1` through `m8`, each with
RESEARCH.md, SOLUTION.md, PROVENANCE.md, source-hash ledgers and verification
or fetch logs. Read them for every additional inspected file/hash, rather than
fast-forwarding their text into code without evidence. Their conclusions are
research guidance with accepted scope—not “the source proves QIP for us.”

## 7. Task and source-channel reproducibility

The general read-only routine used across these reviews was:

```sh
# inspection-only, within a private research directory
git clone --filter=blob:none --no-checkout URL TARGET
# then resolve/fetch/check out the exact manifest pin and select only relevant paths
git -C TARGET fetch --depth 1 origin FULL_40_HEX_REVISION
git -C TARGET sparse-checkout init --no-cone
git -C TARGET sparse-checkout set PATH_OR_PATHS
git -C TARGET checkout --detach FULL_40_HEX_REVISION
# inspect and compute sha256 of only the selected files
sha256sum PATH_OR_PATHS
```

Where dependency versions mattered, I additionally inspected their
`lean-toolchain`, `lakefile.lean` and `lake-manifest.json`. If a repo had no CI,
I did not manufacture a passing CI from a preexisting parent. A valid
`submodule usePartial` flag doesn't mean only inspect-only; info was taken
from the source and logs, not hidden metadata/code snippets globbed from
repositories without validation.

For any subsequent native statement, the standardizer of truth is now:

1. Write the completely faithful declaration against native interfaces.
2. Look back at the public precise proof idea and preserve its full intended
   assumptions and applicability. Repeat no duplicate pattern already shown
   not to fit.
3. Independently elaborate a private client and direct/aggregate full-
   `#print axioms` audits with only `propext`, `Classical.choice`, `Quot.sound`.
4. Guard import order and auxiliary names/instances from collisions. Then
   perform complete root build/audit rather than mixing the client into root.
5. Record every remaining input and negative evidence in the native Markdown
   ledgers just as here, including what needs original mathematics rather than
   a library wrapper.

For the one external already Native-probe process that passed wholesale Fejér,
there was no special licence dependency override or root load. The modern
foreign packages remain text examples whose definitions and proof style
requires an actual faithful translation effort. No improved ETA or completion
claim follows mechanically from these sources.

## Next-wave inspection-only receipts

The fresh bounded-stopping/modification search is recorded in
[WAVE83_SOURCES.md](WAVE83_SOURCES.md). It pins `formal-mathfin` to
`cbe842dda1e71fd7173f3325971796686dbf7feb` and `MarkovProcess` to
`2486404169c10c774164626503aba4ed7c1f0da5`, both Lean 4.35.0/Apache 2.0,
with selected source hashes and exact mechanism limitations. These are
candidate arguments for new native stopping and finite-horizon constructions,
not additional cited square-ice inputs or completed proofs.

### Outcome of the dyadic candidate

The exact `MarkovProcess/Path/StoppingTimeDyadicCeiling.lean` mechanism was
subsequently adapted and audited natively in
`Probability/CorrectedNaturalDyadicCeiling.lean`. The complete finite Real
arithmetic and stopping preservation, bounded WithTop bridge, common T+1
horizon and actual corrected-natural constructor were independently re-
elaborated here with standard-only axioms. The root retains the original Scott
Armstrong notice and complete upstream Apache 2.0 licence. This proves a
countable decreasing approximation to bounded optional times, **not** a
stopped-path limit, fourth-moment extension, class DL or tightness statement.
No `formal-mathfin` mechanism was imported into the Wave 83 root. See the full
aggregate gate in `BUILD_801.log` and `verification/run-801.log`.


## Wave 84 outcome: actual native adoption of the stopping candidates

The pre-board candidates in [WAVE84_SOURCES.md](WAVE84_SOURCES.md) were read
in full. `Probability/CorrectedNaturalArbitraryStoppedFourth.lean` now uses
the finite from-above limit from TauCeti PR32193 at
`94ac3a4f16f080d638dee2403b3e347e22939c61`, specialized to the native
ℝ≥0 path. Moment-domination, AE measurability, fourth/square budgets and UI
families at every bounded natural optional time are new root results, not
merely advertised effects of that PR.

The independently reviewed late
`ContinuousCorrectedNaturalArbitraryOptionalSampling.lean` implements the
bounded CE-UI/Vitali and set-integral sampling arguments from TauCeti PR36784
at `85cb88f567651e41d29f2ac3100d1b3d7ed92b58`. It adds a new right-grid
countable-fibre strong-progressivity proof for the actual corrected process.
Its exact bounded sampling and deterministic-pair client passed the whole root
gate. The m6 direction itself ended abandoned and is **not** relabelled as an
accepted swarm solution; the artifact was independently reviewed separately.
Both notices remain retained, as is the complete Apache 2.0 file
`SquareIce/LICENSE-TA_CETI`. The primary API records closed and unmerged.
The unverified finite-graph issue candidates are not copied into the root.


## Wave 96/97 preflight: covariation and tightness

The existing LevyStochCalc, conditional-variance FCLT, Aldous/tightness,
Freedman, Mikhlin/transference and cell-fold receipts were re-read before
allocating the next directions. Two narrow Ceramic searches were also run:
"Lean 4 martingale covariation square compensator conditional expectation
Hermitian product proof" and "Lean 4 Skorokhod J1 martingale tightness
conditional variance quenched invariance principle". Both returned no results.
That is a search miss, not a nonexistence claim; no new external code was
imported on its strength.

The known `LevyStochCalc` square-compensator body and the already documented
conditional-variance/Aldous sources remain mechanisms to inspect before any
adaptation. Their statements do not construct SquareIce's projected natural
covariation, physical terminal UI or changing-corrector tightness. Wave 96's
native striped counting construction used no external Lean implementation.

## Wave 97 native outcomes and reuse boundary

All seven integrated packages are native against the pinned root: no external
Lean implementation or foreign OLean was imported. The raw two-index Wiener
obstruction reuses the already integrated native Wiener jump theorem through a
zero-row isometry/projection, and the flat-family package reuses native
`FiniteSignAction`/periodized flat-star mechanisms. None licenses a stronger
DKKLM law or phase approximation result.

The F member recorded a narrow search for Wiener-symbol/multiplier code and no
code candidate; that is not a nonexistence claim. Existing LevyStochCalc,
conditional-variance/FCLT and tightness receipts remain leads only for the
remaining common natural-covariation and UI obligations. The late coordinator
repairs were proof-state/integral-coercion, integer-coordinate and typed-sample
fixes, not a licence to restate a stronger physical model.

## Wave 98 native adaptations and boundaries

The periodic Fourier construction adapts the root's own finite-character
pattern from `PeriodicPhysicalSpectral` to the literal augmented action rather
than a surrogate. It imports no external Lean implementation. The non-
summable approximation and bounded-covariant full-field work are likewise new
native SquareIce mechanisms, not an imported CCW/Mikhlin theorem.

The narrow pre-wave checks for terminal UI/covariance and non-summable singular
operators yielded no compatible new Lean implementation. Generic probability
texts were not used as proof evidence, and an empty singular-operator search
was not treated as nonexistence. Existing LevyStochCalc/conditional-variance/
FCLT sources remain inspected leads only for the common covariation/tightness
gates. Any source with a required `sorry`/axiom dependency remains excluded.
