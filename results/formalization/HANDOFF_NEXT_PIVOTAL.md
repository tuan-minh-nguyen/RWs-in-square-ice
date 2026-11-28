# Next handoff: square-ice common limit and the remaining pivotal proof work

## Mission

Continue the Lean formalization in `tuan-minh-nguyen/RWs-in-square-ice`, using
the existing `main` branch only. Work on the actual missing mathematical
obligations, not aliases or counts. Start with this repository's verified
`main`, then check `git fetch` and `git status` before editing so later inputs
are not overwritten.

The entropy identification and reversible application have now been accepted
as a **conditional** proof package: raw, balanced and both-zero-winding torus
limits are constructed on **one** law, followed by the corresponding
`E1.BalancedPlaneLimit` and per-axis `hMinusEnergy` logarithmic bounds. They
retain exactly the three sourced premises described below. The next proof
programme is the actual physical-response, changing-cell and corrected-process
work; reversible auxiliary estimates must not be mistaken for `thm:main` or QIP.

The programming and proof environment is already present. Do not replace it,
the original mathematical definitions, or the supplied model with convenient
finite examples. Preserve all binders, quantifier order, signs, normalizations,
and common-carrier requirements.

## Verified starting point and source of truth

The published predecessor at this wave's start is
`8cc6e70531c32e065d103b17535e9566210fc68b`. The follow-up registry checked **1,583 local Lean sources / 993 audits**,
with **25,761 nonempty permitted-axiom groups** and **373 axiom-free
reports**, in **2,383 seconds** (cache-assisted). The frozen input digest
before and after was `9d3e8eae09b69ee6581425b28eb085ce2121de5586b55dc3ccc00cd938cc6f4b`. The records are
`verification/final-1583-gate.json`, `verification/run-1583.log` and
`verification/source-1583-scan.txt` under `results/formalization/`. The new
packages and exact remaining premises are documented in
[SMX0N0OJN_INTEGRATION.md](SMX0N0OJN_INTEGRATION.md), with the preceding
integrations in [SMX0JO7MN_INTEGRATION.md](SMX0JO7MN_INTEGRATION.md).
The fair-base and normalization results do not prove the base corrector
equation or its omitted dual bound, actual `qident` convergence, changing-cell
statistics, random-count/spatial occupation control, a uniform nonzero spectral
gap, or an alternative to literal all-time null visibility. The flat-star
obstruction makes periodized/orbit transport a necessary positive-sector
alternative, and neither intended DLR statistics nor QIP is established.
Fetch/check actual HEAD before the next integration, and
do not infer completion from boards or declaration counts.

Read first:

- `results/formalization/HANDOFF_COMMON_TORUS_LIMIT.md`: the complete entropy
  argument and the desired reversible application;
- `SquareIce/TorusLimit/ReflectedHeightCounting.lean`;
- `SquareIce/TorusLimit/ReflectedHeightBoxes.lean`;
- `SquareIce/TorusLimit/SquareIceNativeColoringTransferM7.lean`;
- `SquareIce/TorusLimit/ShiftedColoringLawM7.lean`;
- `SquareIce/TorusLimit/DCHLRRLogConversion.lean`;
- `SquareIce/TorusLimit/StoppedWalkHeightVariance.lean` and its client;
- `SquareIce/Analysis/BalancedPlaneReversibleTranspose.lean`;
- `SquareIce/Analysis/ReversibleGeometricBridge.lean`;
- `results/formalization/SMX06OR8N_INTEGRATION.md`,
  `SMX08TMG1_INTEGRATION.md`, and `SMX0991ZQ_WINDING_AUDIT.md`.

The fetched reflected-height sources were freshly built in this checkout; the
focused `tests/square_ice/ReflectedHeightCountingAudit.lean` succeeds. Its main
declaration, `card_pow_le_zeroWindingEnvironment_of_common_boundary`, enforces
common boundary values, unit increments, origin anchoring and interior
recovery. Reuse this theorem rather than reproving a weaker padded bound.
The first standalone missing-build-artifact failure was repaired by the normal
dependency-aware build; it was not a failed mathematical assertion.

The finite entropy step is verified in Lean.
`card_iceEnvironment_mul_three_le` bounds the torus count, and
`exists_common_boundary_count` supplies one fixed boundary class for every
even torus size in the reflection construction. The finite entropy bounds
are `log_card_torusSector_mul_three_sub_le_box_entropy` and
`entropy_le_partition_of_marginals_eq`. In `TorusEntropyDensity.lean`,
the normalized box-colouring counts and each of the three even-square
torus counts converge to `boxTopologicalEntropy`. The remaining passage from
these count limits to the law uses the finite box marginals of the native
shifted colouring and uniqueness of the stationary law of maximal entropy.

The supplied paper source is
`attachments/autoformalise-the-lean-code-rnuv/main-4.tex`, SHA-256
`d2bc8369cc79eceb068fb108d4c1b4f0bb8fbd113805d92e4ed8792ba9bfe9cc`.
For sufficiently large `T`, the paper uses `a_T = sqrt(T * sbar(sqrt T))`,
with the actual cutoff energy. For the remaining `T ≥ 2`, it uses
`a_T = sqrt(T) * (log T)^(1/4)`. Preserve this definition in any assembly of
the physical-scale result.

### Accepted work, its canonical state and bounded review

The earlier entropy/common-limit campaign has concluded. Its accepted primary
application is `.ultramath/smx0emypp/m4/`; its eight library modules and four
audits are now integrated in the completed 1,550-source / 961-audit canonical
registry. One formerly mid-file duplicate import was removed during integration
without changing a declaration. The complete registry was rerun afterward.
See [SMX0EMYPP_INTEGRATION.md](SMX0EMYPP_INTEGRATION.md) for the exact scope.

Four independent accepted reviews checked the conditional-fibre construction,
the three-colouring recovery alternative, client and source-premise fidelity,
and sequential release declarations. Their reruns are recorded under
`.scratch/review-smx0emypp/`. These are scoped reproducible checks, not
independent verification of `qip`, physical response or main moments.

The accepted compact-window contribution is in
`smx0arc3o/m2/WhittCompactBracketWindow.lean`: existing diagonal pointwise
weak convergence plus zero initialization and monotonicity gives compact-window
convergence in probability. It is integrated into `main`. It assumes the actual
square-ice pointwise bracket convergence, monotonicity and zero; none is
constructed by that proof. The current raw pre-stopping compensated-Hermitian
package likewise preserves arbitrary correlated spatial histories. It proves
continuity, adaptation/predictability, fixed-time integrability, AE local
bounded variation and the compensated-product martingale before optional
stopping. It is **not** common corrected-natural covariation, a deterministic
bracket limit, tightness or QIP.

The new common-limit work constructs the balanced and both-zero-winding
tendencies from actual finite source PMFs and the entropy theorem; no
`CommonLimitCertificate` is postulated. On its certificate law,
`balancedPlaneLimit` uses the true raw-limit transposition and balanced-limit
constructor. The downstream radius and energy theorems are evaluated on that
same model. Check for a later canonical integration record before writing new
wrappers around this application.

## Part I: exact entropy/carrier argument retained as a fidelity specification

The argument below is retained because it fixes the mathematical content of
the accepted implementation. It is no longer an instruction to redo the
construction. Compare exact declarations against these sources and premises,
especially finite-box measures versus changing global winding probabilities:

Read the handoff's mathematics rather than just its request. It is substantive:
the earlier route did not prove that either winding probability tends to one.
Indeed, striped maximal-winding constructions miss genuinely nonmaximal
complementary configurations at every larger even size. The new route avoids
that failure by entropy comparison, not by assuming probabilities or uniform
slice floors.

For a positive even side `N`, let `Z_N^{00}`, `Z_N^{bal}`, `Z_N` be the counts
of both-zero-winding, balanced, and unrestricted torus configurations. Let
`C_n` count proper three-colourings of the `n×n` box. Prove on the actual Lean
carriers:

1. The proper-colouring/anchored-height dictionary on boxes and reflection
   extension. Establish
   $$|\mathcal B_m|\ge C_{m+1}/(3\,2^{4m})$$ for a largest common-boundary class.
2. With `N = 2qm + 2k`, use
   `card_pow_le_zeroWindingEnvironment_of_common_boundary` to obtain
   $$|\mathcal B_m|^{(2q)^2}\le Z_N^{00}.$$ This needs the actual box height,
   common boundary and interior recovery, not merely a proof sketch.
3. Prove
   $$Z_N^{00}\le Z_N^{bal}\le Z_N\le 2^{2N}C_N/3.$$
   The last bound must reflect the at-most-`2N` unspecified period-boundary
   arrows, with normalized height on the box. Do not lose a factor, swap a
   winding direction, or count an arbitrary stationary orbit instead.
4. Pass from box subadditivity and fixed-`m`, `2q/N → 1/m` estimates to the
   common entropy density of all three sequences. Treat positive constants,
   log positivity, positive-even indices and integer arithmetic explicitly.

Then use `shiftedColoringLaw`: the normalized full-plane height mod three plus
an independent uniform colour. Use translation invariance from
`measurePreserving_nativeColorTranslate_shiftedColoringLaw`, continuity from
`tendsto_shiftedColoringLaw`, and recovery from `shiftedColoringLaw_injective`.
The normalized gauge is subtly different from `iceColoring`; the existing
shear/gauge dictionary must be used rather than assumed.

Prove the finite Shannon-entropy inequalities on the actual proper-colouring
simplex. Given a chosen sector with count `Z_N^{sel}`,
$$H(\eta|{B_N})\ge\log Z_N^{sel}-2N\log 2,$$
and by stationarity/subadditivity over `m×m` boxes,
$$H(\eta|{B_N})\le
 \lfloor N/m\rfloor^2H(\eta|{B_m})+2mN\log3.$$
Finish the weak-cluster argument using compactness and continuity of entropy
on each box finite simplex. Every weak cluster of all three sequences has the
maximal entropy density. Use local small-box restriction, not full global
mixing as an invented assumption.

### Precise allowed external inputs

Inputs from the literature may remain explicit, but never turned into ordinary
proof obligations with no content or no relevant hypotheses:

- `RectangularTorusLimitInput`: the raw arbitrary-rectangle weak limit, as in
  DKKLM Theorem 2.2 and the discussion following (6),
  <https://arxiv.org/html/2603.06268v1>. Distinguish this from its separate
  ordered balanced limit `lim_L lim_M`.
- Uniqueness of the appropriate translation-invariant maximum-entropy proper
  three-colouring law. Ray and Spinka state that this uniqueness follows from
  earlier results and identify that law with the Bernoulli zero-slope Gibbs
  measure; see <https://arxiv.org/abs/2004.00028v1> page 2 and references there.
  A Lean input must describe true finite-box entropy density and colour
  translation invariance, and identify colour rather than arrow laws as its
  conclusion. It must not simply assume the desired common arrow-law limit.
  No Lean proof of that uniqueness is claimed by this handoff.
- `PositiveLogTorusDCHLRRInput` is the uniform two-sided logarithmic bound on
  the height second moment on every nonempty zero-winding torus, at torus
  distances at least two. Existing code treats distances zero and one and
  the eventual agreement of torus and lattice distances.

If a uniqueness/maximal-entropy input is not currently in scope for the solver,
read the exact primary source and spell out the narrowest faithful proposition
instead of a blanket `CommonLimitInput` already asserting `E` or the three
limits. Retain theorem/section identifiers, version, and licence/source receipts
in a report.

## Part II: one law, one `BalancedPlaneLimit`, reversible estimate

The accepted `commonLimitCertificate H U` is definitionally on `H.law`.
`balancedProbability_tendsto H U` and `zeroWindingProbability_tendsto H U`
are proved from finite sector uniform-source entropy bounds and
maximal-colouring recovery, not supplied as certificate fields. A second
`commonLimitCertificate_of_finite_bounds` is a lower-level assembly interface,
not evidence that arbitrary entropy bounds have already been established.

The following is the construction chain on that one common arrow law; it must
not be replaced by a new stationary law, finite orbit, or periodic example:

- derive transpose invariance using the raw torus transport;
- use `E1.BalancedPlaneLimit.of_balancedLimit_and_transpose` with the completed
  full balanced weak limit;
- construct one `E` and record the identical law on raw, balanced, and
  both-zero-winding sequences as applicable;
- apply `zeroWinding_log_height_variance_of_dchlrr_of_cluster` with identity
  subsequence (`strictMono_id`) and the same zero-winding weak convergence;
- apply `log_one_add_stoppedWalkRadius_le_logL1Distance` and
  `logL1Distance_le_two_log_one_add_stoppedWalkRadius` from
  `StoppedWalkHeightVariance.lean` to the bound for `V E.model z`;
- apply `balancedPlane_components_hMinusEnergy_log_growth` on **that same
  `E.model`**, keeping `0 < lambda ≤ 1/2`, positive height constants and
  `72/c ≤ Real.log lambda⁻¹`.

For the original source constant `K>0`, the appropriate slack is `c=K⁻¹` and
`C=2K`. The desired final form is both axes satisfying

$$c/144 * Real.log lambda⁻¹\le hMinusEnergy\,\lambda(E.model.phi\,i)
 \le C * Real.log lambda⁻¹,$$

under the remaining small-mass window. This is the actual `hMinusEnergy`, not
the nonreversible `massiveResponse`, and does not assert any additional intended
component, sign or crossing statistic not proved here.

The construction must not introduce `hp : horizontal probability → 1`, raw
balancedness probability →1, a uniform slice floor, fictitious existing
`BalancedPlaneLimit`, or direct full-plane log variance as a desired input.
The only remaining height statistics should be the explicit sourced DCHLRR
input and the genuinely supplied common limits established above.

## Part III: next genuinely hard obligations after this pass

The common-limit and reversible estimate are accepted in their bounded
conditional scope. The solver should now address substantive unfinished
mathematics rather than more wrappers:

1. one coherent intended realization of all component/sign, parent/external,
   DKKLM, radius/crossing, phase, offset and `hfinite` fields on the same law;
2. changing-scale `celiso`/`celshort`/`celwide`/`celall`/`celmass2`, glued
   residual and omitted-tail estimates, then the genuine direct
   `dualSkewEnergy ≤ C*a^(3/2)` source control;
3. correct continuous compensated-process covariation, normalized bracket,
   Whitt/FCLT/tightness, bounded-horizon J1 and identity covariance;
4. both-sided actual `massiveResponse` estimates with the true `2*lambda`
   normalization, and physical scale identification/Green–Kubo/main assembly.

Do not claim progress on these from the reversible equality or the compact-
window helper. Fixed-mass response covariance is not a small-mass asymptotic,
and a lower comparison involving `dualSkewEnergy` is not an upper skew estimate.
Finite-dimensional martingales, finite-grid formulas and endpoint convergence
do not make a full path-space QIP.

## Verification contract

Stay on Lean **4.33.1**, compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`,
and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

- Work in the existing DAG, with canonical `SquareIce.*` imports. Use
  `export LEAN_PATH="$PWD/.lake/build/lib/lean:${LEAN_PATH}"` for focused Lean.
- New declarations get no `sorry`, `admit`, custom axiom, `native_decide`,
  `unsafe`, `opaque`, `proof_wanted`, declaration-level `constant`, or bare
  unqualified `choice`. No new axioms are to be disguised as definitions.
- Every new global/private/local declaration needs a full-`@` signature with
  `pp.fullNames`, `pp.universes`, and `pp.explicit`, plus its own `#print axioms`.
  Only `propext`, `Classical.choice`, `Quot.sound` are allowed.
- Compile direct modules and clients with zero errors/warnings, audit against
  the full root, and after integration run incrementally
  `python3 scripts/build_square_ice.py --incremental` followed by
  `python3 scripts/verify_square_ice_additions.py --jobs 1` on this small VM.
  Do not mistake a cache-assisted build for from-empty verification.
- Preserve source and registry hashes before/after verification. Guard against
  duplicate module names and named-instance collisions; build in dependency
  order, not alphabetically.
- Keep proof status distinct from external assumption status. A conditional
  result must name every remaining external input, rather than saying "all
  inputs established" because its declarations elaborate.
- Do not overwrite local modifications, reset hard, stage private `.ultramath`
  work, scratch, attachments, or the locally modified
  `results/formalization/verification/IntegratedAudit.log` without explicit
  review. Review the intended publication set and commit only it on `main`.
- If a proposed shortcut is false, record the exact finite or analytic
  obstruction and leave the true theorem open. Do not turn failures into
  proof-completion claims.

The endpoint of this handoff is **conditional on precisely identified sourced
inputs**, with genuine entropy/common-limit proofs and reusable checked client
code. `qip`, `MainMomentStatement`, `thm:main`, complete common component
statistics, actual physical response and changing-cell estimates remain open
unless genuinely discharged and audited. Never count a board's solved status or
module totals as completion of those targets.
