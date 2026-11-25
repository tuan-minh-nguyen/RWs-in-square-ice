# Wave 88: conditional occupation structure and exact finite bounds

`smww07g7o` closed with **six accepted bounded directions**: A, B, H, E, G and
F below. Their full sources and clients were read and their reproducers were
independently rerun before acceptance in the previous coordinator work.
Directions C (fitted occupation increments) and D (cutoff-two noninvariance)
ended without a board solution. Their late modules are included only as
**separately coordinator-reviewed late artifacts**, not as seventh or eighth
accepted directions.

Neither literal `thm:main`, `MainMomentStatement`, conditional QIP nor literal
`qip` is proved. No new source is treated as discharging the physical changing-
cell statistics, the model-level prefix reconstruction, a normalized bracket,
a Gibbs/torus limit or the small-mass response gate.

## Accepted fragments

### A — Strongly predictable conditional occupation version (`d8/m2`)

`CorrectedNaturalPredictableOccupation` and its client contribute four audited
declarations. A generic strict-left sampling theorem gives a strongly
predictable version of a strongly adapted process with AE left-continuous
paths. For technical compatibility with old Mathlib, indistinguishability is
stated directly as one AE event with equality at every time. At occupation,
a supplied `CorrectedNaturalPrefixReconstruction` family gives an
`IsStronglyPredictable` process `A` on the literal raw corrected-natural
filtration, all-time equality to `fixedTimePhysicalBracketOccupation` on that
common selection/consistency event, plus each fixed-time version separately.
Initial-stratum and time-zero clients are included. The proof intersects the
strict-left selection event with the Wave 87 literal-version event: it does not
infer all-time equality from separate fixed-time equalities.

This is not predictability of the unreconstructed literal occupation, a model
reconstruction or a covariation theorem. The selected `A` need not be
left-continuous on exceptional paths. Prefix reconstruction remains input.

Upstream provenance is TauCeti PR31917 commit
`e480c6bf8faa793fca778fd6df7238945729ab4f`, closed and unmerged by its actual
API fields, at Lean 4.36.0-rc2 and under Apache-2.0. Only the used strict-left
mechanism is natively re-elaborated/private-packaged in Lean 4.33.1; no foreign
artifact is imported. The copyright/source notice is retained in the module and
full source, licence and compatibility evidence in m2's `PROVENANCE.md` and
`upstream/`.

### B — Continuous occupation finite variation (`d2/m5`)

`CorrectedNaturalContinuousOccupationVariation` and client contribute two broad
audited declarations. Under the same reconstruction, the previously selected
strongly adapted continuous version simultaneously has, on one AE event,
all-time identification with the literal occupation, initial value zero,
monotonicity, local bounded variation and exact interval `eVariationOn`,
including reversed endpoints. Ordered energy-cap bounds bound both variation
and norm increments. Every fixed-time version and uniform convergence on each
`Set.Iic T` is preserved. The initial physical-energy client does not replace
the observable by a zero one.

These are path regularity facts about the conditional selected version, not
strong predictability of the literal occupation, a product compensator or
normalized covariation convergence.

### H — Iterated conditioning of the both-winding law (`d1/m4`)

`SixVertexBothWindingIteratedConditioning` and client prove 16 declarations.
For every real observable `G(b,c,d)` of the three non-base normalized heights,
the global both-zero-winding integral is the sum of its two unnormalized east
`±1` fibre integrals. It is equally the actual fibre-mass-weighted sum of the
two fixed-east conditional expectations, with both positive masses `1/2`, and
therefore equals `E_1(G_1)/2 + E_{-1}(G_{-1})/2`.

Globally centred forms retain the actual east, north and diagonal global mean
integrals. Horizontal clients keep the literal balanced indicator, `Z6Vn`
density and exact bridge. A nonlinear test of all three centred heights has
expectation exactly `2`. This is an exact finite two-torus conditioning tower:
no product law, spatial independence, asymptotic covariance or torus-limit
claim follows.

### E — Actual residual row mean/variance (`d6/m1`)

`CellJoinedBoundaryResidualRowVariance` and client prove 15 declarations. The
coordinate-weighted row variance is nonnegative and satisfies, for the actual
normalized exponent-one left residual,
`V = M_2 - M_1^2` and `D = (M_1-b)^2 + V`. Positive common translation leaves
`V` unchanged and gives
`D(f+c) = D(f) + 2(M_1-b)c + c^2`.
The literal joined-gradient source and unchanged uniform bond bound accompany
the proof that both normalized and full two-adjoint residuals exceed every
threshold. On the nonconstant `rect22` client, `V=1/2`, translated
`D(c)=(31+c)^2+1/2`, and unit-translation full residual equals `8196`.

This is the native fixed-cell residual, not residual smallness or the separate
physical changing-cell residual. It does not identify minimizing pairs, imply
Moser iteration or discard the earlier common-boundary baseline terms.

### G — Arbitrary-partition massive-response variation (`d5/m6`)

`MassiveResponsePartitionVariation` proves seven declarations and its nonempty
nonzero two-torus client is compiled inside the registered audit. At
`0<mu<=lambda`, the actual source response obeys
`mu^2 |R_mu-R_lambda| <= 2(lambda-mu)||V||^2`.
For arbitrary positive nonincreasing mass sequences, finite sums telescope by
`2(m_0-m_N)||V||^2`; the entire weighted increment sequence is summable with
`tsum <= 2*m_0*||V||^2`. The literal anisotropic trace has analogous bounds
retaining each source norm, and its dimension-free finite budget is exactly
`4(m_0-m_N)`. The client includes masses `3/(n+1)`, 3- and 17-step bounds,
full infinite sums, the positive two-torus response and the three-step
dimension-free budget `9`.

No response monotonicity, unweighted variation, small-mass limit or logarithmic
asymptotic is asserted.

### F — All-horizon Whitt jump conditions (`d4/m3`)

`ChangingFieldWhittJumpCondition` and client prove ten declarations. Under the
stated integer-horizon annealed summability for
`annealedNormalizedMaxSquaredJump`, positive raw-time scales and continuous
compensators where needed, the literal `CorrectedProcessJumpCondition` is shown
almost everywhere. A new `CorrectedRealPathJumpCondition`, expressed directly
with squared strict-left path maxima, is exactly equivalent to it. On one AE
path event, every shifted squared real-path tail at every positive real horizon
is summable and both the maximum and its square tend to zero.

Nonpositive raw times are treated separately by count zero. Positive real
horizons are dominated by the next integer: only countable null events are
intersected. The zero-corrector client retains unit genuine raw-walk jumps.
These are process-jump inputs, not tightness, an FCLT, bracket convergence or a
normalized bracket theorem.

## Late artifact C — Fitted occupation increment (`d7/m7`, abandoned)

`PhysicalOccupationFittedIncrement` and client contribute eight declarations.
The completed-arrival residual identity is restricted with the proved
stratified pre-stopping test-set route, without inventing a global filtration
inclusion. For any strongly adapted occupation version `Y` with fixed-time AE
versions, writing `N_s` for the joint corrected-natural past and `C` for the
full current/unfinished correction, the exact conditional increment is

`E[|D_{s,t}|^2 | N_s] = E[Y_t|N_s] - Y_s + E[C_t|N_s] - E[C_s|N_s]`.

Arbitrary real normalization and a reconstructed continuous-version client are
included. The initial unfinished self/cross term is explicitly
`U_0-|M_1|^2`. The independent source/client/direct/root-aggregate/audit replay
was read and passed with eight permitted-only report groups (`m7-late/PASS.json`).

This is a fitted conditional increment, not an `O`-alone compensator, negligible
defect or covariation limit. The current and unfinished self/cross terms stay
present; no irrelevant board acceptance is attached.

## Late artifact D — Cutoff-two noninvariance (`d3/m8`, abandoned)

`SingularSheetRawPhaseCutoffTwo` and client contribute **47 declarations**: six
principal declarations and 41 client declarations. The raw/phase dictionary at
cutoff two contains augmented translations at displacements `-2,-1,1,2`, with
coefficients `1/2` at two steps and `1` at one step. Even and odd canonical
sector outputs are `L+S` and `L-S`, and their norm-square difference is exactly
`4 Re <L,S>`. On the actual stationary period-six translation orbit, these
sector norm squares evaluate to `6` and `2/3`. Hence the cutoff-one universal
sector norm compatibility fails at cutoff two. Finite computation uses ordinary
or kernel `decide`, not `native_decide`.

The only source-packaging change is the client's import qualification
`import SquareIce.Analysis.SingularSheetRawPhaseCutoffTwo`. The corrected private
replay has fresh principal/client/direct/full-root aggregate outputs; both
reports have 47 permitted-only axiom groups. Its initial wrong `LEAN_PATH`
record is in `m8-late/candidate.log`. The first corrected rebuild compiled but
stopped at the coordinator's obsolete assertion of 38 expected probes; the
actual generated audit has 47 unique names. Passing `m8-late-corrected/PASS.json`
records the true count, source and fresh-output hashes separately. No swarm
verdict is attached. This is a finite exact obstruction, not an approximation,
general transference or compatibility result at higher cutoffs.

## Integration and verification

The six accepted directions were integrated in **11 source modules**; the two
late artifacts add **four more**, for **15 new root source modules and eight
new audits**. Accepted directions account for 54 direct and 54 integrated
probes. Late C contributes eight in each form and late D 47 in each form, for
**109 new direct and 109 new integrated probes**. The final state is:

- **867 local modules / 635 registered audits / 796 unique aggregate imports**;
- **1,059 artifacts**, comprising 867 ordinary `.olean`s and 192 retained
  sidecars;
- **1,190 integrated probes** and **10,957 permitted axiom-report groups**;
- only `propext`, `Classical.choice` and `Quot.sound` in audited declarations,
  with standard universe-suffix normalization, and no scanned placeholders.

All accepted sources and the fitted late artifact were copied under no-overwrite
guards and otherwise byte-identical. The cutoff client's only substantive
packaging change is import qualification. Its principal proof has only
linter-level unused-simp/sequencing cleanup. An attempted similar cleanup in
the client proof failed; that line was restored exactly, and the failed build
`BUILD_867-client-lint-failed.log` and original patch are retained. The final
build consequently retains the original client's one unused-simp warning. No
theorem statement was altered by any packaging or linter edit.

The corrected cutoff-two replay and all accepted reproducers were independently
rerun. The eight new direct audits and full integrated audit then passed, with
**1,299 permitted report groups** across those two test forms. Their receipt
is `verification/wave88-targeted-pass.json`. The first receipt wrapper used an
incorrect group-count assertion after the successful Lean invocations; the
actual complete count was independently checked from the retained log.

`BUILD_867.log` and `verification/run-867.log` are the successful full-root
build and complete registered audit gate. `BUILD_867-warnings.log` retains the
initial full build before the principal linter cleanup. Source/audit hashes are
`verification/wave88-sources-and-audits.sha256`; log hashes are
`verification/run-867-checkpoint.sha256`; the final packaging diff is
`verification/wave88-cutoff-linter.patch`.

The toolchain remains Lean 4.33.1 with the pinned Mathlib. This is an
incremental, cache-assisted root gate, not a from-empty Mathlib rebuild. Six
accepted board directions do not become eight and, more importantly, no wave
count becomes a proof of a principal square-ice target.

## Remaining decisive gaps

Model-level prefix reconstruction, unconditional adaptation/predictability of
the literal occupation, `O`-alone product compensation and normalized
predictable covariation remain open. Physical changing-cell statistics and
residual smallness, nonzero-corrector exit visibility, Gibbs/DKKLM/DCHLRR
inputs, sharp singular norm approximation/transference beyond these finite
obstructions, small-mass logarithmic response, tightness and corrector/J1/FCLT
assembly are still required. Every finite positive-mass response estimate and
finite-conditioning identity remains exactly bounded to its own hypotheses.
