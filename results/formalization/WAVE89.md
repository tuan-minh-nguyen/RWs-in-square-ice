# Wave 89: defect-preserving compensation and finite exact bridges

Swarm `smww1uxum` finished with **six accepted bounded directions**, A–F.
Every accepted reproducer was independently rerun on the verified Wave 88
baseline. Directions H and G abandoned without a submitted solution. Their
late artifacts were separately read and independently reproduced by the
coordinator; they are **not** accepted board directions and receive no verdict.

Neither literal `thm:main`, `MainMomentStatement`, conditional QIP nor literal
`qip` is proved. All new results retain their finite, conditional or fixed-cell
scope. Solving this board does not supply the physical statistics, prefix
reconstruction, normalized bracket, tightness or small-mass response needed by
those targets.

## Accepted directions

### A — Defect-preserving joint-natural compensated square (`d1/m4`)

`CorrectedNaturalFittedCompensatedSquare` and client provide ten audited
declarations. With `N_t` the literal joint corrected-natural past and `C_t` the
whole remaining-current/unfinished correction, the process

`K_t = |V_t(i)|² - A_t - E[C_t | N_t]`

is strongly adapted, integrable at every fixed time, and a genuine joint-natural
martingale. It equals the conditional residual almost everywhere at each fixed
time. Subtracting occupation increments from the squared process increment
leaves exactly the conditional projected-current/unfinished defect. Prefix
reconstruction supplies a strongly predictable occupation version also having,
on one common AE event, continuity, initial zero, monotonicity, exact finite
variation and energy-cap bounds.

This is a real compensation theorem, but not an occupation-only bracket. The
projected defect is not shown predictable/cadlag or negligible. The initial
current-minus-first-completed-square survives, and the nonzero diagonal client
has outgoing physical energy `1/2` and unit-time occupation contribution `1`.
No stopped-K theorem, model-level reconstruction or covariation limit is
claimed.

### B — Mixed-endpoint response weights and Cauchy tails (`d2/m8`)

`MassiveResponsePartitionCauchyTails` and its concrete client provide twelve
principal and sixteen client declarations. At positive `mu≤lambda`, the actual
nonreversible response obeys

`mu * lambda * |R_mu - R_lambda| ≤ 2 * (lambda - mu) * ‖V‖²`.

This strengthens the old lower-square weight without an upper/lower ratio or
an upper-mass-square inference. Arbitrary positive nonincreasing mass
partitions retain the mass-gap budget for both the actual source and literal
anisotropic trace. Full absolute sums bound corresponding signed sums, whose
partial sums are Cauchy and tend to the actual `tsum`. Shifted absolute tails
are bounded by `2*m_N` times the source norm and themselves tend to zero by
summability, not by an assumed vanishing-mass premise.

The nonzero two-torus source uses masses `5/(2n+3)`, strict weights
`1<5/3<25/9`, finite constant `20/9`, full constant `10/3`, and shifted trace
budget `4`. No unweighted response limit, mass-zero continuity, response
monotonicity or logarithmic small-mass asymptotic follows.

### D — Exact cutoff-two energy identity (`d3/m3`)

`SquareIce/Analysis/SingularSheetRawPhaseCutoffTwoEnergy` and client prove nine
declarations. With the Wave 88 `L`/`S` cutoff-two terms and new control
`C = v + (T_2+T_(-2))v/2`, translation unitarity proves

`‖L‖² + ‖S‖² + ‖C‖² = 4‖v‖²`.

Consequently the actual even and odd phase outputs satisfy
`‖E‖² + ‖O‖² + 2‖C‖² = 8‖v‖²`, giving the uniform joint bound `≤8‖v‖²`.
On the actual nonzero period-six orbit, the input norm is one, phase pair norm
sum is `20/3`, and positive control defect is `2/3`. No higher-cutoff or
untruncated compatibility, approximation, Mikhlin/CCW or QIP claim follows.

### E — Arbitrary-pair conditional covariance (`d4/m1`)

`SixVertexBothWindingConditionalCovariance` and client provide 36 declarations.
For arbitrary observables on the three non-base heights, globally centred
covariance divides into half-weighted east-fibre covariances plus the
conditional-mean deviations. With the actual fixed-east probabilities `1/2`,
the between contribution is exactly one quarter of the product of the
conditional-mean differences. Each observable is centred by its conditional,
not unauthorized global, mean inside the fibre definition. Conditional
centring is restricted to the two actual nonempty fibres.

The horizontal presentation retains the literal `Z6Vn` weight and global means.
North/diagonal splits into within `4/9` and between `2/9`, while east/north
splits into within zero and between `1/3`. These nonconstant examples avoid a
fictitious within-fibre product law. No independence, asymptotic covariance,
torus/Gibbs limit or full-plane conditional-sign theorem follows.

### F — Bounded varying and uniform Whitt horizon control (`d5/m6`)

`ChangingFieldWhittBoundedHorizon` and client provide twelve declarations.
Under Wave 88's integer-horizon annealed input, every bounded positive horizon
sequence has all shifted square-tail summability and vanishing max/square jump
paths. More strongly, both functions converge `TendstoUniformlyOn` to zero on
each `Ioc 0 q`, including the endpoint and terminal arrivals. Nonpositive
raw-time clock handling is retained in the existing process-jump theorem.

A general measurable bounded corrector has exact geometric annealed majorants
with raw-walk contribution `16t` and corrector contribution `256*E(u)t`; both
remain visible. The unit-norm horizontal-arrow observable differs on every
reversal pair, and the alternating horizon `1/3,2,...` is a genuine nonconstant
client. This is jump localization only: no Aldous control, tightness, bracket
limit, changing-cell corrector proof, corrector removal or FCLT is supplied.

### C — Residual oscillation and strict zero criteria (`d6/m7`)

`CellJoinedBoundaryResidualOscillation` and client provide 17 declarations. For
ordered weighted row differences `O`, the exact identity `O=2N²V` lets every
unequal pair lower-bound the actual normalized defect. Two shifted rows being
different implies strictly positive variance and residual; `V=0` iff all
shifted values equal their weighted mean, and `D=0` iff they all equal the
baseline. The concrete nonconstant `rect22` data has `O=4` and a nonzero
outer-pair lower bound; the constant zero field verifies the other case.

The full exponent-one recurrence retains its literal source and bond fields,
mixed lower power, predecessor energy, baselines and coefficient `128`. Its
new oscillation form is not credited as residual smallness, physical changing-
cell control or completed Moser iteration.

## Separately reviewed late H — Weighted Boolean fold (`d7/m2`)

`CellJoinedBooleanFold` and client contribute 28 declarations. The mean/difference
split only forces the antisymmetric half-difference to vanish on the common
boundary; the symmetric component carries completely arbitrary boundary data.
Exact original and joined moment and Dirichlet-energy splittings retain the
doubled boundary bonds and literal `BoundaryAgree`. Applying the native
horizontal zero-boundary Poincare estimate to that antisymmetric part proves

`joined moment ≤ 2 * V(mean) + (m²/2) * joined Dirichlet energy`.

The normalized joined moment is bounded by `vertexInner(mean,mean) + m²/2`
times normalized joined energy. No input is replaced by a zero-boundary or
cutoff substitute. The nonzero `rect22` interior bump has common nonzero
boundary data, `V(f−)=66`, `V(f+)=114`, `V(mean)=86`, `V(diff)=4`, joined
moment `180` and normalized moment `45/2`; sharp energy lower bound `1` follows.
This is a fixed weighted-cell primitive, not full Sobolev transport, changing-
cell statistics or Moser completion. The independent replay passed with 28
permitted-only reports (`verification/wave89-late-h-validation.log`), not an
`ultramath_verdict`.

## Separately reviewed late G — Conditional adaptive resampling (`d8/m5`)

`RaySpinkaAdaptiveExteriorConditional` and client contribute 27 declarations.
A realized adaptive-summary event is identified with its literal observed-pattern
extension fibre. Its exact real probability is `E/N`. Conditional on that event,
the first independently resampled colouring is uniform on that fibre while the
second retains its original law `ν`, producing the exact normalized factorization
for arbitrary observables of both colourings. The second's normalized
expectation therefore equals its original expectation.

The actual diamond client reveals the literal origin on a nonempty branch,
distinguishes plus/minus summaries, proves positive extension and second point
masses, and gives three signed test values `1,-1,0`. This is a finite pair-law
conditional disintegration, not spatial independence of one colouring, global
Ray--Spinka mixing, a nested-limit coupling or a Gibbs conclusion.

The abandoned member's final file failed fresh elaboration on the invalid
`omit [Fintype K] in` line. Removing precisely that erroneous command and
rerunning the complete native client, direct and full-root aggregate audits
succeeded with **27+27 permitted-only groups**. The unused-instance warning
remains visible; no typeclass premise was hidden merely to silence it. The
source repair and failure/replay evidence are in
`verification/wave89-late-g-source-repair.patch`,
`verification/wave89-late-g-initial-failure.log` and
`verification/wave89-late-g-coordinator-replay.log`. This is a coordinator-
reviewed late artifact only, not a seventh accepted direction.

## Integration and verified checkpoint

The six accepted directions contribute **112 direct and 112 integrated probes**;
late H/G add **28 and 27** respectively. The total is
**167 direct and 167 integrated probes** in **16 new source modules / 8 audits**.
Late-G is the repaired independently compiled coordinator copy, never the
failed unchecked member file. One bare client import in the mixed-weight audit
was normalized. Integrated declarations were fully qualified for the source-
response and anisotropic-trace namespaces and for the finite-cell/covariance
namespaces; no original member aggregate with duplicate client names was
installed.

Independent replays covered every accepted direction and both late artifacts.
All eight new direct audits and the complete integrated audit then passed with
**1,524 permitted axiom groups across those two forms**. The canonical whole
root gate `BUILD_883.log` plus `verification/run-883.log` verifies:

- **883 local modules / 643 registered audits / 812 unique aggregate imports**;
- **1,075 artifacts** (883 ordinary `.olean`s and 192 retained sidecars);
- **1,357 integrated probes** and **11,291 permitted axiom-report groups**;
- only `propext`, `Classical.choice` and `Quot.sound` in audited declarations,
  and no scanned placeholders.

Source/audit hashes are in `verification/wave89-sources-and-audits.sha256`;
build/audit hashes are in `verification/run-883-checkpoint.sha256`. The target
receipt is `verification/wave89-targeted-pass.json`. These are Lean 4.33.1,
cache-assisted checks on the unchanged Mathlib pin, not a from-empty rebuild.
A single nonfatal unused-typeclass warning remains from the late-G repair.

## Remaining decisive gaps

Model-level reconstruction, the actual normalized predictable bracket,
negligible residual defect, sharper changing-cell statistics, physical small-
mass response and final J1/FCLT/tightness assembly remain open. H's weighted
finite primitive does not give the full required Sobolev/fold machinery; G's
conditional product pair law does not give separated-region mixing. No result
here identifies the intended full-plane Gibbs law, proves DKKLM/DCHLRR inputs,
or promotes any of these bounded mechanisms to the principal targets.
