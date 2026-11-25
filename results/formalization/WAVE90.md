# Wave 90: exact conditional laws, tails and bounded optional sampling

Swarm `smww3iqui` finished with **seven accepted bounded directions**:
B, E, F, I, D, H and G. Every submission reproducer was independently rerun.

Direction A abandoned after producing a complete optional-sampling artifact.
That artifact was separately read and reproduced by the coordinator and is
included only as a **late independently reviewed artifact**, not an eighth
accepted board direction.

Neither literal `thm:main`, `MainMomentStatement`, conditional QIP nor literal
`qip` is proved. Source hypotheses, finite-cylinder/period models, torus
subsequences, bounded horizons, fixed cells and any prefix reconstruction are
all retained in the corresponding theorem signatures. No root-label totals
change that principal status.

## Accepted directions

### E — Exact diagonal-fibre conditional law (`d2/m4`)

`SixVertexBothWindingDiagonalConditional` and client provide 31 declarations.
The diagonal normalized height has three nonempty fibres with actual masses
`1/6`, `2/3`, `1/6`. The upper and lower singleton laws are at `(1,1,2)` and
`(-1,-1,-2)`, while diagonal zero contains four east/north sign pairs. Full
iterated conditioning and arbitrary-test reversal are proved with these actual
weights, not by transposing the east-fibre work.

For arbitrary functions `f,g` on the integers, the normalized zero-diagonal
expectation of `f(B)g(C)` factors into the normalized marginal expectations.
The proof enumerates all four equally weighted states: it does not assert
independence on the unconditioned law or on any spatially separated fields.
The other diagonal fibres are not assigned a false product property. Nonzero
checks are the mixed-sign point `1/4`, east marginal `1/2`, conditional cross
moment `0` and sum of globally centred squares `2`. Their horizontal versions
retain the literal `Z6Vn` weight and all three denominators. No empty fibre is
included in these normalization statements.

### I — Positive-logarithm DCHLRR conversion (`d4/m2`)

`TorusLimit/DCHLRRLogConversion` and client provide 19 declarations. The
analytic input remains a named hypothesis for the descended zero-winding torus
height average, on distances at least two with the same uniform positive `c,C`
and shortest torus `L¹` distance. It is not claimed to be proved here.

The native distance-zero average is `0`, and the distance-one average is `1`.
That proves the literal all-pair unshifted-log upper estimate cannot hold on
this native unit pair, since its right side is zero. The client computes this
actual unit distance and checkerboard increment by ordinary `decide`. This is a
precise normalization warning, **not** a claim that the published asymptotic
DCHLRR result is false; bounded-distance conventions and source compatibility
still require future checking.

For integer `d≥2`, the proof gives `log(1+d) ≤ 2 log d`. Combining the positive-
log input with the exact short-distance computations produces all-distance
`log(1+d)` bounds with explicit positive constant
`K = C + 2/c + (log 2)⁻¹ + log 2`. The established representative dictionary
identifies these bounds with the eventual `logL1Distance` hypotheses, and the
existing zero-winding cluster theorem transports them to a supplied zero-winding
weak-limit law. The final statement is a conditional zero-winding
bound with positive `K`; it does not identify DKKLM's balanced or Gibbs law, prove
GFF, or unconditionally validate the main moment/QIP targets. The primary
source and proof were also inspected directly, not merely the abstract.

### B — Limit-aware mixed-endpoint tail errors (`d1/m5`)

`MassiveResponsePartitionLimitTails` and client provide six principal and 13
client declarations. The exact identity

`tsum - explicit partial sum = actual shifted signed tsum`

holds for both actual source response and literal anisotropic trace. For
positive nonincreasing masses converging to `ell`, every finite shifted prefix
is bounded by its endpoint-minus-`ell` mass gap, giving
`≤ 2 (m_N-ell)‖V‖²`. Norm domination gives that same genuine partial-sum error
bound, and the absolute shifted tail is summable. The older `2 m_N` bound is
recovered at `ell=0` but not strengthened without the convergence argument.

The nonzero client uses a floored partition tending to one, proves strict
improvement `2‖phi_0‖²<4‖phi_0‖²`, gives one-term source/trace tail identities,
and obtains dimension-free trace error at most `4`. The lower–upper weights and
source-axis norms are exact and distinct. This says nothing about unweighted
response convergence, mass-zero asymptotics, response monotonicity, changing-
cell statistics or a logarithmic physical response.

### F — Expected bounded-interval jump suprema (`d3/m8`)

`ChangingFieldWhittIntervalSup` and client provide 11 declarations. The pathwise
supremum of squared jumps over `Ioc 0 q` is proved exactly equal to the squared
endpoint maximum and its canonical continuous-coordinate statistic: endpoint
q belongs to the range, and monotone finite-arrival maxima give the other bound.
Terminal arrivals are included.

The proof then establishes joint coordinate measurability and proper quenched
integrability, supplies annealed integrability through kernel measurability and
an integrable vector-budget majorant, and derives square-root and convergence
budgets from the actual annealed response statistics. This is not a supremum of
integrals, a Bochner-zero convention for unknown integrability, or an all-time
supremum. For bounded correctors, explicit geometric majorants with the raw-walk
`16` and corrector-fourth-moment `256*E(u)` terms prove summability and
convergence of expected interval suprema. The nonzero horizontal-arrow client
does not identify the unresolved changing-cell corrector, prove tightness,
perform corrector removal or provide FCLT/QIP.

### D — Sharp cutoff-two saturation (`d5/m3`)

`SingularSheetRawPhaseCutoffTwoSaturation` and client provide 11 declarations.
For arbitrary stationary models and vectors, the complementary control vanishes
iff two-step horizontal translation is `−1` on the vector. Unitarity is used
for the forward implication and the group action for the reverse. Therefore
the actual phase-pair budget is `8‖v‖²` exactly on that −1 eigenspace.

If four-step translation fixes `v`, its two-step antisymmetric part `v-T₂v`
is a saturation vector. On the actual period-four defect orbit, fourth
translation fixes the vertical arrow, the explicit two-step arrow difference at
a positive-mass base point is `−2`, and the resulting nonzero vector saturates
the phase-pair energy with strictly positive total energy. No individual energy
norm, higher-cutoff compatibility, untruncated approximation or Mikhlin/CCW
result is claimed.

### H — Dual Boolean-fold response estimate (`d6/m1`)

`CellJoinedBooleanFoldDualResponse` and client provide 14 declarations. The
normalized signed response difference of two copies is exactly twice the
inner product with the antisymmetric fold. Weighted Cauchy–Schwarz and the
zero-boundary Poincare inequality for only that antisymmetric part give

`(response difference)² ≤ 4 m² E(D) Q(s)`.

A second scalar Young bound is `|difference| ≤ εE(D) + (m²/ε)Q(s)` for all
`ε>0`. Area normalization, endpoint weights, and the common-boundary symmetric
fold are all retained; only the antisymmetric component is forced to zero on
the boundary. The nonzero client has response discrepancy `−1`, source norm
`1/4`, and strictly positive antisymmetric energy and source side, while using
an arbitrary common nonzero boundary datum. This is not coefficient-128 source
recursion, a minimizing-pair identity, Moser iteration or changing-cell
statistics.

### G — Genuine two-stage adaptive exterior resampling (`d7/m6`)

`RaySpinkaAdaptiveTwoStageConditional` and client provide 23 declarations. The
one-step pair is retained, its first component is revealed and resampled in the
new extension fibre, and its independently sampled second component is retained
as well. The output is a genuine triple `(a,b,d)`, with point probability
`μ(a,d)*K₂(a,b)`.

Under literal stopping/observation compatibility, a common second-summary point
has exact mass `N⁻¹ * E₂(a,b)⁻¹ * ν(d)`, and an incompatible second summary has
mass zero. A charged one-step point recovers the second kernel through the
probability ratio. The concrete nonempty centre/outer-east fibres give two
distinct positively charged triples, while repeating the centre observation
produces the exact off-fibre zero. This is a finite PMF construction, not an
infinite-volume nested coupling, a successful common-interior splice, equality
of arbitrary first/second marginals or separated-region Ray–Spinka mixing.

## Late artifact A — Bounded countable optional sampling (`d8/m7`)

`CorrectedNaturalFittedOptionalCountable` and client provide 17 declarations.
The full compensated square keeps its occupation and projected current/
unfinished residue. Every countable-range optional value is an AE terminal
conditional expectation, hence integrable. One-time and ordered-pair bounded
optional sampling identities follow, preserving full terminal mean. The
resulting family indexed by all countable-range stopping times bounded by a
fixed horizon is genuinely **uniformly integrable at exponent one**.

The complete current/residue correction is not removed and no càdlàg,
progressive, predictable or right-continuous modification of that projection is
asserted. This is not arbitrary-real stopping time sampling or all-time UI, and
it is not an occupation-only bracket. The concrete two-valued raw-exit selector
uses the existing reconstructing visibility route; it does not invent a
filtration inclusion. The diagonal `1,2` client preserves stopped projected
residue and nonzero initial physical occupation values `1` and `2`, with prefix
reconstruction and visibility hypotheses explicit. Independent replay produced
17+17 permitted-only axiom groups and left baseline/cache untouched.

## Integration and verification

The seven accepted directions contribute **128 direct and 128 integrated
probes**; late A contributes **17**. The integrated set is
**16 root source modules / 8 audits / 145 direct and integrated probes**.
All seven reproducers and the optional-sampling reproducer were independently
rerun on the exact Wave 89 baseline. All new direct audits and the complete
integrated audit then passed, with **1,647 permitted axiom groups** across these
two testing forms. The first optional audit packaging lacked its client import;
the preserved failure receipt required the canonical client import and fully
qualified commands. That did not change the mathematical root sources.

`BUILD_899.log` and `verification/run-899.log` verify the full complete gate:

- **899 local modules / 651 registered audits / 828 aggregate imports**;
- **1,091 artifacts** comprising 899 ordinary `.olean`s and 192 sidecars;
- **1,502 unique integrated probes** and **11,581 permitted axiom-report groups**;
- only `propext`, `Classical.choice` and `Quot.sound` in audited closures and no
  scanned placeholders.

Source hashes are in `verification/wave90-sources-and-audits.sha256`; log hashes
are in `verification/run-899-checkpoint.sha256`. The targeted receipt is
`verification/wave90-targeted-pass.json`; the preserved first failure is
`verification/wave90-targeted-initial-packaging-failure.log`.
The build remains cache-assisted Lean 4.33.1 with the original pinned Mathlib,
not a from-empty rebuild. All newly used theorem bodies are native to this root;
nothing imports foreign compiled artifacts or uses closed-PR merge titles as
proof.

## Remaining decisive gaps

The analytic DCHLRR estimate and its literal bounded-distance convention still
need source-faithful verification. DKKLM/DCHLRR and full Gibbs identification,
the actual normalized bracket and projection-defect regularity, all-real-time
optional stopping, sharp changing-cell statistics, genuine separated-region
mixing, full-cell/Sobolev transport, physical small-mass response, singular
transference and J1/FCLT/tightness assembly remain unsupplied. These bounded
conditional, finite and fixed-cell results must not be promoted to either
principal target.
