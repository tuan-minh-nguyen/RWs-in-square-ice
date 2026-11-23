# Wave 36: scalar orbit blocks and zero-model spatial estimates

Source: `attachments/autoformalise-the-lean-code-rnuv/main.tex`.
The preceding complete global checkpoint is [WAVE35](WAVE35.md), with **381
sources and 208 audits**. This batch adds **8 modules and 8 independent-import
audit files**. All eight source builds and eight audits passed; 119 principal
declarations use only `propext`, `Classical.choice` and `Quot.sound`.

The resulting **389-source, 216-audit** umbrella was rebuilt successfully.
The complete pipeline is retained as `BUILD_389.log` and
`verification/run-389.log`. No solved board or this batch's count establishes
`thm:main`, `celall` or `qip`.

## Second square covariance and scalar orbit blocks

`Analysis/GridTranspose.lean` preserves the normalized weighted edge inner
product, the potential-zero and solenoidal-zero spaces and the actual weighted
coarse response on an arbitrary positive square cell. `Components/
ActualBandTranspose.lean` transports the actual marked complement components,
primitive supports, exterior certificates, fills and radii through transposition,
with oriented value `-B.value∘swap`. `Components/BandCoarseTranspose.lean` proves
the odd-phase anchor identity using the even displacement `(-1,1)` and the
corresponding actual offset/expectation laws.

`Components/PhaseSquareOrbitScalarity.lean` combines these with the earlier
one-axis reflection. The explicit original/reflected/transposed/quarter-turn
four-orbit average has potential and flux off-diagonal entries zero and equal
two-axis diagonal entries, including actual finite-torus and supplied torus
clusters. No identification `B.reflect = B` in law or individual-cell scalarity
is assumed. The source's unsymmetrized expected cell response and its full
4×4 `(celiso)` matrix still need to be identified with this orbit or proved
scalar directly. That is a real remaining mathematical gap.

## Finite volume probability/geometric instances

`TorusLimit/WiredSmallDyadicEnergyMoment.lean` proves that for the actual
normalized positively wired zero-winding law, at `j ≤ 4`, every natural source
energy moment is bounded by `64516^p`. Positive shells use `S≤4N` and the
actual small-component count; the initial shell uses `S0≤36`. The bound is
only for the five small scales and does not give a large-scale tail.

`Components/ZeroEvenCellLaw.lean` realizes the literal corner stream as the
actual singleton square-ice component potential and evaluates its exact uniform
two-configuration joint law. Both signs occur with probability 1/2. The
potential diagonal is `2351/1488`, the flux diagonal `59/62`, and the mixed
expectations vanish. The within-block off-diagonals remain `-191/1488` and
`3/62`, both nonzero. This is not a torus/Gibbs law or a `celiso` theorem.

`Probability/RaySpinkaEligibleNesting.lean` gives full certified rectangular
separating geometries and two overlapping eligible children, showing that
`AllEligibleChildrenNested` is false on the current broad certificate class.
The height witness is explicitly non-unit-step, so this does not refute proper
Ray–Spinka ×-loop nesting. It also proves eligible circuits are adjacency-free
under genuine `IsHeight`. Future work needs that physical geometry or an outer
envelope, not merely a larger finite catalogue.

## Zero-model spatial/CZ ingredients

`Analysis/ZeroModelSpatialAssembly.lean` uses all four completed third-residual
channels for real mass-uniform zero-model estimates. Its size bound is

`‖K(x,y)‖ ≤ 27(C+2) / Real.vol(x,y)`,

and its two-sided spatial bounds have shape

`9(32C+32π) * (δ/R)^(1/4) / Real.vol(x,y)`.

The dyadic split `q≈R` for size and `q≈(δR³)^(1/4)` for spatial differences
eliminates the old explicit N-shell loss. It uses actual core phase/support
bounds and exact literal channel-specific denominators. Attaining an axis gives
the required nonzero denominators and a half-scale non-straddling bound; mixed
YXX and XYY channels use their genuine integration-by-parts formulas.

Still outside this batch: numerical `C_K(4)` comparisons, the resulting
`IsTwoSidedKernel` instance, weak (1,1)/transference, a proof that another
curved fourth-oscillation channel is unnecessary, and `thm:main/celall/qip`.
The newer quarter-Hölder evidence must not be quietly replaced by the older
stronger linear cubic-Lipschitz wrapper.

The follow-up `smwrit12l` addresses the remaining endpoint, probability and
essential-loop gates. Every principal result in this ledger has an independent
source build and separate axiom audit; conditional interfaces are not counted
as model-level closure.

## Post-checkpoint strong-interface correction

The accepted `smwrit12l/m2` countermodel constructs an actual one-Lipschitz ice
height with an injective northeast ray in the literal complement component of
any selected odd seed. Hence every `ActualBandData` satisfies
`actualBandData_isEmpty`: its all-environment `finiteComponent` field is
incompatible with the constructed environment whenever a marked index exists.

The finite-torus and supplied-cluster specializations of
`PhaseSquareOrbitScalarity` remain correct **conditional theorems**, but a
reading with a nonempty marked index family is vacuous. The earlier
“non-vacuous actual-model instance” wording is not valid for those strong
specializations. This does not refute `AEActualBandData`, almost-sure
component finiteness, or the source's mathematical `celiso`; it prevents using
the current strong interface to realize those statements. The complete
countermodel, fresh build and nine permitted-axiom audits are accepted in the
following integration ledger.
