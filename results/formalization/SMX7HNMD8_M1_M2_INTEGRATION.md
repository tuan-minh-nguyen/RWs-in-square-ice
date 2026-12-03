# SMX7HNMD8 m1/m2 integration — shell moment and constructed-window transverse bound

Parent: `08e566d977e09a5682cb50f9a4fc65c1a9dbc12f`. O4 is untouched.

## Literal unaveraged shell moment (m1)

`Analysis/O2NativeCelwideFixedRatioSecondMoment` proves
`0 < 4*P.mass.toReal²` for a represented full-plane DKKLM input `P`, and for
`n≥5` every `j<N` in the C family it proves
`4*P.mass.toReal² ≤ ‖∑q∈fixedRatioBlock n j, dyadicObservable ... q‖²`.

The localized component's raw centre potential is `2c`, with seed value ±1,
so its square is four, retaining the raw sign. Exact seven-band indexing uses
`scale_q < r ≤ 2 scale_q` to force the component into the corresponding
ratio-128 block. Duplicate-free rooted shell energy, physical same-scale
moments, exact CoherentE3/sign identities, and represented circuit probability
`c²` then yield the lower physical moment. Both checkerboard phase anchors
retain the full `4c²` term. The initial-window theorem and probability-only
substitutions are not used.

The direct explicit-regularization client feeds this certificate into the
existing consumer and removes `hshell`/`hc`, retaining the large-window step at
that stage.

## Constructed large window and two-sided dyadic estimate (m2)

`Analysis/O2NativeCelwideFixedRatioLinearClient` fixes the actual uniform band
moment `K₀`, computes `combinedErrorConstant E.beta K₀ a`, and chooses by a
ceiling a natural index increment wide enough to absorb the combined budget.
It proves `L=d*log 2`; the large-window implication is discharged, not
renamed.

`Analysis/O2NativeCelwideFixedRatioLinearCircuitClient` feeds m1's literal
`4*P.mass.toReal²` certificate through represented, actual, and fully eventual
actual clients. For the selected dyadic `m≥n`, with `T` the sum of the two
projection energies and `L=log(dyadicScale m/dyadicScale n)`, the conclusion is
`((4*P.mass.toReal²)/(2 log 128))*L ≤ T/2 ≤ (2K/log 2)*L`.
`10<E.beta` and the explicit radius normalization are handled from the beta/radius
arguments rather than added as smallness assumptions.

This is a literal native dyadic `c*h ≤ V ≤ C h` estimate with `h=L`, `V=T/2`.
It does not assert arbitrary-real rounding, full `celwide.variance`, `celwide`,
`celall`, `qrate`, QIP or the main theorem. The represented full-plane DKKLM
input and native model/coherence interfaces remain external.

## Independent reproduction and root checks

m1 replay: exit 0 in 15.10 s; fresh source/client/full-umbrella/audit, 46
public/generated entries plus two separately recorded metadata-only artifacts.

m2 replay: exit 0 in 20.11 s with m1 freshly elaborated by exact hash, 24
public/generated entries, no private/metadata omissions, and only the three
permitted axioms.

`BUILD_SMX7HNMD8_M1_M2_TARGETED.log` freshly elaborates both packages and the
umbrella: **2,236 modules**, five fresh elaborations, exit 0 in 11.74 s and
7,540,548 KiB peak RSS with dependency-aware caches.

`verification/run-SMX7HNMD8-targeted.log` passes **2 of 1,375 unique registered
audits**, scans all **2,236 sources**, and uses two independent Lean
invocations. This is targeted cache-assisted checking, not a new complete
1,375-audit registry or hosted CI. Only bare imports and audit module
identifiers were rewritten to full `SquareIce.Analysis.*` paths.
