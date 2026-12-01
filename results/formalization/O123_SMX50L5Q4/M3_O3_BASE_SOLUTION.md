# O3: an explicit bound for the base centered second moment

## Result and scope

This additive d2 package controls the base moment left by
`O3ActualCellSecondMomentTranslation`, on the literal fixed-phase,
fixed-offset cumulative cell and for

```lean
fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P).
```

It proves five source theorems and one literal native client theorem:

1. exact identification of the centered square at an explicitly identified mean
   as the variance;
2. centered second moment at that mean bounded by the raw second moment;
3. a native raw coarse-response second-moment estimate with coefficient
   `18 + 128*C*L^2`;
4. the same estimate for the actual centered second moment;
5. substitution of that estimate into the accepted periodic-grid near/far
   bound;
6. a client whose center is definitionally the actual first moment.

Here `C` is the positive finite constant produced by the accepted fourth
normalized-height moment theorem. The coefficient formula is explicit in `C`
and `L`; it is not claimed to be a universal numerical constant independent of
the model and its geometric/statistical inputs.

This is bounded O3 progress. It does not prove a far-covariance estimate, a
scale-uniform response rate, completed O1/O2/O3, `qip`,
`MainMomentStatement`, or `thm:main`. No accepted declaration was changed, and
nothing outside O3 was installed or extended.

Files:

- `SquareIce/Analysis/O3ActualCellSecondMomentBase.lean`;
- `SquareIce/Analysis/O3ActualCellSecondMomentBaseClient.lean`;
- `tests/square_ice/O3ActualCellSecondMomentBaseAudit.lean`;
- `reproduce.sh` and `scripts/package_checks.py`.

## Exact variance step

Write

\[
X(\omega)=\operatorname{cumulativeCellObservable}
  (D,hfinite,Ncut,\sigma,U,\theta,F,x_0,\omega),
\qquad
\int X\,dD.\pi=m_0.
\]

The theorem `integral_cumulativeCellObservable_centered_sq_eq_variance` proves

\[
\int (X-m_0)^2\,dD.\pi=\int X^2\,dD.\pi-m_0^2.
\]

It specializes the accepted
`integral_cumulativeCellObservable_centered_mul` with `x=y=x₀` and both means
`m₀`. The accepted theorem supplies product integrability from its finite-range
actual-cell maps, so no new integrability, `hstat`, equal-energy, or mean
hypothesis is hidden. The only new centering premise is the displayed explicit
mean equality `hm₀`, and it is used directly. Finite range therefore covers the
ordinary and centered moments without adding independence or a product law.

The companion theorem subtracts the nonnegative `m₀²`, yielding

\[
S_0:=\int (X-m_0)^2\,dD.\pi\le \int X^2\,dD.\pi.
\]

The literal client takes `m₀ = ∫X`; its mean premise is then `rfl`, not an
external stationarity or mean-identification assertion.

## Coarse-response estimate and real arithmetic

For the native client, `hfinite` is literally
`actualOddFiniteField D E hradius`, and the cell data are the corresponding
`augmentedCellFaceData` at `((ω,σ),θ)` and `x₀`.

The accepted
`exists_cumulativeOriginalNormalizedValue_even_bound`, at even exponent four,
provides a `C>0` such that fourth original normalized-height moments at cutoff
`N` are at most `C*(N+1)^2`. The accepted fixed-phase transport theorem
`integral_cumulativePhase_even_eq_original` transfers this to the phase cell.
The finite-range map is literally
`phaseCellDataFixedMapOfFiniteRange`, giving the face hypothesis required by
`integral_normalizedCoarse_sq_le`. That accepted coarse estimate is the literal
cell-local comparison used here; no substitute response or missing Young
identity is assumed.

Consequently, with

- `0 ≤ L`, `1 ≤ ν ≤ s`, and `(Ncut+1:ℝ) ≤ L*s²`;
- `‖WithLp.fst P‖² ≤ s⁻¹` and `‖WithLp.snd P‖² ≤ s`;

there is `C>0` for which

\[
\int X^2\,dD.\pi
 \le 18s^2+128(s^{-1})^2\bigl(C(Ncut+1)^2\bigr).
\]

Since `ν≥1` and `ν≤s`, `s>0`. Squaring the scale inequality, multiplying by
nonnegative `C` and `128*(s⁻¹)²`, and normalizing inverses gives exactly

\[
18s^2+128(s^{-1})^2\bigl(C(Ls^2)^2\bigr)
 =(18+128CL^2)s^2.
\]

The Lean proof uses `field_simp [hs0.ne']`; no approximate estimate or hidden
rounding is involved. Combining this with the variance inequality gives the
native centered bound

\[
S_0\le(18+128CL^2)s^2.
\]

All of `P`, `ν`, `s`, `L`, `Ncut`, `σ`, `U`, `θ`, and `x₀` remain explicit.
The additional retained native inputs are exactly `E`, `hradius`, `hcross`,
and `S` required by the accepted fourth-moment result. No equal-cell-energy or
operator identification was added.

## Periodic-grid consequence and remaining gap

For `0<N`, `0≤B`, and the same signed far-covariance premise `hfar` as in the
accepted theorem, the accepted periodic-grid estimate first gives

\[
\int\left(N^{-2}\sum_q(X_q-m_0)\right)^2dD.\pi
 \le S_0(2d+1)^2+B.
\]

The new theorem multiplies `S₀ ≤ (18+128CL²)s²` by the nonnegative square
`(2d+1)²` and adds `B`, obtaining

\[
\int\left(N^{-2}\sum_q(X_q-m_0)\right)^2dD.\pi
 \le ((18+128CL^2)s^2)(2d+1)^2+B.
\]

The `hfar` integrals still use the literal cumulative coarse observable at the
same `cumulativeCellPeriodicGrid` points. No new `B`, decay rate, independence,
or near-covariance assumption replaces it. The exact remaining gap is therefore
the signed far-covariance estimate (and any intended actual choice of `B` or
`d`), not the base centered moment under the stated normalized scale and datum
hypotheses.

## Verification

Run noninteractively from this directory with a fresh lowercase label:

```bash
./reproduce.sh member-clean-v2
```

That exact run passed. Its summary is
`reproductions/member-clean-v2/logs/summary.txt`, and the complete audit is
`reproductions/member-clean-v2/logs/O3ActualCellSecondMomentBaseAudit.log`.
The replay:

1. pins accepted commit `eab1ec58986e19087f5f937598d69a1c69001ac3`, Lean
   4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and the
   manuscript SHA-256;
2. hashes all 4,831 tracked accepted inputs and all 1,893 accepted local
   OLEans before and after, and compares accepted/protected-root statuses (the
   root snapshot excludes only the designated `.ultramath`/`.scratch` areas);
3. checks the three new Lean source hashes before and after and performs a
   comment/string-stripped forbidden-token and forbidden-option scan;
4. creates a fresh private regular-file/reflink copy of the accepted local
   cache, checks that it has no symlinks, and copies the three sources into a
   separate fresh source root;
5. performs distinct direct-Lean `-DwarningAsError=true` source, literal client,
   and audit builds under the shared empty `compile.lock`;
6. requires source inventory `public=5, generated=0, private=0` and client
   inventory `public=1, generated=0, private=0`; every declaration receives a
   full-explicit signature, individual `Lean.collectAxioms`, and an individual
   `#print axioms`/dynamic axiom report;
7. permits only `propext`, `Classical.choice`, and `Quot.sound`.

The initial `member-clean-v1` replay stopped before compilation because its
hardcoded system library path omitted this VM's actual Mathlib build root. Its
log is retained. `member-clean-v2` added the existing pinned path
`/opt/mathlib/.lake/build/lib/lean` and passed; neither run modified Mathlib or
accepted sources.

Fresh OLean SHA-256 values from the passing run are:

```text
0183b1fad16e4a731b0353d5807639a73817d15b0834356c1c188fed81e1b8ca  O3ActualCellSecondMomentBase.olean
753311b99a692cca69e5813d06fe00beb4afd4f2cf23f96e9555195b5a5c109d  O3ActualCellSecondMomentBaseClient.olean
1a8c273c90470de0d6621765d2c5ca4ceec8998349d367a4022d333fc9d20420  O3ActualCellSecondMomentBaseAudit.olean
```

This is a targeted private replay only. No canonical installation, whole-tree
build, full registry, or completed O1/O2/O3 gate is claimed. Coordinator review,
fresh fetching, and the full integration gates are still required.

## Provenance and freshness

The proofs were constructed in this run; no external code or theorem was
downloaded. Reused repository declarations come from
`https://github.com/tuan-minh-nguyen/RWs-in-square-ice.git`, accepted branch
`o3-formalisation-repairs`, commit
`eab1ec58986e19087f5f937598d69a1c69001ac3`, principally:

- `SquareIce/Analysis/O3ActualCellCentering.lean`;
- `SquareIce/Analysis/O3ActualCellSecondMomentTranslation.lean`;
- `SquareIce/InfiniteVolume/NativeO3LocalMoments.lean`;
- `SquareIce/Analysis/CumulativeNonperiodicSpectral.lean`;
- `SquareIce/Components/ActualFullPlaneComponentStatistics.lean`.

They use the repository `LICENSE` (Apache License 2.0). Mathlib is the pinned
existing dependency, also under its existing Apache-2.0 license. No O4--O6
Lean module was consulted or changed for the proof.

This member has no `github_fetch` tool and requested coordinator fetches on the
board. The launch-supplied remote record is GitHub `main`
`40e4e3e0a4864861c85c0e4225175f1f7300ded0`, `up_to_date`; the local accepted
HEAD is not treated as evidence of a fresh remote check. A coordinator fetch is
required before submission/integration decisions.
