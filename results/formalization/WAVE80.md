# Wave 80: finite-knot J1 approximation, coarse polarization and finite statistics

This checkpoint integrates **eight accepted `smwvmflpx` fragments**, totaling
82 declarations. The board is solved only for those bounded directions. Literal
`qip`, conditional QIP and `MainMomentStatement` remain unproved.

The root has **777 local modules / 573 registered audits / 706 aggregate imports
/ 969 artifacts** (777 ordinary `.olean` files plus 192 sidecars). The new
probes raise the integrated set to **532**. There are **9,640 permitted axiom
groups** and **43 axiom-free declarations**, with only `propext`,
`Classical.choice` and `Quot.sound` in the complete audit record.

## A — Finite-arrival multi-knot J1 construction (`m2`, accepted)

`Probability/CadlagFiniteJumpTimeChange.lean` has 17 exports. For normalized
strictly ordered knots `s,r`, the actual two-piece spline sends each source
knot to its corresponding target and fixes both horizon endpoints. Count
threshold tests align the induced finite clocks. Then

```text
j1EDist (finiteJumpPath s v) (finiteJumpPath r w)
  ≤ max (ofReal knotError, ∑ k, boundedEDist (v k) (w k)),
knotError = ∑ i, |(r(i+1)-r(i)) - (s(i+1)-s(i))|.
```

This is an estimate, not an assertion of equality for the metric. Holding-value
errors are summed after count alignment, initial/right endpoint values are exact,
and finite-data formation is continuous and strongly measurable for literal J1.
The generic JumpClock restriction theorem identifies any clock-subordinated path
whose next jump is beyond the horizon.

`scaledSquareIcePath_eq_finiteJumpPath_of_arrivals` identifies the actual scaled
path for arbitrary nonzero `a` and arbitrary `start` when each of the first `K`
realized physical arrivals equals `T` times a supplied interior knot and the
next is beyond `T*U`. The regular realized clock fallback is included. At
`T=0` the explicit zero path is identified as well. A concrete two-knot client
verifies error `2/3` and both endpoints.

This is not full hpath: global measurable count/knot selection, terminal-arrival
cell treatment, infinitely many shrinking jumps and limiting collisions remain
open. The new finite formation theorem does not establish the missing global path
family. The earlier unfinished m2 draft from Wave 79 was not promoted or counted.

## B — General finite-knot approximation (`m6`, accepted)

`Probability/CadlagFiniteKnotApproximation.lean` has 11 exports and proves that
**every** `x : CadlagInterval U E`, for arbitrary `PseudoEMetricSpace E`, is
the limit in the genuine project J1 topology of selected finite-knot càdlàg
paths. Half-open-cell errors bounded by any positive `η` imply
`j1EDist x (finiteKnotPath l zs) ≤ η` using the identity time change.

Existence of the partitions uses right continuity to extend the good set, left
limits to close it at its supremum, and an explicit final knot with `x U` at
the right endpoint. Repeated knots and unsorted input lists are accepted.
Infinitely many shrinking jumps are absorbed within the cells rather than
summarily enumerated. This is a general pathwise result, not inferred from
finite-large-jump finiteness or a separability/Borel identification.

It is not convergence of the strong-measurable `scaledSquareIceGridStepPath`,
and not positive-time hpath. Classical choice supplies the knots and values;
there is no measurable selection result here, and arbitrary left-limit choices
are not automatically evaluations at knots. Those are exactly the remaining
obstructions to using the approximation for quenched/annealed mixing.

## C — Normalized Hermitian covariance variation (`m4`, accepted)

`Probability/NormalizedHermitianMeshTotalVariation.lean` has seven exports.
For `C_ij = normalizedRealizedCorrectedIncrementCovariance` and `M_i` the
literal normalized increment second moment, complex `L²` Cauchy--Schwarz gives
`‖C_ij‖² ≤ M_i M_j` at arbitrary `i,j` and arbitrary real `a` (including zero).
The exact covariance telescope gives the diagonal mesh sum. For every ordered
finite grid, the **absolute block-covariances** obey

```text
(∑ k, ‖C_ij(qk,q(k+1))‖)² ≤ M_i(q0,qn) * M_j(q0,qn),
```

with the equivalent square-root upper bound. No independence, isotropy or
fourth-moment premise is needed. These are deterministic covariance estimates;
they do not bound random predictable covariation or identify a normalized
predictable bracket/its convergence, tightness or terminal UI.

## D — Polarized coarse derivative (`m8`, accepted)

`Analysis/FiniteCellCoarsePolarizedDerivative.lean` has four theorems. At every
`ν₀>0`, any zero-extended coarse bilinear form, arbitrary finite orthonormal
coarseMatrix entry, and literal Rect bilinear/standard-basis entry has a true
`HasDerivAt` at `ν₀`. If `F(P)` is the potential and `R(P)=J(P)-K F(P)` at that
base mass, its derivative is

```text
inner F(P) F(Q) - (ν₀²)⁻¹ * inner R(P) R(Q).
```

The proof polarizes `inner P (A Q)` into quadratics at `P±Q`, divides by four,
and uses exact linearity of the minimizing minimizer map. No minimizer
differentiability, operator-norm/inversion derivative, scalarity, isotropy,
zero-mass response or principal-target result is supplied.

## E — Corrected fixed-time fourth moments (`m5`, accepted)

`Probability/ContinuousCorrectedEndpointFourth.lean` has four declarations for
the literal continuous corrected process. If `a` is the raw lattice coordinate,
`b` the bounded-observable corrector increment and `c` the occupied-drift
primitive, its pointwise norm is controlled separately by
`‖a‖≤N_t`, `‖b‖≤2F.bound`, and `‖c‖≤(1+8F.bound)t`. Two uses of the exact
`L⁴` Minkowski estimate yield

```text
‖X_t‖⁴ ≤ 8 N_t⁴ + 64(2B)⁴ + 64((1+8B)t)⁴.
```

The moment polynomial of the realized Poisson is inserted exactly. Every
fourth power is integrable, and the same bound is available after an arbitrary
real normalization `a^4`, with Lean's inverse/zero conventions retained.

This is not the scaled raw path, fourth-jump energy, a normalized joint terminal
product UI result, a bracket or an FCLT. The leading paper-scale term is
`128U⁴T²/sbar(sqrt T)²`, while corrector and drift remain separate. No slowly
varying scale/UI, covariance or tightness conclusion is hidden.

## F — Shifted-power Sobolev/exponent doubling (`m3`, accepted)

`Analysis/CellJoinedShiftedMomentSobolev.lean` has nine exports. The defect
`shiftPowerDefect n b t = (shift b t)^n - b^n` vanishes whenever `f` satisfies
`JoinedZeroBoundary`, rather than incorrectly requiring the positive shifted
power itself to vanish. Its gradient differences, hence its ordered Dirichlet
energy, are unchanged by the constant subtraction.

Applying the joined zero-boundary Poincaré inequality with the original exact
signed source absorption gives
`M(defect) ≤ 8m²n²β² bondShiftLowerMoment U n b f`. Expanded directly,

```text
M(2n) ≤ 2b^n M(n) - 2 area(U)b^(2n)
        + 8m²n²β² bondShiftLowerMoment U n b f.
```

The successor retains `2m²(n+1)²β² E_n` on the **left**, preserving predecessor
energy, without asserting positivity of the source or equal conductances. A
nonzero rect22 witness covers the boundary premise. This supplies a weighted
cell moment step, not an all-real-q heat-space comparison, full Moser iteration,
source instantiation, focal-slit or physical response estimate.

## G — A concrete raw Young operator (`m7`, accepted)

`Analysis/SingularSawtoothBandRawLp.lean` has eight exports. The earlier
endpoint-flat band is shown to have exact zero Fourier mean using an explicit
antiderivative. Its coefficient norms obey
`∑ ‖periodicKernel smoothSawtoothBand n‖ ≤ 9π/2`, by quadratic decay and
`ζ(2)` rather than a fabricated finite-support cutoff.

`Kernel(f)(n) = ∑_m K(n-m) f(m)` is constructed as a translated-vector series
on counting-measure `Lp(ℤ)` for **every 1≤p≤∞**. Absolute convergence follows
from the coefficient sum, while each integer translation is an isometry. In
particular the pointwise formula is exactly the literal raw convolution, not
only an AE weak representation. Its operator and vector bounds are uniformly
`9π/2`, and the corresponding `HasStrongType` theorem includes L1/L2/L∞ clients.

This is not a lower or optimal norm estimate, nonzero-capacity claim, dyadic
band, Schwartz periodization, general Mikhlin, CCW, weak-(1,1), nonsummable `1/n`
operator bound, actual massive-symbol result or QIP conclusion.

## H — Exact dependence of centre/east outputs (`m1`, accepted)

`Probability/RaySpinkaAdaptiveOriginalOutputDependence.lean` has 22 exports.
The actual unconditioned centre, east and joint laws are identified as literal
original-pair splice marginals, with exact finite-sum point masses that account
for duplicate donors and the regular-fallback contributions. An explicit
bind/map product of the two actual scalar marginals is defined as the comparison
law, not substituted for the joint law.

Positive unconditioned atoms occur at centre `2` (plus donor) and east `-1`
(minus donor), but the joint atom `(2,-1)` vanishes by the exact unit-step
height identity `|(-1)-2|≠1`. Hence joint ≠ product: the actual unconditioned
centre/east coordinates are dependent. This is not an assertion about all other
coordinates or arbitrary height assignments, Ray–Spinka nested coupling, full
mixing, DKKLM, FCLT or `qip`. No configuration enumeration is used.

## Sources and inspection boundaries

The pre-board fresh searches and exact source hash records are
`.scratch/public-review/WAVE80_SOURCES.md` and `wave80/SOURCE_HASHES.sha256`.
The per-application native bodies used were read before each verdict and each
private candidate reproducer was then rerun at the clean Wave 79 baseline.

Sources inspected for bounded mechanisms only:

- `nitromannitol/Percolation-Rigidity` at
  `0b11e694aaa28b906f7006d3cfe6486bf8ab1828`, Lean 4.32, Apache-2.0. The full
  `Poincare/MultiscalePoincareHolds.lean` supplies a genuine all-real-`q≥2`
  heat/multiscale bound; `Poincare/BoxMaximal.lean` supplies actual discrete
  maximal estimates. Their heat/centring and graph normalizations are not our
  doubled Rect data, so no automatic full Moser/source result was inferred.
- `matthewrosenzweigwork-max/Riesz-Gases` at
  `5569eefb2686e745f3c425cd7635f30ef9e3d3f3`, Lean 4.34.1 with its HRS licence.
  `HRS/lean/HRS/Torus/Basic.lean`, SHA-256
  `19fe172c269b0ef6f268a685273477067a8f7cb826058ec43ca5c626064b0fa7`,
  gives genuine torus lift/mode/lattice conventions, Parseval, mode derivative
  controls and `Lattice.jp`. It is not a general lattice-Mikhlin/CCW theorem.
- Atlas at `686c8b885d3a9b48fd60a85e14ed4d1e22a9cc5e`, FunctionalCLT body as
  previously inspected. It still does not prove the J1 separability or Borel=
  projection identification and did not supply the new finite-knot selector.
- TauCeti at `99132078e53b2537807e50bd1835ab67c46ed3e4`, continuous-volume
  Mihlin–Hörmander/Sobolev as previously inspected. Finite-dimensional smooth
  derivative and temperate-growth conditions, let alone the origin-singularity
  and junk-zero-wrapper distinctions, are not erased and no discrete transfer
  was inferred.

No foreign `.olean`, dependency or toolchain change was made. Every integrated
module was independently read, reproduced and axiom-audited natively with only
propext, Classical.choice and Quot.sound.

## Verification boundary

The saved replay logs are `.scratch/review-smwvmflpx/m1.log` through `m8.log`.
The root integration uses full qualified `SquareIce` module paths, unique audit
registration, an explicit no-overwrite guard, aggregate client tests and all 82
new probe names. The pipeline commands are

```sh
TMPDIR="$PWD/.scratch/tmp" python3 scripts/build_square_ice.py --incremental
TMPDIR="$PWD/.scratch/tmp" python3 scripts/verify_square_ice_additions.py
```

The build completed as `Built 777 local SquareIce/Carleson/JordanPick modules
(using the verified local cache where eligible).` The actual final complete-audit
results are in `verification/run-777.log` and covered **573 independent audits**
and all **777** source files. All root probes use only the three standard axioms.
The two-worker audit took **699.76 seconds**, with maximum recorded resident
memory **7,117,636 KiB**. The OSE step keeps the full baseline as a cache-assisted
replay, not from-empty. Integrity records are
`verification/wave80-sources-and-audits.sha256` and
`verification/run-777-checkpoint.sha256`. The latter and the 39 source/audit/
documentation entries in the former were checked with `sha256sum -c`.
