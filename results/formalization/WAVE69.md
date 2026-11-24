# Wave 69: covariation, stopping, approximation and native application bridges

This checkpoint integrates all eight accepted directions of `smwutjmyj`: **nine
source modules, nine audit files and 134 declarations**. The resulting scope is
**693 local modules / 489 registered audits / 622 aggregate imports**, with
**8,520 permitted axiom groups** and **43 axiom-free declarations**. Every new
declaration uses `propext`, `Classical.choice` and `Quot.sound`, giving 134 new
ordinary axiom groups and no new axiom-free declaration. There are **885
artifacts**: 693 ordinary `.olean` files and 192 retained sidecars.

The solved board denotes completed, independently reviewed **bounded
fragments**, not completion of the paper. Literal `qip`, the proposed
conditional QIP assembly and `MainMomentStatement` remain open. No statement was
weakened or renamed into a proof of those targets.

## Completed-arrival predictable covariation

`Probability/CompletedJumpPredictableCovariation.lean` and
`Probability/CompletedJumpRealPredictableCovariation.lean` use Mathlib's Doob
`predictablePart` on the actual completed-arrival coordinate products. They
prove strong predictability, finite-index integrability, zero initial value and
process-level compensated-product martingales. Inverse-square real amplitude
normalization preserves the same package and finite-time `L²` inputs. The
Hermitian diagonal is identified almost everywhere with the established
completed-arrival bracket, hence with half the accumulated physical rate-two
bracket density. Arbitrary continuous real-linear observations include the
literal real/imaginary coordinate products. **39 declarations** are audited.

This is an arrival-indexed construction on the clock/choice filtration. It does
not construct the continuous natural-time bracket, prove continuous-time strong
predictability/local bounded variation/cadlag paths, remove unfinished
residues, establish covariance convergence or give tightness, Whitt/FCLT or QIP.
Individual real-coordinate diagonals are not identified with the full complex
physical bracket.

## Sharp reciprocal-kernel approximation

`Analysis/SingularReciprocalStrongApproximation.lean` truncates the literal
reciprocal kernel to symmetric integer frequency windows. It proves finite
`ℓ¹` summability and its exact finite-window mass, exact matrix/finite-support
convolution entries, and the error bound

```text
‖partial_N a - reciprocal a‖
  ≤ (∑ m ∈ support(a), ‖a m‖) * ‖truncatedSawtoothL2 N - singularSawtoothL2‖.
```

Circle-`L²` Fourier convergence then proves strong approximation of the actual
untruncated reciprocal operator on every fixed finite-support input. **11
declarations** are audited. This is dense strong `ℓ²` approximation, not operator
norm convergence, convergence on every `ℓ²` vector, a decay rate, an `ℓᵖ`
result, or the two-dimensional raw approximants required by closure
transference. General Mikhlin/CCW remains open.

## Natural-path finite-grid stopping

`Probability/FiniteGridCorrectedStopping.lean` constructs a bounded finite-range
hitting time from any strongly adapted complex process on a finite time grid,
with terminal fallback. It proves no-hit/order/countability lemmas and the
native stopping-time property, together with a direct `ℝ≥0` deterministic-lag
proof. For the literal continuous corrected path, when `S + δ ≤ T`, it proves

```text
E |X_(τ+δ)-Xτ|² = E |X_(τ+δ)|² - E |Xτ|²
```

and a terminal second-moment envelope. **15 declarations** are audited. Both
stopped values retain their unfinished corrections. The terminal envelope is
not shown to vanish as `δ ↓ 0`; this is not the Aldous source condition,
tightness, normalized bracket convergence or QIP.

## Actual changing-cell pointwise quartic bounds

`Probability/NormalizedDyadicChangingCell.lean` packages each literal normalized
dyadic two-phase field as a bounded covariant scalar field by evaluating its
phase at the evaluation face. It proves full translation covariance, cell
restriction and fixed-offset measurability without asserting finite global
range/support. The existing minimizer estimate then gives, at canonical source
amplitude `s_n`, the actual changing-field local-minimizer bound

```text
fourthEnergy_U(localGradient_U(...)) ≤ 50 * area(U) * s_n^4,
```

with a square-cell `N²` specialization. **18 declarations** are audited. The
existing a.e. component-finiteness premise remains. Joint minimizer
measurability/integrability, the old finite-range moment interface, integrated
fourth moments/scale series, ungradiented summability, Moser and `qhtail` are
not supplied.

## Finite DLR support and finite-box positivity

`TorusLimit/FiniteDLROpenSupport.lean` proves, for a bind-invariant finite law,
the quantitative fibre estimate

```text
p x * card(RelationFiber r z)⁻¹ ≤ p z    (r z x),
```

and its positivity propagation, including the literal zero-winding exterior
kernel and arbitrary laws invariant under that kernel. The ordinary admissible
finite-torus uniform law is positive on every nonempty set and therefore has
derived `IsOpenPosMeasure`. Its periodic lift charges every measurable cylinder
containing an admissible witness, yielding positive `3 × 3` finite-volume mass
for `bandSkewCylinder` and the nonzero horizontal direct-skew event. **Nine
declarations** are audited.

There is no positive full-plane periodic singleton. These finite-volume results
do not construct an infinite-volume exterior kernel, prove cluster DLR,
identify DKKLM, preserve positive mass in weak limits, or establish full-plane
open support. The band witness is not claimed to lie in the zero-winding
exterior specification.

## Nested deterministic common-interior splices

`Probability/RaySpinkaNestedLoopSplice.lean` proves that circuit-compatible
splices preserve `IsHeight`. Two-exterior pairs agree on their enclosure and
retain their respective exteriors; nested core/annulus versions preserve both
heights and give exact core, annulus and exterior identities. The literal
`CommonZeroHeightLoop` specialization proves both output height laws,
common values and `ZMod 3` colours throughout the selected enclosure, target
membership and exterior preservation. **27 declarations** are audited.

This is the deterministic successful-loop/common-interior mechanism. It does
not prove law preservation, domain–Markov marginal identification, FKG, loop
existence/tails, equations (4.7)–(4.8), parallel all-region coupling or
infinite-volume power-law mixing.

## Concrete normalized coefficient-one return

`Analysis/NormalizedGridRateOneReturn.lean` applies normalized Morera
continuation and the Joukowski two-constants theorem at centre `8/3`, scale
`1/2` and outer radius `7/2`. It computes target radius `3`, closure margin
`5/12`, positive slit weight, and the centered normalized-entry bound

```text
ε^(1 - log 3/log(7/2)) * M^(log 3/log(7/2)).
```

A native real-cell version uses the exact positive-real coarse/minimizer
identification. **Five declarations** are audited. The rectangle, normalization
and arbitrary `SFinite` stream-field law remain fixed; measurability,
compact-local domination, rectangle Fubini and literal outer/slit errors remain
premises. This is not a scale-uniform statistical `qrate`, changing-cell
bound or original-unit physical response.

## Finite-mass original-source propagation

`Analysis/ReversibleSourceMassPerturbation.lean` uses the exact two-mass
resolvent identity to prove

```text
‖u_μ-u_λ‖ ≤ |λ-μ| * μ⁻¹ * λ⁻¹ * ‖A‖ * ‖V‖.
```

It proves a primitive-only half-norm large-mass estimate, an explicit two-sided
mass window with quantitative and strict response-amplitude floors, and literal
original `phi 0` specializations under `[D.π.IsOpenPosMeasure]`. Full and
reversible minimizers remain distinct. **Ten declarations** are audited. This
is a finite-mass result, not an every-small-mass or logarithmic theorem. DKKLM
open support and the scaled small-mass gates remain open.

## Verification evidence

All eight submissions were read semantically and independently replayed by the
coordinator before acceptance. Fresh candidate/audit/direct-client and aggregate
checks passed; all baseline artifact mirrors and immutable root/integrity
records matched. The full baseline 480-audit sweeps were independently replayed
for the completed-arrival, changing-cell, finite-DLR and nested-loop
submissions; the other reproducers checked their fresh candidates and immutable
baseline, with existing full replay evidence where applicable.

The final root pipeline is decisive for integration:

- `BUILD_693.log`: **693 modules**, all nine new sources and the aggregate
  freshly elaborated, the other **683 baseline non-aggregate modules** cached,
  no warnings;
- `verification/run-693.log`: **489/489 audits**, **693 scanned sources**,
  **8,520 permitted axiom groups**, only the usual three logical axioms;
- **134 new ordinary axiom groups**, no new axiom-free declarations, and
  **885 artifacts**;
- `verification/wave69-sources-and-audits.sha256`: source, aggregate, registry,
  new audit-log and status-document integrity;
- `verification/run-693-checkpoint.sha256`: the two global log hashes.

The build is cache-assisted, not a from-empty-cache claim. No dependency,
Lake manifest, toolchain or GitHub state was changed.
