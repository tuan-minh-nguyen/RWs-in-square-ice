# Wave 66: analytic inequalities and conditional path inputs

The checkpoint integrates all eight independently reviewed directions of
`smwuh1c8p`. The scope is **666 local Lean modules / 463 registered audits**, with
**595 aggregate imports** and **206 new declaration-level axiom reports**. Every
new report uses only `propext`, `Classical.choice` and `Quot.sound`; none is
axiom-free. Together with the unchanged Wave 65 baseline this gives **8,183**
permitted axiom groups. The root has **858 artifacts**: 666 ordinary `.olean`
files and 48 each of `.olean.server`, `.olean.private`, `.ir` and `.ir.sig`.

The eight sources are byte-identical to their reviewed handoffs. Each member
reproducer was independently rerun and passed before acceptance. A private
seven-candidate rehearsal also checked cross-candidate coexistence before the
last handoff; the final integrated aggregate is checked by the root pipeline.
This is an incremental, cache-assisted checkpoint, **not a from-empty rebuild**.
The eight new sources and the aggregate are freshly elaborated for the final
checkpoint; the 657 baseline non-aggregate modules reuse their verified cache.

No faithful target was edited or discharged. `qip` and `MainMomentStatement`
remain unproved definitions. The still-intended conditional implication from
precisely sourced inputs to literal `qip` is also not proved. The following are
bounded interfaces, not evidence that a solved swarm board equals mathematical
paper completion.

## Bounded-jump Freedman inequality

`Probability/BoundedFreedmanExponential.lean` proves a genuine discrete-time,
fixed-terminal, two-sided Freedman inequality through the conditional mgf,
compensated exponential, optimized tail bounds and predictable bracket stopping.
Its main event estimate is

```text
P {ω | t ≤ |M n ω| ∧ V n ω ≤ v} ≤
  ENNReal.ofReal (2 * exp (-(t² / (2 * (v + b*t / 3))))).
```

The bracket gauge starts at zero, is nondecreasing and predictable, and dominates
conditional increment second moments. The stop retains increment `k` exactly
when `V (k+1) ≤ v`. The zero-bracket limiting case and both signs are proved.
Its 33 declarations are all audited. The Rademacher client is a mechanism test,
not a square-ice instantiation.

This does not supply physical bounded increments or a normalized bracket, a
running maximum, continuous-time optional sampling, the forward/backward
truncated-current estimate, tightness or Whitt/FCLT. Public source adaptations
use Apache-2.0 code from `nitromannitol/Lattice-Probability` at
`424de9b04279b9aa58364ab227b44c8007e0b5ba` and
`nitromannitol/Centrally-Excited-Random-Walk` at
`20b9f57dff29d5f1194ab02ea3f6da3a663b6988`, re-elaborated on Lean 4.33.1 from
full source bodies. Original toolchain 4.32 is not imported.

## Joukowski--Hadamard two constants

`Analysis/JoukowskiTwoConstants.lean` proves the unit-circle parametrization of
the focal slit for `J(w)=c+L(w+w⁻¹)`, then applies the pinned Mathlib Hadamard
three-lines theorem after composing with `exp`. For maps into an arbitrary
complex normed space it obtains
`‖f‖ ≤ ε^(1-Re z/log Q) M^(Re z/log Q)` on the corresponding Joukowski layer.
The explicit inverse-radius parameter `q(t)=(t+sqrt(t²-4))/2` satisfies
`q+q⁻¹=t`; a half-turn covers both real-target directions. Coefficient one to
the left of `[ρ,ρ+1]` has a strictly positive exponent, and slit errors tending
to zero force the target norm to tend to zero. All 27 declarations are audited.

This is a locally proved replacement for the needed elementary two-constants
step, not a general transcription of Ransford or a universal disk/slit theorem.
It does not construct square-ice `C_r(z)`, its holomorphic continuation,
compact-uniform outer bounds, real-slit errors or the final geometry/closure
containment. Those remain application premises, and the original return-to-rate-
one assembly remains open.

## One-copy normalized changing bands

`Components/ComponentNormalizedSaturatedBand.lean` weights every marked physical
summand by the reciprocal `(Set.ncard C : ℝ)⁻¹` of its actual complementary
component cardinality. Infinite components have zero `ncard` and zero signed
potential, so no all-environment finite-component premise is reintroduced.
Finite components contain a seed and their positive marked cardinality makes
`m • m⁻¹ = 1` exact.

The resulting normalized complete cylinder equals one physical component
summand, with representative independence, active-component nonvanishing and
exact local/exhausted-dyadic normalized-height reconstruction. Cardinality and
summands are measurable, reciprocal weighting preserves the previous geometric
bound, and odd/even translations give full two-phase covariance. The resulting
`dyadicNormalizedPhaseField` is genuinely indexed by the changing dyadic scale.
All 42 declarations are audited.

It is not a global summed height identity, whole-function finite range,
`FiniteRangeFaceField`, or identification with every analytic `G_n`. Changing-cell
minimizers, source bounds, Moser iteration and the quartic moment series remain
open. The AE finiteness/Gibbs/DKKLM inputs are not discharged.

## Regular periodic-symbol `L²` transference

`Analysis/RegularMikhlinPhaseL2.lean` defines the non-reflected
`periodicLatticeKernel` reindexing from `TwoIndex` to `ℤ²`. For a continuous
symbol and summable raw kernel, an explicit period symbol bound `B` transfers to
exactly the same operator-norm bound for the augmented actual action. The module
includes arbitrary-`L²` observable application, an AE untruncated positive-
translation evaluation and a `PeriodicMixedThird` version deriving summability.
At each fixed positive mass the three nonconstant low Riesz zero/X/Y models have
bounds `2`, `2` and `1`, respectively. All 11 declarations are audited.

This consumes the already proved raw Fourier bound and finite-p transference
interface. It is not the general singular Amri--Kerfaf Mikhlin theorem, not a new
Calderón--Coifman--Weiss theorem, no new estimate for `p ≠ 2`, and not a
mass-uniform raw `ℓ¹` assertion.

## Physical terminal second moments and continuous interval corridors

`Probability/PhysicalSecondMomentEnvelope.lean` retains the literal unfinished
self/cross residue. With continuous corrected terminal moment `V`, completed
first-arrival moment `M`, physical occupation/current budget `O` and uniform
unfinished-correction envelope `C`, it proves

```text
M ≤ 2V + 2C,       |ρ| ≤ C + 2 √(M C),       V = O + ρ.
```

Cauchy--Schwarz bounds both self and cross parts, rather than deleting the cross
term or assuming independence. The resulting quadratic inequality is solved
using Young's inequality to obtain `V ≤ 2O + 11C`. The actual density cap gives
`V_i ≤ 4 E_i t + 2 E_i + 11 C`; summing the two axes uses no common cap or
axis independence. All 16 declarations are audited.

This explicit terminal envelope now feeds the previously proved nested-dyad,
right-continuous full-interval crossing theorem. Both unnormalized and
amplitude-normalized continuous-time corridors have the vector envelope as
numerator, without a user-supplied terminal `K`. It remains a second-moment weak
corridor, not normalized bracket convergence, a same-block mixed covariance
identification, modulus/tightness control, spatial corrector removal or QIP.

## Flat-star remote expected-law independence

`TorusLimit/FlatStarRemoteIndependence.lean` shows that a fixed finite height
support avoiding two distinct flat-star centres eventually avoids both torus
residue classes. Each physical periodized flip therefore fixes that remote
height-local event. The full flip-between action then has four equinumerous
physical sign fibres after restriction to the same remote predicate, including
empty predicates. Finite torus averages and clopen weak convergence yield

```text
π.real (FlatSignedEvent x y s ∩ C)
  = (1/4) * π.real (FlatPairEvent x y ∩ C).
```

Positive flat-sector mass gives the corresponding conditional product formula;
a concrete normalized-height-cylinder interface and a balanced-mixing wrapper
keep their literal hypotheses. All 32 declarations are audited.

This is exact expected-law independence **on the two-flat-star sector**, not
Ray--Spinka's separated-region exploration/coupling or its power law. It gives
no arbitrary-component conditional sign law, nesting, radius tails, Gibbs or
proper-colouring-law identification, flat-sector positivity, quenched mixing or
stationary correlations.

## Literal bounded-horizon corrector removal

`Probability/QuenchedJ1CorrectorRemoval.lean` proves a general pseudo-metric
Slutsky step from convergence of the bad-distance probabilities. The truncation
at one in the root's actual bounded `J₁` metric makes all extended distances
finite and yields an ordinary pseudo-metric with unchanged topology. Identity
time change shows that a uniform spatial path correction dominates the `J₁`
distance, so no time-reparametrization estimate is needed from the corrector.
All 15 declarations are audited.

`quenchedLocalJ1Convergence_of_identityCorrection` concludes the existing
literal local quenched whole-path convergence from a corrected whole-path
Brownian limit, second countability, literal path measurability and correction
to zero in quenched probability. It does not construct the corrected square-ice
family or discharge Whitt's bracket/jump/tightness assumptions, the spatial
maximum/exit argument, arbitrary-time interpolation, AE environment assembly,
annealing or covariance.

## Period-four original physical response

`Analysis/RowBandPhysicalResponse.lean` constructs an actual full-plane
stationary square-ice model as the uniform 16-label translation orbit of a
period-four row band. Horizontal row signs `(1,1,-1,-1)` cancel at opposite
neighbouring rows, proving the **original** physical forcing satisfies
`S(phi 0) = -phi 0`. Direct skew drift at the positive-mass base environment is
`-1`, so `A(phi 0) ≠ 0`. The symmetric resolvent is then exactly
`(λ+1)⁻¹ phi 0` at every `λ > 0`. The original reversible-minimizer source,
its dual-skew energy and the normalized response amplitude are strictly
positive. All 30 declarations are audited.

This is a model-specific positive counterpart to the period-two skew-zero
obstruction. It uses original `phi 0`, not the skew-derived forcing, and the
reversible rather than full resolvent. It invents no skew potential. It does not
identify the DKKLM/Gibbs law, transport through a period limit, supply a
quantitative logarithmic small-mass gate or prove the moment/QIP theorem.

## Remaining dependency boundary

The next target remains a **checked conditional assembly from precisely
transcribed inputs**. In particular, the general singular Mikhlin theorem,
general augmented-action CCW, Whitt FCLT and separated-region Ray--Spinka
coupling are not discharged. The fixed-terminal Freedman and Joukowski--Hadamard
mechanisms are narrower than their eventual applications. The actual physical
response, full-plane cutoff/cell moment statistics, normalized natural bracket,
Whitt application and complete corrector/tightness chain remain native work.
NguyenQ is not inserted as an external theorem or as its square-ice QIP.

## Evidence

- `BUILD_666.log`: complete local-module build, with the eight new source
  modules and aggregate freshly elaborated and 657 baseline modules cached.
- `verification/run-666.log`: all **463 audits** run and all **666** local
  sources scanned; **8,183** permitted axiom groups, only the usual three.
- `verification/wave66-sources-and-audits.sha256`: hashes of the integrated
  sources, all eight new audits and their individual logs, registries and the
  mathematical status documents.
- `verification/run-666-checkpoint.sha256`: hashes of the build and verifier
  logs only (not a semantic `sha256sum` manifest for artifact equality).

Independent member reproduction logs and a cache-assisted seven-candidate
rehearsal preceded integration. `FlatStarRemoteIndependenceAudit.lean` removes
one redundant trailing blank line at EOF, with unchanged declarations and a
fresh audit output byte-identical to the full verifier's report. No GitHub
synchronization is part of this checkpoint.
