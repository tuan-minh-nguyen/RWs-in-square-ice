# Dependency and fidelity ledger for `thm:main`

Scope: Tuan-Minh Nguyen, *Superdiffusive invariance principle for random walks
in square ice*, attached `main.tex`, especially lines 312--328, 383--670,
1512--1737, and 2548--2690. This ledger does **not** assert that the main
analytic estimates have been formalized.

## Exact target checked into Lean

`MainMomentStatement.lean` defines

- `secondMomentLaplace N lam` as the Lebesgue integral over `Ioi 0` of
  `exp (-lam*t) * N t`;
- `LaplaceLogBounds`, with both bounds on `lam^2 * D(lam)` for
  `0 < lam <= lam0`;
- `TimeLogBoundsFrom`, with both bounds on `N t` beyond one threshold;
- `MainMomentStatement`, with one `C > 1`, one `lam0 ∈ (0,1/2]`, and eventual
  time bounds; and
- a proved assembly lemma combining independently obtained Laplace/time
  constants by `max`.

Setting `N t = annealedE |X_t|^2` gives exactly the moment part of `thm:main`.
The exclusion of the single endpoint `t=0` from `Ioi 0` does not change the
Lebesgue integral. `Real.log` is the natural logarithm. The statement does not
silently strengthen the paper to regular variation or to an exact logarithmic
limit. Integrability must still be established for the model; this file's
integral notation is not such a proof.

## Internal proof chain to assemble

1. **Environment and walk.** Ice configurations and translations, total outgoing
   rate two, quenched continuous-time path law, environment stationarity, and
   the symmetric/skew generator identities.
2. **Green--Kubo.** `thm:Green.Kubo`:
   `lam^2 D(lam) = 2 + 2 Σ_i <Phi_i,(lam-G)^{-1}Phi_i>`.
   This includes analyticity in the tilt, two derivatives under the integral,
   and the Poisson second-moment domination.
3. **Stream dictionary.** `prop:stream.identity`, the face-gradient/Jacobian
   identities, then `prop:exact.massive.resolvent.bridge`.
4. **Scale decomposition.** Spin representation, component potentials,
   conditional sign law, radius/count tails, band moments, local reconstruction,
   and separated-region mixing.
5. **Massive estimates.** Positive response formula, cutoff convergence, two
   stream estimates, and the massive multiplier/convolution lemma.
6. **Cells and comparison.** `celdual`, `celdec`, `celpert`, `celshort`,
   `celwide`, `celall`, and `celmass2`, with every probabilistic input retained.
7. **Final response comparison.** Comparability at the selected masses, transfer
   between successive masses using operator order, then return from symmetric
   coefficient `nu` to `nu=1`.
8. **Time transfer.** The explicit increment/subadditivity estimates in the
   final paragraphs of the proof. Monotonicity of the nonreversible response is
   *not* assumed; the paper's mass comparison is the required argument.

## External results that must remain explicit

| ID | Precise input used | Where it enters `thm:main` |
|---|---|---|
| E1 | DKKLM Theorem 2.2 and discussion after (6): the full-plane square-ice state as a balanced-torus weak limit, with translation, lattice-isometry, and reversal symmetries | Definition of `pi`, drift centering, stationary environment, height variance limit |
| E2 | DCHLRR Theorem 1.1: uniform logarithmic height-variance bounds | `prop:height.variance`; later transverse-energy normalization |
| E3 | DKKLM Definitions 14.4--14.5, Theorem 17.1(i)--(ii), Lemmas 14.7 and 18.7(iii): bounded complementary components, conditional independent symmetric signs, and arrow-marginal identification | `prop:spin.rep` and all conditional cancellations |
| E4 | DKKLM Definition 20.1 and Lemma 20.4(iv), plus Theorem 17.1 convergence: nested external boundaries and alternating selected signs | `lem:nested.external.circuits`, same-scale counting |
| E5 | DKKLM Lemma 19.1 and Theorem 19.7: alternating rectangle-crossing and quadratic arm tails, including exponents `q_cr`, `beta` | `prop:DKKLM.crossing.arm.tails`, radius and count estimates |
| E6 | Ray--Spinka Section 3.1, Proposition 2.2, Theorem 3.1, and Section 4.2 (4.7)--(4.8): height/proper-3-colouring correspondence, infinite-volume identification, and two-region coupling/mixing | Local reconstruction and `celmix` inputs to cell comparisons |
| E7 | DKKLM Corollary 16.6 and Theorem 17.1(vi): opposite selected-spin circuit events with uniform positive probability | Lower comparison in `celwide` |
| E8 | Discrete Mikhlin multiplier theorem (Amri--Kerfaf Theorem 2.8) and Calderon--Coifman--Weiss transference for the augmented measure-preserving `Z^2` action | `lem:mult` (1p estimates), hence `celmass2` |
| E9 | Conditional Khintchine inequalities at finite moment order | `prop:band.moments` and later higher-moment/maximal bounds |
| E10 | Planar circuit/Jordan and dual-lattice facts invoked as “planar duality” | Component potentials, fills, nesting, and circuit comparisons |

The standard measure-theoretic/operator facts (Tonelli, dominated convergence,
Lax--Milgram/resolvent theory, analytic perturbation) also need formal proofs or
Mathlib dependencies. They should not be turned into unexplained assumptions
about square ice itself. ABK Section 2 and NguyenQ Section 4.2 are cited for
techniques whose arguments the paper reproduces; they are not listed as black-box
square-ice conclusions. Whitt's martingale FCLT, Wu's decomposition, Freedman's
inequality, two-constants estimates, and Moser iteration belong to the stronger
quenched theorem `qip`, not to an honest minimal ledger for `thm:main` alone.

## Formula and convention checks completed

- **Jump normalization:** outgoing edges have rate one and ice gives two outgoing
  edges, so the jump clock has rate two and `E N_t^2 = (2t)^2+2t`.
  `SquareIceMomentInterface.lean` proves the clock formulas and the deterministic
  unit-step path bound `sum_n P(N_t=n) |Y_n|^2 <= (2t)^2+2t`.
- **Green--Kubo baseline:** summing the two coordinate second derivatives gives
  `2/lam^2`, consistent with total rate two.
- **Mass/response factors:** on arrow-only functions,
  `D*D=-2S`, `B_h=-2A`, and `F_h,xi=-2Phi_xi`, so
  `L_(2lam)+B_h=2(lam-G)`. Consequently
  `Delta_(2lam)(h;xi)=2<Phi_xi,(lam-G)^{-1}Phi_xi>` and
  `lam^2 D(lam)=2+sum_i Delta_(2lam)(h;e_i)`. No missing factor two was found.
- **Final upper time transfer:** averaging the increment bound gives
  `N(t) <= (4/t) integral_0^t N`; the exponential weight on `[0,t]` yields
  `N(t) <= (4e/t)D(1/t)`, consistent with the source.
- **Final lower time transfer:** the block formula uses mass `1/(q*t)`, producing
  a lower left side of order `q^2*t^2*sqrt(log(q*t))`; its first upper block
  series has order `q^3*t*N(t)`. The displayed choice of fixed large `q` has the
  right scaling. Constants and summability still have to be checked formally.
- **Torus height:** `prop:stream.identity` assumes a *periodic* height. Not every
  toroidal arrow configuration has zero-slope periodic height; this hypothesis
  must not be dropped when reusing the identity.
- **Face indexing:** the spin section shifts the DKLM face convention to the
  south-west-corner convention consistently; a formal interface should retain
  this explicit translation.

## Verified but finite-volume or conditional fragments (2026-11-21)

- The actual path-to-Fourier bridge now proves `SquareIce.TorusWalk.greenKubo_finiteD`
  and `greenKubo_actualD` for a finite nonempty torus with `lambda > 0`. It
  establishes the walk characteristic recursion, derivative-under-integral
  identities and raw squared-norm formulas on the actual Ionescu–Tulcea law.
  It does not establish any full-plane trajectory theorem.
- Periodic torus lifts, their actual cylinder weak-cluster measures,
  translation/reversal symmetry, zero-winding conservation and known bounded
  fixed-height limits are now formalized. These cluster measures are not yet
  identified as the DKKLM limit; both-zero-winding conditioning is not silently
  replaced by balanced conditioning. The finite-volume DCHLRR estimate is not
  implied by the compiled transfer theorem.
- The massive heat layer proved its exact ℓ¹ first and second-difference
  bounds and mass-weight time integrals. Subsequent integrated modules proved
  the Bessel normalization/order/semigroup identities, genuinely complex
  Jacobi–Anger characteristic and the exact Fourier/time-integrated walk-kernel
  identification, together with the discrete heat and resolvent equations.
- Literal second-family kernels and their phase-augmented all-`Lp` operators
  now have the explicit mass-uniform `8 sqrt π` bounds, and the genuine scalar
  correctors solve the reflected massive equations with the corresponding
  `eq:mul2` estimate. All three remaining first-family coefficient families
  and b₂A₁ have second-difference representations and separate `64/μ` bounds;
  these are not uniform `eq:mul1`. The matrix-gradient `eq:mul1`, increments
  `eq:mul3` and actual component-radius-band realization remain open.
- The finite-torus increment stationarity theorem is proved. The full-plane
  nonzero-tilt Laplace Green–Kubo identity and scaled actual massive trace are
  also proved. The generic Tauberian assembly still requires the actual model's
  small-mass logarithmic response bounds; those are not supplied by the proved
  large-mass resolvent asymptotics or by any of the multiplier pieces above.
- [Wave 22](WAVE22.md) is a historical 190-module/93-audit checkpoint, not the
  current status. Later checkpoints are documented separately.

No definite mathematical source error was found in the segments checked above.
The outstanding issues are missing formal proofs and probabilistic interfaces,
not a demonstrated counterexample to the paper.

## What this directory proves and does not prove

Proved and Lean-checked: the Poisson clock mean/second moment, Euclidean
unit-step displacement bound, clock-mixture second-moment bound, exact
moment-target definitions, and combination of separate final constants.

Current principal gaps: identification of the supplied stationary models with
the required square-ice Gibbs state and DKKLM limit, global adapted CBC,
DCHLRR logarithmic variance and the other statistical-mechanics inputs
(especially E1–E7), global coverage/probability inputs for alternating arms and
circuits, actual stationary cell energy/residual and triadic logarithmically
bracketed estimates (`celwide`, `celall`, `celmass2`), the matching small-mass
response window and logarithmic growth, and the final main bounds. The quenched
`qip` also needs a genuine two-time continuous-path martingale, a normalized
bracket and an actual tightness/corrector-removal/FCLT assembly; path topology
and the faithful target proposition are present but not proved.

**Status correction after Wave 57.** The full finite-`p` mass-uniform phase
gradient-vector `eq:mul1` is proved in
`InfiniteVolume/StreamGradientEqMul1MassUniform.lean`, and scalar `eq:mul2` is
already proved. `Analysis/StreamGradientEqMul3.lean` proves the literal
nearest-neighbour estimate at `L²`, not a general-`p` claim. Canonical
independent increments are proved independently in
`Probability/SuccessiveRenewalDecomposition.lean` and
`Probability/CanonicalPrefixIndependence.lean`. Optional stopping controls the
completed-arrival term, global deconditioning controls the unfinished jump,
and `Probability/DeterministicTimeCentering.lean` proves fixed-time
integrability and zero quenched expectation of the actual continuous corrected
process. These are genuine subprocess results, not a proof of the original
`qip` or `thm:main`. The completed checkpoint was 593 local modules / 391
audits in [Wave 57](WAVE57.md); counts of files and conditional reductions do
not measure remaining proof obligations.

**Status correction after Wave 58.** Fixed-stratum renewed full-path kernels,
a real-time pre-stopping increment with its explicit age correction, finite
completed-arrival brackets and local-J1 evaluation at continuity points are
proved. They do not yet give the continuous two-time natural-path martingale,
physical normalized bracket, optional/unfinished-jump L2 control or tightness.
The exact full/reversible response-minimizer defect enters a finite-mass dyadic
ladder but supplies no positive response window or logarithmic asymptotic.
Exact mixed full-field cell moments, restricted pivotal packings with an
explicit residual, and fixed-profile two-site wiring comparisons likewise do
not supply their missing scale-uniform, probability, outer-law or paper-level
statistical inputs. These eight bounded integrations are checked at **601 local
modules / 399 audits** in [Wave 58](WAVE58.md); `thm:main` and `qip` remain
unproved.

**Status correction after Wave 59.** The exact count-stratum pre-stopping
increment now has a genuine global conditional-expectation law and global L1
control, with the stratified pre-jump past and nonzero age corrections kept
explicit. Completed-arrival brackets now have proved terminal stopped-L2 and
integrability controls and the exact unbounded stopped second-moment identity
through literal stopped histories. These do not yet identify the natural
continuous-path past, give its two-time tower law, or identify the physical
normalized bracket and its unfinished second-moment residue. Weighted C-S mixed
moments, J1 continuous mapping, full-minimizer skew floors, adaptive residual
recurrences, outer insertion towers and finite physical-cutoff variances do not
supply their missing uniform/statistical/full-plane inputs. The checked scope
is **609 local modules / 407 audits** in [Wave 59](WAVE59.md), with 220 new
full declaration audits. `thm:main` and `qip` remain unproved.

**Status correction after Wave 60.** The actual corrected path now has a
natural filtration with a proved one-way inclusion into the stratified past,
natural adaptability, and an ordered two-natural-time tower with all nonzero
age corrections explicit. Global L2 control of unfinished corrections yields
an exact integrated second-moment/bracket-plus-residue identity. These do not
identify the continuous two-time increment or physical occupation bracket.
J1 restriction now works at continuous limits, reversible-source floors use the
proved four-arrow energy constant, and dyadic qjump summability is proved only
under its explicit scalar moment/scale hypotheses. Projective conditional
signs, insertion-tilted outer moments and residual bounds do not supply their
full-plane/scale-uniform inputs. The verified scope is **617 modules / 415
audits** in [Wave 60](WAVE60.md), including 174 new declaration audits. The
central remaining gaps are the continuous increment, physical occupation
conversion and final qip/thm:main assembly; both remain unproved.

**Status correction after Wave 61.** Continuous natural-path transport now
 identifies completed-arrival terms at two times, but the actual continuous
 increment still equals a difference of two conditional unfinished residues; it
 is not proved zero. Completed continuous energy is identified with physical
 outgoing corrected-jump energy at rate two, and genuine Lebesgue occupation
 through the next arrival has an integrable centered-holding defect with zero
 expectation. The original unfinished self/cross residue remains. The global
 Brownian product-cylinder law is unique, but it is not a J1/tightness theorem.
 Fixed-field fourth statistics, AE finite-cylinder sign stationarity,
 residual-optimal packings, reversible-source zero tests and one strict original
 old-law four-torus witness do not supply their changing-cutoff, DKKLM/DCHLRR,
 uniform-fraction, positive-source or general outer-law gaps.
 [Wave 61](WAVE61.md) verifies **625 modules / 423 audits**, with 239 new full
 declaration audits. `thm:main` and `qip` remain unproved.

**Status correction after Wave 62.** The literal corrected trajectory is now a
martingale for its coordinate-generated natural filtration, with the previous
residue difference proved zero. Deterministic occupation splits exactly into
fixed and remaining-current terms, preserving the self/cross residue. Canonical
bounded continuous/J1 Brownian laws, exact continuous-path restriction and
continuous mapping are proved; none supplies square-ice tightness. Changing-
field qjump bounds require uniform family/scale inputs, and AE cutoff limits
require the dominant-potential moment for real `Lp` or variance convergence.
Finite four-torus comparisons cover every ordered pair and its equality cases,
without giving general-modulus monotonicity. The initial residual floor and
one-mode source bounds retain their geometric restrictions; the full-plane
physical nonzero source and logarithmic response remain open.
[Wave 62](WAVE62.md) verifies **634 modules / 431 audits**, with 204 new full
declaration audits. Both faithful targets remain unproved.

**Status correction after Wave 63.** The actual two-axis corrected vector has
a common natural-filtration martingale and exact mixed Hermitian moments; the
off-diagonal increment remains to be normalized and identified. Current
occupation has a conditional mean one-half times outgoing physical density at
positive times. Marked components have simultaneous AE finiteness and literal
geometry, with tail-dependent finite-cylinder Lp and variance limits. The non-
vacuous but radius-tail, sharp-moment and positivity inputs remain necessary:
large-mass periodic source positivity does not give the full-plane log window,
and general old-law comparison is proved only for adjacent, origin and diagonal
pairs. Maximal-jump and scalar-scale estimates do not yet establish commuting
brackets, changing-cutoff corrector estimates or tightness/FCLT.
[Wave 63](WAVE63.md) verifies **642 modules / 439 audits**, including 159 new
full declaration audits. Both faithful targets remain unproved.


**Status correction after Wave 64.** Hermitian cross-block increments are proved
zero in both orientations on the actual joint natural past: the future factor
is centered by the common martingale and the past factor is pull-out from the
adapted middle past. This gives exact two-block covariance coalescing, not a
zero same-block off-diagonal bracket or covariance limit. Two-time diagonal
moments still subtract both physical occupation and current-residue formulas;
the outgoing density is not asserted to be natural-past measurable.

The actual saturated dyadic family is even-covariant, bounded at each scale,
and exhausts each finite signed cylinder exactly. It requires per-odd-seed
almost-sure component finiteness or the corresponding radius tail; it does not
establish that statistical input or the odd-phase/global analytic cutoff laws.
The actual balanced and zero-winding arrow test laws and exact winding column
and row projections are proved, but are not physical conditional fair signs or
a uniqueness/tail theorem. Original old-law order is now additionally proved
when both vertices neighbour the normalized origin, including a genuine
nonadjacent non-origin witness. General nonadjacent covariance remains open.

For `V=A W`, the all-positive-mass skew-range criterion proves positivity and
a rational physical response floor, with the torus conclusion for `A(phi 0)`
rather than the original `phi 0`. A true original-drift skew potential is still
needed. The two-way symmetric-rate theorem transfers both logarithmic response
halves between actual fixed-rate responses and gives
`MainMomentStatement (fullPlaneAnnealedSecondMoment D start)` from precisely
that actual scaled-response gate. This is a conditional reduction, not an
unconditional main theorem or positive-response proof.

Changing-field annealed fourth-jump summability transfers to a single
probability-one quenched event for genuinely varying fields, with expected
normalized maximal squared skeleton jumps tending to zero under the original
cell-moment series. Finite-grid Doob control adds a terminal-second-moment
maximal increment bound. Neither provides continuous-time tightness or
corrector removal. No cell/statistical estimate is hidden in abstractions.

[Wave 64](WAVE64.md) verifies **650 modules / 447 audits**, **579 aggregate
imports**, **177** new declaration audits, and **7,747** permitted axiom
groups. All eight new sources and the aggregate were freshly elaborated; the
641 other baseline modules reused verified cache. No from-empty rebuild is
claimed. There is no demonstrated counterexample to the paper, and both
faithful targets remain unproved.

**Status correction after Wave 65.** The eight
checked mechanisms are now integrated: seed-saturated phase covariance,
actual flat-star sign laws, three-time covariance, `J₁` endpoint transport,
quartic cell error, a period-two source obstruction, nonempty-boundary insertion
reversal and corrected continuous-time maximal control. Their precise remaining
statistics stay separate:

* **Multiplicity:** complement representatives are independent of the selected
  seed, and each signed raw saturated sum is its marked-face cardinality `m`
  times the one-seed summand. Thus normalized-height increments require the
  factor `m⁻¹`. Full two-phase covariance does not generate globally finite
  range or a `FiniteRangeFaceField` argument.
* **Local signs:** a flat star gives singleton actual complementary geometry.
  Periodized physical flips give four correctly equinumerous actual odd-spin
  fibres. Cofinal zero-winding cluster transfer and a conditional balanced form
  hold, but flat-sector positivity, global DKKLM conditioning, nested selected
  signs and radius tails remain pending inputs rather than consequences.
* **Mesh and endpoints:** covariation telescopes exactly on ordered finite
  meshes and at three times, with mixed same-block terms retained. Endpoint
  transport works by the genuine `J₁` metric because time changes fix horizons;
  do not infer conditional density adaptation, second-moment convergence or
  tightness from it.
* **Quartic estimate:** the quartic nonconstant-competitor field bound uses the exact
  two constants rather than an octic weakening. Its scalar and paper-scale
  reductions still need an actual bounded changing field, scale/radius inputs
  and no continuous-time raw-path claim.
* **Bounded obstructions:** the uniform `2 × 2` lift has nonzero original drift
  but zero skew generator, zero reversible source and zero response defect.
  This is not a claim about the full Gibbs state. The initial singleton-wired
  four-torus has separately normalized
  `156/148 = 39/37 < 23/21 = 92/84`, negating arbitrary-boundary original
  insertion order without touching the existing empty-boundary theorem. Both
  are domain-specific modeling caveats, not counterexamples to the paper.
* **Corridors:** right-continuity and terminal dyadic exhaustion give one entire
  corrected-path interval-crossing inequality, including off-grid jumps and
  endpoints. A remaining terminal normalized second moment/meshlessness of
  tightness/raw displacement are not supplied by the corridor.

The root accepts **658 modules / 455 audits**, **587 aggregate imports**, **238**
new declaration audits and **7,977** permitted axiom groups, only the three
usual logical axioms. The new groups number 230; eight declarations use no
axioms. There are **850** artifacts including every baseline sidecar. This is an
incremental 649-cache-plus-nine-fresh checkpoint, not a from-empty build.

The scoped current target is **conditional QIP from precisely transcribed cited
inputs**. Near-proved external results are admissible as conditional inputs after
an exact transcription/applicability audit. The remaining external emphasis is
Ray--Spinka mixing, general Mikhlin, augmented transference, Ransford's
two-constants theorem, Freedman and Whitt, with small native mechanisms
preferred when that is practical. **NguyenQ must not be used as an external
hypothesis:** its arguments are internal adaptation work. The physical source,
cell moments, normalized bracket and corrector/tightness proofs must not be
relabelled external results by this conditional programme. Full unconditioned
`thm:main` and `qip` remain open.

**Status correction after Wave 66.** Eight bounded mechanisms are now integrated
with **666 modules / 463 audits**, **595 aggregate imports** and **206 new
full declaration audits**. They add a genuine fixed-terminal Freedman package,
an explicit Joukowski--Hadamard two-constants theorem, one-copy inverse-
cardinality changing bands, regular-symbol actual-action `L²` transference,
physical terminal second-moment envelopes for the full continuous-time
corridor, sector-restricted flat-star remote independence, literal bounded-
horizon `J₁` corrector removal, and a period-four original-response positive
example.

The mathematical boundary does not move merely from these additions:

* physical current jumps/brackets, the running-max/continuous-time Freedman
  application and Whitt FCLT are still missing;
* square-ice holomorphic continuation, compact bounds and the final rate-one
  return still have to be constructed before the two-constants estimate applies;
* changing-scale covariant fields do not yet give global height reconstruction,
  finite range, changing-cell minimizers or the needed scale-moment series;
* the regular scalar `L²` estimate is not general singular Mikhlin or augmented-
  action CCW;
* the retained unfinished self/cross residue yields an explicit terminal
  envelope, not normalized bracket convergence, modulus or tightness;
* exact conditional independence on the flat-pair sector is not separated-
  region Ray--Spinka coupling or the global DKKLM conditional sign law;
* literal corrector removal begins with an already supplied corrected whole-
  path limit, so it proves neither Brownian convergence nor its bracket/jump
  hypotheses;
* positive original `phi 0` response on one periodic stationary orbit does not
  identify the full-plane Gibbs law or a logarithmic small-mass response gate.

The integrated reports contain **8,183 permitted axiom groups** (7,977
baseline groups plus 206 new groups), only `propext`, `Classical.choice` and
`Quot.sound`. There are **858 artifacts**: 666 `.olean` files and 192 retained
sidecars. Both unconditional faithful targets and the proposed final
`CitedExternalInputs → qip` theorem remain unproved.

**Status correction after Wave 68.** Nine bounded modules and audits are
integrated: **684 modules / 480 audits / 613 aggregate imports**, with **92**
new declarations and no new axiom-free declaration. They provide normalized
finite-cylinder omitted-radius convergence, bounded countable-valued optional
sampling of the actual continuous corrected path, exact adaptive finite exterior
independence, a clopen band-cylinder replacement for the fragile periodic
singleton premise, real coarse/minimizer identification, normalized expected
Morera continuation, coordinatewise Whitt jump control, and a finite raw-natural
Aldous modulus. The final stage reports **8,386 permitted axiom groups** and
**43 axiom-free declarations**, only with the three allowed axioms. Artifacts:
**876**.

The remaining native gaps are explicit:

* finite-cylinder omitted-radius results are not the global `qhtail` or changing
  minimizer/Moser statistics;
* optional sampling is bounded/countable-valued, not arbitrary continuous-time
  stopping, and bounded Aldous modulus is not proof of its source condition or
  tightness;
* finite adaptive independence is not nested-loop all-area agreement/power-law
  mixing, and a clopen band under `IsOpenPosMeasure` is not an intended DKKLM
  open-support proof;
* the coarse/minimizer identification is finite-coordinate, while expected
  scale-uniform normalization, real coarse/minimizer rates, slit estimates and
  the coefficient-one response are not assembled;
* coordinate jump inputs and the Whitt wrapper do not construct the normalized
  natural predictable bracket or tightness.

**Support warning.** The earlier positive-periodic-singleton hypothesis may be
impossible for intended torus-cluster laws and must not be used toward them.
The new clopen finite band cylinder avoids atoms, but actual open support for
DKKLM remains a separate local-specification obligation. Literal `qip`,
conditional QIP and `MainMomentStatement` are all still unproved.

**Status correction after Wave 67.** Nine bounded modules are now integrated
with **675 modules / 471 audits**, **604 aggregate imports** and **115 new
declaration audits**, giving **111 new standard axiom groups** and four
axiom-free declarations. The completed-arrival skeleton has a genuine stopped
bracket/count-lag modulus. Discrete Freedman now controls every finite prefix.
Actual finite cells have a complex normal-equation continuation and exact real-
rate energy fit. The normalized physical diagonal has an expectation-limit
bridge after eliminating current and unfinished residues. Global normalized
edge gradients reconstruct physical heights along arbitrary finite paths.
Raw norm convergence lifts to augmented-action operator limits. Corrected
continuous-time jumps fit Whitt's process-jump input. A positive local cylinder
forces original source positivity at large mass.

The remaining gaps are more specific, not closed:

* the modulus is completed-arrival only; arbitrary continuous-time natural-path
  stopping, unfinished current control and genuine Aldous/J1 tightness remain;
* normalized diagonal terminal expectations are not normalized quenched
  predictable-bracket convergence or off-diagonal covariance control;
* global gradient reconstruction does not give ungradiented value summability,
  finite range, changing-cell minimizers or their moment series;
* norm closure needs raw summable approximants and is not general Mikhlin/CCW
  completed as a theorem;
* finite-cell complex continuation is not yet normalized expected `C_r(z)` or
  real coarse/minimizer identification with the required uniform slit errors;
* the Whitt process-jump condition is established, but normalized predictable
  covariation, tightness and FCLT remain;
* positive-witness original `phi 0` response at large mass is not a full-plane
  Gibbs finite-energy/positive-cylinder theorem or a small-mass response window.

The full verifier reports **8,294 permitted axiom groups** (8,183 baseline plus
111 new) and **43 axiom-free declarations**, only `propext`,
`Classical.choice` and `Quot.sound` in the new groups. There are **867**
artifacts. Literal `qip`, conditional QIP and `MainMomentStatement` remain
open.

**Status correction after Wave 69.** Nine bounded modules and audits are
integrated: **693 modules / 489 audits / 622 aggregate imports**, with **134**
new declarations, no new axiom-free declaration, **8,520 permitted axiom
groups** and **885 artifacts**. Completed-arrival Hermitian and real angle
covariations are now constructed by Doob decomposition with martingale,
predictability, integrability and initialization proofs. Sharp reciprocal
cutoffs strongly approximate on every finite-support input. The continuous
corrected path has a genuine finite-grid stopping time and exact nonterminal raw
lag identity. Literal normalized changing fields have pointwise actual-
minimizer quartic cell bounds. Finite DLR fibre support and the positive `3 × 3`
band cylinder are proved. Nested common-interior splices preserve heights and
colours. A concrete normalized coefficient-one Joukowski estimate and an
explicit finite-mass original-response window are also present.

The principal gaps are sharpened, not removed: continuous natural-time brackets,
raw two-dimensional singular-kernel approximation, Aldous vanishing/tightness,
joint minimizer measurability and integrated scale moments, full-plane DLR/open
support, probabilistic loop coupling/mixing, all outer/slit statistics and the
small-mass logarithmic response remain open. Literal `qip`, conditional QIP and
`MainMomentStatement` are not proved.

**Status correction after Wave 70.** Eight bounded modules and audits are
integrated: **701 modules / 497 audits / 630 aggregate imports**, **99** new
declarations and groups, **8,619 permitted axiom groups**, **43 axiom-free
declarations**, and **893 artifacts**. Actual natural real-time grids now have
Doob angle covariation and conditional same-block increments. Finite-grid
stopped second moments have explicit clock/corrector/drift control with a
constant-corrector zero-lag limit. Adaptive common-pattern coupling preserves
both exact original marginals. A zero-winding six-torus witness charges the
literal band cylinder. Envelope-derived normalized outer bounds, joint
changing-cell minimizer measurability and integrated quartic area estimates,
reversible-resolvent curvature, and two-index reciprocal-sheet approximation
are proved.

These are still fragments. A genuine all-real-time predictable bracket,
mesh-uniform Aldous control and general corrector limit, post-splice first
height marginal and success probability, full-plane open support, pointwise
slit statistics and scale sums, full-minimizer/logarithmic response, and global
raw/phase approximation remain open. Literal `qip`, conditional QIP and
`MainMomentStatement` are not proved.

**Status correction after Wave 71.** Eight bounded modules and audits are
integrated: **709 modules / 505 audits / 638 aggregate imports**, **67** new
declarations/groups, **8,686 permitted axiom groups**, **43 axiom-free
declarations**, and **901 artifacts**. Full-response increments now retain the
minimizer-defect terms exactly along the physical dyadic ladder. Orthogonal
rows define global reciprocal operators and a summable-energy strong limit,
while raw masses provably diverge. Actual sampled cell laws have compact-local
statistical envelopes, and normalized dyadic moments have an explicitly
weighted finite series. Zero-winding clusters have a remote four-sign law and
support propagation. One-step loop success has a certificate-dependent positive
lower bound. Deterministic compensators restrict exactly to real-time grids,
and a proved nonconstant invariant observable supplies another small-lag case.

Missing are defect control or divergence, raw/phase norm limits, native slit and
rectangle-Fubini statistics, unweighted/paper-normalized moment series,
full-plane open support and DLR, first post-splice marginal and unconditional
success probabilities, random continuous brackets, and oscillating-corrector/
mesh-uniform Aldous control. Literal `qip`, conditional QIP and
`MainMomentStatement` are not proved.

**Status correction after Wave 72.** Eight bounded modules and audits are
integrated: **717 modules / 513 audits / 646 aggregate imports**, **48** new
declarations/groups, **8,734 permitted axiom groups**, **43 axiom-free
declarations**, and **909 artifacts**. Minimizer-defect upper bounds and an
explicit full-response floor are proved, but not small-mass logarithmic
asymptotics. Uniform bounded-energy reciprocal-sheet estimates are not
operator-norm/raw/phase convergence. The explicit finite diamond computes a
positive splice probability, and joined-cell Caccioppoli gives a new endpoint
moment bound. Oscillating bounded correctors now have a common-cardinality grid
small-lag estimate; genuine sampled-cell rectangle Fubini removes the old
continuation premise. Remote flat-pair conditioning gives exact quarter sign
masses. Random initial-history separable compensators restrict to real-time
grids under their predictability and martingale hypotheses.

Still open are the physical logarithmic response/unit return, general augmented
transference, native slit and changing-cell scale/Moser estimates, first
post-splice random marginal and global mixing, full-plane DLR/DKKLM/open support,
arbitrary continuous-time random brackets, growing-grid Aldous/tightness, final
FCLT/J1 assembly, and both literal targets. No solved board or count discharges
those obligations.

**Status correction after Wave 73.** Seven accepted `smwva1qxe` modules and one
coordinator-reviewed counterexample are integrated: **725 modules / 521 audits /
654 aggregate imports**, **55 new declarations**, **8,844 log-level permitted
axiom groups**, **43 axiom-free declarations**, and **917 artifacts**. Stopped
correctors have an exact first-bridge budget, adjacent dyadic-cell energies have
a weighted shifted-regret bound, and actual sampled-cell coefficient-one return
no longer assumes rectangle Fubini. The response defect satisfies `λg≤R` and
has a coercive finite-window energy cap. Explicit post-splice centre and exterior
coordinate laws are proved. The joined graph has cutoff localization and an
exact ordinary-Dirichlet/half-power dictionary. Actual real-time-grid real
observations have stopped second-moment control and convergence on their finite
conditional-variation envelope. Finally, separated phased unit blocks prove
the sharp reciprocal cutoffs are not operator-norm Cauchy.

These results do not make that envelope nonzero or continuous, do not remove
the mesh loss without actual future/path independence, and do not prove positive
raw/phase convergence. The retained comparable-defect, pointwise focal-slit,
`hfinite`, graph-source and finite-loop hypotheses remain explicit. Original
full post-splice output laws, physical logarithmic response, native slit and
scale estimates, genuine all-time normalized brackets and tightness, and both
literal `qip` and `MainMomentStatement` remain open. One board direction ended
without a solution; its unfinished raw-bridge portion was not integrated.

**Status correction after Wave 74.** Six accepted `smwvcattz` modules and one
bounded coordinator rescue are integrated: **732 modules / 528 audits / 661
aggregate imports**, **64 new declarations across 128 per-module and integrated
axiom groups**, **8,972 permitted groups**, **43 axiom-free declarations**, and
**924 artifacts**. Actual corrected spatial hitting fibres factor clock lag: the
first-bridge clock budget is exactly `(2δ)²+2δ`, with no cardinal multiplier.
The joined-cell degree is at most `8` times joined mass. Finite-cell coarse
matrices have explicit positive-mass Lipschitz transport. Sheet/raw has a
two-sided isometry and strong convergence on summable bounded-row inputs; this
is not operator-norm convergence. One stationary odd-seed radius tail yields
simultaneous AE finiteness. Bounded grid interpolation is strongly predictable,
cadlag and locally bounded variation.

These do not supply spatial future independence, continuous bracket
normalization, native slit smallness, scale-uniform cell statistics, or tightness.
Walker/drift terms and original full output law still require separate work.
The weak-cluster positivity and original adaptive-splice directions ended
without accepted submissions; the coordinator's unfinished original-good repair
was not integrated. The single-seed DKKLM tail remains an external hypothesis.
Both literal `qip` and `MainMomentStatement` remain unproved.

**Status correction after Wave 75.** Six accepted `smwvex7eo` modules are
integrated: **738 modules / 534 audits / 667 aggregate imports**, **37 new
declarations across 74 per-module and integrated groups**, **9,046 permitted
axiom groups**, **43 axiom-free declarations**, and **930 artifacts**. Discrete
squares are compensated by the actual conditional quadratic variation. The raw
fixed-stratum walker innovation has an explicit second moment. Actual original-
colouring good splices have a fair ±2 centre after normalization. One stationary
DKKLM radius tail yields finite uncapped q-moments for all positive q below the
tail exponent, with no finite value assigned to an infinite radius. Flat-odd
cylinders have positive finite-torus mass and exact quarter sign fibres.
Quenched local whole-path J1 convergence anneals under an explicit strong-
measurability premise.

These inputs do not provide spatial future iid increments, continuous-time
bracket convergence, normalized covariation, joint Poisson family laws, native
focal-slit smallness, scale statistics, infinite-volume positivity, or actual
walker/drift elimination. Literal qip and MainMomentStatement remain unproved.

**Status correction after Wave 76.** Seven accepted `smwvgcanz` modules and one
late independently reviewed m2 artifact are integrated: **746 modules / 542
audits / 675 aggregate imports**, **46 new declarations across 92 per-module and
integrated groups**, **9,138 permitted axiom groups**, **43 axiom-free
declarations**, and **938 artifacts**. The two-step walker artifact was not
submitted before m2 ended and is not counted as an accepted swarm solution.

The finite canonical count now has exact finite pairwise-disjoint natural product
laws. Actual normalized grid observations have both scalar square and mixed-product
compensation. Coordinate evaluation and finite-coordinate annealing are proved
without `hpath`, plus genuine J1 strong measurability only when `U=0` or `T=0`.
Positive-time J1 strong measurability is still missing. Finite-cell
nearest-unit matrix transport is explicit but is not focal-slit smallness or a
unit coarse/physical response. The original adaptive four-pair filter has a fair
two-point centre, not a full output law. One stationary odd-seed DKKLM tail gives
nonnegative weighted finite-family moments and normalized mean bounds; the tail
itself remains external, and no infinite-family moment is asserted. A late
finite-stratum Hermitian walker cross-moment does not supply continuous brackets,
mesh elimination or tightness. Literal `qip`, conditional QIP and
`MainMomentStatement` remain unproved.

**Status correction after Wave 77.** Seven accepted `smwvil6e0` fragments and
one coordinator-reviewed late m1 artifact are integrated: **754 modules / 550
audits / 683 aggregate imports**, **48 new declarations across 96 per-module
and integrated groups**, **9,234 permitted groups**, **43 axiom-free
 declarations**, and **946 artifacts**. The centre/east output was not submitted
before m1 ended and is not an eighth accepted swarm solution.

Actual corrected observation now has a true every-time maximal L² bound,
finite-grid covariation has AE conditional and cumulative Cauchy--Schwarz, and
annealed endpoint convergence holds after retained AE-quenched J1 convergence.
Finite large-left-jump sets are proved but do not solve sample-measurable jump
selection or general `hpath`. Genuinely infinite nonnegative-summable weighted
radius moments and normalized bounds follow from the same retained single-seed
DKKLM tail. The joined-cell successor recurrence retains old energy explicitly,
while the original adaptive centre/east vector is exactly coupled on the named
four-pair good event, not independent or globally known. Realized finite
interval products now hold on clock and every independent quenched law. Physical
logarithmic response, full output/mixing, positive-time J1 measurability, tightness
and both literal targets remain open.

**Status correction after Wave 78.** Seven accepted `smwvjv4at` fragments plus
one late independently reviewed m2 artifact are integrated: **762 modules / 558
audits / 691 aggregate imports**, **68 new declarations**, **9,370 permitted
axiom groups**, **43 axiom-free declarations**, **397 integrated probes**, and
**954 artifacts**. The late right-continuity artifact was not submitted and is
not an eighth accepted swarm solution.

Actual finite-grid step paths are strongly J1-measurable, but the new
full-path result retains its mesh-to-J1 convergence premise. Arrival times,
fixed-window arrival events and nonzero corrected-discontinuity events now
have explicit measurable dictionaries. Corrected real observations have true
right-continuity-in-measure/L2 and deterministic-stopped L2-sup convergence;
neither gives pathwise-uniform/J1 convergence or filtration right-continuity.
The unit-mass coarse quadratic has the genuine potential-minus-raw-residual
derivative. The joined-cell defect recurrence now retains both previous
energies. Hard-clipped terminal products converge and unbounded covariance
follows only under explicit UI or product-square domination, not merely the
older maximal-L2 estimate. The complete interior vector law on the four-pair
good event is projected to its centre/east marginals without coordinate
independence.

No mesh convergence, terminal fourth-moment/UI bound, normalized physical
bracket, tightness, FCLT, full Ray–Spinka mixing, small-mass response window,
general singular Mikhlin theorem, augmented-action CCW completion or final
moment bound is thereby established. Literal `qip`, conditional QIP and
`MainMomentStatement` remain unproved.

**Status correction after Wave 79.** Seven accepted `smwvl006z` fragments are
integrated: **769 modules / 565 audits / 698 aggregate imports**, **53 new
declarations**, **9,476 permitted axiom groups**, **43 axiom-free declarations**,
**450 integrated probes**, and **961 artifacts**. No late artifact was integrated;
the actual-clock finite-arrival direction abandoned without a solution and its
private development draft does not count toward these totals.

Genuine finite-dimensional corrected-vector L2 right-continuity and a two-sided
arbitrary-positive-mass coarse derivative are proved. Joined-cell zero-boundary
Poincare has constant m²/2 and a signed localized moment estimate. Exact rate-two
Poisson fourth moments bound terminal product squares, leaving the uniform paper
scale/UI condition explicit. A one-jump J1 time change does not imply arbitrary
mesh convergence. The original finite-diamond output now has an unconditioned
uniform second-donor law because regular sampled heights share the zero circuit;
its regular sampling fallback is still present and no nested/separated-region
coupling follows. An endpoint-flat concrete Fourier band has explicit second
derivatives and quadratic decay, not a general discrete Mikhlin or CCW bridge.

Positive-time hpath, its model count-fibre/multi-knot/infinite-jump treatment,
terminal scale-uniform fourth moments, natural filtration modification, full
Moser iteration, genuine continuous-to-discrete multiplier transfer and both
literal principal targets remain open. No new external premise is discharged.

**Status correction after Wave 80.** Eight accepted `smwvmflpx` fragments are
integrated: **777 modules / 573 audits / 706 aggregate imports**, **82 new
 declarations**, **9,640 permitted axiom groups**, **43 axiom-free declarations**,
**532 integrated probes**, and **969 artifacts**.

Every CadlagInterval path now admits finite-knot approximants in the genuine J1
topology, and arbitrary multi-knot finite-arrival paths have exact distortion,
joint formation continuity and finite-family strong measurability. Coarse
bilinear/matrix entries admit arbitrary-positive-mass derivatives, while
Hermitian corrected covariance has finite-grid absolute total-variation bounds.
Shifted-power defects provide weighted fixed-cell moment control. Exact fourth
moments for the actual corrected coordinate separate walker, corrector and drift
terms. The concrete endpoint-flat band has a genuine all-p Young operator, and
the finite output centre/east marginals have an explicit product-law counterexample.

None of these supplies global measurable knot selection or full positive-time
hpath. General shrinking-jump J1 approximation is pathwise, but its chosen knots
and values are not selected measurably. Nor do they supply a normalized random
predictable bracket, terminal product UI, full Moser iteration, general discrete
Mikhlin/CCW transfer or principal theorem. The completed 573-audit scope must not
be read as a proof of `qip`, conditional QIP or `MainMomentStatement`.

**Status correction after Wave 81.** Eight accepted `smwvnf4jw` fragments are
integrated: **785 modules / 581 audits / 714 aggregate imports**, **34 new public
 declarations**, **9,706 permitted axiom groups**, **43 axiom-free declarations**,
**566 integrated probes**, and **977 artifacts**.

The literal scaled square-ice path is now **strongly measurable in every bounded
J1 horizon, for every spatial scale and start**, including fallback clocks and
terminal arrivals. This discharges the old positive-time `hpath` obligation;
the separate quenched convergence input remains open. One compiler-artifact
manifest defect was rejected and repaired before integration. An instance-name
collision and a member-private aggregate-import error were also corrected
without changing mathematical statements. Both defective logs are preserved
separately from the new complete replay.

Hermitian positivity, continuous Whitt bracket jumps, endpoint-to-vertex
moment reduction, stopped small-lag control without grid-cardinality loss,
positive-mass reciprocal-rate differentiation, full finite-diamond output laws
and every-input raw `L²` singular convolution are meaningful local advances.
They are not normalized natural bracket convergence, changing-cell statistics,
full Whitt/FCLT/tightness, source positivity, general Moser iteration,
raw-to-phase norm approximation or the actual small-mass physical response.

The finite original first-height law applies only to the prescribed sampled
diamond, not nested or infinite-volume Ray--Spinka mixing. The full physical
response gate and both leading moment bounds **remain open**. Source positivity,
cell-scale statistics and response-logarithm estimates do not follow from a
fixed-cell coarse-ratio derivative. Read [REMAINING_OBLIGATIONS.md](REMAINING_OBLIGATIONS.md)
for precise native work orders and the external-input separation.

**Status correction after Wave 82.** Seven accepted `smwvqqtfn` fragments in
eight source modules are integrated: **793 modules / 588 audits / 722 aggregate
imports**, **74 principal audited declarations**, **9,857 permitted axiom
groups**, **43 axiom-free declarations**, **640 integrated probes**, and **985
artifacts**. The Wiener obstruction direction ended without a solution and
was not credited.

`FiniteGridLenglartStoppedIncrement` has a genuinely random bounded ordered-
stopping-pair inequality with a predictable conditional-square truncation,
actual-grid process and normalized corollaries. `ContinuousCorrectedStoppedFourth`
gives an exact fixed-horizon fourth-moment bound and fourth/square UI on the
explicit bounded countable-valued stopping subtype. These remain bounded
mechanisms: the common predictable bracket, all-real-time optional sampling,
scale-uniform UI, class DL and tightness are open.

`RawWalkFirstExit` proves finite/top characterizations, strict earlier
insideness, threshold attainment and one-unit overshoot in the actual Euclidean
walk geometry, plus realized-count bounded event measurability. A.s. hitting,
an arrival-time optional exit and Brownian escape probabilities remain separate.
`RaySpinkaOriginalSampledHeightMarginal` identifies the complete stitched height
with the second donor, hence the exact unchanged output/first-height PMF;
the joint coupling need not be a product and infinite-volume mixing does not
follow. `SixVertexWindingDictionary` gives the exact even-torus unit-weight
half-row/horizontal-zero-winding dictionary. Balancedness follows separately
by transposition; it is not equated with vertical half filling or a Gibbs limit.

`SingularReciprocalAllWeak11` identifies the radius-1/2 CZ action with the
unconditional raw tsum for all counting-measure L¹ inputs and proves the original
weak-(1,1) bound on that domain. It does not prove a strong L¹ estimate or a
2D/phase/singular-symbol target. `FejerCircle` and `RegularFejerRawApproximation`
add the constructive constant-preserving Fejér mean, exact second derivative
including zero mode, and a genuine smooth periodic one-frequency ℓ¹ error
limit. It cannot be used for the discontinuous sawtooth or the TwoIndex phase
operator without additional carrier-specific work.

Complete member reproduction and full root registration/build/audit were rerun.
The verified reference is [WAVE82.md](WAVE82.md), `BUILD_793.log` and
`verification/run-793.log`; two Fejér linter warnings are disclosed there.
Literal `qip`, conditional QIP and `MainMomentStatement` remain unproved.

**Status correction after Wave 83.** All eight accepted `smwvsfu4z` directions
are integrated: **801 modules / 596 audits / 730 aggregate imports**, **78
principal audited declarations**, **718 integrated probes**, **10,013 permitted
axiom groups**, **43 axiom-free declarations** and **993 artifacts**. The full
combined root build and all registered audits passed. Seven previous directions
are retained byte-for-byte; no contrary strong-endpoint or smooth-axis result is
mistaken for a singular physics theorem.

The new Lenglart family bound retains the grid-value sum and quadratic family
cardinality; it does not become an Aldous theorem. Dyadic ceilings preserve
stopping and countable range and decrease to an arbitrary bounded corrected-
natural time at horizon T+1, but no stopped-path convergence or class DL is
claimed. The finite-family maximum fourth moment has exactly the same fixed-
horizon terminal Poisson/corrector/drift budget without a cardinal factor. It
still needs the refinement to uncountable times and scaled-corrector proof.

Complex actual-grid covariation has conjugate symmetry, AE real nonnegative
diagonals, and normSq no more than twice the diagonal product, including the
zero-scale inverse convention. This is a finite algebraic covariance estimate,
not qbrack/qbrsum or a compensator. Raw first-exit geometry is now indexed
exactly at canonical arrivals on good clocks under a finite-exit hypothesis,
without producing optional time/hitting probability. The one-frequency axis
embedding has exact l¹ mass and Fejér raw/phase operator-norm convergence;
the discontinuous or nonsummable singular-symbol question remains separate.
Horizontal-first zero-winding conditioning is a genuine uniform probability
law, with balanced reverse conditioning exactly normalized by Z6Vn; full-plane
winding/Gibbs limits remain outside its scope.

The exact references are [WAVE83.md](WAVE83.md), `BUILD_801.log` and
`verification/run-801.log`. Primary remaining gaps are still the physical
small-mass response, changing-cell moment/scale laws, normalized predictable
covariation, actual tightness/corrector removal and both faithful targets.


**Status correction after Wave 84.** Seven accepted directions and one
independently reproduced late artifact are integrated: **810 modules / 604
audits / 739 aggregate imports**, **61 principal theorems plus one
deterministic-pair client**, **780 integrated probes**, **10,137 permitted axiom
groups**, **43 axiom-free declarations** and **1,002 artifacts**. The abandoned
optional-sampling direction is not retroactively counted as accepted: late m6
was checked independently by the coordinator instead.

`CorrectedNaturalArbitraryStoppedFourth` gives arbitrary bounded stopping-time
fourth and square moment/UI bounds, with exact T rather than T+1 somewhere its
scope would be wrong. `ContinuousCorrectedNaturalArbitraryOptionalSampling`
adds genuine right-grid strong progressivity and bounded ordered pair
conditional sampling on the raw natural filtration. The latter does not prove
all dynamics, strong predictability or covariation. The true bounded-horizon
maximum identified by countable dyadic refinement retains the exact terminal
fourth budget and actual terminal point; it is not all-time control or tight.

Real diagonal physical occupation now has every sample-path regularity of a
finite-variation càdlàg initial bracket: monotone continuous paths, exact local
variation, explicit energy increments, and identically zero strict-left jump.
Strong predictability and the product-minus-occupation martingale property are
not supplied. The two discrete exit filtrations are proved exactly, but not the
continuous natural stopping arrival.

Response now has quantitative bounded-ratio absolute remainders and
mass-squared summability, retaining the entire nonreversible response and
nonzero trace with no monotonicity claim. Cell recursion now holds with common
nonzero boundary replaced by an explicit doubled left-boundary residual and
coefficient 128; that residual is unbounded and the physical minimizer/source
pair has not been fed. The changing-field Basel tail is quantitative only under
the sharp cell-moment/radius/scaling inputs, not a full statistical delivery.

An audit-only namespace mistake was corrected and its failed log retained at
`verification/run-810-audit-namespace-failed.log`, with immediate
`IntegratedAudit.namespace-failure.log`. The run completes the genuine root gate
at [WAVE84.md](WAVE84.md), `BUILD_810.log` and `verification/run-810.log`; no
principal theorem is promoted to proved by these additions.

**Status correction after Wave 85.** Seven accepted `smwvvqdfe` directions and
one separately reviewed late m2 artifact are integrated in **14 source modules /
8 new audits**, leaving **824 modules / 612 audits / 753 aggregate imports**,
**872 integrated probes**, **10,321 permitted axiom groups** and **1,016
artifacts**. The abandoned covariation direction did not receive a verdict and
is not counted as an eighth accepted direction.

Arbitrary corrected-natural stopping times now give a stopped-process
martingale at deterministic observation times. Realized raw first exits are
optional for an explicit joint clock/choice pre-stopping filtration, not for
the smaller corrected natural filtration. Strict-prefix physical occupation
and an exact completed-arrival square/occupation/current-residue conditional
law are proved; strong natural predictability, the normalized predictable
bracket and its convergence are still missing. A boundary normalization has a
nonconstant residual-deletion obstruction, not a smallness theorem. The new
maximal-jump/annealed tail, finite Z6Vn both-winding bridge and scaled response
windows remain conditional, finite-volume or non-asymptotic in their stated
scopes.

The late artifact's convergence client needed three proof-only annotations
after its original reproducer failed on seven stale hashes. Its independent
current-source/client/audit replay and the complete root gate now pass. The
repair, stale-hash failure and two integration-packaging failures are retained
under `verification/`. Build [`BUILD_824.log`](BUILD_824.log) and audit
[`verification/run-824.log`](verification/run-824.log) are authoritative.
See [WAVE85.md](WAVE85.md) and
[REMAINING_OBLIGATIONS.md](REMAINING_OBLIGATIONS.md). Neither faithful principal
target is thereby proved.

**Status correction after Wave 86.** Seven accepted `smwvxorh0` directions are
integrated in **12 source modules / 7 new audits**, leaving **836 modules / 619
audits / 765 aggregate imports**, **959 integrated probes**, **10,495 permitted
axiom groups** and **1,028 artifacts**. Direction B on current-residue control
abandoned without a submission and contributes no module or acceptance claim.

Random optional observations now have genuine fixed-horizon class-DL families
for arbitrary outer stopping times. Zero-corrector/constant-drift reconstruction
makes a real exit optional for the literal joint corrected natural filtration.
Endpoint-max response estimates strengthen finite-mass remainders, shifted-row
residual control keeps every baseline term, actual six-state both-winding
covariances are computed, and two-stage Tonelli gives quenched maximal-jump
tails under the sharp cell inputs. Prefix reconstruction supplies an AE-equal
natural-adapted occupation version; exact literal adaptation additionally
requires natural null completion. Neither reconstruction nor null completion is
claimed for square ice, so strong natural predictability and a normalized
predictable covariation remain open.

Every accepted reproducer was independently rerun. The canonical cache-assisted
build, all 619 registered audits and 959 integrated probes passed. The complete
report records only `propext`, `Classical.choice` and `Quot.sound`. Authoritative
logs are [`BUILD_836.log`](BUILD_836.log) and
[`verification/run-836.log`](verification/run-836.log). See
[WAVE86.md](WAVE86.md) for exact boundaries and reproduction/source receipts;
sharp statistics, residual smallness, nonzero-corrector reconstruction,
small-mass response, tightness and both faithful targets remain open.

**Status correction after Wave 87.** Seven accepted `smwvyv13q` directions and
one separately reviewed late continuous-occupation artifact are integrated in
**16 source modules / 8 new audits**, leaving **852 modules / 627 audits / 781
aggregate imports**, **1,081 integrated probes**, **10,739 permitted axiom
groups** and **1,044 artifacts**. The abandoned occupation direction is not
counted as an eighth acceptance; the initially rejected residual successor is
not integrated.

The real vector now has arbitrary-range bounded sampling, stopped joint
martingale and joint optional class DL on its literal raw natural filtration,
with the exact factor-four Euclidean fourth-power budget. Continuous maximal
jumps of the accelerated corrected path are exactly indexed by arrivals, with
quenched tail and vanishing consequences. Current/residue integral absolute
control preserves self/cross terms. Finite both-winding conditional reversal
and positive-mass lower response continuity are proved. The translation
obstruction preserves gradient source and bound while making the *majorant*
gap unbounded, not the physical residual. Sharp cutoff raw/phase dictionaries
and cutoff-one sector norm compatibility are proved but no untruncated norm
approximation or general transference follows.

Under explicit prefix reconstruction, genuine supergeometric dilation gives
summable UniformLimit errors. The late artifact then selects a strongly
adapted, almost-surely continuous occupation version AE-indistinguishable from
the literal occupation at all times, with actual uniform convergence of the
dilations. That does not discharge the square-ice reconstruction, natural
strong predictability, product compensation or normalized covariation. Closed,
unmerged TauCeti PR32745 is natively re-elaborated with full attribution and
licence; its missing-document reproduction failure is retained separately.

All accepted reproducers, the independently checked late work, the cache-
assisted root build, all 627 audits and all 1,081 integrated probes passed. The
remaining scans contain only `propext`, `Classical.choice` and `Quot.sound`.
See [WAVE87.md](WAVE87.md), [`BUILD_852.log`](BUILD_852.log) and
[`verification/run-852.log`](verification/run-852.log). Source pins, warning
logs and the UniformLimit adaptation receipt are included. The principal
moment, QIP, physical statistics, nonzero-corrector visibility, small-mass
logarithmic response and normalized bracket remain open.

**Status correction after Wave 88.** Six accepted `smww07g7o` directions and
two separately reviewed late artifacts are integrated in **15 source modules /
8 new audits**, leaving **867 modules / 635 audits / 796 aggregate imports**,
**1,190 integrated probes**, **10,957 permitted axiom-report groups** and
**1,059 artifacts**. Directions C and D were abandoned and are not counted as
accepted solutions; their late modules were independently replayed and are
labelled accordingly. The six accepted directions contribute 54 direct and
integrated probes. Late artifacts C/D add eight and 47, for **109 new direct
and 109 new integrated probes**.

Explicit prefix reconstruction now gives a strongly predictable occupation
version on the literal raw filtration, plus a continuous finite-variation
version with exact interval variation and energy-cap bounds. Neither discharges
reconstruction or proves unconditional predictability. An iterated finite
both-winding conditioning tower, arbitrary-positive-partition weighted response
variation bounds, all-real-horizon Whitt process-jump inputs and actual
fixed-cell residual mean/variance decomposition are also established. Their
finite and conditional scopes do not supply model-level statistics, tightness,
a bracket or small-mass asymptotics.

Late C retains the complete current/residue correction in its fitted
conditional increment; it is not an `O`-alone compensator. Late D gives the
exact cutoff-two sector dictionary and a period-six counterexample to the
cutoff-one universal norm compatibility, with norm squares `6` and `2/3`. Its
private audit contains **47 declarations**, not the 38 initially written in a
provisional handoff. The corrected environment/replay and all 47 permitted-only
reports were checked before root integration.

Every accepted reproducer was independently rerun. The cutoff-two late source,
client, direct and full-root aggregate freshly elaborated in the corrected
overlay. All eight new direct audits and the complete integrated audit passed,
with 1,299 permitted report groups across those two forms. The canonical
cache-assisted build and all 635 registered audits are verified by
[`BUILD_867.log`](BUILD_867.log) and [`verification/run-867.log`](verification/run-867.log).
The source/audit and log hashes are under `verification/`, with the complete
targeted receipt and cutoff-two linter patch retained. Prefix reconstruction,
conditional negligibility, normalized covariation, physical statistics, the
QIP/FCLT/J1 assembly and both faithful principal targets remain open.

**Status correction after Wave 89.** Six accepted `smww1uxum` directions and
two separately reviewed late artifacts are integrated in **16 root modules and
8 audits**, leaving **883 modules / 643 audits / 812 aggregate imports**,
**1,357 integrated probes**, **11,291 permitted axiom-report groups** and
**1,075 artifacts**. Accepted A–F contribute 112 direct and integrated probes.
Late H/G add 28 and 27 respectively. Neither abandoned direction is counted
as accepted.

The new compensated square genuinely is a joint-natural martingale after
subtracting occupation and the complete conditional projection of
current/unfinished correction. This is stronger than a conditional increment
identity but is still not an occupation-only bracket or a negligible-defect
claim. Mixed lower–upper mass weights, Cauchy partial sums and shifted tail
consequence bounds improve finite response control without inferring mass-zero
continuity or logarithmic small-mass rates. The finite cutoff-two control vector
gives an exact three-term energy and joint pair budget. Arbitrary-pair finite
conditional covariance now splits within and between east fibre contributions;
one client is purely between-fibre, preventing accidental product-law narration.

Bounded varying and uniformly bounded positive horizons now carry literal Whitt
path-jump tails, while actual nonconstant arrow behavior and nonzero raw-walk
and corrector contributions are retained. Fixed-cell ordered-pair oscillation
implies strict positivity and sharp zero criteria, with all coefficient-128
source-recursion data retained.

Late H supplies arbitrary-common-boundary Boolean fold moments and normalized
Poincare inequalities with all duplicated bonds present. Late G gives exact
adaptive-summary extension-fibre disintegration with normalized factorization
and a nonempty three-valued diamond client. G's original abandoned file did
not reproduce. Only its invalid `omit [Fintype K] in` command was removed
before independent coordinator replay succeeded; the failure, retained source
patch and late/non-accepted status are explicit. There is no promoted spatial
mixing or global Sobolev/physical Moser conclusion.

Every member reproducer was independently rerun; both late packages were
separately checked. All eight new direct audits, the complete integrated audit
and the full registered gate passed, with 1,524 permitted groups across the new
direct/integrated test forms and 11,291 in the complete report. Authoritative
logs are [`BUILD_883.log`](BUILD_883.log) and
[`verification/run-883.log`](verification/run-883.log), with hashes in
`verification/`. `WAVE89.md` preserves the exact remaining obligations.

**Status correction after Wave 90.** Seven accepted `smww3iqui` directions and
one separately reviewed late optional-sampling artifact are integrated in
**16 new source modules / 8 audits**, leaving **899 modules / 651 audits / 828
aggregate imports**, **1,502 integrated probes**, **11,581 permitted axiom
groups** and **1,091 artifacts**. The accepted directions contribute 128 direct
and integrated probes; late A adds 17. No eighth board acceptance is claimed.

The full-level diagonal conditional law computes its actual fibres and an
arbitrary four-state product formula, without implying spatial independence.
The DCHLRR module proves short-distance averages and a positive-logarithm-to-
regularized-logarithm conversion, preserving a conditional positive-log
hypothesis and zero-winding transport. It separately proves the literal unit-
distance unshifted upper estimate impossible; bounded source normalization must
not be silently taken as discharged. Mixed endpoint tails now include explicit
partial-sum identities and limit-subtracted budgets.

Expected interval jump suprema now have an exact endpoint identity and real
joint/annealed measurability/integrability results, with finite geometric bounds.
A genuine saturation vector on a period-four orbit fills the cutoff-two phase
energy exactly. Dual fold responses have new weighted/source absorption bounds.
The adaptive resampler now has a second stage, full normalized triple point
masses and exact off-fibre zero cases.

The late optional sampler preserves the full current/unfinished defect and
proves bounded countable-range optional sampling plus UI of the whole complete
compensated square, via terminal conditional-expectation representation. It is
not all-real-time UI or a normalized/O-only bracket, and uses only plain fixed-
horizon conditional ranges.

The full root gate passed all 651 registered audits, including all new direct
probes and the integrated 1,502 probes. Only the three permitted axioms occur.
See [`WAVE90.md`](WAVE90.md), [`BUILD_899.log`](BUILD_899.log) and
[`verification/run-899.log`](verification/run-899.log). The initial optional
client-import failure is separately preserved and repaired only in audit
packaging. Analytic DCHLRR, full Gibbs inputs, normalized brackets, changing-cell
statistics, complete Moser/Sobolev, actual J1/FCLT/tightness and both principal
targets remain open.

**Status correction after Wave 91.** Six accepted `smww5e29d` directions and
two independently reproduced late artifacts are integrated: **915 modules /
659 audits / 844 aggregate imports**, **178 new declarations across 356
per-module and integrated axiom groups**, **11,937 permitted axiom groups**,
**43 axiom-free declarations**, **1,680 integrated probes** and **1,107
artifacts**. Directions B and F abandoned without reports and are not counted
as accepted solutions.

Sector saturation under `T₂v=-v` gives two independent actual cutoff-two
norm identities; centred height second moments equal raw moments by genuine
reversal reindexing but preserve `PositiveLogTorusDCHLRRInput` and weak-cluster
premises. Positive-endpoint response partitions give unweighted Cauchy limits,
not mass-zero asymptotics. Boolean-fold refinements prove a vertical-corrected
scalar optimum and an exact full-source/right-boundary dual; neither closes
changing-cell Sobolev/Moser statistics. Two-stage retained-pair marginals and
charged-fibre towers are finite PMF laws, not nested separated-region mixing.

The complete fitted compensated square has arbitrary-range bounded optional
sampling and fixed-horizon L1 UI only under explicit pointwise occupation and
full projected-residue right continuity. No càdlàg modification, predictable
normalized bracket or defect-negligibility theorem is supplied. Sharp separate-
axis bounded suprema have equality clients and summable dyadic majorants, but
no Aldous/tightness/corrector-removal result. Positive-log DCHLRR, Gibbs/DKKLM,
spatial coupling, small-mass logarithmic response and both faithful targets
remain open.

The accepted directions contribute 135 direct and 135 integrated declarations;
late F/B contribute 43 of each. Every accepted submission and both late
artifacts were independently read and replayed. The intermediate D/H build
was temporarily staged away to restore the clean baseline needed by the
endpoint-tail reproducer and was then reintegrated; it is not the final gate.
The authoritative full build and audit are [`BUILD_915.log`](BUILD_915.log) and
[`verification/run-915.log`](verification/run-915.log), with hashes in
`verification/run-915-checkpoint.sha256` and the 24-file source/audit manifest
`verification/wave91-sources-and-audits.sha256`. See [`WAVE91.md`](WAVE91.md)
for the exact statements, source scopes and late-artifact boundaries.

**Status correction after Wave 92.** Seven accepted `smwwintpn` directions and
one independently reproduced and packaging-repaired late artifact are
integrated: **932 modules / 667 audits / 861 aggregate imports**, **275 new
declarations across 550 per-module and integrated axiom groups**, **12,487
permitted axiom groups**, **43 axiom-free declarations**, **1,955 integrated
probes** and **1,124 artifacts**. Direction A received no verdict and is not
counted as an eighth accepted solution.

The actual tiled `D.H` trial has a local/full omission residual decomposition
and explicit dual budget, but its energy-two comparison and half-gate remain
hypotheses rather than changing-cell evidence. Cutoff three has the exact
`82/9` budget and a T₄=−1 saturation characterization, with a nonzero
period-four defect 74/9. Full-source absorbing fields now optimize the exact
nonzero boundary defect; vertical Poincare and top-boundary dictionaries give
independent new finite-cell mechanisms. None supplies changing-cell Moser/
Sobolev statistics, physical minimizers or small-mass response.

The zero-stream focal slit has sharp necessary uniform error 3/8—not a
nonzero-stream/statistical result. Adaptive middle/third exact PMF identities
have an explicit first/middle dependence counterexample, not nested global
mixing. The normalized interval/current-residue common-event limit retains all
actual/envelope summability/integrability hypotheses. A projected-residue right
version transfers the complete square's arbitrary bounded optional law under
common all-time AE continuity plus null visibility, with a precise diagonal
counterexample to treating separate deterministic condExp representatives as
one event. That actual version, bracket negligibility, normalized natural
bracket and tightness remain open.

Late A's stale 25-name package was carefully repaired to include all 30 public
declarations with updated hashes and a complete independent replay; its receipt
path error was also preserved and corrected. It was not retroactively accepted.
Every accepted submission was independently reproduced, and the integrated root
gate passed fully. Authoritative artifacts are [`BUILD_932.log`](BUILD_932.log),
[`verification/run-932.log`](verification/run-932.log), with hashes in
`verification/run-932-checkpoint.sha256` and declaration sources in
`verification/wave92-sources-and-audits.sha256`. See [`WAVE92.md`](WAVE92.md).
Literal `thm:main`, `MainMomentStatement`, conditional QIP and `qip` remain
unproved.

**Status correction after Wave 93.** Six accepted `smwwke57o` bounded
submissions and two independently reviewed late artifacts are integrated:
**945 modules / 675 audits / 874 aggregate imports**, **169 new declarations**
in 169 direct + 169 integrated probes, **2,124 unique integrated probes**,
**12,821 permitted axiom groups**, **45 unique axiom-free declarations**, and
**1,137 artifacts** (945 ordinary OLEans + 192 retained Carleson sidecars).
Directions D (raw spatial exit topology) and E (balanced centred conditional
comparison) abandoned without verdicts and are not counted as accepted
submissions. These measured values correct a preliminary handoff projection
of 948/877/1,140/12,825; actual source, import, artifact and log counting
controls the checkpoint.

The complete common-scale residual retains all omitted-stream and forcing
terms: $4G/s^2+8sd+8R+8(2\lambda)^{-1}N^2$, with necessary $G,N$ decay
conditions rather than supplied changing-cell bounds. The exact nonzero-
stream coarse response retains every mixed block, physical weighted-boundary
source and residual-transformed gap. The finite-orbit singleton signs have
conditional mean 1/6, probabilities 7/12 and 5/12, and unconditional mean 1/8;
that model is not reversal preserving or a full-plane DKKLM law.

The literal physical occupation is strongly predictable under `R,hnull`, and
the diagonal normalized grid still carries its complete correction endpoints.
Product compensation is exactly equivalent to the projected full correction
being a martingale; no actual reconstruction, null completion, common
continuous product bracket or mesh limit follows. Whole-past/future canonical
count independence is a fixed-split clock theorem, not spatial restart.
One-dimensional summable kernels cannot approximate the sawtooth reciprocal
operator in operator norm and remain at distance at least $\pi$; this does
not supply augmented CCW/transference. Late balanced lower comparisons need
both a nonzero density floor and, for an upper bound, the complementary
winding input. Late exit topology does not provide a hitting probability or
tightness.

All thirteen member sources and eight direct audits were staged with
no-overwrite checks. Nine accepted-source modules/six audits provide 85
unique declarations and four late modules/two audits provide 84. All new
probes have full-`@` schemas and permitted axiom reports through the root.
The m5 and m4 consolidated audits had private aggregate imports repacked to
public final imports only. The fresh m3 direct/integrated log files differ
only by the COMMAND audit-file header; their report payloads are identical.

The authoritative artifacts are [`WAVE93.md`](WAVE93.md),
[`BUILD_945.log`](BUILD_945.log) and
[`verification/run-945.log`](verification/run-945.log), the machine count
record `verification/wave93-targeted-pass.json`, hashes in
`verification/run-945-checkpoint.sha256`, and the new 21-file source/audit
manifest `verification/wave93-sources-and-audits.sha256`. The additional
native work-order guide is `ACCELERATION_PLAYBOOK.md`. Actual changing-cell
statistics, physical small-mass logarithms, normalized natural brackets,
conditional Gibbs/sign/radius convergence, corrector maximum and escape law,
Whitt/FCLT/tightness and both literal principal targets remain open.

**Status correction after Wave 94.** Six accepted `smwwnq029` bounded
submissions are integrated, together with two independently reviewed late
artifacts B and C (neither was accepted by the board). The root is now
**960 modules / 683 audits / 889 aggregate imports / 1,152 artifacts**.
Exactly **136 new public declarations** have direct and aggregate probes:
Exactly 272 permitted axiom groups, giving **13,093** total, with **2,260**
unique integrated probes and **45 unique axiom-free declarations** (none new).
The submission baseline is [`WAVE94.md`](WAVE94.md); the machine record is
`verification/wave94-targeted-pass.json`.

The common balanced/zero-winding/density refinement is real, but only gives a
density `p∈[0,1]` and gap-preserving charged/complement limits—not positivity
`p>0`, full convergence or DKKLM/Gibbs identification. Lost single-axis prefix
information has a genuine nonconstant diagonal-arrow counterexample, not a
straw zero observable. Whole raw relative futures now have exact history-
dependent full-path kernel disintegrations on count strata, with zero-count
initial law and an exact first unit spatial jump. Literal sextic fourth-jump
tails have a `k≥2` summable estimate and exact `k=1` harmonic obstruction,
conditional on still-missing native cell/radius statistics. Constant face
fields force zero Dirichlet/primal budgets, requiring a zero-budget comparison;
their common-scale omitted forcing is retained and finite-orbit coarse/tiled
gap is exactly 3. Unit-radius exit has exact quenched probability `1−exp(−2t)`
(and probability one on its full-horizon event), not a large-radius bound.

Important O5 advance: the signed complete unfinished self/cross residue has
conditional mean negative enough to cancel remaining-current occupation. The
joint natural current-residue projection is AE zero at every deterministic
time, so its projections form a martingale, and the squared increment minus a
strongly adapted occupation version has zero conditional mean. With `R,hnull`
this proves an actual occupation-only diagonal compensated square. **This is
not the statement that the physical residual is zero.** It is separate AE
conditional-mean cancellation at each time; common negligible residuals,
cadlag versions, actual `R,hnull`, normalized mixed covariation and the limit
remain open. The genuine Hermitian occupation/product dictionary retains the
mixed self/cross products and completed-holding residual, not erasing them.

Late C required a coordinator mechanical private untop helper and interval
associativity repair; its original preserved source and failed elaboration
log remain distinct. No public statement was weakened. The complete root
build passed 960 modules, but initial aggregate wrapper generation omitted
`#print axioms`; that format error is preserved in
`verification/run-960-audit-generation-failed.log`, corrected, and the whole
683-audit gate passed. All new fields/hidden residual terms remain visible.

The requested presentation now makes QIP primary and `thm:main` its corollary
in the root README. Third-party licences for recycled SquareIce code are all
consolidated into one `SquareIce/THIRD_PARTY_NOTICES.md`, with all seven
original texts preserved verbatim and a special Atlas-use notice kept; seven
redundant original notice files were removed after verification. Principal
QIP, conditional QIP, `thm:main` / `MainMomentStatement`, normalized planar
covariation, full response and tightness remain unproved.


**Status correction after Wave 95.** Six accepted `smwwt6ew5` bounded
submissions are integrated, together with two independently reproduced late
artifacts A and B; neither abandoned direction was counted as accepted. The
complete gate is **974 modules / 691 audits / 903 aggregate imports / 1,166
artifacts**. There are 14 new modules and eight direct audits, with 87 new
unique public declarations checked directly and through the aggregate. The
new direct + aggregate modes add 170 permitted axiom reports (85 distinct
new axiomatic declarations on each side). The totals are **2,347 unique
integrated probes / 13,263 permitted axiom groups / 47 unique axiom-free
declarations**. The 13,193 groups at 969 modules and 13,243 at 972 modules
were successful intermediate checks, not the final count. One preliminary
coordinator arithmetic warning confused report occurrences with unique names
and was corrected from the raw logs; proof status was unaffected.

`QipMainMomentAssembly` proves a faithful conditional corollary: qip's
covariance conjunct and explicit two-sided squared-`paperSpatialScale`
logarithmic bounds yield the exact `MainMomentStatement` for the actual full-
plane moment. It includes a new time-to-Laplace transfer derived from native
underclock, integration and block estimates. It does not prove `qip`, the
covariance, the physical `a_T`/`sbar` identification or any unbounded-product
convergence from weak paths alone. The main moment theorem remains open.

Mixed positive-count Hermitian compensation now identifies completed Doob
density, unfinished self/cross and remaining-current occupation with their
explicit sign cancellation. The actual off-diagonal nonzero-walk client is
nontrivial, but the zero-arrival stratum, all-count projection, joint-natural
martingale, common continuous-time representative and normalized convergence
remain unproved. This adds 17 direct and 17 aggregate probes as a late
independently reviewed artifact, not an accepted board solution.

The native weighted vertex reflection has nine fibres per target, source weight
at most twice the target coordinate weight and factor 36 for the literal
ordered second moment. Its abandoned edge/gradient-energy file is excluded:
seam orientation and weighted edge fibres are still open. It is an adaptation
of `nitromannitol/Percolation-Cluster-Homogenization` at revision
`14d0d209af3261da9a24da0e3f41426c69237885`, Apache-2.0, upstream Lean 4.32.0.
No foreign OLean is used; attribution is in `SquareIce/THIRD_PARTY_NOTICES.md`.

Positive-mass cell moments reach $50N^2s^8$ under the stated strong source and
inverse-mass conditions, but the paper's radius, scale growth and small-$
u$
regime remain inputs. A fixed diagonal beyond-unit exit calculation has exact
skeleton probability 1/2 and realized rate-two-clock lower bound $e^{-2t}t^2$,
without a uniform growing-ball law. The constant half-stream finite-orbit
omitted norm is $2+\sqrt2/2$, hence its finite residual cap is $88+32\sqrt2$;
it supplies no changing-cell or mass-zero response. The positive-mass single-
axis AE prefix reconstruction obstruction leaves joint observations and null
completion open. The finite maximal-winding striped injection gives
$N_{ZW}+2\binom{2m}{m}\le N_{Balanced}$, so $p_k<1$ and explicit positive
complement mass; its lower ratio may nevertheless decay, so no limiting density
or full second-moment comparison follows.

All accepted replays and separate late reviews were independently rerun, and the
whole-root gate was rerun three times for the staged records. The new member
aggregate/candidate compilation was incremental against the pinned cache, not
from empty. Two unused-hypothesis lint warnings in the late fold remain.
Authoritative artifacts are [`WAVE95.md`](WAVE95.md), [`BUILD_974.log`](BUILD_974.log)
and [`verification/run-974.log`](verification/run-974.log), with the machine
record `verification/wave95-targeted-pass.json` and hashes in
`verification/run-974-checkpoint.sha256` and
`verification/wave95-sources-and-audits.sha256`.
Literal `qip`, conditional QIP, `thm:main`, `MainMomentStatement`, physical
small-mass response, normalized covariation, changing-cell statistics and
tightness remain unproved.


**Status correction after Wave 96.** Swarm `smwwvs5tz` ended with six accepted
bounded directions: G/m8 actual positive-mass changing-cell statistics, A/m2
zero-arrival mixed conditional compensation, F/m6 controlled raw/phase
compatibility and a norm counterexample, D/m4 the manuscript transverse-scale
bridge, C/m3 weighted reflected seam energy and E/m5 the vanishing striped
ratio. Two abandoned directions supplied separately reviewed, independently
replayed late artifacts H/m1 terminal covariance and B/m7 initial joint
visibility; they are not board acceptances.

The complete final gate is **990 modules / 699 audits / 919 aggregate imports /
1,182 artifacts**, with **2,473 unique integrated probes / 13,515 permitted
axiom groups / 47 unique axiom-free declarations**. Sixteen new modules and
eight direct audits contribute 126 unique declarations checked directly and
through the aggregate. All new axiom reports use only `propext`,
`Classical.choice` and `Quot.sound`; no new axiom-free declaration was found.
The intermediate complete gate at **988 modules / 698 audits / 917 imports /
1,180 artifacts / 2,463 probes / 13,495 groups** also passed before the
accepted E package was added.

`PaperTransverseScaleBridge` still needs the positive-log DCHLRR input and the
separate `qhcomp` comparison to obtain physical logarithmic scale bounds. The
bounded-covariant cell moment is not the old finite-range statistic. The
zero-arrival mixed proof is stratified, not an all-count martingale; first
joint visibility is not arbitrary-$k$ reconstruction. Terminal covariance needs
an actual terminal-product squared-moment bound, and the old raw-count
majorant diverges at logarithmic normalization. Reflected seam energy has
factor 18 but is not Moser iteration. Four-step raw/phase compatibility is not
universal, as the six-periodic norm counterexample demonstrates. The striped
ratio tends to zero; the full complementary-winding probability has no proved
limit or positive floor.

Authoritative artifacts are [`WAVE96.md`](WAVE96.md), [`BUILD_990.log`](BUILD_990.log)
and [`verification/run-990.log`](verification/run-990.log), with the machine
record `verification/wave96-targeted-pass.json` and hashes in
`verification/run-990-checkpoint.sha256` and
`verification/wave96-sources-and-audits.sha256`. The intermediate logs are
`BUILD_988.log` and `verification/run-988.log`. Compilation was cache-assisted,
not from empty. Literal `qip`, conditional QIP, `thm:main`, physical response,
normalized covariation, changing-cell statistics and tightness remain unproved.


**Status correction after Wave 97.** Swarm `smwx0j8qy` ended with six accepted
bounded directions: H diagonal terminal trace control, C the finite-range/
bounded-covariant scalar moment bridge and nonperiodicity obstruction, D
arbitrary finite actual flat-family sign laws, B all-count pre-stopping mixed
projection, F the summable raw-Wiener obstruction, and E zero-mode-aware finite
spectral comparison. Two abandoned directions supplied separately reviewed and
coordinator-repaired late artifacts: normalized conditional physical-occupation
grid identities and deterministic diagonal arbitrary strict-prefix visibility.
They remain explicitly outside the board's accepted count.

The full gate is **1005 modules / 707 audits / 934 aggregate imports / 1,197
artifacts**, with **2,640 unique integrated probes**, **13,845 permitted axiom
groups**, and **49 axiom-free declarations reported by the run**. There are
fifteen new modules and eight direct audits, contributing 146 accepted and 21
late declarations. Each direct/aggregate set has 165 permitted axiom groups
because `FlatFamilyAt` and `pairFlatSeeds` are axiom-free. No nonstandard axiom,
placeholder or `sorryAx` remains. Compilation was incremental, not from empty.

The trace theorem does not discharge the physical trace budget. The cell
bridge is scalar and has a genuine finite-range counterexample for the physical
east stream, not a changing-process envelope. The sign theorem is restricted to
flat singleton components and finite remote cylinders. Pre-stopping projection
is not a common predictable covariation. Raw summable-kernel approximation is
refuted, not promoted to a phase theorem. Zero-gradient mass correction does
not construct the full-plane spectrum or small-mass response. Strict-prefix
visibility is for the deterministic diagonal zero-corrector model, not a
general physical reconstruction result.

Authoritative artifacts are [`WAVE97.md`](WAVE97.md),
[`BUILD_1005.log`](BUILD_1005.log) and
[`verification/run-1005.log`](verification/run-1005.log), with
`verification/wave97-targeted-pass.json`,
`verification/run-1005-checkpoint.sha256` and
`verification/wave97-sources-and-audits.sha256`. Literal `qip`, conditional QIP,
`thm:main`, physical response, common normalized covariation and tightness
remain unproved. Wave 98 is the next five-wave GitHub checkpoint; it has no
automatic remote-synchronization claim at this stage.


**Status correction after Wave 98.** Swarm `smwx2o2qr` ended with five accepted
bounded directions: H lag-sensitive continuous corridor control, F non-summable
norm approximation outside the summable raw-operator image, D exact marked
radius-one geometry, A polarized terminal covariance, and E periodic augmented
spectral resolution. Abandoned G, B and C have no board submission; useful
artifacts were separately reproduced and, where needed, repaired and audited by
the coordinator. No abandoned result is relabelled accepted.

The full gate is **1018 modules / 715 audits / 947 aggregate imports / 1,210
artifacts**, with **2,928 unique integrated probes**, **14,421 permitted axiom
groups** and **49 axiom-free declarations** (no new ones). Thirteen modules and
eight direct audits contribute 134 accepted declarations and 154 late ones,
288 in total. Every axiom group remains in `propext`, `Classical.choice` or
`Quot.sound`; no new axiom-free declaration or placeholder is present.

The polarized theorem does not supply its moment limits. The periodic spectral
resolution is not the cumulative physical cutoff spectrum. Bounded-covariant
full-field fourth jumps retain mass/source/scale/tail hypotheses. Stopped mixed
covariation remains on completed-arrival/holding filtrations rather than a
common natural covariation. Finite flat-marked positivity does not imply
volume-uniform sector positivity. The explicit three-periodic first-prefix
collision does not rule out every enlarged/null-completed physical observation.

Authoritative artifacts are [`WAVE98.md`](WAVE98.md),
[`BUILD_1018.log`](BUILD_1018.log) and
[`verification/run-1018.log`](verification/run-1018.log), with
`verification/wave98-targeted-pass.json`,
`verification/run-1018-checkpoint.sha256` and
`verification/wave98-sources-and-audits.sha256`. Compilation is incremental,
not from empty. Literal `qip`, conditional QIP, `thm:main`, physical small-mass
response, common normalized covariation and tightness remain unproved. The
integrated Wave 98 commit and its subsequent synchronization receipt were
verified remotely by fresh fetches.


**Status correction after Wave 99.** Seven bounded directions were accepted;
the cumulative nonperiodic cutoff package was independently reviewed as a
late artifact, not a board acceptance. The full gate has **1034 modules, 723
registered audits and 963 aggregate imports**. Exact scopes, all 145 new public
declarations and gate metrics are in [WAVE99.md](WAVE99.md) and
`verification/wave99-targeted-pass.json`.

The cumulative field still requires cross-band orthogonality, large-radius
increment control and corrected-mass comparison. Physical occupation,
moment-residual, scale/radius/tail, common covariation and tightness inputs
remain open. Enriched reconstruction uses extra visible marks and does not
refute the old collision for the original observation. The exact $\pi$ coset
distance excludes the old raw-summable closure route only; neither it nor the
controlled phase defect supplies a singular phase representation. These
remaining interfaces, rather than declaration counts, determine the next
native work.


**Current verified conditional O1-plus-Wave-100 integration.** The complete
coordinator gate passed `BUILD_1056.log` and `verification/run-1056.log`:
**1,056 modules / 734 audits / 985 aggregate imports / 1,248 artifacts**,
**3,390 unique probes / 15,329 permitted axiom groups / 57 axiom-free
declarations**. There are 22 new modules, 11 direct audits and 317 public
declarations: 78 in four accepted Wave 100 packages, 102 in three accepted
O1 packages, and 137 in four separately coordinator-reviewed late artifacts.
The late artifacts are not board acceptances. The machine-derived full
breakdown and hashes are in `verification/o1-targeted-pass.json`,
`verification/o1-sources-and-audits.sha256` and
`verification/run-1056-checkpoint.sha256`.

Accepted O1: `BalancedPlaneE1` transports one supplied diagonal balanced limit
with its isometries into a stationary law and covariance/height dictionary;
`CumulativeNormalizedGeneration` proves finite-support cumulative generation
and common-AE original-height reconstruction; `ExternalBoundaryNesting`
constructs actual signed agreement circuits and proves nesting-dependent
same-scale sign alternation. Accepted Wave 100: reciprocal-mass summability
for a bounded source, finite-grid stopped fourth-increment control, an ordered
completed-arrival residual martingale, and corrector/state-marked two-prefix
reconstruction. These do not prove small-mass asymptotics, Aldous tightness,
the joint-natural covariation or old-filtration visibility.

Late reviewed: `ActualFullPlaneComponentStatistics` supplies actual
count/energy measurability and moments conditional on named crossing/radius
interfaces; `ComponentNormalizedProtectiveTail` supplies protective-failure
and dyadic remainder consequences; `ComponentConditionalOrthogonality` proves
the varying physical-component Rademacher calculation;
`CompatibleSquareIceGeometry`, `CompatibleSquareIceSignCovariance` and their
client assemble one-model geometry and conditional covariance. The abandoned
`PinnedSelectedSignLaw*` independent marked-seed model is excluded: it
misassigns duplicate marks of one physical component. The unfinished
`ComponentConditionalOrthogonalityClient` from `.ultramath/smwx77oxv/m6/` is
also excluded after native elaboration found parity/translate/subtype errors.

O1 remains open. Literal `E3PhysicalComponentSignInput`,
`DKKLMFullPlaneInterface`, `ActualRadiusCircuitInterface` and
`ActualSameScaleCrossingInterface` are not instantiated from the cited full
plane proofs. Those clauses, actual radius/crossing statistics, `qadd`,
`qhtail`, corrected mass/`qhcomp`, and one simultaneous actual-model assembly
remain required. The literal `qip`, conditional QIP and
`thm:main`/`MainMomentStatement` remain unproved. The proposed ChatGPT/O2
handout was cancelled by the user and is not a pending synchronization item.

Synchronization: the exact integration commit
`751c8585776d1514d87fc4eedeeb7f9ea8cf9811` was pushed normally to the
connected repository. A fresh `main` fetch returned that same OID. This
readback covers the verified integration and receipts above, not a completed
O1 proof or principal theorem.


**Verified native O1 follow-up integration.** The complete coordinator gate
passed `BUILD_1076.log` and `verification/run-1076.log` in 886 seconds:
**1,076 modules / 744 registered audits / 1,005 aggregate imports / 1,268
artifacts**, with **3,546 unique integrated probes**, **15,641 permitted axiom
groups** and **57 axiom-free declarations** (no new ones). Ten independently
replayed and accepted packages added 20 modules, 10 direct audits and 156
public declarations. All are board acceptances with bounded mathematical
scopes. Machine records are in `verification/o1-followup-pass.json`; source
and log hashes are in `o1-followup-sources-and-audits.sha256` and
`run-1076-checkpoint.sha256`.

The first six directions, from `smwx9lfml`, prove translated/modal
orthogonality and finite spectral additivity; exact physical-component
unsigned covariance and a common one-E1 model package; grouped selected-field
same-scale moments on the genuine varying component partitions; actual
crossing-arm increment summability for $\beta>10$; positive-circuit
measurability and bounded-radius transport; and literal qhtail $L^2$
generation. They do not instantiate the E3/DKKLM or E5 hypotheses and do not
prove the full `qadd` inequality, the physical beta parameter, or principal
QIP/moment claims.

The four follow-ups, from `smwxamiep`, prove the grouped
`componentMoment = rootedShellEnergy` dictionary using a physical/root
quotient equivalence and complete multiplicity cancellation. The exact scale
dictionary is native band $j+2$ \leftrightarrow source $S_{j+1}$. Together with E3/E5 and the
explicit initial envelopes $1$ and $18$, this gives nonnegative original
cumulative second moments bounded by $(325+C_p)(1+\log_2(2^N))$, not an
arbitrary spectral-variance identification. `CumulativeQhtailCorrectedMass`
proves the corresponding original height second-moment Parseval identity and
$|V-H|\le K+2T+4Z$, retaining its tail/atom and the separate mass equation.
`CumulativePhysicalCovarianceRange` proves physical-component separation and
the exact finite-period zero-atom formula. `ActualProtectiveCircuitOrientation`
adds both source orientations and the inner-circuit bound without falsely
equating their probabilities through arrow reversal; reversal preserves
`evenSpin`. Its NestedTent client also shows the quiet event is a strict subset
of `ShellConstantAt`.

**Not closed by these packages:** arbitrary bands/all $2p$ and the full
logarithmic `qadd` energy bound; the genuine large-period/nonperiodic Cesàro
and spectral-gradient inputs for `qhcomp`; the base-plus-tail covariance and
phase identification; faithful pinned E3 instantiation; local protective
phase reconstruction and its conditional power tail; simultaneous discharge
on the intended full-plane law; and `qip`, conditional QIP and
`thm:main`/`MainMomentStatement`. The level-$0$ finite-period zero atom is
positive for a nonzero observable and is not deleted. The remaining next-wave
directions are the general band moments, large-box zero-atom control, full
`qhcomp` and pinned E3; they are not declared solved by this gate.

A rejected 1068-stage integrated audit spelling wrapper lacked 17
`SquareIce.` prefixes. The failure was retained and corrected only in probe
names; the rebuilt complete registry above passed. Independent root imports
were fully qualified for `ActualNormalizedSourceEnergyClient`. No principle of
proof weakening, empty carrier, Gaussian substitution, foreign OLean, unknown
axiom or cancelled ChatGPT/O2 guide was introduced.

Synchronization: ordinary push of exact integration commit
`68445787ad016e6b8b909f3daed722065e20a218` to the connected repository succeeded.
A subsequent fresh fetch of `main` returned the identical OID. This readback
covers the verified O1 package and receipts, not completed O1, conditional QIP
or either principal target. No forced history rewrite or O2/ChatGPT guide was
published.
