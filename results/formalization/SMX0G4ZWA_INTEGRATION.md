# `smx0g4zwa`: bounded model, cell, response and process fragments

## Scope and proof status

Eight independently reviewed packages from this board are integrated after the
conditional common-limit checkpoint, whose published predecessor was
`7c46935e0a0270e93c5c1ca82f977d143dc85456` (`smx0emypp`). The board's
`solved` status concerns eight bounded exact targets, not the paper. `qip`,
`MainMomentStatement` and `thm:main` remain unproved, as do the actual
coherent change-of-cell statistics, physical small-mass response, normalized
path convergence and the pivotal realizations feeding them.

The canonical integration adds **nine library modules and eight registered
audits**, covering **122 distinct declarations**. Every declaration has a full-
`@` signature with `pp.fullNames`, `pp.universes` and `pp.explicit` as well as an
individual axiom report. The chosen toolchain remains Lean 4.33.1/compiler
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.

The nine modules are:

- `SquareIce/Components/RestrictedGoodSeedsDLR.lean`;
- `SquareIce/TorusLimit/Bridge/CommonRestrictedSignClient.lean`;
- `SquareIce/TorusLimit/MaxEntropyMixtureRigidity.lean`;
- `SquareIce/Components/CumulativeSameField.lean`;
- `SquareIce/InfiniteVolume/NativeCelmass2DyadicResponse.lean`;
- `SquareIce/Analysis/ResponseDefectSkewDecomposition.lean`;
- `SquareIce/Analysis/DirectSkewSpectralObstruction.lean`;
- `SquareIce/Probability/PhysicalStoppedIncrementModulus.lean`;
- `SquareIce/Probability/CorrectedNaturalRealCovariation.lean`.

All bare member imports were canonicalized before installation. The last file
name uses `NativeCelmass2DyadicResponse` for the package locally called
`M7Celmass2DyadicResponse`; the named mathematical declarations and their
scopes are unchanged. No previously discarded singular `LocalFiber` proof,
probability-one winding shortcut, unproved from-scratch probability measure or
weighted-$R$-norm shortcut was imported. The registered audits are the eight
matching `*Audit.lean` files immediately before `IntegratedAudit.lean`.

## 1. Restricted finite-cylinder DLR and marked signs

`RestrictedGoodSeedsDLR.lean` derives the corrected `CoherentE3Input` using,
for every tested finite mark family `s`, native flip invariance only on
`D.pi.restrict {omega | GoodSeeds s omega}`. This is subprobability-flip
invariance, not the old every-environment strengthening and not an artificial
normalization of the restriction. The fixed words act on duplicate marked
components and correlated selected geometry. Actual and fair observables both
vanish outside `GoodSeeds s`; finite-word integration supplies the actual=fair
integrals and fair-side integrability, followed by extension to any selected-
geometry event.

The common client `commonLimit_simultaneous_marked_sign_law_of_goodSeeds_
native_flips` applies this constructor on exactly
`(commonLimitCertificate H U).balancedPlaneLimit.model`. Its conclusions are
one simultaneous AE finiteness event and every finite marked sign-vector law
under the existing `simultaneous_fullPlane_marked_sign_law` interface. It uses
actual `CrossingArmTails`, the corresponding radius interface and every
restricted-flip premise; those are not produced by common-law weak
convergence. Complete parent/external geometry, restricted DLR itself,
changing-cell statistics and QIP are outside the accepted result.

## 2. Fixed-cutoff omitted tails and cumulative fixed-phase normalization

At `beta >= 26`, the fourth-moment rate obeys
`q4 = 2^((18-beta)/8) <= 1/2`. Consequently `r*s^2 <= 2^N` implies both the
literal N2 input inequality and the N4 condition `r*s^2 <= q4^(-N)` at the same
supplied `N`. `NativeCelmass2DyadicResponse.lean` proves the resulting joint
N2/N4 budgets on a supplied finite-range dictionary and on the canonical
native finite dyadic phase/AE field, with unit datum and exact two-origin
transport factors retained. These fixed-$N$ statements do not claim that the
existing least-common-cutoff mechanism was previously impossible.

The square-cell `hU4` and both omitted-stream estimates then instantiate the
existing reduced common-scale response comparison at common
`mass/side/square-cell` normalization. The literal `hceliso` remains a
premise. The direct mass-plus-full-omitted-stream residual budget on the
canonical augmented carrier likewise retains its exact direct cell-gradient
statistic `hG`, radius/crossing input and native `hfinite`. The 40 and 160 N2
constants and the appropriate N4 budget factors are preserved; no law or
simplified dictionary is substituted.

`CumulativeSameField.lean` proves component-multiplicity invariance under
reflection and oriented transposition from image component bijections, then
lifts inverse-multiplicity summands with exact signs and phase-anchor shifts.
Seed saturation absorbs the latter; finite cumulative sums consequently have
each same-field covariance. Reflection kills the `pp` and `qq`
off-diagonals, transposition identifies their diagonal entries, and height
reversal kills the mixed blocks. For the original cumulative raw field and
the actual one-copy normalized phase field, existing defect/positivity and
zero-trial facts therefore give nonnegative defect, positive flux coefficient,
`nu <= inverseFlux` and equality with `fixedBandCelisoDiagonal`, with no extra
four-observable orbit. This is a finite-cutoff fixed-phase statement conditional
on common `hfinite` and the actual three symmetries, not the changing-scale
`celiso` theorem and not smallness of the defect or flux ratio.

## 3. Exact defect/response transport and a spectral obstruction

For a dissipative/skew pair, let `x=(H-A)^(-1)V`, `y=H^(-1)V` and `d=x-y`. The
resolvent equations give `Hd=Ax`, so the mixed skew term vanishes:
`re <Ax,H^(-1)Ad> = re <d,Ad> = 0`. The new operator identities are therefore

$$s=g+t,\qquad q=a-s+t,$$

where `s=dualSkewEnergy`, `g=responseMinimizerDefect >= 0`,
`t=hMinusEnergy(A d) >= 0`, `a=hMinusEnergy V` and `q=resolventQuadratic`.
It follows that `0 <= g <= s`, not that `s` satisfies any three-halves bound.
A second proof is made for actual `massiveResponse=2q`, `fullMassiveResponse`
at augmented mass `2*lambda`, and every solution of the literal stream equation
by the existing uniqueness result. The source remains actual `driftXi`, with
`F_h,xi=-2Phi_xi` supplied by the already proved stream dictionary. No weighted
resolvent norm transport is used.

`DirectSkewSpectralObstruction.lean` separately provides an answered negative
control. In an **abstract scalar spectral countermodel** with `v_n=2^-n` and
`lambda_N=v_N`, primitive/minimizer/source weights yield summable energies
`a_N` and `s_N` with `(N+1)/2 <= a_N <= N+2`,
`log(lambda_N^-1)=N log2`, and `2^N/8 <= s_N`. The critical shell itself equals
`2^N/8`. Hence for each real `C`, eventually `C*a_N*sqrt(a_N)<s_N`: generic
reversible logarithmic energy windows cannot imply a uniform three-halves source
bound. This is not a `DissipativeSkewPair`, a square-ice law or a refutation of
the intended physical estimate. It isolates the necessity of genuine physical
source/cell cancellation beyond stand-alone spectral comparisons.

## 4. Stopped increments and corrected-natural real covariation

`PhysicalStoppedIncrementModulus.lean` lifts exact mixed-product and stopped-
increment second-moment identities from countable-range to arbitrary bounded
ordered stopping times, on both a coordinate corrected natural filtration and
the full joint natural filtration. The proof uses existing genuinely corrected
optional sampling and fourth-moment controls, not clock-only optional stopping
or independent spatial choices. Vector square integrability is projected from
the actual fourth-moment dominant, and the complex norm expansion gives
`E|Y-Z|^2 = E|Y|^2 - E|Z|^2`. The final identity retains the entire
`jointNaturalCurrentResidueProjection` in
`E[(A_tau+Q_tau)-(A_sigma+Q_sigma)]`, with predictable occupation,
right-continuity and a supplied `ProjectedResidueRightVersion` explicit.
There is no normalized residue-smallness, Aldous, tightness, FCLT or QIP claim.

For `CorrectedNaturalRealCovariation.lean`, fixed-time Hermitian occupation is
the raw integral of the real conditional occupation density, meaning the
`a^(-2)` normalization is applied once to its symmetrized real part. Under
prefix reconstruction `R`, null visibility `hnull` and pointwise imaginary-
zero corrected coordinates `hreal`, the resulting bracket is integrable,
strongly predictable, every-fibre continuous and locally BV, and zero initially.
The product of the actual normalized real coordinates minus that bracket is a
continuous-time joint-natural martingale. `hreal` genuinely excludes the
imaginary-product obstruction; it is not silently removed.

The `e1+e2` square has its explicit summed covariation, and polarization
recovers the off-diagonal entry without assuming it zero or reasoning from
independent signs. The AE limits `t,t,2t` for the two axes and diagonal sum
therefore imply the existing Whitt `CorrectedBracketConvergence` in all four
entries, with zero mixed entries by exact subtraction. No plane/accelerated-
path identification, those three limits themselves, summable bracket-rate,
tightness/FCLT or qip closure is asserted.

## 5. Finite entropy/cylinder mechanism, not external uniqueness

`MaxEntropyMixtureRigidity.lean` proves -xlogx entropy concavity, strict finite
interior-mixture gain, probability-mixture compatibility with `boxLaw` and
stationarity, and closure of the actual `IsMaxEntropyColoringLaw` interface
under mixtures. It also translates arbitrary finite cylinders into a proper
positive box, computes their laws by stationarity, and identifies a stationary
`ProbabilityMeasure ProperColoring` by all its existing positive-box marginals.
Distinct maximal laws therefore give a strict finite-box entropy gain.

This does not establish `MaxEntropyColoringUniquenessInput`: a fixed gain may
vanish per area, and entropy concavity does not show all ergodic components of a
maximal law are maximal. Entropy-rate affinity, an appropriate decomposition,
Gibbs-extremality/Sheffield--CPST and the integer-height-to-colouring bridge
remain outside this proof. The common theorem variables `H`, `U` and
PositiveLogTorusDCHLRRInput wherever used still denote precisely the three
explicit sourced premises described in `SMX0EMYPP_INTEGRATION.md`; none is
inhabited or proved by these packages.

## Review and canonical verification

Each of the eight member reproductions was rerun by the coordinator, and all
122 declarations were checked at their actual types before integration. The
source API comparisons checked the native finite words/integrability, duplicate
marked components, fixed cutoff and phase anchors, fourth-moment hreal needs,
N2/N4 scale inequalities, response sign/mass conventions, actual correctors,
filtrations and polarization. Alternative proof fragments and abstract or finite
obstructions are not promoted to physical statistics.

The following final registry is authoritative for full-root integration,
regardless of board labels and individual reproduction success.

The completed canonical check verified **1,559 local Lean source files** and
**969 registered audits**, reporting **25,468 permitted
nonempty axiom groups** and **371 axiom-free reports**. All 122 new reports
are nonempty and use only `propext`, `Classical.choice` and `Quot.sound`.
No Lean warning or error was reported. Nine new library modules and the umbrella
were elaborated; 1,549 modules used the verified cache. The dependency-aware
build took 27 seconds and the serial registry took 2,334 seconds, for **2,361
seconds in total**. This was cache-assisted, not from empty.

The frozen input digest before and afterward was
`64e28c04fe9c90e5c8ad71ec5b03499f32e8f5a8b72c303534ecd3b6dfb9ee81`.
The exact records are `BUILD_1559_dependency_aware.log`,
`verification/run-1559.log`, `verification/final-1559-gate.json`, and
`verification/source-1559-scan.txt`. Their build and registry SHA-256 values are
`99c3d3affea016ab825eeafd2838e73dc794bf4b7fa9265ae5f662c0f278599f` and
`24c5be3b6fac33c4d3604739c15e022deb6ceea319d51f7ae9a373f18e64d1a6`,
respectively. One whitespace-only trailing blank line was removed from
`MaxEntropyMixtureRigidityAudit.lean` for the publication staging check. Its
replayed output was byte-identical to the completed `MaxEntropyMixtureRigidityAudit.log`,
so no declaration or proof changed. These counters are measured logs, not
declarations of paper completion.

Frozen source/configuration/audit hashes were compared before and after the
registry. These checks are cache-assisted and not from-empty rebuilds. They
verify kernel elaboration, declaration coverage and logical-assumption hygiene
for the bounded code; they do not measure mathematical completion or enlarge
any theorem's scope.

## Explicit nonclaims and next obligations

No integrated declaration proves the three named external inputs, simultaneous
parent/external/crossing/radius/DLR realization, changing-scale
`celiso/celshort/celwide/celall/celmass2`, unconditional direct-gradient hG,
physical `dualSkewEnergy <= C*a^(3/2)` or
`SmallMassMassiveResponseLogBounds`, R/hnull/hreal on the intended process,
the three actual AE bracket limits, full Whitt covariation/tightness/FCLT/J1,
terminal covariance/UI, `qip`, `MainMomentStatement` or `thm:main`.

Combining fixed-cutoff formulas, abstract identifications and a common model
does not remove the changing-cell/statistical inputs. Subsequent work should
use the precise remaining gaps, not an anticipated package count as a
completion percentage.
