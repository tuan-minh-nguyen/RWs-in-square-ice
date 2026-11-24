# Wave 62: natural martingale, fixed-time occupation and J1 law

The complete **634-module / 431-audit** checkpoint integrates all eight
independently reviewed directions of `smwu03fyw`. There are **9 new source
modules**, **8 independent audit files**, and **204 new declaration audits**.
The aggregate has **563 imports**; the four-torus main module imports its row
certificate, so a separate aggregate import for that certificate is unnecessary.
Board `solved` is not completion of `thm:main` or `qip`.

The root build freshly elaborated all nine modules and the complete aggregate,
using the verified cache for eligible old modules. Every one of the 431 registered
audits passed and all 634 local Lean source files were scanned, without warnings
or errors. The log contains **7,411** axiom reports, all confined to propext,
Classical.choice and Quot.sound. This is an incremental cache-assisted checkpoint,
not a from-empty rebuild. No remote synchronization was performed.

## Corrected process and deterministic physical occupation

`Probability/ContinuousCorrectedNaturalMartingale.lean` proves the genuine
natural-path martingale for the literal realized continuous corrected process
under `independentQuenchedLaw ω start`. The raw-innovation and negated-age
conditional identities cancel exactly. It treats zero time through `N₀ = ⊥`,
uses the ordered tower rule, and supplies adaptability and all integrability
separately. It does not claim separate natural measurability of the residue,
age or count. The result is coordinatewise for each axis and bounded observable;
there is no common two-axis filtration, normalized bracket, tightness or FCLT.

`Probability/DeterministicTimePhysicalOccupation.lean` defines the literal
physical Lebesgue occupation up to deterministic `s` and the literal remaining
current-jump occupation. On good strata the latter is quenched overshoot times
physical density. It proves the explicit completed-bracket/centered-defect/age
formula, all-fibre fixed-occupation measurability, interval nonnegativity,
integrability of both terms, and `O_first = O_s + U_s` a.e. The integrated
second moment is now exactly `E|X_s|² = E O_s + E U_s + E ρ_s`, where
`ρ_s` is the original unfinished self/cross residue. The current occupation is
kept nonnegative; neither it nor the residue is discarded. No normalized
conditional bracket or two-time predictability assertion is supplied.

## Brownian topology and cutoff statistics

`Probability/QuenchedJ1BoundedLaw.lean` proves evaluation-generated continuous-
map Borel measurability on compact horizons. It shows AE measurability of the
literal Brownian J1 path, constructs an exact measurable modification, and
identifies the all-time product law with bounded continuous and J1 Borel laws.
These laws are model independent. Continuous-path restriction is globally
continuous on its native source, and continuous mapping in distribution follows
for already continuous-path-valued convergence. No arbitrary product-trajectory
continuity fallback, global cadlag restriction continuity, square-ice tightness
or weak convergence is introduced.

`Probability/TiledCorrectorQjumpChangingFieldStatistics.lean` places `G n` in
the actual level-`n` corrected fourth-jump process and both scalar cell moments.
A constant family recovers Wave 61 definitionally. It proves the changing-field
majorant, summability/total bounds, the uniform-family `50*r²*sCell⁸` estimate
and `800*m*Cscale` specialization, plus exact `paperSpatialScale sbar (2^n)`
rewriting. Construction of the actual cutoff family, its uniform face bound,
scale comparisons and summable scale series remain explicit hypotheses. No
cross-field continuity or Moser/DKKLM/DCHLRR claim is made.

`Components/FullPlaneActualSignExhaustion.lean` proves nested radius cutoffs,
eventual stabilization on every finite `GoodCylinder`, AE cylinder/projective-sign
and energy convergence, and unconditional ENNReal monotone energy convergence.
Every real `Lp`, second-moment or variance limit retains the explicit
`MemLp cylinderDominant p` hypothesis on the sum of absolute zero-on-infinite
potentials (`p=2` for variance). Infinite components remain zero. This is not
an unconditional physical moment/tail estimate or DKKLM/DCHLRR input.

## Finite probability and reversible response

* `TorusLimit/BoundaryInsertionOuterMomentFourTorusAllPairsCertificate.lean`
  and `...AllPairs.lean` prove the complete original old-law classification for
  all **256 ordered pairs** on the actual four-torus. Sixteen ordinary kernel
  certificates check the exact filtered data sums/cardinalities. Actual signed-
  height equivalences retain the old `990` and separate wired normalizations.
  Equality is exactly the diagonal or non-origin adjacency (all four
  orientations), and every other distinct pair is strict. Empty origin sectors
  are handled by Lean's `0/0` rule and strict positivity of the old average,
  not by inventing nonempty laws or cross-multiplying vacuously. This is not a
  general-modulus, profile-limit or scale-uniform statement.
* `TorusLimit/WiredPivotalResidualFloor.lean` proves the actual flat-odd
  environment lies in every initial residual on positive even empty-boundary
  tori. Hence the initial residual occupies at least one over the environment
  cardinality, including after normalization. It constrains an overly small
  initial optimal ratio but does not supply scale-uniform decay. Comparing the
  optimum with any key-independent packing gives full inserted-weight
  subtraction, with positivity witnessed by an actual member. Nonempty
  multi-candidate packings remain geometric inputs.
* `Analysis/ReversibleSourceSpectralFloor.lean` expands the dual-skew energy
  at the literal reversible-minimizer field `A Hλ⁻¹V` with physical Fourier
  weights (not those of `V`). One source mode gives a quantitative lower floor,
  strict energy/physical response consequences, and the exact cubic-mass
  `(‖S‖+3)²‖V‖²` response window. Lifted finite-volume and `D.phi i`
  specializations preserve the sole nonzero-mode premise. No nonzero source
  mode is supplied for the full-plane paper law, and no logarithmic asymptotic
  is supplied.

## Remaining obligations

The finite four-torus classification does not solve the general outer-law
comparison. New wave fragments do not construct the actual changing cutoff
family or uniform scale law, discharge the dominant-potential moment gate,
establish DKKLM/DCHLRR geometry or tails, extend the finite pivotal obstruction
to multi-candidate scale control, or prove a nonzero full-plane physical source
mode and logarithmic response. Normalized multi-axis brackets and exact self/
cross residue analysis, corrector removal, tightness/FCLT, and the faithful
`qip` and `thm:main` propositions remain open.

## Evidence

[BUILD_634.log](BUILD_634.log) builds all **634** local modules.
[verification/run-634.log](verification/run-634.log) verifies all **431**
registered audits and scans **634** local Lean source files. All seven thousand
four hundred eleven axiom reports use only propext, Classical.choice and
Quot.sound. The eight new audit files independently cover all 204 declarations.
Integrity records:
[verification/wave62-sources-and-audits.sha256](verification/wave62-sources-and-audits.sha256)
and [verification/run-634-checkpoint.sha256](verification/run-634-checkpoint.sha256).
Immutable public proof-body reviews, licences and mechanism limits are recorded
in [QIP_PUBLIC_SOURCES.md](QIP_PUBLIC_SOURCES.md).
