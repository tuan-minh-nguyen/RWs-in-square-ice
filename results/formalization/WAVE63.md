# Wave 63: joint natural paths, predictable occupation and real tail moments

The complete **642-module / 439-audit** checkpoint integrates all eight
independently reviewed directions of `smwu4zn5y`. There are **8 new source
modules**, **8 audits**, **571 aggregate imports**, and **159 new declaration
audits**. Complete verification reports **7,570** permitted axiom groups. The
board's solved status is not a proof of the faithful `qip` or `thm:main`.

All eight new sources and the aggregate were freshly elaborated; eligible
baseline modules reused the verified cache. Every registered audit and the full
source placeholder/unsafe scan passed with no warnings or errors. Only propext,
Classical.choice and Quot.sound occur in audited declarations. This is an
incremental cache-assisted checkpoint, not a from-empty-cache rebuild and not
a synchronized GitHub checkpoint.

## Joint natural filtration and predictable bracket mechanics

`Probability/JointCorrectedNaturalMartingale.lean` first constructs the full
two-axis corrected past path, then its genuine natural filtration. It proves
pre-stopping inclusions, the age/raw-innovation cancellation and first-arrival
optional sampling on that larger past. Both coordinate processes and the actual
`EuclideanSpace ℂ Axis` vector are martingales on one joint filtration, with no
independence premise or post-hoc enlargement. Fixed-time/increment `L²`
integrability and Hermitian-product integrability are proved. The mixed moment
identity is exact:
`E[V_t(i) conj(V_t(j)) | N_s] = V_s(i)conj(V_s(j)) +
 E[D(s,t)(i)conj(D(s,t)(j)) | N_s]`.
The off-diagonal `0/1` increment is **not** asserted to vanish or to be a
predictable physical covariance bracket. Tightness/FCLT corrector-removal and
planar Gaussian uniqueness remain open.

`Probability/DeterministicTimePredictableOccupation.lean` proves, for positive
`s`, the conditional pre-stopping identity
`E[U_s | realTimePreStoppingMeasurableSpace s] = (1/2)*physicalJumpDensity`.
The conditional experiment is supplied on every fixed stratum: the true residual
product kernel for positive count, and the separate bottom-past initial residual
law at count zero. Global pre-stopping measurability and both integrability
requirements are checked. The second-moment bridge is exactly
`E|X_s|² = E O_s + (1/2)E density + E unfinishedSecondMomentResidue`.
The pathwise overshoot fluctuation remains nonzero in general. No `s=0`
conditional theorem, completed natural filtration, two-time normalized bracket,
corrector removal or tightness is asserted.

`Probability/NormalizedMaximalSquaredJump.lean` bounds the square of the literal
finite maximal corrected skeleton jump by fourth-jump energy (including empty
counts), proves true `L¹` integrability, and obtains the expected normalized
maximum bound by Cauchy--Schwarz. A fixed tiled-cell dyadic `qpaperNormalization`
limit follows from existing summability. This is an exact post-`qjump` mechanism
on one canonical law, not maximal full-cadlag-path control, changing-cell
corrector removal, or tightness.

## Component geometry and moment control

`Components/FullPlaneActualGeometry.lean` uses seed injectivity into the
countable lattice to obtain a single AE event where **every marked** component
is finite. It constructs literal `Geometry` from the actual component potentials
and fills, proves planar support, exact finite-cylinder restriction and the
signed-field identity, and gives even-translation gauge/fill/radius laws. It
never assumes the refuted all-environment `ActualBandData`. Conditional fair
signs remain auxiliary projective signs, not a Gibbs/DKKLM construction: marked
seeds only, with unmarked components, physical sign marginals, nesting and tails
left open.

`Components/ActualCylinderRadiusMoments.lean` derives actual `MemLp` bounds for
every natural `0 < p < β` from per-seed polynomial radius tails at `L ≥ 64`.
Capped absolute-potential estimates use literal zero-on-infinite and radius
bounds; dyadic `C+64^β` correction and monotone convergence complete the gate.
Finite cylinder dominants and projections inherit the moment, giving real
crossover energy and exact projective-sign variance limits when `β > 2`.
The radius tail remains a hypothesis. The endpoint `p = β`, uniform control on
infinitely many components, and physical DKKLM/DCHLRR inputs are not proved.

`Probability/TiledCorrectorPaperScaleSummability.lean` proves the exact physical
ratio identity, extracts a uniform amplitude comparison from the paper's
ratio-to-one input, and derives the scalar qjump series from radius decay with
`A=k+3`, `k≥2` and `c(n+1) ≤ sCell²`. Application to the actual changing-field
error preserves the `16*m*K*Cscale` bound and the sharp cell-moment hypotheses.
It does **not** construct a nonzero cutoff field, establish those moments,
prove the DKKLM/DCHLRR inputs, or solve bounded-covariant realization.

## Source positivity and original old-law comparisons

`Analysis/ReversibleSourceLargeMassFloor.lean` gives the exact finite-range skew
physical drift. On an actual positive-mass `3 × 3` band it evaluates to one, so
the uniform periodic physical `phi 0` is nonzero. Quantitative symmetric
resolvent errors yield an explicit large-mass threshold, exact `λ⁴` response
floor and a literal nonzero Fourier mode, eaten by the existing spectral
response theorem. This is strictly a uniform finite-torus large-mass result:
possibly lambda-dependent frequency, no full-plane small-mass period/log
response, no DKKLM transport, and no `thm:main`/`qip`.

`TorusLimit/BoundaryInsertionOuterMomentGeneralZeroAdjacent.lean` proves the
original old-law comparison in **every** modulus for torusGraph adjacency,
origin and diagonal pairs, without nonemptiness premises on the main order
inequality. Nonempty adjacent sectors have exact mean one. Equality for
adjacent faces is exactly new-sector nonemptiness (when old is nonempty), and
empty new sectors are strictly smaller if old is nonempty. Positive origin
wiring is empty because normalized height is zero. This advances the original
normalization honestly but does **not** prove the nonadjacent, non-origin
covariance/order or the inverse-tilt normalization comparison.

## Remaining obligations

The nonadjacent/non-origin original old-law order, full-plane Gibbs and
conditional-sign/tail statistics, actual band/cutoff-field and gradient moments,
small-mass/full-plane response, normalized joint covariation and tightness/
corrector removal remain open. Finite-cylinder moment mechanisms do not prove
infinite-family control. Maximal-jump and scalar-series estimates are not alone
an FCLT. Both faithful targets remain unproved, and there is no demonstrated
error in the paper at this checkpoint.

## Evidence

[BUILD_642.log](BUILD_642.log) builds all **642** local modules.
[verification/run-642.log](verification/run-642.log) verifies **439** audits and
scans **642** local Lean source files, with **7,570** permitted axiom groups.
Integrity records:
[verification/wave63-sources-and-audits.sha256](verification/wave63-sources-and-audits.sha256)
and [verification/run-642-checkpoint.sha256](verification/run-642-checkpoint.sha256).
All eight accepted source/audit pairs are byte-preserved. Immutable public proof-body
reviews, raw file hashes, toolchains, licences and mechanism limits are retained
in [QIP_PUBLIC_SOURCES.md](QIP_PUBLIC_SOURCES.md). No remote synchronization was
performed.
