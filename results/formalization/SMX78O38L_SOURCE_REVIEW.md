# SMX78O38L — Ray–Spinka source-dependency review

## Scope and verification status

The two requested source reviews were independently read and accepted as
**reviews only**. Both members used `moonshotai/kimi-k3.1-pro` at maximum
reasoning effort. No member edited Lean sources or ran a build; no build was
required by this source-review task. No coupling, probability, covariance, cell
recursion, QIP or main-theorem result was accepted by either verdict.

The reviewed mathematical source is
`83a5527b5eef55e0e086d33ca8c03e7d7acaba29`. Evidence-only successor
`03925a5176996c69a99e064b1b7ee6c3989c8345` has no diff under `SquareIce/`,
`SquareIce.lean`, or `paper/`. Its completed gate covers 2,205 modules and
1,359 registered audits, with only `propext`, `Classical.choice` and
`Quot.sound`; see [SMX75C2I1_FULL_VERIFICATION.md](SMX75C2I1_FULL_VERIFICATION.md).

The accepted reviews are preserved byte-identically:

* [RS_SOURCE_DEPENDENCY_ROUTE_M1.md](RS_SOURCE_DEPENDENCY_ROUTE_M1.md),
  SHA-256 `068374085e17d12fbce629ddb621bb557240083f26bfb92db261d1cc92b24210`;
* [RS_SOURCE_DEPENDENCY_ROUTE_M2.md](RS_SOURCE_DEPENDENCY_ROUTE_M2.md),
  SHA-256 `99e8cecd328a0c6b4feee82cc5b080f9eee4861295a334127ffa3a4876dd0d57`.

## Established dependency conclusions

1. Ray–Spinka Definition 2.1/Theorem 3.1 can be cited for a finite per-vertex
   local-mixing power and retained-exterior/whole-second independence. Neither
   their statements nor the probability part of Section 4.2 gives the
   manuscript's one whole-region event. Proposition 2.2 pays the region
   cardinality in its total-variation union bound. That weakening is not a
   proof of `celcoupl` or `celmix`.
2. Proposition 4.1 and Corollaries 4.2–4.3 remain admissible cited inputs when
   their exact domain, boundary and loop-index hypotheses are instantiated.
   Their RSW/FKG internals need not be reconstructed at the current milestone.
3. `survivingUniformLaw` is the uniform law conditioned on fixed-depth trace
   survival, not the unconditioned law in Corollary 4.3. The native
   `hgood`/`hprotected` premises therefore do not follow by quotation. The
   return/sign disintegration must be restaged on the source's stopped law, or
   an exact weighted law bridge must be proved.
4. `ReturnDyadicGate` is a separate protected scale/enclosure statistic.
   Corollary 4.3 finds a first loop contained in the test box and does not
   guarantee enclosure of the observation region.
5. Absolute FKG domination in the native common-zero client is quantified over
   every surviving first height for one fixed second height. The static
   ordered PMF proves domination only on the coupled support. The actual
   adaptive ordered joint law must carry this support through the recursion.
6. The manuscript's second large-domain resampling is an internal conditional
   kernel construction, distinct from Ray–Spinka Step 3. It gives two
   larger-domain marginals, retained-exterior/whole-second independence and a
   single factor-two whole-region bound. The existing `WholeInteriorLimit`,
   proper-limit identification, arrow-support and whole-failure Hölder
   transports then apply after the finite power and finite-law identifications
   are supplied.
7. For the fair canonical matrix, `t²=s⁻¹` and `d≥0` make
   `normalizedMeanCellErrorBound` equal to `d/2`; the inverse-flux error is
   zero. This is checked elementary algebra, not yet a new Lean declaration
   closing the canonical-mean task. The contiguous-grid phase imbalance,
   separated-cell covariance, changed-cutoff errors and good-event probability
   remain substantive work.
8. The actual triadic client still needs `hAfine` and cellwise `herror`.
   `celwide.variance` still needs the fixed-ratio two-circuit logarithmic lower
   bound. These are separate workstreams after their actual inputs, not
   consequences of Ray–Spinka coupling.

## Dependency-respecting development order

* Construct the source-simple adaptive selector and stopped-history law, with
  the adaptive absolute ordered kernel on coupled support.
* Resolve the unconditioned stopped-law sign/return estimate and the protected
  whole-box gate, then assemble the finite power.
* Implement the second large-domain resample and feed the existing limiting
  and covariance clients; do not add another quantitative-coupling premise.
* Close the actual canonical mean/coarse-matrix/good-event statistics, then
  instantiate the existing `celdec` client and complete `celshort`.
* Independently prove the fixed-ratio spectral lower bound and complete the
  wide comparison; only then assemble `celall` and `qrate` through the existing
  deterministic ladder.

All of those mathematical objectives, and `qip`, `MainMomentStatement` and
`thm:main`, remain open. O4 was not resumed.
