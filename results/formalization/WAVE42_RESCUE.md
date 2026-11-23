# Coordinated rescue from `smwruv7zj` (after the 468-source integration)

This is a **review record**, not an extra swarm verdict and not a proof of
`thm:main` or `qip`.

`smwruv7zj` closed with one accepted direction (m3/d6) and seven abandoned
directions. Abandoned does not mean rejected: three of those members left
complete compiled products and audits on disk. They were read against the
actual project/paper definitions and independently reproduced by the
coordinator under Lean 4.33.1. Their integration is classified as
**coordinator-reviewed rescue**, not as a board acceptance and not as evidence
that the abandoned directions' ultimate targets were reached. The separate
`smwrvm1b4` run had no registered directions and no submitted solution; it
provides no mathematical evidence for or against DKKLM.

## 1. Actual finite-p scalar corrector bound (m4, rescued)

`SquareIce/InfiniteVolume/SecondFamilyActualFiniteP.lean` uses the real
raw `A_i/(mu+Lambda)` kernels of `SquareIce/Analysis/SecondFamilyRawLp.lean`,
raw strong type and the existing untruncated phase-action transference. The
reflected lattice dictionary is explicit, with scale one and zero translation.
For every supplied `StationaryModel`, NNReal finite p>1, and mu>0, both actual
`streamCorrectorOne/Two D p μ` continuous operators satisfy

  norm u <= (8 * sqrt(pi)) * (sqrt μ)^(-1),

as do their application forms. This is not a finite-cutoff or raw-only
conclusion. Genuine real and imaginary output maps use `Complex.reCLM` and
`imCLM` through `compLpL`; a.e. pointwise forms are proved, not claimed to be
scalar algebraic notation. `norm_reCLM_le` and `norm_imCLM_le` bound the
postcompositions by one, so no new mass factor enters.

The paper-range operator exports use an explicit `Fact (1 <= (p : ENNReal))`
instance from `1 < p : NNReal`, hence genuinely finite p. This addresses the
literal scalar `eq:mul2` on the phase-correctors, distinct from the remaining
mass-uniform phase-gradient `eq:mul1` endpoint.

Independent `REPRODUCE.sh` rebuilt the required new raw/transference sources
before the product, independently imported the product and audited **33**
signatures/axiom closures. Only `propext`, `Classical.choice`, `Quot.sound`
were present; proof-token scans passed. Log:
`.scratch/rescue-smwruv7zj-m4.log`.

## 2. Volume follows from second capped-radius moments (m1, rescued)

`SquareIce/TorusLimit/RootedComponentVolumeFromRadius.lean` contains the
reverse geometric direction to the previously integrated volume-to-radius
bound, at the correct (quadratic) moment order:

  ncard C <= (2*ceil(dualRadius - 1)_+ + 1)^2,

for the actual rooted component at an odd seed, and hence the real bound
`(2*dualRadius+1)^2`. Radius-truncated component volumes increase to the
existing componentVolume (which deliberately remains zero on infinite
components), and ENNReal monotone convergence reduces expected volume to a
uniform bound M on the capped-radius second moments: the conclusion is at most
`ofReal (6*M+3)`. The cap applies to the top-valued radius, including infinite
components, and is taken before toReal. Actual positive wired zero-winding
finite-volume dyadic and explicit-cut-arm-sum specializations connect to
`WiredRadiusArmMoment`.

It does **not** establish that uniform M, an arm exponent, infinite-volume
component finiteness, or a Gibbs law. It is a conditional geometric/integration
reduction, not a second proof of the previous component tail M/(N+1).

Independent `reproduce.sh` rebuilt the dependency and product and its separate
audit checked **16** exports with permitted axioms only and no forbidden
constructs. Log: `.scratch/rescue-smwruv7zj-m1.log`.

## 3. Actual tiled-corrector Dynkin and fixed-horizon fourth jumps (m8, rescued)

`SquareIce/Probability/ActualTiledCorrectorDynkin.lean` constructs the actual
environment-marginal tiled cell trial as a `BoundedObservable`. Its history
conditional increment has mean zero, position drift `drift/2` and corrector
drift `complexEnvironmentGenerator(u)/2`; these result jointly in
`(drift + generator u)/2`. The generated-path identity expresses position plus
corrector minus accumulated drift as the sum of exact centered innovations.
The independent Poisson rate-two factor is deliberately added later, not
inside the skeleton kernel.

Its actual real two-component tiled vector, supplied by two full datum P and
Q, is not radially truncated. It is bounded by B_P+B_Q using the known tiled
potential joint bound. Consequently the quenched corrector fourth-jump
estimate is `32*(B_P+B_Q)^4*timeCut t`, and the actual corrected `X+u`
fourth-jump energy has fixed-horizon bound

  16*timeCut t + 256*(B_P+B_Q)^4*timeCut t,

with the previously proved coefficient-eight reduction to the Poisson count.
This is genuine cell-corrector information, unlike an arbitrary radial-band
family; however it is not yet literal qequ, a registered continuous-time
martingale, the four-dimensional paper corrector family, or normalized
`qjump` decay at the paper scales.

Independent `REPRODUCE.sh` fresh-rebuilt the bounded-jump overlay, product and
separate import, with **21** permitted axiom reports and clean scans. Log:
`.scratch/rescue-smwruv7zj-m8.log`. An initial invocation reported permission
denied because the retained script lacked execute permission; invoking that
same script explicitly with `bash` succeeded. No product source was changed.

## 4. Accepted one-step bracket (m3)

`SquareIce/Probability/TiledCorrectorPredictableBracket.lean` is the one result
with an actual accepted verdict in `smwruv7zj`. Its forward/backward corrected
jumps are F_i(x) and -F_i(x-e_i). Its second moment under the literal
outgoing choice weights currentRate/2, multiplied by the Poisson rate two, is
exactly the current-rate weighted sum of squared full minimizing-field values.
The ice-rule expression and its value as symmetric vertex energy minus half
the signed backward divergence are proved pointwise and then integrated over
the actual joint stationary/offset law. Paper `qbrack` signs are retained.

The independent audit checked **12** declarations, permitted axioms only.
This remains a one-step identity without residual d/g estimate, time
integration, martingale limit or full convergence claim.

## Public Lean implementations inspected

No proof imports were made from another toolchain and no package was changed.

* [fpvandoorn/carleson at f7487cc](https://github.com/fpvandoorn/carleson/tree/f7487cc9da4d1e73f009dc0280cd5b958f3e2c78),
  Apache 2.0: relevant source interface inspected in the m4 background,
  including `Carleson/Defs.lean` and metric/CZ material. The actual m4 product
  uses Mathlib's genuine `compLpL` real/imaginary mechanism and the root's
  untruncated phase transfer, not a raw finite-support semantic replacement.
* [anthropics/formal-math at 795efb8](https://github.com/anthropics/formal-math/tree/795efb86f191735c5481675763537cfb4ff37e55/percolation),
  Apache 2.0, Lean 4.32: `Percolation/Literature/GMFiniteSize.lean`,
  `.../LatticeModels/ProdBernoulliClusterLocality.lean`,
  `.../SetClusterExploration.lean`, and
  `Percolation/Continuity/AdditiveGluing/BystanderCluster.lean` were read for
  finite-size/cluster locality/exploration mechanisms. They are not a proof of
  the actual square-ice arm rate and are not imported.
* [RemyDegenne/brownian-motion at 8fd8dc5](https://github.com/RemyDegenne/brownian-motion/tree/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f),
  Apache 2.0: `BrownianMotion/Martingale.lean` and filtration/martingale
  adaptation were inspected for the Dynkin route. Its source was not compiled
  under the active toolchain and was not used as an axiom or replacement for
  the square-ice skeleton transition proof.

Four source/audit pairs were copied byte-identically into the root after
these reviews. Their root DAG imports and global audit registrations follow
completion of the 468-source/273-audit checkpoint; the intended next global
inventory is **472 sources and 277 audits**, to be asserted only after its
full build/audit completes. The still-unproved mass-uniform mul1, DKKLM/Gibbs
arm input, second outermost scale loss, qequ residual, actual scaled qjump,
qcov, brackets/path-space assembly and two-sided thm:main remain open.
