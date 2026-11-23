# Finite Ray–Spinka extension fibers and successful-region coupling

## Result and precise scope

`RaySpinkaFinite.lean` is a Lean 4.33.1 formalization of a **finite,
conditional part** of the Ray–Spinka coupling, not of local mixing, Bernoullicity,
the square-ice infinite-volume identification, or `thm:main`.

For arbitrary finite proper-3-coloring models with frozen boundary values, it
constructs:

* `Coloring M`, the subtype of proper colorings satisfying all the frozen
  values;
* `restrict ι`, restriction to a labeled finite common region;
* `Extension M ι f`, the subtype of boundary-compatible extensions of the
  interior pattern `f`; and
* `JointlyFeasible M N ι κ`, patterns for which both extension types are
  explicitly nonempty. Uniform PMFs are formed only after these nonemptiness
  data are available.

The main proved results are:

1. **Exact finite enumeration law.**
   `FiniteColoringModel.uniform_fiber_outerMeasure` computes the probability
   of a restriction pattern under the uniform boundary-compatible law as
   `card (Extension M ι f) / card (Coloring M)`. This is the finite
   domain-Markov denominator/numerator algebra with no black-box Gibbs input.
2. **Exact conditional marginals.**
   `conditionalCouplingAt_fst` and `conditionalCouplingAt_snd` identify the two
   marginals of independent uniform extension sampling as the uniform
   extension-fiber laws. `conditionalCoupling_fst` and
   `conditionalCoupling_snd` do the same for an arbitrary PMF `ν` of jointly
   feasible patterns, giving the explicitly defined left/right conditional
   mixtures.
3. **Exact common-region agreement.**
   `mem_support_conditionalCouplingAt` and
   `mem_support_conditionalCoupling` prove pointwise equality on every labeled
   common vertex for every pair in the support.
   `conditionalCouplingAt_disagreement_eq_zero` and
   `conditionalCoupling_disagreement_eq_zero` give zero PMF outer measure to
   the disagreement event. For these finite discrete laws this is zero
   probability of disagreement.
4. **The actual finite square-lattice `μ_D^{ij}` configuration space.**
   `internalBoundary` contains exactly the vertices of `D` with an east,
   north, west or south neighbor outside `D`. `squareLatticeModel` freezes
   the parity-dependent colors `i,j` there. `alternatingSquareLatticeColoring`
   proves nonemptiness for all distinct `i,j`, without imposing simple
   connectedness merely to define the model. `squareLatticeUniformLaw` is its
   normalized uniform PMF, and `squareLatticeUniformLaw_apply` records its
   exact cardinality normalization.
5. **Square-ice distinction.**
   The general extension theorem is about proper colorings, not an invented
   generic square-ice mixing theorem. The final corollary
   `environment_normalizedHeight_proper_on_squareLattice` uses the existing
   normalized-height/proper-coloring theorem for a genuine square-ice
   environment. No additional independent color shift, Gibbs-limit law or
   equality of the square-ice and Ray–Spinka laws is assumed.

The two finite graphs and the common region may have different types. The maps
`ι : K → V` and `κ : K → W` preserve all relevant boundary/circuit information
through the extension predicates; agreement is proved for every `k : K`, hence
simultaneously on an entire box when `K` enumerates that box.

## Relation to the literature and to Nguyen's E6 step

Publication: G. Ray and Y. Spinka, *Proper 3-colorings of `Z^2` are Bernoulli*,
Ergodic Theory and Dynamical Systems 43 (2023), no. 6, 2002–2027,
DOI [10.1017/etds.2021.160](https://doi.org/10.1017/etds.2021.160).
The detailed statement and equation text checked here is the public manuscript
[arXiv:2004.00028v1](https://arxiv.org/abs/2004.00028); the publisher metadata
confirms the journal record above. The publisher PDF endpoint returned its
article HTML page in this environment, so no separate publisher-PDF text diff
is claimed.

* **Proposition 2.2** obtains a unique limiting locally mixing measure from a
  locally mixing family. Neither weak convergence nor uniqueness is proved in
  this module.
* **Theorem 3.1** asserts a power-law local-mixing rate for finite simply
  connected parity-boundary models. This module defines those finite models
  and their uniform laws but does not assert a rate.
* **Section 4.2, Step 3**: after a successful exploration, identical
  conditional boundary data allow the inner colorings to be sampled from a
  common law. `conditionalCoupling` is an exact finite replacement for this
  algebra: choose a common feasible pattern using `ν`, then sample the two
  sides uniformly and independently from its extension fibers.
* **(4.7)** is the loop-depth/failure probability estimate and **(4.8)** is
  the scale sandwich used to obtain a uniform success chance. No analogues of
  these estimates, FKG domination, level-loop existence or circuit tails are
  hidden in the finite construction.

For `main.tex` around lines 1485–1510, the agreement event can encode all of
`Q_r`. The missing quantitative estimate is the probability of reaching such a
common feasible pattern, together with the actual explored-pattern law `ν`.
The module does **not** infer `celcoupl` or `celmix` from zero disagreement on
an event whose probability has not been estimated.

## Explicitly remaining inputs

1. The domain-Markov exploration producing the correct `ν`, including its
   exterior/circuit boundary data and the initial exterior independence.
2. Absolute-height FKG, nested-loop geometry and the probabilistic estimates
   behind Section 4.2 (4.7)–(4.8), hence a lower bound on the success event.
3. Reconstruction of the desired unconditional boundary measures from their
   conditional extension mixtures, and the independence property in the full
   Ray–Spinka coupling. The marginal formulas here concern the explicitly
   defined conditional mixtures only.
4. Proposition 2.2/Theorem 3.1 passage to the infinite-volume measure and the
   identification with the independently color-shifted square-ice height law.
5. The final two-region covariance/Hölder step leading to `celmix`.

## Verification

Run `./verify.sh`. It compiles the substantive source and then runs
`RaySpinkaFiniteAudit.lean`, which prints axioms for all central declarations.
The checked source has no `sorry`, `admit`, custom `axiom`, `unsafe`,
`native_decide` or `sorryAx`. Every audited declaration depends only on
`propext`, `Classical.choice`, and `Quot.sound`.

The source imports the integrated `SquareIce.HeightColoring`; no coordinator
owned root file or other member's work is modified here.
