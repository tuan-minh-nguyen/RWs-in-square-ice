# Full-plane environment/path joint law

## Result

`FullPlaneFiniteJoint.lean` proves the measurability needed for a genuine annealed joint law on the **actual** full-plane square-ice walk. It does not put the discrete σ-algebra on `Environment`; all measurability uses the existing arrow-cylinder measurable space.

The main declarations are:

* `nextChoiceJointKernel_apply`: the environment-parametrized one-step kernel evaluates exactly to `FullPlaneWalk.nextChoiceKernel`.
* `finiteSkeletonKernel_apply`: for every `ω`, `start`, and `k`, the measurable finite-prefix kernel equals `(skeletonLaw ω start).map (frestrictLe k)`. The proof follows `Kernel.partialTraj` recursively and uses the actual initial outgoing rates.
* `measurable_skeletonLaw`: `ω ↦ skeletonLaw ω start` is measurable into the space of measures on `ℕ → Choice`. Finite cylinders use the preceding identity; complements use the quenched probability instance; countable disjoint unions use measurable sums.
* `skeletonKernel`: a Markov kernel `Kernel Environment (ℕ → Choice)` whose value is definitionally `skeletonLaw ω start`.
* `annealedSkeletonLaw D start := D.π ⊗ₘ skeletonKernel start`: a probability measure on `Environment × (ℕ → Choice)` for any supplied `D : StationaryModel`.
* `fst_annealedSkeletonLaw` and `snd_annealedSkeletonLaw`: the environment and path marginals.
* `lintegral_annealedSkeletonLaw`: Tonelli for every measurable `ℝ≥0∞` observable, with inner integration against the original quenched `skeletonLaw`.

## Exact input and remaining omissions

The only model input is an existing `D : InfiniteVolume.StationaryModel` (together with a chosen lattice starting point). Its stationary probability measure `D.π` is used; the construction itself does not invoke the stationarity field. No extra measurability, ellipticity, moment, or Gibbs-law hypothesis is introduced.

This result does **not** prove annealed increment stationarity, asymptotic moments, a Green–Kubo derivative, torus-limit uniqueness, or `thm:main`. It constructs the joint environment/path law and its marginal/Tonelli identities only.

## Rebuild and audit

From this directory (`.ultramath/smwq5xng9/m6`):

```bash
export LEAN_PATH="../../../.lake/build/lib/lean:$LEAN_PATH"
lean FullPlaneFiniteJoint.lean
```

The local-root import is `SquareIce.Probability.FullPlaneWalk`. The command completed successfully under Lean 4.33.1. A separate placeholder scan

```bash
rg -n '\b(sorry|admit|axiom)\b' FullPlaneFiniteJoint.lean
```

returned no matches. The `#print axioms` checks at the end of the file reported exactly `[propext, Classical.choice, Quot.sound]` for all five audited declarations. Raw output is in `audit.out`; the only diagnostics are style-linter suggestions, not errors or proof placeholders.
