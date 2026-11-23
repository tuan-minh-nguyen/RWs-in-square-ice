# Handoff: finite Holley comparison for zero-winding torus heights

## Result

`TorusHeightHolley.lean` is a new, self-contained 187-line member module. It
uses the existing exact equivalence between zero-winding square-ice torus
configurations and periodic normalized heights, and Mathlib's proved Holley
inequality. It proves:

* `uniform_holley_finset`: normalized uniform finite-set comparison on a finite
  distributive lattice, from the mixed meet/join Holley condition.
* `torusHeight_exteriorBoundary_holley`: comparison of uniform periodic-height
  laws with exterior data `xi <= eta` outside an arbitrary set `D`.
* `zeroWinding_exteriorBoundary_holley`: the same comparison on finsets of
  actual `ZeroWindingEnvironment` values, transported through
  `zeroWindingHeightEquiv`.
* `mem_exteriorBoundaryEnvironmentFinset`: the latter finsets are exactly the
  environments whose associated height has the prescribed exterior data.
* `zeroWinding_exteriorBoundary_threshold_holley`: the explicit increasing
  probability comparison for the event `k <= h(x)` (encoded by a normalized
  sum of a real-valued 0/1 indicator).

The key exact lattice calculation is that if `a` has low exterior data `xi`
and `b` has high exterior data `eta`, then `a inf b` has data `xi` and
`a sup b` has data `eta`. The finite normalized sums are precisely the
expectations for the uniform laws on the two boundary admissible finsets.

## Exact hypotheses and limitations

For the general comparison theorem the hypotheses are `NeZero n`, existence
of at least one periodic torus height for each boundary condition, pointwise
`xi x <= eta x` for `x` outside `D`, and nonnegativity plus monotonicity of the
real observable `F`. `D` need not be finite. The threshold corollary does not
need an observable hypothesis. No admissibility/nonemptiness theorem for
particular geometric boundary data is claimed.

This is only a finite ordered-boundary Holley step. It is **not** a DCHLRR
logarithmic upper or lower moment estimate, and no `c log d`, regularized-log,
or infinite-volume statement occurs. It does not construct multi-cluster
Bpos/Bsym sign fibers, prove a full CBC decomposition, identify full-plane
limits, or advance the main time bounds. The exterior-conditioning convention
is the explicit one defined in this module; no identification with a different
boundary convention in the literature is asserted.

To use this in DCHLRR, one still needs to construct the relevant ordered
admissible boundary data, identify the required conditioned sectors, and
combine this comparison with the missing multi-sign/cluster and moment
arguments. This module is not integrated into the coordinator-owned root or
source tree and is not a global proof of `thm:main`.

## Build and audit

Tested with Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`).
From this member directory, with the project root three levels above:

```bash
export LEAN_PATH="../../../.lake/build/lib/lean:$LEAN_PATH"
lean -o TorusHeightHolley.olean TorusHeightHolley.lean 2>&1 | tee holley-build.log
export LEAN_PATH="$PWD:$LEAN_PATH"
lean HolleyAudit.lean 2>&1 | tee holley-axioms.log
```

Both commands exited with status 0. `holley-build.log` is empty (no errors or
warnings). The independent `HolleyAudit.lean` prints axioms for all six main
declarations. Every audit reports only `propext`, `Classical.choice`, and
`Quot.sound`; see `holley-axioms.log`. A token scan found no `sorry`, `admit`,
or `axiom` declaration in the source or audit file. No custom axioms are used.

SHA-256 of the checked source:
`fc5f762498787a4007f38150463a2a71658f2a829231d178f6ec99141ca1532f`.

## Dependencies, authorship, and licensing

The only project import is `SquareIce.TorusLimit.TorusHeightFKG`, which in
turn supplies the accepted height/environment equivalence. The probabilistic
step invokes `holley` from Mathlib's
`Combinatorics/SetFamily/FourFunctions.lean`; that installed primary source
was read directly. No board fragment or unverified result is an input.

The new Lean code and this note were authored during this run by swarm member
`m1` (Kimi). No external code was copied. The new code is offered under
Apache-2.0, matching `SquareIce/LICENSE-APACHE`; existing project and Mathlib
code retain their own authorship, copyright, and license notices. No change
was made to coordinator-owned files.
