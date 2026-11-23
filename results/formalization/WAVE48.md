# Wave 48: adjoint transfer, Poisson-style periodization and lattice weak/action reassembly

Seven further directions of `smwsq2e3d`, alongside the previously integrated
adjoint result, were judged as bounded components and integrated.  This wave's
main campaign result is a general weak-`(1,1)` action-transference theorem for
**absolutely summable raw kernels**, assuming the raw weak estimate.  It is not
a general Amri–Kerfaf or GCC discrete Mikhlin theorem.  Literal `thm:main` and
`qip` remain unproved.

## Transfer and reassembly

* `InfiniteVolume/WeakActionTransference.lean` proves finite-support weak
  `(1,1)` Følner transfer and a literal untruncated action convolution bound
  with constant `2*C` from a finite raw constant `C`.  The factor two comes
  from removing the explicit complementary `l1` tail.  AE absolute summability
  holds for every `MemLp 1` observable.  A tail-intersection distribution lemma
  avoids assuming a weak limit or finite ambient measure.  Signed, reflected
  and translated rows preserve their counting-measure constants.  The genuine
  diagonal and north B2A2 rows receive weak `(1,1)` phase bounds under the
  canonical action, for arbitrary phase `l1` inputs.  These are not strong
  `(1,1)`, full gradient-vector, `eq:mul1`/`eq:mul2` or finite-p realizations.
* `Analysis/LatticeFatouReassembly.lean` proves pointwise convergence of the
  actual square-support raw cutoffs for summable `K` and counting-measure
  `MemLp p` inputs.  Hence a uniform finite-square strong bound at one
  nonzero `p` passes to raw untruncated convolution at the same constant.
  That finite-cutoff strong bound remains an explicit assumption.
* `Analysis/CountingAdjointFullRange.lean`, the first accepted component in
  this campaign, transfers weak and strong `(p,p)` estimates to the formal
  adjoint at the same finite exponent and constant, by counting-measure
  negation/reflection, without requiring summability.  Literal raw B2A2 then
  supplies its adjoint finite-p estimate, including `p=4`.

## Fourier bridges and CZ components

* `Analysis/EuclideanPeriodicBridge.lean` derives the root's exact periodic
  kernel for a normally summable integer periodization: its Fourier-series
  coefficient at `n` is the Euclidean Fourier transform at `n`.  A Schwartz
  inverse transform therefore returns `f n`, not a sample of the original
  physical kernel.  It also supplies lattice summability, a separable
  two-coordinate version and the self-dual `exp(-pi*x^2)` Gaussian.
* `Analysis/CoordinateMikhlinBridge.lean` converts ordered-coordinate Fréchet
  derivative bounds to invariant bounds with the proved `d^k`/`d^N` constants.
  On the actual first massive paper symbol it proves local fundamental-cell
  first-order bounds uniformly in positive mass.  The periodic global positive
  order condition has a rigorous obstruction whenever there is a nonzero
  period and a nonzero derivative.  The raw and period-one normalizations are
  kept separate.
* `Analysis/ContinuousCZTail.lean` gives inverse-Fourier decay/integrability
  and translation estimates for compactly supported `C^N` symbols with `N>d`,
  and proves the two-sided Hörmander-exterior translation-tail bound by a line
  integral and Fubini.  It does not close the singular low-frequency
  reassembly.
* `Analysis/DiscreteCZTail.lean` proves the counting-measure version of the
  deliberately coarse `2*l1(K)` translation-tail bound on arbitrary output
  sets for summable lattice kernels, with the exact complex heat
  characteristic/Skellam specialization.  It does not derive a singular
  Calderón–Zygmund condition or an operator endpoint.
* `Analysis/MikhlinFamilyComparator.lean` packages all ten ordered
  two-coordinate partials through order three on the centered period cell for
  the literal `b1A2LowModelZero`, with mass-independent constants and its root
  bounds.  It also proves the exact massless blow-up to
  `x^2/(x^2+y^2)`, with the complex constraint yielding the factor `2`, and
  proves the directional noncontinuity without treating it as a counterexample
  to derivative bounds away from zero.

## Fidelity audit

`TorusLimit/DKKLMFidelityAudit.lean` does not formalize the DKKLM theorem.
It proves three conditional identifications of weak subsequential clusters
when the entire corresponding torus sequence converges.  It constructs the
actual all-forward ice configuration and proves the two normalized period
heights `+n` and `-n`, hence a genuine distinction between the raw torus and
both balanced/both-zero-winding sectors.  The associated member report keeps
DCHLRR's two zero-winding restrictions and DKKLM's iterated balanced limit
separate from raw or diagonal torus limits.  The full external torus,
height-variance, component-circuit and arm-tail inputs are unchanged external
obligations.

## Remaining main gap

No new declaration above proves singular low-frequency Mikhlin reassembly,
its required finite-cutoff estimates, complete independent-increment phase
transference, a DKKLM/DCHLRR theorem, the small-mass cell response, the real
independent Poisson path or `qip`.  The next campaign `smwsrq11v` works on the
last of these dependencies, with an explicit real clock/product law rather
than a substituted weighted sum.

## Verification and provenance

The final build and full verifier completed at **540 local modules / 338 audits**:
[BUILD_540.log](BUILD_540.log) and [verification/run-540.log](verification/run-540.log).
All 540 source scans pass, and all audited declarations use only `propext`,
`Classical.choice`, and `Quot.sound`.  The source/audit integrity list is
[verification/wave48-sources-and-audits.sha256](verification/wave48-sources-and-audits.sha256),
and the checkpoint digest is
[verification/run-540-checkpoint.sha256](verification/run-540-checkpoint.sha256).
Accepted member sources are integrated byte-for-byte and all eight workers'
worktrees remain under their original `.ultramath/smwsq2e3d/` directories.
