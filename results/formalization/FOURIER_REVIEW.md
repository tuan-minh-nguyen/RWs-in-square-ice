# Status of DKKLM, DCHLRR and Mikhlin/transference

Status at the verified `BUILD_540` / `run-540` checkpoint: 540 local modules,
338 passing audits, and only `propext`, `Classical.choice`, and `Quot.sound`.
These labels refer to the **theorems as used by the paper**, not merely to
local declarations of a related finite identity.

## DKKLM and DCHLRR

Their full statements are not formalized in this project.

* `TorusWeakLimit.lean` proves existence of a stationary/reversal-invariant
  weak torus cluster. It explicitly does **not** identify this with DKKLM's
  zero-slope/infinite-volume measure, prove the full torus limit, uniqueness,
  the rectangular formulation, or the Gaussian-free-field theorem. Those are
  external inputs in the manuscript.
* `HeightVariance.lean` proves that fixed normalized-height second moments
  are bounded continuous observables and passes eventual finite-volume bounds
  through the corresponding torus subsequence. Its `log_height_variance_of_cluster`
  is conditional on the displayed eventual finite-volume bounds `hbounds`; its
  own file comment calls this a reduction, not a proof of DCHLRR.
* Conditional component/radius-tail machinery and several exact (
  also new finite-period parities, finite stopped-cone recursions, mass and
  cost identities) do not substitute for the complete DKKLM external results.
  Genuine newly proved finite geometry remains finite.

The paper's actual top-level `thm:main` and separately `qip` remain unproved.
The new components do not jointly discharge all their inputs.

## Mikhlin/transference in this project

There are real proved parts, but not a standalone general Amri–Kerfaf theorem
2.8 plus the complete Coifman–Weiss transference theorem in the generality
invoked by the manuscript.

* `DiscreteMikhlin.lean` and successors prove derivative/summability and
  special kernel estimates, rather than the full theorem for arbitrary smooth
  symbols.
* `GeneralPActionTransference.lean` transfers a supplied strong raw strong
  estimate through finite-support finite-group actions, then the full
  untruncated phase action. That requires the appropriate raw endpoint as an
  input; it is not a general proof of a Mikhlin condition giving it.
* Full raw B2A2 weak (1,1) and mass-uniform strong (p,p) for every finite p>1
  are proved (`hasWeakType_one_one_periodicB2A2Kernel_mass_uniform` and
  `hasStrongType_kernelConvolution_periodicB2A2_mass_uniform_all_finite`).
  Raw B1A1 strong (p,p) is obtained by the explicit negative coordinate swap,
  not by mistakenly identifying it with another kernel's norm.
* The actual finite-p phase-gradient `eq:mul1` is proved, with genuine real
  and imaginary output operators and both complete PiLp gradient vectors:
  `norm_streamFaceCorrectorOneLp_massUniform`,
  `norm_streamFaceCorrectorTwoLp_massUniform`, and
  `norm_correctorOne_vector_massUniform`, `norm_correctorTwo_vector_massUniform`.
  The scalar `eq:mul2` is also proved. These results still require the
  separate sharp probabilistic/spectral inputs for `thm:main` and `qip`.

## `roos-j/lean-spherical` inspected and how it will be used

Source inspected by actual checkout:
https://github.com/roos-j/lean-spherical at immutable commit
`f0dde64dcef87118c1d1dc9253e039da8f3f0482`. License: Apache-2.0. Its own
toolchain is Lean `v4.35.0-rc3`, with Mathlib revision
`c55e6e786f49471c72fbddbec5415808896aec1e`; this project's absolutely pinned
Lean 4.33.1 must not be changed, so no external dependency was installed.

The checkout contains the full dimension-generic Mikhlin multiplier theorem
`Auto.MikhlinHormander.mikhlin`, planar specializations
`mikhlin_two` and `mikhlin_two_of_coordinateMikhlinCondition`, a
coordinate-to-invariant derivative bridge, finite raw Calderón–Zygmund tails,
weak/L2 finite-convolution estimates, formal adjoints and an all-exponent
assembly. This is a Euclidean-Fourier theorem family, not itself the paper's
Amri–Kerfaf/Coifman–Weiss theorem on the periodic lattice/counting-action.

Relevant read source paths:
`Auto/MikhlinHormander.lean` (5268 lines, SHA256
`a71d25f0e5b95787d5fb26177740d0e9953f78e20c3b9c45a54607fb5440f9fb`),
`Auto/CalderonZygmund.lean` (5251 lines, SHA256
`12904d6730574ac8d2c2f6d232325d57dbf3c37a42ba5fca7e8bf274b0fe6ef8`),
and `Auto/MarcinkiewiczInterpolation.lean` (3182 lines, SHA256
`746d115e38c3ea037546866a1a77ca19711954e0ca580182d58cdc34c3c2c046`).
The focused sources have no `sorry`, `admit`, custom `axiom`, `native_decide`,
`unsafe` or `opaque` match. That is a source scan, not a full upstream build
under its incompatible newer toolchain; it does not by itself verify all
transitive dependencies.

The focused adaptation campaign `smwsq2e3d` has ended.  All eight bounded
submissions were reviewed, freshly checked and integrated at Wave 48; see
[WAVE48.md](WAVE48.md).  Compared with the old status, the root now supplies
weak `(1,1)` action transference for summable raw kernels and fixed raw weak
constants, exact-constant summable strong-`Lp` cutoff reassembly, an
explicit normal-summability periodization bridge, finite-regularity CZ tails,
the coordinate/Fréchet bridge and an ordered third-order literal-family
comparator.  These declarations retain their hypotheses: singular
low-frequency reassembly and the *general* Amri–Kerfaf/Mikhlin-derivative to
operator-bound theorem remain open.  The campaign's solved marker therefore
does not complete that theorem, `thm:main` or `qip`.

The next campaign `smwsrq11v` addresses the separate actual Poisson trajectory
and independent-product subordination dependency.  Its source review and
remaining proof obligations are recorded in [POISSON_REVIEW.md](POISSON_REVIEW.md).
