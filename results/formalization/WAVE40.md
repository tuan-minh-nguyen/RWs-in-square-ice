# Wave 40: untruncated B1A2 phase L2 and general finite-support Lp

Baseline: [WAVE39](WAVE39.md), with **428 sources and 242 verified audits**.
This wave adds **ten source modules and eight audit packages**, resulting in
**438 sources and 250 passing audits**. It integrates the seven reviewed
accepted directions of `smwrpadbj` and one independently verified coordinator
rescue from its abandoned direction. Seven accepted domains are not a proof of
`thm:main`, `celiso`, `celall`, or `qip`.

## Accepted results

* **Exact full finite-support Lp transference.**
  `Analysis/GeneralPActionTransference.lean` and
  `InfiniteVolume/GeneralPPhaseTransference.lean` lift the finite-window/square
  argument from L2 to every finite nonzero NNReal exponent. The supplied raw
  strong-(p,p) constant is preserved exactly, with explicit Foelner limits,
  AE HasStrongType inputs and genuine checkerboard-phase action forms. This is
  not by itself a truncation bound or an untruncated B1A2 estimate.

* **Full raw B1A1 and B2A2 L2 multipliers, and B2A1 gradient rows.**
  `Analysis/B1A1RawL2.lean` and `B2A2RawL2.lean` derive global symbol bounds
  one and identify their exact period-one Fourier coefficients with raw
  convolution on all raw lp2 vectors, producing strong-(2,2) constants one.
  B2A2 also has the exact massless coordinate-axis zero, diagonal closed form
  and right limit one. `Analysis/StreamGradientB2A1VectorLp.lean` adds the
  B2A1/corrector-One rows 1 and 3 at every finite 1<p<∞, with unchanged raw
  B1A2 constant and correct signs/displacements. These distinct raw results
  were not relabelled as stationary-action or full vector estimates.

* **Exact original-cell anisotropy.**
  `Components/OriginalCellAnisotropy.lean` evaluates the literal untransformed
  original cell at phase zero, ν=1, on the genuine sixteen-sample finite-orbit
  AE band. It has pp00=pp11=2847/1984, pp01=pp10=-191/1984,
  qq00=qq11=239/248, and qq01=qq10=9/248. Every branch includes the
  zero-stream base response, with kernel-checked 4/12 counts and a genuine
  measurable-orbit modification for `integral_map`. This rules out deriving
  original-cell scalarity from reflection alone; it does not refute `celiso`.

* **Generic adaptive and wired-component probability lemmas.**
  `Probability/AdaptiveDomainMarkov.lean` preserves any finite uniform
  colouring law under a stopping rule determined by its own observation,
  including the actual square-lattice conditional form when that stopping
  compatibility is supplied. It does not prove the genuine recursive trace
  compatibility. `TorusLimit/WiredRootedPathFKG.lean` proves actual rooted
  positive-graph monotonicity and the finite-family Harris/FKG avoidance
  product bound on the positive-boundary zero-winding measure. A displayed
  cap q on one-root arm probability is a hypothesis, not a supplied decay.

## Coordinator rescue: untruncated actual B1A2 phase L2

The abandoned direction d7/m5 left complete sources rather than a submitted
solution. They were independently reviewed and rebuilt as coordinator work in
`Analysis/RawConvolutionYoung.lean` and
`InfiniteVolume/MassiveB1A2UntruncatedL2.lean`. The proof constructs raw
translated-vector convolution with summable kernels, finite-cutoff raw bounds
at `C + complementary ℓ¹ tail`, exact spatial reflection (not adjointness), and
operator-series tail convergence. Finite-support L2 transference gives each
phase cutoff, and the same vanishing tail recovers the untruncated actual

  `‖convolutionOperator D 2 (massiveB1A2LatticeKernel μ)‖ ≤ 2`

for every supplied stationary model and every μ>0, with no new convergence,
representative, Gibbs or stationarity premise. See
[UNTRUNCATED_B1A2_L2_RESCUE](UNTRUNCATED_B1A2_L2_RESCUE.md) for details and
scope. This is not a member acceptance and not a vector/matrix or general-p
conclusion.

## Global verification

`BUILD_438.log` ends with **438 local SquareIce/Carleson/JordanPick modules**.
`verification/run-438.log` reports **250 audits and 438 scanned sources**.
Every audited declaration uses only `propext`, `Classical.choice`, and
`Quot.sound`; the source-placeholder and unsafe-declaration scans passed.
Import qualification was adjusted only for root paths; the accepted theorem
mathematics was untouched. No strong-band countermodel was weakened, no
reversed reflection was mistaken for equality of individual cell blocks, and
no arm-decay/root probability estimate was invented.

Remaining central work includes B2A1/general-p untruncated action transference,
whole finite-p multipliers and `mul3`, proper DKKLM cell identifications,
actual radius tail/decay, adaptive positive scale loss, and final TAUBERIAN/
quenched invariance assembly. `thm:main` and `qip` remain unproved.
