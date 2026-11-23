# DKKLM/DCHLRR results used but not discharged by the Lean code

This is the expanded dependency list for the attached paper. It is not a claim
that the published results are wrong: they are simply not formalized in this
project. Finite checked fragments, conditional interfaces and weak-cluster
arguments are not substitutes for these full results unless noted explicitly.

The root also has a dependency table in `DEPENDENCIES.md`, including E1--E10.
The items below enumerate what those labels mean and their status after the
531-module/329-audit verification checkpoint. The top-level `thm:main` and
`qip` remain unproved.

## DCHLRR — Theorem 1.1 (logarithmic height variance)

Hugo Duminil-Copin, Matan Harel, Benoit Laslier, Aran Raoufi and Gourab Ray,
*Logarithmic variance for the height function of square-ice*:
<https://arxiv.org/abs/1911.00092>.

**Missing formal result:** the analytic finite-torus estimate giving positive
constants `c` and `C` with

`c log ||u-v||_1 <= E[(h_u-h_v)^2] <= C log ||u-v||_1`.

DCHLRR's torus formulation uses excluded nonzero winding and uniform torus
height laws. In the paper this is used both for transverse-energy
normalization and in its full-plane form, passed to the DKKLM weak limit.

The root proves only the corresponding **reduction**: fixed normalized-height
squares are bounded continuous observables, and eventual finite-volume bounds
pass through a convergent subsequence to any weak cluster. In particular
`HeightVariance.log_height_variance_of_cluster` assumes the finite-volume
bounds `hbounds` as hypotheses. It does not prove that analytic estimate or
its zero-winding torus version. The regularity/norm-identification details
between fixed plane coordinates and their torus representatives still need
the elementary conversion bookkeeping too.

DCHLRR's Question 1.6, convergence of zero-boundary heights to a multiple of
the Gaussian free field, remains a conjecture, not a proved input.

## DKKLM — Theorem 2.2 and discussion following (6)

Duminil-Copin, Kozlowski, Lammers and Manolescu, *Gaussian free field
convergence of the six-vertex model with -1 <= Delta <= -1/2*:
<https://arxiv.org/abs/2603.06268>.

**Missing formal results:** balanced finite-cylinder weak convergence and the
resulting zero-slope full-plane law; its description on every finite-edge
cylinder event; equality of balanced and unconditioned rectangular torus
limits; and the translation, lattice-isometry and reversal symmetries used by
the manuscript. The weak-full-plane limit also remains needed to identify
the arrow-marginal law used later with the paper's `pi`.

The root `TorusWeakLimit.lean` only produces a stationary/reversal-invariant
weak cluster by compactness. Balanced conditioning, both-zero-winding and
unconditioned rectangular routes are not identified, and arbitrary cluster
uniqueness is not proved. Its own comments explicitly avoid claiming the
DKKLM zero-slope/Gibbs measure. No full torus limit follows from compactness.

## DKKLM — Definitions 14.4--14.5, Theorem 17.1, Lemma 14.7 and Lemma 18.7

These are the complementary-component and conditional spin inputs used in
`prop:spin.rep` and later cancellations:

* Definition 14.4--14.5 define the selected/odd spins and auxiliary agreement
  edges `Xi`. At square ice this set also participates in a winding condition;
  it is not safe to identify an arbitrary uniform torus with the DKKLM spin
  measure. Definition 18.1/Remark 18.3 are the relevant E8 warning.
* Theorem 17.1(i): every component of `R^2 \ Xi` is bounded almost surely.
* Theorem 17.1(ii) and Lemma 14.7: conditional on selected spins and `Xi`,
  opposite spins on bounded components are independent fair symmetric flips,
  using appropriate flip-closed finite-component fibers. The flip property on
  the full-plane limiting object is needed, not just a finite special model.
* Lemma 18.7(iii): the full-plane arrow marginal agrees with the square-ice
  law `pi`. The same winding constraint obstructs merely assuming finite-torus
  flip invariance; the limiting law and its arrow identification must be
  transported.

The root has actual finite component flips, finite fibre counts, a zero-even
validation model and exact local one-form/potential identities. These prove
the mechanism, not the missing boundedness of all full-plane components, the
identification of the spin law at the correct boundary conditions, or the
full-plane conditional independent sign law. Definitions 14.1 and 2.3 provide
conventions for components and height signs; the source-level geometry and
identification required to use them here remain separate work.

## DKKLM — Definition 20.1 and Lemma 20.4(iv), with Theorem 17.1 convergence

**Missing formal results:** the level-line-tree outer-boundary parent rule,
strictly nested external boundaries of contributing components, and alternated
selected spins between successive outer boundaries. Lemma 20.4(iv) supplies
the recursive conditional height law behind this alternation. The paper then
passes those finite-local nesting/sign facts to the full plane through
Theorem 17.1.

`Cutoff.DKKLMInput` and the level-line cost lemmas record/prove nested
finite-order and sign alternation formalisms, but do not construct the DKKLM
geometric input for the full-plane measure. Finiteness of a constructed
component is elsewhere an explicit hypothesis. Clean separation, external
circuits, dual fills and the relevant Jordan/containment facts needed to turn
this into the actual nested geometry are still inputs, not consequences of a
finite proof alone.

## DKKLM — Definition 16.3 and Lemmas 19.1, 19.7

Definition 16.3 defines the alternating circuit/crossing events used to turn
nested external boundaries into many alternating arms. The following two
probabilistic estimates remain substantially unproved:

* Lemma 19.1, the alternating rectangle-crossing bound `(1-c_lin^rho)^n`,
  with the conditional/distant-spin version required by its source;
* Theorem 19.7, the quadratic arm bound
  `mu(K_{R,r,x} >= n | E) <= (r/R)^(c_arm*n^2)`, with its full-plane and torus
  regimes as used by the paper. This is not merely a finite-component
  first-moment computation.

The root proves some finite blocking steps, signed-fibre mass inequalities,
component-radius bookkeeping and eventually-periodic limit reductions. No
polynomial rectangle-crossing or quadratic DKKLM arm tail follows from them.
A `dkklmRadiusTail` transported as a hypothesis cannot count as proving it.
The arc clipping/crossing construction linking nested external boundaries to
the quantitative crossing events also remains incomplete.

## DKKLM — Corollary 16.6 and Theorem 17.1(vi)

These give the required positive circuit events, applied in `celwide` to
opposite selected-spin circuits in nested annuli and yielding a comparison
`P(G_A) >= c_circuit^2`. They are not supplied by the fixed-radius stopped
proper-colourings or the new exact conditional exponential moments: those are
finite cone fibres, not a radius-uniform probability or full-plane circuit
law.

## DKKLM — full Gaussian free field theorem

At the notation point in the paper, the full theorem proves convergence of
height to a Gaussian free field for `a=b=1` and `sqrt(3) <= c <= 2`. That full
statement is not formalized here either. The manuscript's proof specifically
uses the component, spin, circuit and measure-coupling inputs above rather than
passing directly to Brownian motion from the GFF theorem itself.

## Additional related inputs, not silently proved

DCHLRR Proposition 2.2 and its absolute-height/holley wiring calculations are
also used as a model in the local `Wired*` and `AbsoluteProfile*` developments.
Finite two-fibre weights and some conditional mass comparisons are proved,
but not that complete conditional rerouting/absolute-height proposition. They
are listed separately because `main.tex` chiefly cites DCHLRR Theorem 1.1,
whereas this is additional background machinery in the project.

Likewise, genuine new parity exterior representatives, multiscale stopped
families and spectral computations do not close the DKKLM law identification,
finite DCHLRR analytic estimate or either arm/circuit tail. They extend the
bounded library, not the external-probability premise set.

## Evidence checked

The breakdown above is based on `main.tex` citations rather than names alone:

* Theorem 2.2/(6) at 420 and 445, and again for the enlarged proper-colouring
  law at 1485;
* Definition 2.3 at 430, Sections 14/17 at 675,
  Definitions 14.1 at 679 and 14.4--14.5 at 837;
* Theorem 17.1(i)--(ii) and Lemma 14.7 at 837 and 1381, with Lemma 18.7(iii)
  at 839;
* Definitions 20.1 at 851 and 20.1/Lemma 20.4(iv) at 1079, followed by
  Theorem 17.1 convergence at 1086;
* Definition 16.3 at 1098 and the tails at 1133;
* Corollary 16.6 and Theorem 17.1(vi) at 2319;
* DCHLRR Theorem 1.1 at 445 and its GFF Question 1.6 at 362.

Primary reference notes and gaps are recorded in
`TORUS_LIMIT_SOURCES.md`, `E3_GAPS.md`, `E3_COMPONENT_SIGNS.md` and
`EXTERNAL_CIRCUIT_GAPS.md`.
