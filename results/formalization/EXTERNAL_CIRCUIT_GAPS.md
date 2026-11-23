# Sources and precise unproved bridges (E4/E5)

## Primary source

H. Duminil-Copin, K. K. Kozlowski, P. Lammers, and I. Manolescu,
*Gaussian free field convergence of the six-vertex model with
`-1 ≤ Δ ≤ -1/2`*, arXiv:2603.06268v1, submitted 6 March 2026, 132 pages.
The abstract page verifies the authors, version and date:
<https://arxiv.org/abs/2603.06268>. The theorem statements below were checked
in the full v1 HTML, not inferred from their names.

The attached `main.tex` uses the same source. Label references there include
`fill.comparison`, `lem:nested.external.circuits`,
`lem:interface.to.crossing`, `prop:DKKLM.crossing.arm.tails`, and
`lem:radius.tail`.

## Gap 1: exterior circuits and fills

What is still required is a formal continuum trace for a discrete agreement
circuit, its Jordan interior, and a proof that the external boundary of the
actual complementary component gives such a circuit. One must then establish

* `Fill(C) ⊆ closure(Int(Gamma_C))`;
* the bounded-distance comparison of `Gamma_C` with `Fill(C)`;
* identification of `dualFill` here with `Fill(C) ∩ ℤ²`; and
* a trapping inclusion `planeFill ⊆ closedBall(c,L/8)` whenever the stated
  inner alternating circuit surrounds the component.

DKKLM Definition 20.1 defines the level-line tree and its outer-boundary parent
rule in finite even domains:
<https://arxiv.org/html/2603.06268v1#S20.counterEnvDefault1>.
It is not a Lean theorem and does not by itself formalize Jordan separation.
After the trap inclusion is supplied, the Lean theorem
`dualRadius_le_of_planeFill_subset_closedBall` proves the remaining exact
metric inequality for the discrete radius. The continuum diameter comparison
is intentionally left separate, rather than identifying two different radii.

## Gap 2: `C_x` nesting and selected-sign alternation

The required deterministic step is to identify signs affecting the height at
`x` with nodes on a level-line-tree path, then use the parent rule to prove
strict interior/fill nesting and alternation of selected signs on consecutive
external boundaries. Full-plane passage requires the finite-domain/cylinder
limit as well; finite-even-domain statements cannot simply be quantified over
an arbitrary torus with winding.

Primary inputs are DKKLM Definition 20.1 (link above) and Lemma 20.4:
<https://arxiv.org/html/2603.06268v1#S20.counterEnvDefault4>.
Lemma 20.4 gives measurability, conditional fair odd-vertex coins, constancy
of height on tree vertices, and the recursive conditional height law, including
the even-parent height relation. The geometric nesting statement in the
attached paper additionally uses the planar tree interpretation. The existing
root `Components.Cutoff.DKKLMInput` records those desired geometric conclusions;
this handoff does not manufacture a value of that structure for the full-plane
measure. The zero-even instance proves the active-family uniqueness in a real
model only.

## Gap 3: from nested circuits to rectangle crossings

`CircuitGeometry.lean` proves the exact rectangles, their `Q_{3t}` containment,
`2*t ≤ 24*n`, and disjointness of opposite-sign paths. The unproved geometric
part is precisely:

1. choose an extremal direction from the external-circuit diameter lower
   bound;
2. split each simple circuit at coordinate extrema and apply continuity of the
   coordinate functional on both arcs;
3. clip each arc between the two short-side coordinate levels, retaining the
   strip inside the chosen rectangle;
4. order the selected crossings from the nesting order and read alternating
   selected signs; and
5. delete the first crossing if it has sign `-`, and the last if necessary to
   leave an even count, hence at most two deletions.

Once those crossings are constructed, the desired deterministic conclusion is
`N_t(x) ≤ 2 + Z_d(R_d(x,t)) ≤ 2 + sum_d Z_d(R_d(x,t))`. This finite
arc/clipping argument is a distinct gap from the probabilistic tail. The
infinite-index `sameScaleSet_finite` and `ncard_sameScaleSet_le` results already
prove finiteness and the explicit box bound independently of that construction.

## Gap 4: the two probability inputs

* DKKLM Lemma 19.1, the log-linear rectangle crossing bound:
  <https://arxiv.org/html/2603.06268v1#S19.counterEnvDefault1>.
  In v1 it states, for the full-plane even-spin measure and a rectangle with
  aspect ratio `rho`, an `n`-th power bound `(1-c_lin^rho)^n`, including a
  conditional version for events measurable from sufficiently distant even
  spins/edges. The square-ice arrow marginal and any unconditional/factor-two
  reformulation used in the attached paper must be derived explicitly.
* DKKLM Theorem 19.7, the quadratic arm-exponent bound:
  <https://arxiv.org/html/2603.06268v1#S19.counterEnvDefault7>.
  For `c ∈ [1,2]`, `r ≥ 4`, `R ≥ 2r` and `n ≥ 0`, it gives
  `μ({K_{R,r,x} ≥ n} | E) ≤ (r/R)^(c_arm*n^2)` for exterior even-spin events,
  and a cylinder version when `L > 2R`.

Both are substantial probabilistic theorems, not finite combinatorial
identities. No portion of their proofs is replaced here by a generic mixing
statement or by a `CrossingArmTails` value. Instantiating them for the paper's
square-ice measure also requires the cited full-plane spin/arrow-law transport;
the existing arbitrary stationary-measure model is insufficient for that step.
