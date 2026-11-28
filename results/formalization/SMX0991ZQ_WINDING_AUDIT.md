# `smx0991zq`: winding statistics — verified audit and open analytic gap

## Scope

The two directions ended as bounded audits. Neither actual high-probability
winding limit was proved or refuted. The exact targets
`Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1)` and
`Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 1)`, all nonzero-density
and fixed-cylinder-mixing alternatives, and the common intended realization
remain open. The finished board means only that its two audit directions are
closed, not that a pivotal gate has been discharged.

## Exact probability/cardinality identities

For positive even side length `n = 2*(k+1)`, let `A_n`, `B_n`, and `J_n` denote
the numbers of native ice, vertical-period-zero/balanced, and both-zero-winding
configurations. The canonical cardinal and uniform-measure theorems give

$$q_k=B_n/A_n,\qquad j_k=J_n/A_n,\qquad p_k=J_n/B_n,$$

and `j_k = q_k * p_k`. Here `q_k` is the raw vertical balancedness probability
with the usual orientation exchange; it is not the additional-horizontal ratio.
The horizontal target is literally the diagonal ratio `J_n/B_n`. Transposition
does not equate a raw one-axis probability with the conditional ratio.

The elementary union lower bound `j_k ≥ 2*q_k - 1`, together with
`0 ≤ j_k ≤ q_k ≤ 1`, would transport an independent theorem `q_k → 1` to
`j_k → 1` and then `p_k → 1`. This is an exact dependency, not a proof of
`q_k → 1`. Direct proofs of `j_k → 1` or of vanishing upper mass of the **full**
balanced complement would likewise suffice.

The positive, not necessarily probability-one, alternative also remains meaningful: existing conditional
conditioning interfaces can consume a nonzero limiting additional-horizontal
probability together with actual fixed-cylinder mixing. Neither ingredient was
supplied by this board.

## The striped sector is not the whole complement

The accepted independent finite construction is in
`.ultramath/smx0991zq/m2/BalancedStripedComplementObstruction.lean`. For every
`m ≥ 2`, it produces an actual balanced configuration on the native
`2*m`-torus whose periodic lift belongs to
`(horizontalPeriodZero (2*m))ᶜ`, with base vertical signed sum
`2 - 2*m`. For `m ≥ 2`, this is nonzero and different from both maximal values
`±(2*m)`. Each of the canonical striped sectors has one of those maximal sums.

Horizontal arrows alternate in the other coordinate; vertical arrows are
forward at first coordinate zero and backward elsewhere. The ice relation is
therefore pointwise preserved, and balancedness follows from the canonical
checkerboard base-sum identity. The proof uses the literal
`preimage_horizontalPeriodZero` carrier. In particular, it does not alter the
measure, index or event convention. The four-torus has an explicit sum `-2`.

Thus the sharp two-torus striped exhaustion cannot be extended to larger tori.
Moreover, the scalar witnesses `p_k = 1/2` and `r_k = 2^{-(k+1)}` satisfy the
published positivity and one-sided ratio inequalities and `r_k → 0`, yet
`p_k → 1/2`. This is a logical non-entailment model, **not** a square-ice
probability counterexample. Neither conclusion evaluates the true asymptotic
probabilities.

The member reproduction (`bash .ultramath/smx0991zq/m2/reproduce.sh`) was rerun
independently. Source, client and full canonical-root import compiled with no
errors or warnings; three full-`@` signatures and axiom reports use only
`propext`, `Classical.choice`, `Quot.sound`, and baseline hashes stayed fixed.
The coordinator's retained replay is
`.scratch/review-smx0991zq/m2-reproduce.log`.

## What DKKLM does and does not supply

The primary HTML retained by the campaign was independently inspected against
its recorded hashes. These source facts were checked rather than inferred from
a search excerpt:

- [DKKLM, arXiv:2603.06268v1](https://arxiv.org/abs/2603.06268v1),
  *Gaussian free field convergence of the six-vertex model with
  `-1 ≤ Δ ≤ -1/2`* (submitted 6 March 2026).
  **Theorem 2.2** states weak convergence of balanced torus measures first as
  `M → ∞` and then as `L → ∞`, with equation (6) quantified over finite-edge
  observables. Its subsequent discussion separately characterizes the same
  planar measure via the raw arbitrary-rectangle torus limit. Neither is a
  changing global-winding sector estimate on the positive-even square diagonal.
- **Lemma 18.7** gives the full-plane/cylinder torus limits for observables
  depending on finitely many spins and edges, with the local-Markov/FKG and
  circuit consequences. The balancedness floor used in the proof has a
  fixed-`L` (`eta^L`) dependence: it is not a size-uniform square-diagonal
  estimate.
- The source's slope-free-energy and full-plane component/circuit/radius facts
  do not, by their statements, evaluate `J_n/B_n`. Fixed-transverse and
  accelerated diagonal assertions do not provide the prescribed square
  diagonal. No transfer-matrix or surface-tension winding asymptotic is present
  as a canonical Lean theorem.

The primary-source reading also found no basis to turn full-plane finite
components into a vanishing probability for a noncontractible torus winding.
These observations identify a missing theorem; they are not a new external
statistical premise silently accepted as proved.

## Finite diagnostics, not an asymptotic result

`.ultramath/smx0991zq/m1/winding_fast.py` implements exact sparse transitions
using the native `IceAt` recurrence. It tracks closure of the incoming vertical
state and the horizontal-arrow winding, and reproduces raw `A_n`, balanced
`B_n`, and both-zero `J_n` in unbounded integers:

| side | `A_n` | `B_n` | `J_n` |
|---:|---:|---:|---:|
| 2 | 18 | 10 | 6 |
| 4 | 2,970 | 1,682 | 990 |
| 6 | 16,448,400 | 9,399,280 | 5,482,716 |
| 8 | 2,901,094,068,042 | 1,664,556,520,274 | 966,957,357,294 |
| 10 | 16,178,049,740,086,515,288 | 9,301,670,109,703,052,440 | 5,391,944,202,076,597,296 |

The side-four both-zero count agrees with the canonical `card_zeroWinding_four`;
raw totals were independently checked against the unrestricted torus count
OEIS A054759. These validate the recurrence at the named finite sizes. The
full-`@` canonical cardinal interfaces and seven axiom reports were also
replayed. No new declarations were introduced. The coordinator's complete
reproduction took about 38 seconds; its record is
`.scratch/review-smx0991zq/m1-reproduce.log`.

These counts do **not** prove convergence, monotonicity, any limiting constant
or a counterexample to probability one. No estimate should be extrapolated
from that table. The separate all-divisible-by-three observation at the finite
sizes was deliberately not promoted to a general theorem.

## Actual next analytic obligations

A completion must provide real new mathematics, such as one of:

1. a uniform estimate for the **full** complementary sector, with a proved
   inclusion/equivalence between noncontractible agreement paths and the
   canonical horizontal winding event; or
2. a transfer-matrix/winding partition-function asymptotic precise enough to
   compute `J_n/B_n` on the square diagonal, including the relevant subleading
   amplitudes.

Alternatively, it may discharge the existing positive-density/fixed-cylinder
mixing route with the actual nonzero eventual probability. Finite recurrences,
ordinary contractible component circuits, fixed-cylinder convergence, striped
vanishing and `j=q*p` alone are insufficient. This audit changes no canonical
statement and closes no gate.
