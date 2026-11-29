# Ordered rectangle crossings on zero-winding tori

This follows [HANDOFF_BOTTLENECK_MAIN5.md](HANDOFF_BOTTLENECK_MAIN5.md) and
Section 3 of [paper/main.tex](../../paper/main.tex), with base commit
`dcda77a89ad1b68d0d3a59f88b0c900a86d02750`.

## The event and its finite-volume law

Let $n=\lfloor t/8\rfloor$ and let $\mathcal R_d(x,t)$ be the existing
rectangle in direction $d$. Its short and long sides have lengths $n$ and
$48n$. The following order is used at the starting side of every rectangle.

| Direction | Starting side | Order on that side | Opposite side |
| --- | --- | --- | --- |
| East or west | Left | Top to bottom | Right |
| North or south | Top | Left to right | Bottom |

For a normalized height $h$, the event `HasOrderedCrossings h x n d sign m`
requires $m$ distinct starting vertices in the indicated order. The signs of
the paths from those vertices to the opposite side alternate, starting with
`sign`. For the published event we take `sign = 1` and $m=2j$.
`le_actualOrderedCrossingZ_iff` identifies that event with
$\{2j\leq Z_d(\mathcal R_d(x,t))\}$ and uses `crossingN t` literally.
`HasOrderedCrossings.prefix` applies to odd lengths as well.
`le_two_add_orderedCrossingCount` proves the deletion of at most two crossings
from an ordered family beginning with either sign. The source convention is
Duminil-Copin, Kozlowski, Lammers and Manolescu (DKKLM), Definition 16.3.
[DKKLM, arXiv:2603.06268v1](https://arxiv.org/html/2603.06268v1#S16.SS1).

To identify the embedded paths, translate the face centres by
$-(e_1+e_2)/2$ as in the manuscript. Each diagonal edge then has integer
endpoints and changes both entries by one in absolute value. Since all four
sides of $\mathcal R_d(x,t)$ lie on integer lines, an edge whose relative
interior meets the rectangle is contained in the rectangle. An edge can
meet the starting or opposite side only at a vertex. Distinct edges of the
even diagonal lattice meet only at common endpoints. Therefore the connected
components of the finite signed graph have disjoint compact realizations.
A continuous path between sides must stay in one such component, where its
endpoints can also be joined by a graph path. Conversely, the line segments
of a graph path give a continuous path in the signed edge set. This justifies
the signed list-path convention in
[OrderedRectangleCrossings.lean](../../SquareIce/Components/OrderedRectangleCrossings.lean).

Let $L=2(k+1)$ be the torus period. When $48n+1<L$, reduction modulo $L$
embeds the rectangle vertices and their induced diagonal graph. For two
vertices $u,v$ of the rectangle, each entry of $v-u$ has absolute value at
most $48n$. If the two residues are joined by a torus diagonal, then
$$v-u-\varepsilon\in L\mathbb Z^2,\qquad \varepsilon\in\{-1,1\}^2.$$
Each entry on the left has absolute value at most $48n+1<L$, hence
$v-u=\varepsilon$. The zero-winding height descends to the torus and has
exactly the same value at each projected vertex as the periodic lift has at
the original vertex. Using these two facts, we obtain
`le_actualOrderedCrossingZ_periodicLift_iff` and the exact finite probability
identity `zeroWindingProbability_orderedCrossingEvent` in
[the torus module](../../SquareIce/TorusLimit/OrderedRectangleCrossings.lean).
These results hold for every term of the actual sequence satisfying the
size condition, including both the odd prefix and the next even event.

The same module proves `isClopen_orderedCrossingEvent` and
`tendsto_zeroWinding_orderedCrossingEvent`. Instantiate the latter with
`(commonLimitCertificate H U).zeroWinding_tendsto` for the probability
measure of `D := (commonLimitCertificate H U).balancedPlaneLimit.model`.
The law of that model is `H.law`.

For any fixed $N\geq0$, `exists_orderedCrossing_tail_of_bounded_width`
proves the rectangle inequality for $n\leq N$ with the common rate
$q_N=2^{-1/(24N+1)}$. There are at most $48n+1$ distinct starts, hence at
most $24n$ pairs. For $j\leq24N+1$ we have $2q_N^j\geq1$, and for
$j>24N+1$ the event is empty. The estimate is uniform in the volume, with
$q_N\uparrow1$ as $N\to\infty$.

## Next probability estimate

Eight bridge modules are now canonical: highest-start exploration, Jordan/sign
blocking, exterior-fibre ordered-pair reduction, two-gauge law, stable adaptive
exterior DLR, conditional finite energy, conditional dyadic bookkeeping and the
fixed-angle obstruction. Read [ORDERED_PROBABILITY_INTEGRATION.md](ORDERED_PROBABILITY_INTEGRATION.md)
for their exact declarations and premises. Do not repeat these sixty-plus
conditional wrappers or mistake the angular counterexample for a refutation of
DKKLM. The positive adaptive/local estimate is still the central missing step.

For each embedded rectangle and every $j\geq0$, let $F_{k,m}$ be the event
of an alternating family of length $m$ starting with plus in the unpinned
spin law on the zero-winding torus. Write $\mu_k$ for this law. For a
positive-probability event $\mathcal E$ determined by even spins and edges
at $\ell^\infty$-distance at least $n/5$ from the rectangle, prove for a
single $\delta>0$ independent of $k,n,x,d,j,\mathcal E$ that
$$
\mu_k(F_{k,2j+2}\cap\mathcal E)
\leq (1-\delta)\mu_k(F_{k,2j+1}\cap\mathcal E).
$$
Identify the revealed event for the highest alternating paths and prove
the partial circuit estimate for its unrevealed region. Compare DKKLM
Lemma 19.4 and equation (332). The cylinder size restriction in Lemma 19.1
is $L\geq2(48+1/5)n$ here. The zero-winding torus comparison needs its own
proof for the relevant finite-volume size range.
The first-pair estimate alone leaves all $j\geq1$ open. After the decrement,
prefix inclusion gives the geometric tail by induction.
[DKKLM, Section 19.1](https://arxiv.org/html/2603.06268v1#S19.SS1).

At $\mathsf c=1$ the auxiliary edges in the DKKLM spin law are the agreement
edges. Conditional on both height periods vanishing, the spin representation
has two gauges for each torus arrow field. Indeed, at the reference even
face the only two mod-four heights of even parity are $0$ and $2$, and the
same arrow increments determine all the other mod-four heights. Conversely,
each nearest-neighbour mod-four increment fixes the arrow since $1$ and $-1$
are distinct mod four. On the zero-period event every represented arrow
field satisfies $\mathcal E_8$, and the positive weights in Definition 18.1
are equal at $\mathsf c=1$. Thus mathematically the conditional spin law is
the uniform zero-winding arrow law with a fair choice of the two gauges.
`hasOrderedCrossings_height_add_two_iff` checks the effect of the gauge on
the ordered event. If $F^0_{k,m}$ is the corresponding pinned event, then
$\mathbb P(F^0_{k,m})\leq2\mu_k(F_{k,m})$ by the equal-weight average.
The source spin-law identification and the conditional comparison after imposing
zero winding remain Lean obligations. In particular, Lemma 18.5 concerns
the $\mathcal E_8$ measure, and requires a separate argument on its
both-zero-winding conditioning.
[DKKLM, Definitions 14.4–14.5 and 18.1, Lemma 18.5](https://arxiv.org/html/2603.06268v1#S18).

For a contractible explored domain, first locate two torus period cycles in
its exterior. The height gains along those cycles determine the zero-winding
event $W$ from the full exterior spin pair. Write $B$ for the event that the
boundary of the domain $\mathcal D$ is open with sign $\#$, and let
$\mathscr F_{\rm out}$ contain the full exterior spins and edges. For every
interior event $X$, Lemma 18.4 gives, when $\mu_{\mathbb T}(B\cap W)>0$,
$$\mu_{\mathbb T}(X\mid B\cap W,\mathscr F_{\rm out})
  =\mu_{\mathcal D}^{\#}(X)
  \quad\text{almost surely under }\mu_{\mathbb T}(\cdot\mid B\cap W).$$
Here $\mu_{\mathbb T}$ is the $\mathcal E_8$ law on the torus. The comparison
for the partially explored circuit events still requires a separate proof
under the stated conditioning on even spins and edges.
[DKKLM, Lemma 18.4](https://arxiv.org/html/2603.06268v1#S18.SS2).

For the arm estimate do **not** apply the source cyclic-order reduction to the
repository's fixed-`Complex.arg` event without repairing the convention. A
kernel-checked explicit environment proves
$2\le\texttt{actualCutArmK environment seed 16 4}$ while
$\texttt{actualCutArmK environment seed 16 8}\leq1$, so the proposed literal
dyadic comparison is false. This is an obstruction to our current formal event,
not to DKKLM's original cyclic theorem. Use genuine circular order or an
angular cut/gauge throughout `alternatingArmNumber` and `actualCutArmK`; see
[ACTUAL_CUT_ARM_OBSTRUCTION.md](ACTUAL_CUT_ARM_OBSTRUCTION.md).

After that repair or an exact bridge, retain the outermost-plus-circuit cut and
literal arm data, and prove the finite-volume comparison with Theorem 19.7 for
every $4\leq r\leq R/2$ before constructing the radius/count interfaces.
The rectangle decrement, quadratic arm estimate, and same-scale circuit
ordering remain open. [DKKLM, Section 19.2](https://arxiv.org/html/2603.06268v1#S19.SS2).


## Verification

Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474` checked the 24-module dependency
closure. Both new source modules and the audit passed with
`-DwarningAsError=true`. The [audit log](verification/OrderedRectangleCrossingsAudit.log)
contains 37 declaration reports. All report only `propext`,
`Classical.choice` or `Quot.sound`. The stripped-source checks passed.
The root imports and audit registration are included. Removing `open
Classical` to meet the root scanner required two local `classical`
tactic/definition changes in the component source; no theorem statement was
changed. A private overlay then passed both sources and their 37 audits.

After merging with the completed Gate A package, the complete incremental
root build and serial registry passed **1,652 modules and 1,038 audits**, with
**27,017 permitted nonempty axiom groups and 376 axiom-free reports**. Build
plus registry took **2,484 seconds (9 second build, 2,475 second cache-assisted
registry, not from empty)**. The frozen input digest is
`c38913e60a9fbeac70b236278ec105c8236082dd7bf0046b26ce3bb0d0a1466e`.
See `BUILD_1652_dependency_aware.log`, `verification/run-1652.log` and
`verification/final-1652-gate.json`. These checks cover the geometric and
bounded-width package; they do not establish the successive-pair estimate,
quadratic arm tail, complete `CrossingArmTails`, same-scale circuit interface,
`qip` or `thm:main`.

| Source file | Source SHA-256 | Checked `.olean` SHA-256 |
| --- | --- | --- |
| `SquareIce/Components/OrderedRectangleCrossings.lean` (with two local `classical` changes after merging) | `f47a77d8cca529a532ae60d5d9df058f2646da598006bddfffcb81a9eb3dd87c` | `122a85f48fbd0811e164aee118b98953333b527f1a3d0bf06731253476650442` |
| `SquareIce/TorusLimit/OrderedRectangleCrossings.lean` | `20ec619c212be915bf9a9d718bcbdbe765e49041d5080a254543d81d0350e525` | `e81431bdb8896a4252b5488b7b666338f9f244b5c6d118f41e63839217af34e8` |

The audit source and log SHA-256 digests are
`bbeb945eac03d62bf1bd40a87ebb6b06839115988520bf3749ba8045e6134caa` and
`d508551ba009bfe691e23e4fa8be85d7c95c667fb97716b78dad38ad1f5a2e82`, respectively.
