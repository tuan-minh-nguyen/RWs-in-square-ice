# The weighted E8 spin law on square tori

This continues Gate 2 of [HANDOFF_PIVOTAL_GATES.md](../HANDOFF_PIVOTAL_GATES.md).
The base commit is `878658535b1d7ec0e5be6b2b8539dfba3ccc9c37`. The
manuscript is [paper/main.tex](../../../paper/main.tex).

## Checked results

Let $L$ be a positive even torus period, and let $c\geq1$ be the
six-vertex parameter, with $a=b=1$. For a pair of checkerboard spin
fields, write $A$ for the even agreement edges and $D$ for the even
edges whose dual odd edges are agreement edges. Index the even edge
and its dual by their common midpoint. The ice rule gives $A\cup D$
equal to the set of all edge indices. Write $B$ for the open even
edges. On the E8 sector, the two edge conditions in Definition 18.1
are $B\subseteq A$ and $B\cup D$ equal to the set of all indices.
[DKKLM, Definition 18.1, equations (311)–(315)](https://arxiv.org/pdf/2603.06268v1#page=73).

For every such $B$, set $C=A\setminus B$. The allowed sets $C$ are
exactly the subsets of $A\cap D$. The weight of $B$ in (315) is
$$c^{|A|}(1/c)^{|B|}(1-1/c)^{|C|}=(c-1)^{|C|}.$$
Consequently, the sum over open sets is
$$\sum_{C\subseteq A\cap D}(c-1)^{|C|}=c^{|A\cap D|}.$$
`sum_auxiliaryWeight` verifies this identity. The weights retain the
optional edge choices at $c>1$. At $c=1$, the only positive-weight
choice is $B=A$.

The theorem `hasEightPeriodGains_iff_same_residue` verifies that the
two fundamental height gains in $8\mathbb Z$ are equivalent to a gain
in $8\mathbb Z$ between any two lifts of the same torus face. We
reconstruct the actual torus arrows from any height lift satisfying
this condition. Two lifted values of an arrow with the same residue
can differ only by a multiple of eight, and each is $1$ or $-1$, so
the arrow is well-defined on the torus. The local ice condition then
descends. Conversely, the two choices of height at zero for each E8
arrow field produce the two unpinned spin fields, and the spins
determine the arrows and the choice of height at zero.

| File | Main result |
| --- | --- |
| `SquareIce/TorusLimit/DKKLMAuxiliary.lean` | Actual period constraint and cancellation and summation of the auxiliary weights |
| `SquareIce/TorusLimit/DKKLMAuxiliaryLaw.lean` | `normalizer_eq`, `filter_zeroWindingEvent_apply`, and `zeroWindingPMF_one_arrow_measure` |
| `SquareIce/TorusLimit/DKKLMSpinProjection.lean` | `torusSpin_vertexMod`, both agreement-set identifications, and `toSpinState_injective` |
| `SquareIce/TorusLimit/DKKLMSpinLaw.lean` | `isE8SpinField_iff_exists_torusSpin` and `spinPMF_apply_eq_weight` on the full finite spin and edge space |

The full normalizing sum is twice the sum of $c^{|A\cap D|}$ over the
E8 arrow fields. For the restriction to both zero windings, the sum
is over exactly the both-zero-winding arrow fields. Lean proves both
normalizers positive and proves that `PMF.filter` on the full ensemble
produces the latter law. At $c=1$ the restricted normalizer is
$2|\Omega_0|$, where $\Omega_0$ is the actual finite zero-winding arrow
space. The marginal on arrows is `zeroWindingMeasure L`, and forgetting
the open edges retains the canonical uniform two-gauge law.

## Next proof on the E8 law

For fixed even spins and an open set $B\subseteq A$, let $B^+$ and $B^-$
be the open even edges of the two signs. For each sign, take the graph
on odd faces with the dual edges of the even edges outside $B^+$ or
$B^-$, respectively. Denote the two component counts by $f_+$ and $f_-$.
The next Lean target is that the number of E8 odd-spin completions of
these fixed even spins and open edges is $2^{f_++f_-}/2$. This accounts
for the factors in DKKLM (261) on the torus. The following argument
specifies the maps to formalize. [DKKLM, Lemma 18.5 and equation (261)](https://arxiv.org/pdf/2603.06268v1#page=74).

1. Take a height modulo eight and at each odd face assign the pair
   $(\zeta^+,\zeta^-)$ by the table below. Their product is the odd spin.

   | Odd height modulo eight | $\zeta^+$ | $\zeta^-$ |
   | --- | --- | --- |
   | $1$ | $+$ | $+$ |
   | $3$ | $+$ | $-$ |
   | $5$ | $-$ | $-$ |
   | $7$ | $-$ | $+$ |

2. At an even face of sign plus, $\zeta^-$ is constant on its four odd
   neighbours. At an even face of sign minus, $\zeta^+$ is constant
   there. If $\zeta^+$ changes across an odd edge, both even endpoints
   of the dual edge have sign plus and $\zeta^-$ is constant across the
   odd edge. The odd spin then changes, so the dual edge belongs to
   $B^+$. Apply the same reasoning with the signs exchanged for
   $\zeta^-$.
3. Conversely, take $\zeta^+$ and $\zeta^-$ constant on the components
   of their respective odd graphs. The table fixes the odd heights.
   At an even face of sign plus, set the height to $0$ or $4$ according
   as the common $\zeta^-$ on its four neighbours is plus or minus.
   At an even face of sign minus, use $2$ or $6$ according to $\zeta^+$.
   These choices give increments $\pm1$ modulo eight. On the plane,
   the sum of the signed unit increments around a unit square belongs
   to $8\mathbb Z\cap[-4,4]=\{0\}$, so they integrate to a height.
   Torus period gains are multiples of eight. Across a dual of any
   closed even edge, both $\zeta$ fields are constant, hence the odd
   spins agree as required.
4. A prescribed spin pair fixes the height modulo four. It has exactly
   two lifts modulo eight in the E8 sector, since the nearest-neighbour
   increments already agree and the lifts differ by a constant $0$
   or $4$ modulo eight. Counting the independently chosen signs on
   the two component families then gives $2^{f_++f_-}/2$.

This is the modulo-eight decomposition of Glazman and Lammers,
Section 5, Step 2, with the fixed open sets of Definition 18.1 retained.
[Glazman and Lammers, equations (47)–(49)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11982171/).

After this count, formalize the conditioned even-spin and signed-edge
law for the precise reveal events in Proposition 15.4, then the
partial-circuit comparison of Lemma 19.4. For the restriction to both
zero windings, the checked normalizing ratio is exact at each volume.
A uniform probability comparison for the partially explored region
under that restriction remains open. The cyclic arm repair, adaptive
highest-path blocker, common-law crossing and arm tails, and the paper's
main theorem also remain open.
