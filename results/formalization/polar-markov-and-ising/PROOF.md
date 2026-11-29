# Polar-domain Markov property and Ising lattice inequalities

## Polar domains at both zero windings

We work on the weighted auxiliary law with $c\geq1$ on the square torus
of side length $L$. A state consists of the arrows with both windings zero, a choice of
height at the origin in $\{0,2\}$, and the set of open even edges. We denote
this law by $\mu_0$. The equality `e8PMF_filter_zeroWindingEvent_image`
identifies its event probabilities with those of the full E8 law
conditioned on `zeroWindingEvent L`.

The definition `PolarDomain` specifies an interior and a signed even
boundary. Every nearest-neighbour face edge that leaves the interior has
its outside endpoint on this boundary. The origin is outside the interior.
The boundary has one designated face $p$ of positive sign and one designated
face $m$ of negative sign. On `PolarBoundaryHeight`, an integer height $h$
has constant values $h(p)$ and $h(m)$ on the respective boundary parts,
where $h(p)\in4\mathbb Z$ and $h(m)-h(p)\in\{-2,2\}$.
Using constancy of the height on signed agreement paths, we verify this
condition when two signed agreement arcs cover the boundary and one
diagonal joins the arcs. The theorem is `polarBoundaryHeight_of_signedArcs`.

For two states with heights $h$ and $k$ satisfying these boundary
conditions, choose $\varepsilon\in\{-1,1\}$ so that
$$
\varepsilon\big(k(m)-k(p)\big)=h(m)-h(p).
$$
The map $r\mapsto h(p)+\varepsilon(r-k(p))$ is an isometry and agrees with
$h$ on both boundary parts when applied to $k$. Its translation term is a
multiple of four, so it preserves the even spin $(-1)^{k(x)/2}$ on every
even face $x$. Using the transformed $k$ inside and the height $h$ outside,
we obtain a height with unit nearest-neighbour jumps and with both period
gains zero. The origin condition preserves the exterior gauge. We
construct its arrows with `zeroWindingEnvironmentOfHeight`.

The interior squares are those whose two odd faces are inside. At a square
whose odd diagonal crosses the boundary, the two even faces are outside.
On `PolarBoundaryEdges`, such an even edge is open precisely when its even
endpoints have equal height. At $c=1$, this condition follows from the
support of $\mu_0$.

For a square, let $A$ denote even agreement, $C$ odd agreement, and $B$ an
open even edge. Its contribution to the state weight is
$$
\begin{cases}
1 & \text{if }B\text{ and }A,\\
c-1 & \text{if }\neg B\text{ and }A\text{ and }C,\\
1 & \text{if }\neg B\text{ and }\neg A\text{ and }C,\\
0 & \text{otherwise}.
\end{cases}
$$
We verify the product formula even for states of weight zero. On an
interior square, both diagonal agreement indicators and the open-edge
state are inherited from the interior configuration. When both odd faces
are outside, all four heights and the open-edge state come from the
exterior configuration. On a square crossed by the boundary, the weight
is one. If the even endpoints disagree, the ice rule forces odd agreement.
Thus the exchange of the interiors of two polar states is an involution
preserving the product of their state weights.

Let $P$ denote the event `PolarBoundary`. Let $U$ be read from the interior
even spins and open edges and let $V$ be read from exterior heights and
exterior open edges. Summing over pairs of polar states and using the
involution, we obtain
$$
\mu_0(P\cap U)\mu_0(P\cap V)=\mu_0(P)\mu_0(P\cap U\cap V).
$$
If the two denominators are positive, we obtain the conditional identity
$$
\mu_0(U\mid P\cap V)=\mu_0(U\mid P).
$$
If $V$ fixes all exterior heights and exterior open edges to their values
in a polar state, then $V\subseteq P$ and the same identity holds with
$\mu_0(U\mid V)$ on the left. These statements are
`zeroWindingPMF_polar_markov`, `zeroWindingPMF_polar_conditional_fibre`,
and `e8PMF_polar_conditional_bothZero`. The identity supplies the Markov
step used in DKKLM (329) after the explored region and the relevant events
have been identified. [DKKLM, Lemma 14.13 and (329)](https://arxiv.org/abs/2603.06268v1)

## Ising lattice inequalities

Consider a finite graph with vertex set $F$ and edge set $J$. We write
$u_e,v_e$ for the endpoints of the edge indexed by $e\in J$. Let
$b\in\{0,1\}^J$ record whether the even dual edge is open. Write $H_b$ for
the linear subspace of $(\mathbb Z/2\mathbb Z)^F$ whose functions agree at
$u_e$ and $v_e$ whenever $b_e=0$. We denote its cardinality by $K(b)$.
Meets and joins of edge states and coupling parameters are taken pointwise.
We have
$$
H_{b\wedge d}=H_b\cap H_d
\quad\text{and}\quad H_b+H_d\subseteq H_{b\vee d}.
$$
Using the dimension formula, we obtain
$$
K(b)K(d)\le K(b\wedge d)K(b\vee d).
$$

For $a\in[0,1]^J$, define
$$
W_a(b)=K(b)\prod_{e\in J}\left(a_e\mathbf1_{\{b_e=1\}}+
(1-a_e)\mathbf1_{\{b_e=0\}}\right).
$$
The same lattice inequality with two different parameters holds for the
Bernoulli factors edge by edge. Therefore
$$
W_a(b)W_{a'}(d)\le W_{a\wedge a'}(b\wedge d)W_{a\vee a'}(b\vee d).
$$
By summing $W_a$, we obtain the Ising partition function in (264). For a fixed
colouring, the sum of the two Bernoulli alternatives on an edge is one if
its endpoints agree and is $a_e$ otherwise. The constant colouring has
weight one, and all summands are nonnegative for nonnegative parameters.
Using the four functions theorem, we obtain the lattice condition
in (272), positive association for the dual edge law, and its normalized
stochastic monotonicity in $a$. All these proofs include the endpoints
$a_e=0$ and $a_e=1$. [DKKLM, (263)–(272)](https://arxiv.org/abs/2603.06268v1)
[Mathlib's four functions theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SetFamily/FourFunctions.lean)

On the even torus we take $F$ to be the odd faces and use each square's
odd diagonal. The parameters in `torusSignedCoupling` are one for edges
revealed open with the specified sign, zero for the other revealed edges,
and $1/c$ for free agreements of the specified sign. We prove (271) for
the positive sign and its order-reversed version for the negative sign.
We also verify the lattice inequality for $c^{|A(\sigma)|}$ and multiply
the factors, including the indicator of the fixed even spins. The result
is `torusFactorizedEvenSpinWeight_lattice` for the expression in (269).
The identification of this expression with the marginal of `spinPMF`
requires the odd-spin completion and reveal interfaces stated in
[SCOPE.md](SCOPE.md).
