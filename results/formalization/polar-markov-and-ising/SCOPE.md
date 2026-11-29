# Verified scope and remaining statements

## Verified Lean results

| Module | Results |
| --- | --- |
| [`DKKLMPolarDomain.lean`](../../../SquareIce/TorusLimit/DKKLMPolarDomain.lean) | Two signed arcs and a diagonal joining them determine the boundary levels. Interior exchange preserves unit jumps, both periods, and the interior even spins. |
| [`DKKLMPolarWeight.lean`](../../../SquareIce/TorusLimit/DKKLMPolarWeight.lean) | Exact product formula for the auxiliary weight and invariance of the product of two state weights under interior exchange. At $c=1$, a positive-mass state satisfies the boundary-edge requirement. |
| [`DKKLMPolarMarkov.lean`](../../../SquareIce/TorusLimit/DKKLMPolarMarkov.lean) | Conditional independence on a polar domain for the actual weighted law. The exterior fibre fixes the actual integer heights and exterior open edges. The same identity holds in `e8PMF.filter (zeroWindingEvent L)`. |
| [`DKKLMIsingLattice.lean`](../../../SquareIce/TorusLimit/DKKLMIsingLattice.lean) | Lattice condition for the Ising partition function, positivity of its normalizing sum, positive association, and normalized stochastic monotonicity for the dual edge law. |
| [`DKKLMTorusIsingFactors.lean`](../../../SquareIce/TorusLimit/DKKLMTorusIsingFactors.lean) | The signed couplings use the actual odd diagonal of each square of the even torus. The factorized weight in (269), with fixed even spins and revealed edges, satisfies the lattice condition. |

The polar-domain result assumes that the origin lies in the exterior,
that nearest-neighbour edges leaving the interior meet the signed even
boundary, and that a square with one odd face on each side has its even
edge open exactly when the two even heights agree. The conditional
statements require positive denominators. The Markov identity applies for
all $c\geq1$ and retains both zero windings even when an exterior event is
read from heights and auxiliary edges. [DKKLM, Lemma 14.13](https://arxiv.org/abs/2603.06268v1)

## Required interfaces

Let $A(\sigma)$ be the even agreements of an even spin field $\sigma$, and
let $D(\eta)$ be the odd agreements of an odd spin field $\eta$. Both sets
are indexed by the unit squares. For $B\subseteq A(\sigma)$, let $B^+$ and
$B^-$ be the sets of open edges of each sign in $B$. Write $b^+$ and $b^-$
for their Boolean membership functions. Let $u$ and $v$ be the first and
second endpoints of `torusOddDiagonal`. The precise completion statement
needed by the proof of Lemma 18.5 is
$$
2\,\big|\{\eta:(\sigma,\eta)\in E_8,\ B\cup D(\eta)=\text{all squares}\}\big|
= \operatorname{constantSpinCount}(u,v,b^+)\,
\operatorname{constantSpinCount}(u,v,b^-).
$$
Here the cardinality is on the actual odd spin fields, with both period
gains constrained to lie in $8\mathbb Z$ by `IsE8SpinField`. This is the
completion count in Kimi's assignment.

The reveal theorem needed next has the following form. The event fixes
even spins $\xi$ on a set $R$ containing both endpoints of every edge in
$Q$, and fixes the states of the edges in $Q$. The open revealed edges
have signs $Q^+$ and $Q^-$, and the closed revealed edges are $Q^0$. For a
reveal of positive mass, identify the unnormalized conditional weight
of the projected even spins and the two signed open edge fields as the
product of the reveal indicator, $c^{|A(\sigma)|}$, the two
`dualIsingWeight` factors with parameters
`torusSignedCoupling true Q Qplus (1/c) σ` and
`torusSignedCoupling false Q Qminus (1/c) σ`, and a scalar depending only
on the reveal and $c$. Using the constants in (262), that scalar is
$$
\tfrac12(c^{-1})^{|Q^+|+|Q^-|}
(1-c^{-1})^{|Q^0\cap A(\xi)|},
$$
when the weight is computed from the unnormalized `spinStateWeight`.
Only the endpoints of $Q^0$ enter $Q^0\cap A(\xi)$. A PMF identity must
also include the E8 normalizer and the conditioning event's mass. This
interface makes the contracted law on the even spins proportional to
`torusFactorizedEvenSpinWeight`. It also identifies the two signed edge
laws conditional on the even spins, with their two normalizing sums.
The reveal decomposition and exact finite normalization belong to
Kimi's assignment. The lattice inequalities in this commit apply to the
identified factors once those equalities are established. [DKKLM, Proposition 15.4 and Lemma 18.5](https://arxiv.org/abs/2603.06268v1)

## Remaining probabilistic and geometric work

1. Complete the actual E8 conditional FKG theorem after identifying the
   spin marginal and conditional signed edge laws. Keep the reveal
   consistency, positivity, and denominator hypotheses explicit. The
   extra constraint `zeroWindingEvent L` requires a separate argument
   whenever FKG or a circuit estimate is transferred to both zero windings.
2. For Lemma 19.4, identify the actual explored region with the hypotheses
   of the polar Markov theorem and verify which portions of the completed
   circuit event are measured on each side. The Markov identity addresses
   the equality in (329). The homogeneous boundary Markov step, the
   comparison in (330), and the volume-uniform bound in (331) remain to be
   connected for the explored regions with both windings zero. An origin
   inside such a region also requires changing the reference face or proving
   a version of the identity with a different normalization.
3. On every relevant positive-mass exterior fibre, prove the protective
   event's inclusion in $O\cap E$ and its disjointness from $N$. Prove
   $\delta\,\kappa_\omega(O\cap E)\leq\kappa_\omega(B)$ for a positive
   $\delta$ independent of volume, width, direction, centre, and the remote
   event. Use the reviewed adaptive-fibre decrement only after this estimate
   is established.

The 8-torus winding-measurability obstruction and the 4-torus cardinality
counterexample remain constraints on this work. The Open Math OS reviewed
`.ultramath` sources were unavailable in the checkout used for verification.
The canonical `ZeroWindingAdaptiveExteriorDLR` and `OrderedPairDecrement`
interfaces were inspected on the baseline commit.

## Verification and integration

The source baseline was `0d583567b3e330f3ad45b43cf3215a318f955005`.
The new sources and `DKKLMPolarAndIsingAudit.lean` compiled with warnings
fatal under Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. The audit enumerates 233
declarations of the five modules, including private and generated
declarations, and accepts only `propext`, `Classical.choice`, and
`Quot.sound`.

The repository's full incremental build stopped on the baseline
`ENNReal.coe_lt_coe_of_lt` deprecation in
`Carleson/TwoSidedCarleson/WeakCalderonZygmund.lean` with warnings fatal.
The serial audit registry could not complete in the partial checkout.
The new audit is runnable on its own. Root import and registry integration
belong to Kimi's workstream.
