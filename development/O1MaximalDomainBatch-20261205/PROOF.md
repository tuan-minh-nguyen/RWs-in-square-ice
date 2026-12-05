# Maximal even-domain exploration and exact-zero annular attempts

This batch addresses the missing geometry of the finite coupling in O1. It is a proof and Lean development candidate, not a verified completion. Base of the mathematical sources: `a3a51eeb8dfa0bbc6520118cdf78dee49f4b267f`. We use Ray–Spinka, *Proper 3-colorings of Z² are Bernoulli*, arXiv:2004.00028v1, Sections 3.1–3.2, 4.1, Proposition 4.1, Corollary 4.2 and Section 4.2, https://arxiv.org/html/2004.00028v1. In particular we use their stated essential-loop sign law and count estimates. We do not assume the whole-box coupling or the manuscript's local-mixing estimate.

## 1. A finite domain search without circuit ordering

Let F be a finite simply connected lattice set, v a vertex in F, and P a set of permitted boundary vertices. Here simply connected means that the induced nearest-neighbour graphs on F and its complement are connected. We consider finite simply connected sets E contained in F, containing v, with internal boundary ∂E contained in the even lattice and in P.

For two such sets E and G, let U=E∪G. Fix a vertex a outside F and let H be the complement of the connected component of a in Z²\U. Since E and G meet at v, U is connected. Since F has connected complement, H⊆F. Each added component of Z²\U has a nearest-neighbour path to U: take a path to U and stop at its first vertex in U. Before that first visit it cannot leave the added component. Thus H is connected, and its complement is connected by construction. If x∈∂H, choose a neighbour y outside H. If x were outside U, the edge from x to y would connect x to the exterior component of Z²\U, a contradiction. Hence x∈U and y∉U. Consequently

    ∂H ⊆ ∂U ⊆ ∂E ∪ ∂G.

In particular H is another permitted even domain. The family of domains is finite and closed under taking such upper bounds. Its maximum-cardinality element is therefore its unique inclusion maximum, when the family is nonempty.

Suppose now that a height function is revealed only at the vertices in S. For a prescribed predicate g(x) on the height at x (e.g. |h(x)|=0 or |h(x)|≡0 mod 6), replace the allowed boundary set P by

    P_S = {x∈P: x∉S or g(x)}.

The possible domains are exactly the preceding family with P_S. Find their inclusion maximum E_S. If none exists, no actual domain exists. If ∂E_S⊆S, E_S is the largest actual domain. Otherwise reveal one vertex x∈∂E_S\S and repeat. The query is determined by the observed values only. Every actual domain G is contained in E_S, so x∈G implies x∈∂G, because x has a neighbour outside E_S and hence outside G. Thus no query reveals a strict interior vertex of any actual domain. Every query adds one vertex of F to S; at most |F\S| queries occur. The terminal selection is stable under all changes of the selected strict interior, since the same observation sequence and answer are then obtained. All these assertions concern the actual finite search rather than an arbitrary selection rule.

If the boundary is restricted to F\I for a connected nonempty set I containing v, then I is contained in the strict interior of every candidate. Indeed any path in I from v to a vertex outside E would encounter an internal boundary vertex of E in I. In this search no vertex of I is queried, including when no candidate exists. This last observation is essential for the unsuccessful exact-zero attempt below.

For a simply connected even domain E whose boundary heights are all multiples of six, reduce h|E modulo three. This is a proper colouring with colour zero on ∂E. Using the finite height–colouring bijection (the existing `FiniteAlternating.heightColorEquiv`), we obtain a height g with zero boundary and the same colouring. Adjacent differences of h and g are ±1 and coincide modulo three, so they coincide as integers. Connectedness gives h=g+H for a constant H, necessarily in 6Z. Thus the new domain has one constant boundary height, with no need to prove that the boundary is a simple polygon. Revealing the signed exterior and subtracting H identifies the conditional interior with the uniform zero-boundary height law by the literal finite splice bijection.

## 2. One iteration with a protected exact-zero attempt

Write Q_k=[-k,k]²∩Z² (translated if the target is not the origin). At a retained history let A,B be the two current even domains, with B⊆A, and let the conditional marginal height laws on them be the uniform zero-boundary laws. The heights are normalized by subtracting multiples of six. Let s be the largest nonnegative integer with Q_{2^s}⊆B, using -1 if no such square exists. Choose a fixed integer a≥1, to be specified below. We only need attempts for s≥a and in the protected large-scale range.

Use the common-domain padding and exact absolute-observation coupling from the preceding batch. The lower field is padded on A by height zero at exterior even vertices and independent signs ±1 at exterior odd vertices. On the complement of the strict interior of B, the upper absolute observations dominate the padded lower observations by parity. On the common finite domain A, successive coupled absolute observations have the individual exact conditional laws and are ordered. This is the role of the literal adapted boundary comparison in Ray–Spinka Proposition 3.4 and the preceding exact-observation recursion. It is important that we do not discard sign connections through the observed exterior.

First perform the maximal-domain search of Section 1 in the cap Q_{2^s}, permitting only boundary vertices outside I=Q_{2^{s-a}}, with the predicate |h|=0 for the upper field. At each query reveal the absolute height of both fields using their ordered one-site coupling. If a domain is found, it contains I in its strict interior; the lower field is also zero on its boundary. Reveal the individual signed exteriors and use the same uniform zero-boundary interior for both. This is successful coupling on the entire I.

If no such domain exists, every query in that attempt was outside I. Now search for a maximal domain with boundary height zero modulo six in the cap I (the boundary need no longer avoid I). Use the same ordered observations of the upper and lower fields. If none exists, stop with failure. Otherwise denote the result A'. All queries to date are outside the strict interior of A'. Search for a maximal zero-mod-six boundary domain B'⊆A' in the lower field alone; complete the remaining signed exteriors of both fields individually. If this last search fails, stop with failure. Otherwise B'⊆A'⊆I⊆B, and the two normalized interior marginal laws are again uniform zero-boundary height laws. This is a genuine finite adaptive recursion on the original height carriers. It is not a claim that the conditional law of a pre-sampled globally ordered pair retains its order under arbitrary joint conditioning.

A source level loop enclosing the target and contained in a test square is used only through its enclosed finite simply connected even domain with the same boundary level. This is the standard enclosed domain in Ray–Spinka Sections 4.1–4.2. The native conversion of source simple-loop certificates to these even-domain carriers, including the strict enclosure of a disjoint inner square, must be checked. The new construction needs no assertion that the selected maximal domain is represented by a unique outermost simple circuit.

## 3. Scale loss and a uniform chance of success

Set S=s+1 with zero at failure, and freeze after success or failure. When s≥a+2u with u≥1, suppose the upper field contains a zero-mod-six loop in the annulus between Q_{2^{s-a-u}} and Q_{2^{s-a}}, and the lower field contains such a loop between Q_{2^{s-a-2u}} and Q_{2^{s-a-u}}. If the exact-zero attempt succeeded, the retained domain contains I. Otherwise the upper fallback maximum contains Q_{2^{s-a-u}} and the lower fallback maximum contains Q_{2^{s-a-2u}}. Therefore the scale loss is at most a+2u. When s<a+2u the event of loss at least a+2u+1 is empty. By Corollary 4.2 and a union bound in the two conditional marginals *at the start of the step*, we obtain

    P(S_i−S_{i+1}≥a+2u+1 | F_i) ≤ 2C exp(−c u).

This uses no estimate conditional on the failure of the first attempt. All choices are on the original coupled observations. Thus the conditional exponential moment of a loss is bounded by a constant M, for sufficiently small fixed θ>0. The fixed attempt width a only changes M.

Choose a large enough that Proposition 4.1 (4.2) ensures that the probability of at least two essential loops wholly inside an annulus of ratio 2^a is at least 3/4, provided the inner radius is at least 200. Next choose u_0 large enough that the preceding loss bound is at most 1/2, and set b=a+2u_0. At the first of two attempts, either we succeed, or on an event of conditional probability at least 1/2 we retain nested domains A',B' and a new scale s'≥s−b. On this latter event A'⊆B and the original B did not contain Q_{2^{s+1}}. Hence

    Q_{2^{s'}} ⊆ A',
    A' does not contain Q_{2^{s'+b+1}}.

At the next attempt apply Proposition 4.1 to the uniform zero-boundary upper height on A'. Let N' count essential loops not contained in Q_{2^{s'}}. By the source's argument for Corollary 4.3, all such loops intersect the outer annulus with ratio 2^{b+1}; the upper count tail (4.1) supplies an integer B_0 such that P(N'≤B_0)≥3/4, uniformly over these domains at sufficiently large scales. The probability of the joint count event

    N'≤B_0, and at least two essential loops wholly in
    Q_{2^{s'}}\Q_{2^{s'-a}}

is at least 1/2. Both the first and second essential loops inside the outer square enclose the inner square on this event, by nesting. Put n=N'+1+1_{N' even}; it is the first even time strictly after N'. Conditional on the entire essential-loop geometry, the heights divided by two are the simple symmetric walk of Ray–Spinka Section 4.1. In particular the conditional probability of a return to zero at n is at least 2^{-(B_0+2)}, by choosing one alternating sign path of the even length n. The return loop is either the first or the second essential loop inside the outer square. It is an exact-zero loop enclosing the inner square. We obtain a uniform success probability at the next attempt of at least

    p = 2^{-(B_0+3)} > 0.

This does not depend on identifying the first zero-mod-six nonessential loop. The exact-zero search succeeds whenever any such exact-zero loop exists. There is no circular choice of a and b: choose a using only the lower count estimate, then b from the loss estimate, then B_0 using the upper count estimate for the resulting fixed outer ratio.

Taking the protection threshold sufficiently large ensures that s'−a has inner radius at least 200 on the controlled-loss event. Consequently, conditioned on the initial retained history in the protected range, we obtain a success probability at least p/2 within two attempts (count success even if it occurs below the protection threshold; the scale-exit event is bounded separately). The existing protected-iteration MGF and geometric non-success arguments apply with the changed universal M and p/2, provided the stopped recursion is instantiated on the actual histories. The fixed initial extra loss from the prior batch changes only a constant. In particular no factor depending on the number of observed vertices is introduced.

## 4. Exterior independence, exhaustion, and the exact remaining inputs

Initially use the independent one-sided zero-mod-six search in the larger law, inside the fixed smaller even domain, and reveal its whole signed exterior. The smaller original law is untouched. On finding a domain, normalize its boundary by a multiple of six and interchange the roles so the current smaller domain is contained in the other current domain. Otherwise finish with independent samples and record failure. The first exterior outside the prescribed original mixing box is a function of this initial signed observation. Every subsequent finite transition preserves each conditional marginal. Thus the second original configuration has its fixed marginal conditionally on this initial signed observation and is independent of the first exterior. On a successful step before scale exit, all colours on the protected box agree.

Choose m proportional to log(t/r), use the preceding uniform exponential moment and two-attempt success, and apply the accepted protected-power calculation. Then use the accepted conditional second resampling and subsequential limit arguments. This is a mathematical proof route for the cardinality-free coupling, conditional only on the precise source inputs and the native correspondence/recursion constructions just specified. It is not a completed Lean proof: the following remain to be checked and combined on the pinned toolchain:

- native finite simply connected square caps and enclosed-domain conversion for actual source level loops, including strict inner enclosure;
- verified finite ordered observations and exact signed-exterior splice from the prior batch, followed by the actual stopped probability law for this new two-search iteration;
- source fair-sign/count law applicability to the actual finite normalized height laws, followed by the bounded return and conditional loss inputs of the existing protected-power consumer;
- integration with the limit law, and the other O1 component, parent, circuit-count and sector obligations (E1/E3/E4/E5).

The new maximal-domain search has no conjectural topological assumption other than the defining connectedness of its cap and candidate domains. The exact finite tests are regression checks, not formal certificates. The Lean files have not been elaborated locally.

## 5. Direct conversion of certified enclosing loops

Let C be the finite enclosed set of a certified level loop, with target v∈C, and suppose C⊆F for a finite simply connected cap F. Let U be the nearest-neighbour component of v in C. If x∈∂U and y∉U is a neighbour, then y∉C: otherwise the edge joins y to U. Thus ∂U⊆∂C. The existing `mem_circuit_of_adjacent_not_mem` proves ∂C is contained in the certified circuit. Applying the filled-component construction gives H⊆F, finite simply connected, with ∂H⊆∂U⊆∂C. Every even prescribed circuit value is inherited by ∂H. Any connected protected set I⊆C containing v belongs to U and hence H; if I avoids the circuit then I avoids ∂H. This proves the native conversion without a simple-polygon description of H, and without assuming that the entire certified enclosure is connected. The new file `RaySpinkaCertifiedEvenDomain.lean` implements this argument; its elaboration is still required. It does not establish the source-to-native certificate itself, or source probability-law applicability. The finite test exhausts all 4096 target-containing subsets of the radius-two diamond.
