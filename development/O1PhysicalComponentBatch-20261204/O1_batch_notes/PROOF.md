# Physical-component nesting and the same-scale crossing estimate

Source revision: `bc0dfbf1d2df29e819774c4d5fb53a78b61bf43d`.

Status: mathematical proof and unelaborated Lean candidates. This document does not certify a Lean build, and the full O1 obligation remains open. The notation for signed potentials below is the convention in the existing Lean implementation.

## 1. Deterministic physical-component geometry

Let h be a normalized height function. Write C for a finite physical odd-face component, not an odd seed. Write v_C for any representative in C, a_C for the component form, chi_C for its finite-support primitive, F_C for its discrete filled region, Gamma_C for its exhaustive exterior agreement circuit, and I_C for the bounded Jordan interior of Gamma_C. For even u and adjacent odd v,

    a_C(u,v) = sigma_even(u) 1_{v in C}.

The form on the reverse edge is its negative. Write k_C = chi_C(v_C). We use the existing verified results that k_C is in {-1,1}, chi_C takes values in {0,k_C,2k_C}, C is contained in F_C, and a nonzero chi_C at a vertex implies membership in I_C. The potential is zero at the exterior anchor and at every vertex of Gamma_C; the even spin on Gamma_C is k_C. At an even vertex its only possible values are 0 and 2k_C. These are the signed-potential convention in `ActualComponentPotentialValues.lean` and `PlanarExternalEnclosure.lean`; multiplying by k_C gives the corresponding unsigned potential. The height derivative is reconstructed using the actual odd spin on C as the multiplier of a_C.

**Cross-potential constancy.** For any physical components C,D and any v in D,

    chi_C(v) = chi_C(v_D).

Indeed, for an open odd diagonal step v,w, both endpoints belong to C or neither belongs to C. Choosing their common even neighbor u, we have a_C(u,v)=a_C(u,w), so chi_C(v)=chi_C(w). We apply this identity along a path in D. If C != D, every even neighbor u of D has the same value chi_C(v_D), since the edge from u to D has zero a_C. In particular, this is true at every vertex of Gamma_D, by the exterior edge characterization.

**Transfer of paths.** Suppose a path from x to y has zero a_C on every edge and chi_C(x) != chi_C(v_D). Along this path chi_C is constant. Hence no odd vertex of the path belongs to D, by cross-potential constancy. Every edge also has zero a_D. We obtain chi_D(x)=chi_D(y).

**Strict fill inclusion.** If C != D and chi_C(v_D) != 0, then F_D is a strict subset of F_C. For any x outside F_C, choose a C-zero path from x to the C exterior anchor. Its chi_C value is zero. Choose a vertex z outside the finite excluded sets of both components. Joining x to z via the C anchor, we obtain a C-zero path. Using transfer of paths, it is D-zero. The existing D exterior path from z to its anchor completes a D-zero path from x to the D anchor, proving x outside F_D.

For strictness, choose an exterior even neighbor u of C and adjacent v in C such that u is outside F_C (the existing exterior-boundary lemma supplies such a pair). Then u is outside F_D, and a_D(u,v)=0 since v is not in D. Thus v is outside F_D but belongs to F_C. Consequently,

    chi_C(v_D) != 0  =>  F_D proper-subset F_C, chi_D(v_C)=0.

The second conclusion follows by contradiction from the reverse strict inclusion.

**Cross-potential dichotomy.** If chi_C(x) != 0, the existing component-potential path-cover theorem provides a C-zero path from x to a vertex of C or an even neighbor of C; the alternative of a path to the exterior anchor contradicts chi_C(x) != 0. Suppose also C != D and chi_C(x) != chi_C(v_D). Using transfer of paths and cross-potential constancy at its endpoint, we obtain

    chi_D(x) = chi_D(v_C).

In particular, if C and D are active at x, their two cross-potentials cannot both vanish. Combining with strict fill inclusion, we obtain exactly one of chi_C(v_D), chi_D(v_C) nonzero. If chi_C(v_D) != 0 and D is active at x, the same comparison with C,D interchanged gives chi_C(x)=chi_C(v_D), without requiring beforehand that C is active at x.

**Strict nesting, including equal exterior signs.** If Gamma_C and Gamma_D intersect, the planar agreement-path intersection lemma provides a common even vertex a. Since chi_C and chi_D vanish on their own exterior circuits, cross-potential constancy on the other circuit forces both cross-potentials to vanish. This contradicts the dichotomy at a common active face x. Thus all distinct active exterior circuits are trace-disjoint. Since both bounded Jordan interiors contain x, using the verified disjoint-circuit nesting and strictness lemmas, we obtain one of I_C proper-subset I_D or I_D proper-subset I_C. If chi_C(v_D) != 0, every exterior vertex of D has nonzero chi_C and lies in I_C, whereas it lies on the boundary of I_D. Therefore I_C cannot be contained in I_D. We have proved, at a common active face,

    I_D proper-subset I_C  iff  chi_C(v_D) != 0,
    I_D proper-subset I_C  =>   F_D proper-subset F_C.

No sign-difference hypothesis occurs here.

**Consecutive sign alternation.** If C is active at x and a is a vertex of Gamma_C, then for every finite physical component K,

    chi_K(a) != 0  iff  chi_K(x) != 0 and I_C proper-subset I_K.       (1)

For K=C both sides are false. For K != C, use cross-potential constancy and the preceding comparison at x, followed by the nesting criterion. Suppose C,D are consecutive in the active order with I_C proper-subset I_D. Choose vertices a in Gamma_C and b in Gamma_D. For K != D, (1) and consecutiveness show that chi_K(a) and chi_K(b) are either both zero or both nonzero. As a,b are even, the latter values are both 2k_K. Hence

    chi_K(a)-chi_K(b) = 0  (K != D),
    chi_D(a)-chi_D(b) = 2k_D.

Choose a finite nearest-neighbor path from b to a. If all odd components are finite, every edge of the path is assigned to the unique physical component containing its odd endpoint. Let S be the finite set of these components. Summing the exact edge reconstruction and using that the potentials of all components outside S have equal values at both endpoints, we obtain

    h(a)-h(b) = sum_{K in S} sigma_odd(v_K)[chi_K(a)-chi_K(b)]
              = 2 sigma_odd(v_D) k_D.

The last expression is either +2 or -2. Thus the even spins at a and b are opposite, i.e. k_D=-k_C. This is a finite sum, not an assumed summable infinite height expansion.

There is a local version not requiring finiteness of every odd component in the environment. Starting at a, choose a nearest-neighbor path to a point outside I_D and stop at the first intersection with Gamma_D. Each agreement diagonal intersects a nearest-neighbor lattice edge only at a lattice endpoint; thus the stopped path ends at an even vertex b of Gamma_D. Every odd vertex before b belongs to I_D, and its odd component cannot cross the enclosing agreement circuit. It is finite by circuit separation. The same finite-path reconstruction applies. The draft implements the all-finite version; the local version still needs Lean implementation, including the first-intersection statement.

**Parent.** If C is active and there is an outer active D, the active components between C and D (including D, excluding C) form a nonempty finite family: each has a distinct representative in F_D by strict fill inclusion. The nesting order is total on this family, so its minimum is the unique immediate outer active component of C in the full family. The previous argument proves its sign is -k_C. This finite-interval argument does not require the entire active family to be finite.

## 2. Measurable geometry and physical bands

For any finite physical component C, the closure of its planar component is the union of the closed odd diamonds of its vertices. The verified component identification and diamond-closure inclusion prove both inclusions. Consequently the closure and filled planar region depend only on the finite set C. Using the exterior-side characterization, the complete exterior edge set also depends only on C. This is the assertion in `O1ExteriorComponentInvariance.lean`.

For a fixed list of vertices, require both that it be a valid signed circuit and that its undirected edges be exactly the exterior edge set. This event persists under a finite-height observation: use the existing component-data persistence on a box and the signed-circuit persistence on the list vertices. We may select the least natural code among valid exterior lists and extend by a default off the finite event. This is measurable. In addition, the least natural code of an odd seed in its component gives a unique canonical representative. Activity, the comparison of the two circuit codes, and the absence of a third active representative strictly between them are measurable (the latter is a countable intersection). On the event of parent existence, select the least code of a parent. Uniqueness identifies this selection with the immediate outer active component.

The code-based Jordan interior must still be identified with the existing enclosure interior in Lean. Mathematically both polygons have the same boundary, the union of the segments corresponding to the complete exterior edge set. Their bounded complementary regions coincide. The parent existence and least-code parent selector also still require Lean declarations.

For a finite seed band, take the image of the active seed set under the physical-component map, rather than enumerate seeds individually. When the seeds are complete, this image contains precisely the active components with t<r(C)<=2t. The verified duplicate-free source-count equality identifies its cardinality with `sourceSameScaleCount`. The strict fill order gives radius monotonicity; hence this family is an interval of the full active order. Its finite enumeration has alternating signs. The seed-normalized sums remain unchanged; the sum of the weights 1/|C| over all seeds of C is one.

## 3. Same-scale crossing geometry

The following is a mathematical proof of the remaining ordered-path extraction in `ActualSameScaleCrossingBridge.lean`, not a Lean implementation of that extraction.

Let N_t(x) count the physical components active at x with t<r(C)<=2t, with r(C)=1+diam_infinity(F_C), and t>=32. Let n=floor(t/8). The four rectangles are the rotations of x+[n,2n] times [-24n,24n].

First, F_C is contained in the axis-aligned bounding rectangle of C: from any lattice vertex strictly outside this rectangle, follow a straight lattice path away from C until outside the finite excluded set. Every edge has zero a_C, so that vertex is outside F_C. Since C is contained in F_C, we have diam_infinity(F_C)=diam_infinity(C). Every exterior circuit vertex is adjacent to C. For an active component with r(C)<=2t, x belongs to F_C and thus C is contained in Q_{2t-1}(x). Every vertex of Gamma_C belongs to Q_{2t}(x). This is the sharper bound needed for the actual rectangle constants.

If N_t(x)>0, let C_1 be the innermost component of the band. Since diam_infinity(C_1)>t-1 and x belongs to F_{C_1}, some y in C_1 has signed displacement in one of the four axis directions greater than (t-1)/2>2n. Both x,y lie in I_{C_1} and all larger interiors of the band. Fix this direction. Each exterior circuit has minimum progress less than n and maximum progress greater than 2n in that direction. All its transverse coordinates are of absolute value at most 2t<24n, since n>t/8-1 and t>=32.

Take the two arcs between a minimum-progress and maximum-progress vertex. In each arc select the part after the last hit of progress n before the first hit of progress 2n. Every edge changes progress by exactly one, so the selected part starts and ends at lattice vertices, stays inside the rectangle, and its interior does not hit its left or right side. Thus each circuit has a short crossing.

**Ordering the selected crossings.** Rotate the coordinates to the east rectangle. Suppose gamma is a selected short crossing of one circuit, with interior strictly between the two vertical sides. It lies strictly in the interior of the next outer circuit Gamma, by disjointness and nesting. Cut the rectangle at progress n+epsilon and 2n-epsilon, where 0<epsilon<1/2. The restriction of gamma to the trimmed rectangle is a simple crosscut from the left cut to the right cut. It separates the rectangle into upper and lower regions (apply the Jordan theorem after adjoining the upper rectangle boundary). The outer circuit is disjoint from gamma and from the horizontal upper and lower sides. Along the left cut from the endpoint of gamma to the top boundary, we start in I_Gamma and finish outside it. The cut misses all circuit vertices, and its intersections with the circuit are transversal. At each intersection the Jordan side changes. Hence the number of intersections in this segment is odd.

The parts of Gamma in the upper region of the trimmed rectangle are arcs with endpoints on its vertical cuts (any closed component contributes no endpoints). Arcs with both endpoints on the left contribute two to the above count. Since the count is odd, some arc joins the left cut to the right cut. Extend its two endpoints along their diagonal edges to the original vertical sides. The resulting short crossing stays in the original rectangle. At both ends its transverse coordinate is strictly above that of gamma: otherwise the respective straight end edges of the two disjoint circuits would intersect. The arcs use integer-step progress; the extensions therefore end at lattice vertices. We have obtained an ordered crossing of Gamma, without assuming that an arbitrary chosen crossing is the highest crossing.

Starting with an innermost crossing and repeating this argument, we obtain one short crossing per physical component in transverse order. If the counting convention requires the reverse transverse order, reverse the resulting family. Consecutive signs alternate by Section 1 and the interval property of Section 2. Delete the first crossing if its sign is negative, and the last if needed for an even number. At most two are deleted. For the actual rectangle count Z_d of alternating signed crossings, this proves

    N_t(x) <= 2 + Z_d <= 2 + sum_{d'=1}^4 Z_{d'}.

This argument uses Jordan separation for a crosscut and parity of transversal intersections. Both still require native Lean declarations and their application to the existing `HasOrderedCrossings` predicate. The local finite-path version of the sign argument is necessary if the interface quantifies over every environment rather than almost every environment.

Using the external DKKLM rectangle tail P(Z_d>=2m)<=2 q_cr^m, we obtain, for integer m>=2 and t>=32,

    P(N_t(x)>=m) <= 8 q_cr^{ceil((m-2)/2)}.

For 1<=t<32, all representatives of active components are in Q_64(x), so the count has a deterministic uniform bound. Thus all same-scale count moments are uniformly bounded, conditional on the cited rectangle tail on the actual law. This does not prove the law-specific rectangle estimate.

## Sources and scope

The proof reuses the existing repository declarations in `SquareIce/Components/Representation.lean`, `BoundedOddComponent.lean`, `ExternalBoundaryNesting.lean`, `SquareIce/TorusLimit/ActualComponentPotentialValues.lean`, `PlanarExternalEnclosure.lean`, `SquareIce/Analysis/O2NativeCelwideTwoCircuitLocalization.lean`, and `SquareIce/Components/ActualSameScaleCrossingBridge.lean`. The underlying Jordan curve theorem is the same planar input already used in the repository. The same-scale bound is the assertion of `lem:interface.to.crossing` in `paper/main.tex`; the cited probability estimate is DKKLM Lemma 19.1, as identified there. The new argument does not invoke DKKLM Definition 20.1 or Lemma 20.4(iv) as additional premises for physical nesting.

The common-law, conditional positive/protected circuit, and Ray–Spinka adaptive coupling obligations remain separate. No manuscript final theorem is certified by these notes.
