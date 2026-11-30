# Decreasing-event comparison with both windings zero

Let $L$ be even and positive, and let $c\geq1$. We write $\mu_8$ for the weighted E8 law on the square torus and $W$ for the event that both windings vanish. We write $\mu_0$ for the normalized restriction to $W$. The comparison uses the signed auxiliary open edges of DKKLM Definition 14.5, Proposition 15.4 and Lemma 18.5. [DKKLM, arXiv:2603.06268v1](https://arxiv.org/abs/2603.06268v1)

## Interior exchange

Let $D$ be a polar domain whose interior representatives lie strictly between the first and last rows and columns of the fundamental square. Write $D^\circ$ for the periodic lift of its interior and $\bar x$ for the representative of $x$ in the fundamental square. We call a unit square crossing if exactly one of its odd faces is interior. Let $Q$ be the event that the marked boundary representatives have a common height in $4\mathbb Z$ and that the even diagonal of each crossing square is open.

For states $a,b\in Q$, write $h_a,h_b$ for the gauged heights and $\ell_a,\ell_b$ for their boundary levels. We insert the interior of $b$ into $a$ with height

$$
h_{a,b}(x)=h_a(x)+
\mathbf 1_{\{x\in D^\circ\}}
\bigl(h_b(\bar x)-h_a(\bar x)+\ell_a-\ell_b\bigr).
$$

For a nearest-neighbour step from the interior, both endpoints lie in the same translate of the fundamental square. The boundary height alignment makes the correction in parentheses zero at a marked endpoint. Hence the new increment for a step meeting the interior equals the corresponding increment of $h_b$. The other increments are those of $h_a$. The correction is periodic and vanishes at the origin. We obtain an actual E8 state by reconstructing the torus arrows and the gauge. Every integer period gain of $h_{a,b}$ agrees with that of $h_a$.

We exchange the auxiliary edges of squares with both odd faces inside. Their weight factors are taken from the inserted state. If both odd faces are outside, the even faces are outside as well, since a boundary face adjacent to the interior must be even. Such a square keeps its original factor. In a crossing square, its even diagonal is open with equal endpoint heights. Its factor is one for either value of the odd agreement indicator. The two simultaneous exchanges preserve the product of the weights and preserve both windings of each exterior.

## The conditional identity and comparison

The simultaneous exchange is an involution of $Q\times Q$. Let $U$ depend on even spins in the interior and on the marked boundary and on the open status of interior and crossing squares. Its value after exchange is the value in the inserted state, since the height alignment is a translation by a multiple of four. Applying the exchange in the finite product sum, we obtain

$$
\mu_8(Q\cap U)\mu_8(Q\cap W)=\mu_8(Q)\mu_8(Q\cap U\cap W).
$$

For another such event $V$ with $\mu_0(Q\cap V)>0$, the identities for $U$, $V$ and $U\cap V$ give

$$
\mu_0(U\mid Q)=\mu_8(U\mid Q),
\quad
\mu_0(U\mid Q\cap V)=\mu_8(U\mid Q\cap V).
$$

The first equality only requires $\mu_0(Q)>0$. We read each E8 event on both-zero states by taking its preimage under `includeZeroWinding`.

The even endpoints of crossing squares are marked boundary faces and their planar positions in those squares equal their torus representatives. We assume that crossing even diagonals connect every marked face to the distinguished boundary face. On the support of $\mu_8$, an open even diagonal equates its endpoint heights. Thus the reveal that fixes all marked spins positive and all crossing even diagonals open is exactly $Q$ on this support.

For two decreasing signed events $U,V$ as above, their negative indicators are increasing in the signed order. Using the verified E8 covariance inequality and $\mu_0(Q\cap V)>0$, we obtain $\mu_8(U\mid Q)\leq\mu_8(U\mid Q\cap V)$. Using the conditional identities, we obtain the same comparison under $\mu_0$. [DKKLM, Lemmas 18.5 and 19.4](https://arxiv.org/html/2603.06268v1)

Let $F$ be a family of candidate edge sets, $J$ a set of prescribed explored edges and $H$ a set of forced negative open edges. Define $U$ by requiring some member of $F$ to consist of negative open edges, define $V$ by allowing edges in $J$ in the same family, and let $B=\{H\subset\omega^-\}$. The squares indexing the edges in $F$ and $H$ must be interior or crossing. Their even endpoints are interior or marked. Thus the negative open status of these edges is determined by the specified interior observations. The events $U$ and $B$ are decreasing, and $U\subseteq V$. For $\mu_0(Q\cap B)>0$ we obtain

$$
\mu_0(U\mid Q)\leq\mu_0(V\mid Q\cap B).
$$

The main declarations are `stateWeight_mul_windowSpliceState`, `e8PMF_window_zeroWinding_markov`, `zeroWindingPMF_window_conditional_eq_e8`, `zeroWindingPMF_window_decreasing_comparison` and `zeroWindingPMF_window_negativeOpenFamily_comparison`.

## Prescribed open contour edges

For a set $K$ of even edges, write $Q_K=Q\cap\{K\subseteq\omega\}$, where $\omega$ is the set of open even edges. If both exchanged states belong to $Q_K$, each edge in $K$ remains open, since the exchange takes its open status from one of the two states. The involution therefore restricts to $Q_K\times Q_K$. Using the same product of weights on this restricted set, we obtain

$$
\mu_8(Q_K\cap U)\mu_8(Q_K\cap W)=\mu_8(Q_K)\mu_8(Q_K\cap U\cap W).
$$

Suppose the prescribed edges connect every marked face to the distinguished boundary face and include the even diagonals of the crossing squares. Suppose also that each prescribed edge has both endpoints marked and that the endpoints in its planar unit square equal their torus representatives. On the support of $\mu_8$, the reveal that fixes positive spins at all marked faces and opens $K$ is exactly $Q_K$. Equality of the heights propagates along $K$. The positive spin at the distinguished face makes the common level a multiple of four. For even $L$ the same event identity holds throughout the E8 state space, since equality of the two even spins of a diagonal is equivalent to equality of the endpoint heights. The comparison for two decreasing interior events follows as for $Q$. The exact declarations are `e8PMF_openBoundary_zeroWinding_markov`, `IsHomogeneousOpenReveal.event_iff_of_even`, and `zeroWindingPMF_openBoundary_decreasing_comparison`.

## Conditioning on the full exterior

Let $E$ be determined by the gauged heights outside $D$ and the open edges of squares that are outside or crossing. The exchange keeps these heights and edges from the exterior state. For each interior event $U$ the same finite product calculation gives

$$
\mu_8(Q_K\cap U)\mu_8(Q_K\cap E)=\mu_8(Q_K)\mu_8(Q_K\cap U\cap E).
$$

The origin and its translates by the two torus periods are outside $D$. Their height differences give the two integer period gains, so $E\cap W$ is also an exterior event. Let $B$ be an interior event, and suppose $\mu_0(Q_K\cap B\cap E)>0$. Applying the product identity to $B$ and $U\cap B$, first with $E\cap W$ and then with $W$, we obtain

$$
\mu_0(U\mid Q_K\cap B\cap E)=\mu_0(U\mid Q_K\cap B).
$$

The conditioning events on the both-zero carrier are preimages under `includeZeroWinding`. In particular, the preimage of the E8 exterior fibre of an included reference state is exactly `polarExteriorFibre` of that state. The declarations are `e8PMF_openBoundary_exterior_markov`, `zeroWindingPMF_openBoundary_exterior_conditional_inter`, and `preimage_e8WindowExteriorFibre`. This is the homogeneous-boundary Markov identity for the type of exterior conditioning in (329). [DKKLM, Lemma 19.4](https://arxiv.org/html/2603.06268v1)

## Square-ice height extensions on a planar domain

Fix a both-zero-winding reference height and take the interior representatives as a finite set of faces in the fundamental square. A planar completion has unit increments on adjacent faces and equals the reference height outside that finite set. The one-face margin ensures that a nearest-neighbour step meeting the interior has representatives in the same translated fundamental square. Repeating the interior values periodically therefore preserves unit increments, the given exterior, the gauge at the origin, and both zero windings. Conversely we restrict a both-zero height with the given exterior to the interior representatives and extend it by the reference height. These maps are inverse in `planarHeightFibreEquiv`.

At $c=1$, a state of positive mass has exactly the even agreement edges open. If a square is outside the set of interior squares, at least one of its odd faces is exterior. Both even endpoints are then exterior and the height agreement fixes the open status. Thus on the support of the law, the full exterior fibre is identified with the planar height completions by `planarHeightFibreEquiv_squareIceAuxiliaryFibre`. The fibre has positive mass, and every state in its support has the same mass. We obtain the uniform planar counting probability by dividing by the fibre mass in `zeroWindingPMF_one_exteriorFibre_planar_probability`. An annulus estimate for this particular finite height law can therefore be transported to the actual square-ice auxiliary fibre.

## The canonical open circuit events

Let $\gamma$ be a self-avoiding circuit of even diagonals, with all vertices in the fundamental square at least one face away from its sides. Let $D$ be the canonical polar domain inside $\gamma$. We fix positive spins at the vertices of $\gamma$ and prescribe open every square index of a consecutive diagonal of $\gamma$. This reveal is exactly the event `positiveBoundaryPreimage γ`. Its edges connect the marked faces along the consecutive pairs of $\gamma$. Their planar endpoints belong to the fundamental square, since their reductions are vertices of $\gamma$ with the stated margin. The existing forward crossing-square theorem shows that every crossing even diagonal belongs to the contour. The geometric constructor therefore satisfies `IsHomogeneousOpenReveal`.

Let $U$ be `negativeCircuitPreimage D seed r R`. Its witness is an open negative circuit in the prescribed annulus that surrounds the centre, with vertices in the polar interior. Whenever a square has an interior even endpoint, both odd endpoints belong to the interior, since an exterior face adjacent to the interior must be even. This proves the square-support condition for each edge of an interior circuit. We write $B$ for `negativeBoundaryPreimage S`, and require that the squares in $S$ be interior or crossing. Both $U$ and $B$ are decreasing events of the signed state whose spins and edges are determined by the interior and marked boundary.

Write $Q$ for the positive open contour event. For $\mu_0(Q\cap B)>0$ we obtain

$$
\frac{\mu_0(Q\cap U)}{\mu_0(Q)}
\leq
\frac{\mu_0(Q\cap U\cap B)}{\mu_0(Q\cap B)}.
$$

The corresponding multiplied inequality holds also when $\mu_0(Q\cap B)=0$. The declarations are `zeroWindingPMF_geometricCircuit_comparison` and `zeroWindingPMF_positiveBoundary_negativeCircuit_mul_le`.

Let $J$ be a specified set of explored edges, and let $V$ be the event that an annular circuit surrounding the centre consists of edges in $J\cup\omega^-$. In a witness of $U$ every edge is open negative. The same witness belongs to $V$. Suppose every square outside $J$ indexing a diagonal with endpoints in the outer box is interior or crossing. Then membership in $V$ is determined by the interior and marked boundary. Using the exterior identity and the decreasing-event comparison, for $\mu_0(Q\cap B\cap E)>0$ we obtain

$$
\mu_0(V\mid Q\cap B\cap E)
=\mu_0(V\mid Q\cap B)
\geq\mu_0(U\mid Q).
$$

The declarations for the Markov equality and the comparison on the full exterior fibre are `zeroWindingPMF_positiveBoundary_partialNegativeCircuit_exterior_conditional` and `zeroWindingPMF_positiveBoundary_partialNegativeCircuit_fibre_comparison`. The hypotheses prescribe the geometry of the contour and the support of the unread edges. [DKKLM, (329) and (330)](https://arxiv.org/html/2603.06268v1)

At $c=1$, the auxiliary open set equals the entire even agreement set on the support. A centre-surrounding negative agreement circuit with interior vertices therefore satisfies the same open condition, and all probability masses of this event and the corresponding open-circuit event agree after intersection with any event. This is `zeroWindingPMF_one_negativeCircuitPreimage_inter_eq`. The equality with the unfettered E8 interior probability under the homogeneous open contour is `zeroWindingPMF_positiveBoundary_negativeCircuit_eq_e8`.

For a positive signed path that avoids the endpoints of the edges in $J$, the winding number of a witnessing partial negative circuit is constant along the path. A change in winding would give an intersection of the two polylines. Even diagonals can meet only along a common edge or at a common vertex. The meeting vertex is either incident to an edge of $J$, contrary to the avoidance condition, or has negative spin, contrary to membership in the positive path. This is `exists_partialNegativeCircuit_blocking`.
