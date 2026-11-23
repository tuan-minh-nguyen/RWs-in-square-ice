E3 source check, arXiv:2603.06268v1 (submitted 2026-03-06; 132 pp.)
Duminil-Copin, Kozlowski, Lammers, Manolescu,
Gaussian free field convergence of the six-vertex model with -1 <= Delta <= -1/2.
Abstract/version/license: https://arxiv.org/abs/2603.06268v1
License named there: arXiv.org non-exclusive license to distribute.
No code was copied. The public source was used only to identify missing inputs.

Lemma 14.7 (Flip symmetry)
https://arxiv.org/html/2603.06268v1#S14.counterEnvDefault7
Finite-domain spin measure: conditional on selected spins and the auxiliary
edge configuration, opposite spins are fair independent flips on bounded
components.

Theorem 17.1 (Full-plane limit)
https://arxiv.org/html/2603.06268v1#S17.counterEnvDefault1
Finite-local full-plane limit; (i) no unbounded components a.s.; (ii) full-plane
conditional spin flip property. These are external inputs to this E3 package.

Definition 18.1 / Remark 18.3 (torus)
https://arxiv.org/html/2603.06268v1#S18.SS1
The torus spin measure includes event E8 constraining height gains along closed
circuits. The induced law is not simply the generic uniform arrow law.

Lemma 18.7 (Torus limits)
https://arxiv.org/html/2603.06268v1#S18.counterEnvDefault7
(i) full-plane torus limit, (ii) cylinder limit and arrow identification,
(iii) full-plane cylinder limit. Its final explanatory paragraph explicitly
says conditional opposite-spin flip is not true on the torus due to E8 and is
recovered in the cylinder limit.

Consequence for the remaining gap: construct the actual finite spin measures
and flip-closed bounded-component fibers, preserve winding/balanced conditions
correctly, and transfer finite-local laws through cylinder/full-plane limits;
do not postulate flip invariance for Environment.Torus.uniformData.
