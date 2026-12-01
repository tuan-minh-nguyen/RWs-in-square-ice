# O2 actual residual current: maximal second moment with the exact eighth-moment deficit

## Result

For a measurable real current $V$ on the accepted augmented environment/offset
space, let

$$I_V(q,t)=\operatorname{qfbCurrentOccupation}
  (U,\operatorname{qfbCurrentDivergence}(U,V),q,t),$$

on the unchanged augmented quenched clock/choice law, and let

$$B_8(V)=\int_a \operatorname{currentBudget}(V,a)^8\,
  \mathrm d(\operatorname{jointLaw}D U).$$

The new theorem
`exists_divergence_occupation_second_moment_le_eighth_budget` constructs
$C\geq0$, depending only on $D,U$ and the reversal-invariance input, such that
for every $V$ with measurable components, integrable $B_8(V)$, every `start`,
and $T\geq1$,

$$\int_q \sup_{t\in[0,T]} I_V(q,t)^2\,dq
 \leq \left(C T^4 B_8(V)\right)^{1/4}
 = C^{1/4}T B_8(V)^{1/4}.$$

The formal supremum is the `ENNReal` `iSup` over `Set.Icc 0 T`, and the moment
is a `lintegral`. The equality to the explicitly linear-time form is proved,
not merely asserted.

This theorem retains the accepted hypotheses literally: reversal invariance
of $D.\pi$, component measurability, and integrability of the incident
`currentBudget` eighth power. It does not replace $V$ by a bounded current.
The existing actual clock, all completed holding intervals, the random count,
and the unfinished terminal drift remain inside `qfbCurrentOccupation`.

## Proof

The accepted `exists_divergence_occupation_eighth_moment_le` supplies

$$\int_q \sup_{t\in[0,T]} I_V(q,t)^8\,dq \leq C T^4 B_8(V).$$

For each scalar $x$ the formal identity
$\operatorname{ofReal}(x^2)=(\operatorname{ofReal}(x^8))^{1/4}$ gives the
pointwise bound of the square supremum by the fourth root of the eighth-power
supremum. Measurability of the latter follows by continuity of the finite
horizon occupation in time and reduction to a countable dense set. The
weighted power-mean/Hölder inequality
`ENNReal.lintegral_mul_norm_pow_le`, with weights $1/4$ and $3/4$, then gives
Jensen's inequality on the probability law. Finally,
$(T^4)^{1/4}=T$ since $T\geq1$.

This is independent of the massive/half-Dirichlet `qlow8` occupation theorem;
no `phaseCurrentBudget` or low-frequency resolvent is used.

## Actual residual decomposition and literal client

The accepted path algebra used by the client is

$$F_T(q)+B_T(q)=I_V(q,T),$$

where $F_T$ and $B_T$ are `qfbForwardResidual` and `qfbBackwardResidual`.
No residual drift is discarded. For the literal tiled current,
`qfb_residuals_add_tiledQuenchedDivergenceCurrent` identifies the same sum
with `tiledQuenchedDivergenceCurrentIntegral`.

The source theorem
`exists_tiledDivergenceCurrent_second_moment_le_eighth_budget` and its separate
literal client `tiledDivergenceCurrent_second_moment_client` therefore prove,
on the actual tiled quenched divergence current and unchanged law,

$$\int_q\sup_{t\in[0,T]}
  (\operatorname{tiledQuenchedDivergenceCurrentIntegral}q,t)^2\,dq
 \leq \operatorname{ofReal}
   \left(C^{1/4}T B_8(V_{\mathrm{tiled}})^{1/4}\right).$$

Here $G,U,P,\operatorname{start},T$ are arbitrary within the displayed
signature, $\nu>0$, and $T\geq1$. The required tiled `currentBudget`
integrability is proved from the accepted finite bound and measurability; no
bounded-current premise survives in the statement.

## Exact remaining qcur deficit

This is bounded O2 progress, **not full qcur**. The source qcur estimate asks
for the smaller second-moment control $O(T\,\mathbb E|V|^2)$, whereas the new
result has $O(T\,B_8(V)^{1/4})$. The next missing proof input is a genuine
whole-path forward/reversed residual $L^2$ maximal comparison with their
bracket occupations (the Doob step), not a repetition of terminal $L^2$
identities and not the new low-frequency occupation bound. The present result
makes that deficit explicit and does not relabel it as qcur, qlow8, qip, or any
$v_{R,c_n}$/drift-tail estimate. No such additional statistical estimate is
introduced.

## Validation

Run `./reproduce.sh` from `.ultramath/smx4z4gby/m2/`.

The script pins accepted commit
`1a0fcc1d3db077e65d7687e62c5983dd1bdcca73` and Lean 4.33.1, builds only the
new source, client, and dynamic audit in a fresh private overlay, and uses the
accepted OLEans. Fresh SHA-256 manifests cover 3,672 accepted Lean
sources/OLEans before and after. They and the accepted status compare equal.
The pre-existing accepted status `M scripts/verify_square_ice_additions_batched.py`
is preserved unchanged; it is not an effect of this package.

The fresh dynamic audit processes six source declarations (two public, four
private) and one client declaration individually with full `@` types and
`collectAxioms`; `#print axioms` is also emitted for all three public results.
Every axiom set uses only `propext`, `Classical.choice`, and `Quot.sound`.
Comment/string-stripped scans pass for `sorry`, `admit`, custom `axiom`,
`native_decide`, `unsafe`, `opaque`, `constant`, `proof_wanted`, and linter
suppressions. Source hashes and full logs are under `results/reproduction/`.

## Provenance and non-claims

All mathematics and proof code is native to this package and the accepted
SquareIce base. No external code, manuscript text, or compiled artifact beyond
that pinned base is used. Base: `o3-formalisation-repairs`, commit
`1a0fcc1d3db077e65d7687e62c5983dd1bdcca73`; dependencies include
`SquareIce/Analysis/O2ActualCurrentMoments.lean` and its imported qfb path
modules, under the repository's Apache 2.0 `LICENSE`.

The coordinator-reported prelaunch GitHub main was
`40e4e3e0a4864861c85c0e4225175f1f7300ded0`. This member lacks `github_fetch` and
has requested a fresh coordinator fetch pre-submission/pre-integration; no
fresh remote state is inferred from local HEAD.

No canonical/root installation, full-tree build, registry run, O1/O3/O4--O6
work, full O2 completion, full qcur/qip, `MainMomentStatement`, or `thm:main`
claim is made.
