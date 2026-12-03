# Exact finite Ray–Spinka dependency route (m1 review)

## 0. Scope and verified source tree

This is a source-dependency review only. I read the original arXiv:2004.00028v1 text, the manuscript, and the native declarations in

`W = .scratch/main-o123-next6-integration`.

The mathematical source is `83a5527b5eef55e0e086d33ca8c03e7d7acaba29`. The evidence-only successor `03925a5` has no diff under `SquareIce/`, `SquareIce.lean`, or `paper/`; its report records 2,205 modules and 1,359 passing audits. This review ran no Lean build, script, or full gate and claims none of the open coupling/cell conclusions.

Source locations below are page numbers in the paper and one-based lines in `.scratch/sources/ray-spinka-2004.00028.txt`. Native locations are relative to `W`.

## 1. What the primary source actually states

### 1.1 Definition 2.1 / Theorem 3.1 are per-vertex, not whole-box

Definition 2.1 (p.3, lines 128–136) requires a coupling with

> “(1) f|D\Λn and f′ are independent. (2) P(f(v) ≠ f′(v)) ≤ ρ(n − k) for any 0 ≤ k ≤ n and v ∈ Λk.”

Theorem 3.1 (p.5, lines 253–260) applies this to the family of uniform proper 3-colouring laws `μ_D^{ij}` on finite simply connected domains with distinct alternating boundary colours, and gives a power-law `ρ`. The native encoding `RaySpinkaLocalMixingLimitM7.LocallyMixing` (`.../RaySpinkaLocalMixingLimitM7.lean:149–161`) faithfully retains both the whole-second independence and the quantifier `∀ k hk v hv`.

Thus Theorem 3.1 already supplies the **per-vertex finite coupling and its retained-first-exterior/whole-second independence**. It does not state a bound on `∃v∈Q_r, f(v)≠f′(v)`.

This is not a harmless strengthening. Proposition 2.2’s proof (p.3, lines 148–153) explicitly says

> `distTV((μ_i)|Λk,(μ_j)|Λk) ≤ |Λk| · ρ(n−k)` ... “the inequality follows by a union bound.”

The native `locallyMixing_dist_marginal_real` has exactly the factor `I.card` (`.../RaySpinkaLocalMixingLimitM7.lean:175–189`). Using that route for `celcoupl` gives `|Q_r| C(r/t)^α` (and a similar support-cardinality factor for arrows), not `C(r/t)^α`. Since `r` grows in the manuscript and in the cell applications, absorbing `|Q_r|` into `C` is invalid and changes the requested exponent.

### 1.2 Proposition 4.1 and Corollaries 4.2–4.3

The following can be retained as explicit external cited inputs, with their domains and boundary laws matched exactly; their RSW/FKG proofs need not be rebuilt.

* **Proposition 4.1** (pp.8–9, lines 441–448): for `k≥200`, `a≥1`, equation (4.1) bounds the number `N′` of intersecting essential loops with no domain restriction; if `D` contains `Λ_{2^a k}`, (4.2) bounds the number `N` contained in `A_{k,2^a k}`. The lower-bound proof uses (4.4) and the three steps at pp.14–15, lines 727–767. Step 3 stops at an exploitable domain `D₀` and uses domain Markov, not a fresh global coupling theorem.
* **Corollary 4.2** (p.9, lines 459–480): for `k≥1`, `Δ>1`, `Λ_{Δk}⊂D`, a zero-mod-6 level loop surrounds **`Λ_k` inside `Λ_{Δk}`** with probability at least `1−CΔ^{−α}`. The “moreover” covers finite simply connected `D` and admissible boundary conditions with the stated bounded-oscillation restriction. Its proof’s displayed reference to (4.1) for the contained-loop lower bound should be read as (4.2), as native `RaySpinkaCor42Geometry.lean:16–20` also records; (4.1) is the intersecting-loop upper bound.
* **Corollary 4.3** (p.10, lines 485–497): for `k≥K`, `Δ≥2`, and `Λ_k⊂D` but `Λ_{Δk}⊄D`, the first essential zero-mod-6 loop **inside `Λ_k`** has height zero with probability at least `c/√(log Δ)`. The proof’s global input is precisely `φ_D^0(N≥2, N′≤C log Δ)≥1/2`, followed by the central-binomial return estimate. It does not assert that this loop encloses `Λ_k` or any prescribed `Q_r`.

The stopping-loop definition is at pp.8–9, lines 419–435: stop when no next essential loop exists; the exact `±2` increments are fair conditional on the exploration, indeed i.i.d. conditional on the entire essential sequence. This is the source property to instantiate, not an arbitrary sign model or an artificial continuation after stopping.

### 1.3 What §4.2 proves beyond the abbreviated theorem

The construction and the probability analysis must be distinguished.

* The initialization and exact finite-domain reduction are at p.15, lines 768–799. Steps 1–3 are at pp.16–17, lines 813–846: explore `|h|` alone; use adaptive absolute FKG to explore `|h|` and `|h′|` with `|h|≥|h′|`; stop and sample a common interior only when the two revealed boundary conditions are identical, otherwise explore `|h′|` alone. Failure means that a required loop does not exist. The next iteration shifts both heights back to zero on their respective current loops.
* There really is an **original simultaneous all-vertex parallel construction** (pp.16–17, lines 848–854), using all outermost zero-mod-6 loops, recursively inside each loop. It is not merely an informal repetition of independent single-vertex couplings.
* The exterior independence proof is at p.17, lines 855–859. However, the probability analysis immediately returns to a fixed `v`: (4.6) and (4.7) at p.17, lines 860–887 bound failure **for that `v`**, via conditional exponential scale-decrement tails. The two-step argument and (4.8) at pp.17–18, lines 888–915 likewise give constant conditional success **for `v`**.

Consequently, the full proof supplies the parallel coupling and the fixed-target global scale tail, but it still does not state a probability bound for one common circuit enclosing an arbitrary whole `Q_r`. The parallel description alone does not erase the distinction. A union over its per-vertex successes reintroduces the rejected cardinality loss. For the manuscript, no all-vertex union is needed: the target-0 branch plus the manuscript’s protected scale stopping rule is the shorter route.

## 2. A1–A6: citation versus internal work

| Task | What can be cited/reused exactly | What must still be established internally, and its actual client |
|---|---|---|
| **A1 adaptive exploration** | Source §4.1 lines 419–435 supplies the fair essential-sign mechanism; §4.2 Steps 1–3 supplies the stopping order. Native `AdaptiveObservationRule`, `adaptiveCircuitSwap_involutive`, `adaptiveHistoryTransition_map_exteriorSummary_second`, `adaptiveHistoryTransition_disagreement_eq_failure`, `adaptiveStopOrLoop_agreement` (`RaySpinkaAdaptiveHistoryTransition.lean`) already handle exterior-measurable candidate splices. `RaySpinkaSourceSimpleCatalogue.sourceSimpleOutermostChild?` is a genuine finite, domain-exhaustive source-simple selector, with the exact no-child stopping rule (`...Catalogue.lean:121–173`). | Construct the **actual nested random recursion**: instantiate that selector (not the broader raw-list selector) on the current shifted heights; prove source outermostness/stopped-history stability under allowed interior changes, exact root/boundary laws, unexplored-region and depth geometry, and fair signs after every stop. The existing `ExteriorCircuitSelection` takes the candidate as a field; it does not produce it or its `|h|`-adapted law. `subsequentHistoryTransition_law` handles a correlated predecessor, but `predecessorKernel` is still a product of the two extension-fibre kernels (`RaySpinkaAdaptiveNestedHistoryTransition.lean:111–121`) and is not the Step-2 coupled absolute-height kernel. |
| **A2 loop counts / (4.8)** | Cite Proposition 4.1, Corollary 4.2, and Corollary 4.3 as above. Native `DomainData` and `cor43_source_hypotheses` correctly instantiate `k=2^(s−a)`, `Δ=2^(a+1)` and record `K≤k`, `2≤Δ`, containment and non-enclosure (`RaySpinkaCor43SourceGeometry.lean:40–64,91–111`). `ControlledLoopsGeometry` is the literal (4.8) geometry (`RaySpinkaHistoryTwoStepSuccess.lean:92–111`). The existing stochastic engine `measureReal_stopped_failure_le_exp_of_annulus_estimates` retains precisely its two history-conditioned annulus inputs and gives an exponential failure estimate (`RaySpinkaEquation47StoppedM5.lean:234–261`). | Supply those annulus estimates for the **actual stopped conditional laws**, realize `StoppedStepSpec`, and choose the universal protected constants. Also discharge the controlled-loop event in (4.8) with one global `1/2` estimate. There is a further source-law obstruction to using the native return theorem directly; see §3.1. Neither the tail engine nor `DomainData` proves selector exhaustiveness, conditional laws, loop-count mass, or the final power. |
| **A3 absolute domination** | Source Step 2 (p.16, lines 818–824) gives exactly the needed orientation: `|h′|≤|h|` in the current common domain after Step 1. Native `planarAbsoluteOrderedPMF`, its two `..._map_fst/snd` theorems and `..._ordered` already provide a static exact-marginal ordered coupling for finite planar adapted boundary data (`RaySpinkaPlanarFKG.lean:3102–3143`). `recertifyZeroHeightLoop` and `commonZeroHeightLoop_of_abs_le` perform deterministic zero recertification (`RaySpinkaHistoryTwoStepSuccess.lean:29–90`). | Instantiate the static coupling with the actual `Bsym=L_i′, Bpos=∅` boundary revealed by Step 1, carry it through simultaneous exterior exploration and height shifts, and identify its two marginals with the current nested colouring laws. Do not replace it by independent resampling or a deterministic monotonicity assertion. Absolute domination is random coupled-support data and must be present when the common-zero selector is evaluated. |
| **A4 whole observation enclosure** | Native `exists_commonZeroHeightPair_observation_of_exactZeroFirstInsideEnclosing` takes the explicit `Q⊆δ.certificate.enclosed` hypothesis and gives height and mod-3 equality at **every** `z∈Q` (`RaySpinkaCor43SourceGeometry.lean:218–259`). `AdaptiveHistoryTransition` then performs the whole-interior splice. `NativeColoringCoupling.arrowColorSupport = {q.2,q.2−arrowPrevious q.1}` gives the exact two-colour enlargement for every observed arrow (`...NativeColoringCoupling.lean:33–47`). | Corollary 4.3 alone is insufficient: its selected loop is contained in the test box and need only surround the target. Prove enclosure at the actual stopping circuit, including the supporting-colour box (`Q_{r+1}` for the manuscript’s covariance step), and insert that same circuit into the splice. The manuscript’s condition is success before the protected scale exit, `τ<ζ` (`paper/main.tex:1550–1577`), not a claim that every exact-zero first-inside loop encloses `Q_r`; see §3.2. |
| **A5 second large-domain resampling** | The first pair has exact finite marginals and (4.6)-style exterior independence from the source construction. `RaySpinkaAdaptiveHistoryTransition` and `previousPairLaw_factorization` preserve those properties for an already realized candidate splice. | The two-large-domain stage at `paper/main.tex:1579–1585` is **the manuscript’s own additional construction**, not a statement of Theorem 3.1 or Corollary 4.3. Given `(c_D,c_D′)`, sample `c_D^new` from the conditional kernel of `c_D` given `c_D′`, independently of the retained original `c_D`. Prove that its marginal is again the larger-domain law, that the product identity (mixing.product.law) holds against the retained `D\setminus Q_t` exterior, and use the triangle event bound, paying the explicit factor 2 once. Then exhaust `D′⊂D↑Z²`. No `celcoupl`, `celmix`, or covariance estimate may be inserted as an input to this kernel. |
| **A6 finite power** | Source (4.7) supplies the scale-loss calculation and the two-step success estimate supplies a uniform constant per protected attempt. Native `historySecondStepLaw_twoIteration_success_lowerBound` proves the algebraic `c/2` composition once its two actual probability inputs are supplied (`...HistoryTwoStepSuccess.lean:211–229`). | Assemble the stopped process `τ∧ζ`, its global scale statistic, success and scale-exit probabilities, and the final choice `m=⌊εℓ⌋` exactly as in `paper/main.tex:1550–1577`. The required conclusion is one event `{c_D|Q_{r+1}≠c_D′|Q_{r+1}}` with bound `C(r/t)^α`, uniformly in the exhaustion domains. No existing native declaration proves this power. A positive one-step return or a per-vertex Theorem-3.1 rate is not A6. |

## 3. Two concrete applicability blockers in the current native return client

### 3.1 `survivingUniformLaw` is not the source’s unconditioned current-domain law

`SurvivingExtension γ a H hH n` is defined by

```lean
(genuineEssentialTrace n (interiorRoot ... h)).length = n
```

and `survivingUniformLaw` is uniform on that subtype (`RaySpinkaGenuineExplorationHistory.lean:362–380`). Thus it is the uniform height law **conditioned on not stopping before fixed depth `n`**. In `Cor43SourceGeometry`, `n=returnDepth=b+2`, where `b=C(a+1)` (`...SourceGeometry.lean:60–64,190–209`).

The original Corollary-4.3 proof instead sets `N′=M−N`, uses a parity-corrected random-walk length `N″`, and invokes `φ_D^0(N≥2,N′≤C logΔ)≥1/2` globally (source p.10, lines 490–497). On that source event, `M=N+N′` need not be at least `b+2`: its explicit lower requirement inside is only `N≥2`. Therefore Proposition 4.1/Corollary 4.3 does **not directly imply** the native `hgood` premise

```lean
1/2 ≤ Coupling.probability (survivingUniformLaw ...)
  {h | BoundedGoodCor43History ...}
```

in `probability_boundedGood_exactZeroFirstInside_uniform_lower` (`RaySpinkaCor43GenuineProbability.lean:723–741`). Conditioning on survival can change the earlier loop-count history; no uniform continuation-weight bound is proved.

**Precise missing fact:** a global return estimate on the actual unconditioned stopped current-domain law, or a proved conditional-law/weight bridge strong enough to derive the displayed surviving-fibre mass. The smallest honest next client step is to identify `survivingUniformLaw` explicitly as the conditional uniform law on the length-`n` event and express `hgood` on that law. If that conditioning cannot be controlled, apply the already verified reflection/binomial identities on the source’s random stopping index `N″` under the unconditioned uniform interior law rather than citing Corollary 4.3 as though the native `1/2` were its statement. This is a real probability task, not an external hypothesis to rename.

### 3.2 `ReturnDyadicGate` is additional and is not automatic from first-inside geometry

The native source-faithful predicate is

```lean
InsideZeroModSix B γ := γ.certificate.enclosed ⊆ B ∧ γ.height % 6 = 0
```

(`RaySpinkaCor43ReturnGeometry.lean:35–47`). It says contained in `B`, not enclosing `B` or `Q_r`. `ReturnDyadicGate` separately asks the domain at the corrected return index to contain a dyadic box of radius at least `C₀r` (`RaySpinkaCor43SourceGeometry.lean:613–639`). `probability_sourceDomain_observationBox_firstInsideEnclosing_uniform_lower` assumes a joint `hprotected` mass at least `1/2` for **both** bounded loop count and that gate (`...SourceGeometry.lean:648–670`). The common-zero client still takes this `hprotected` and an absolute-domination input explicitly (`RaySpinkaCor43SourceGeometryClient.lean:46–77`).

There is also an exact quantifier issue in the latter input: the client takes one fixed `h′` and assumes `hdom : ∀ h : SurvivingExtension ..., ∀ z ∈ G.current.enclosed, |h′ z| ≤ |extendedHeight ... h.1 z|` (`...SourceGeometryClient.lean:63–65`). The actual Step-2 second height is a correlated random field, and the static ordered PMF guarantees domination only on its coupled support. It does not imply domination against every independently surviving `h` for one fixed `h′`. The correct application is therefore pathwise on the actual ordered joint support (or an additional proof of precisely this stronger conditional statement), not the product predecessor kernel.

**Precise missing fact:** the protected global scale event on the actual coupled stop time, not an extra deterministic corollary of the first-inside index. The smallest client-provable next step is the deterministic inclusion from `{τ≤m,τ<ζ}` to whole-`Q_r` agreement, using `S_τ` evaluated on the common circuit and `CommonInteriorAgreement`. Then bound `P(ζ≤m∧τ)` and `P(τ>m,ζ>m)` separately as the manuscript does. Do not try to discharge `hprotected` by Corollary 4.3 alone. The native client can still be used wherever its stronger joint protected event is genuinely proved, but it is not needed as a licence to assume that event.

## 4. Exact downstream finite input and native consumers

The finite completion needed by the existing limit machinery is not another abstract local-mixing interface. For fixed `r,t` and an exhaustion `D′_n⊂D_n↑Z²`, with `Q_t⊂D_n` eventually and `Q_{t/8}⊂D′_n⊂Q_{t/2}`, it must produce full raw proper-colouring pair laws `Q_n` satisfying:

1. both marginals converge to the proper Ray–Spinka law after padding/extension;
2. retained first colours on `D_n\setminus Q_t` are independent of the whole second colouring;
3. one `CovarianceL4.finiteDisagreement K` (equivalently `interiorDisagreement K`) has mass at most `C(r/t)^α` eventually, with constants independent of `n`;
4. after the second resampling, the two large-domain marginal laws are the intended ones (the one factor 2 is already included in `C`).

`exists_subseq_interiorExteriorCoupling` consumes exactly convergent marginals, eventual exterior visibility, `hind`, and one eventual `hbound` (`RaySpinkaWholeInteriorLimit.lean:87–102`). `nonempty_properInteriorExteriorCoupling` has the corresponding raw proper-field signature (`...:226–247`). Neither supplies any of these inputs.

The rest is already genuine downstream transport:

* `ProperLimitIdentification.map_environmentOfColoring_eq_balancedModel H U E hmax` supplies the intended native marginal from its explicit `H,U,hmax` inputs (`...ProperLimitIdentification.lean:391–402`). It does not supply quantitative coupling or ergodicity.
* `nativeInteriorExteriorCouplingOfColoring` requires `hμ` and `hJK : ∀q∈J, q.2∈K ∧ q.2−arrowPrevious q.1∈K`; it transports the **one colour-region event**, with no `J.card` factor (`RaySpinkaWholeInteriorLimit.lean:275–284`). `mem_retained_arrows_of_not_mem_colorCube` gives the exact exterior support conversion for arrows outside `Q_t`, using retained colours outside `Q_{t−1}` (`RaySpinkaNativeColoringCoupling.lean:525–553`). This is why the covariance step uses radii `r+1,t−1`, exactly as `paper/main.tex:1589–1599` states.
* `abs_covariance_le_of_nativeInteriorExteriorCoupling` consumes exact native marginals, independence, whole-arrow disagreement and fourth moments (`...WholeInteriorLimit.lean:314–326`). `abs_covariance_le_of_whole_failure_power` then retains exponent `α(1−2/q)`, not a per-index `1/2` and not a support-cardinality loss (`RaySpinkaWholeRegionCovariance.lean:265–299`). These prove fixed-phase/general covariance estimates only once fed the actual finite coupling; they are not completions of `prop:local.mixing`.

## 5. Cell boundary: which consumer actually uses the coupling

The quantitative region event feeds `normalizedCumulativeCell_signedCovariance_le_of_nativeColoring_whole` through its `hrate` over `(arrowObservationBox ...).biUnion arrowColorSupport` (`RaySpinkaWholeRegionCovariance.lean:352–385`). This is a native cumulative-cell input, not a proof of the cell recursion.

The remaining dependency chain is:

* `NativeNormalizedCoarseFourth` + that covariance input + finite-matrix polarization + the actual two-scalar canonical defect are inputs to literal `celnewl2`. `O3ContiguousCellCanonicalMean.abs_cumulativeNormalizedMean_contiguousGrid_sub_one_le` already reduces the mean term to `normalizedMeanCellErrorBound` plus the exact checkerboard imbalance (`...CanonicalMean.lean:463–482`), but does not evaluate the canonical defect at the manuscript scale.
* Actual fine-cell coarse domination and the good-event probability are still `celnewgd`. They and the normalized cellwise second moment are exactly the remaining `hAfine` and `herror` arguments of `actualCumulative_triadic_celdec_of_cellwise_error` (`O3TriadicCeldecClient.lean:35–81`). The triadic contraction mechanism itself is proved.
* `celshort` then consumes completed fixed-cutoff contraction and `CumulativeChangingCellFairInitialEnergy`. `celwide` is a separate spectral/gluing task: the fixed-ratio two-circuit logarithmic lower bound for `lem:celwide.variance` is not implied by Ray–Spinka coupling. `celall` and `qrate` consume the completed short/wide one-cycle coefficients and existing deterministic scale ladder. Assigning the wide spectral task to the finite-coupling workstream would duplicate no needed RS input and delay the independent critical path.

No existing declaration cited here closes `celcoupl`, `celmix`, `celnewl2`, `celnewgd`, `celdec`, `celshort`, `celwide`, `celall`, or `qrate`.

## 6. Shortest valid order (no RSW/FKG redevelopment)

1. **Actual adaptive kernel/selector:** source-simple shifted-height selection, stopped-history law and stability; splice with `AdaptiveHistoryTransition` only after selection is exterior-adapted. In parallel instantiate the existing static absolute ordered PMF adaptively.
2. **Probability on the actual current laws:** discharge the (4.8) controlled geometry using conditional Corollary 4.2; resolve §3.1’s survival-conditioning mismatch before using the native global return estimate. Keep Proposition 4.1’s global mass global, not one lower bound per fixed index.
3. **Protected whole-box stop:** construct `S_i,τ,ζ`; obtain conditional two-step success and the equation-(4.7) tail using the existing stochastic engine; prove the deterministic protected common-circuit/`Q_{r+1}` enclosure and then the two-term power estimate.
4. **Second resampling and exhaustion:** implement exactly the manuscript’s conditional larger-domain resampling, then feed the four finite inputs listed in §4 to `nonempty_properInteriorExteriorCoupling`. Apply `ProperLimitIdentification`, native support transport, and whole-failure Hölder covariance.
5. **Separate statistics track:** use the resulting covariance in actual coarse-matrix moments and canonical-defect evaluation for `celnewl2/celnewgd`, then the existing `hAfine/herror` celdec client. Keep `celwide/celall/qrate` on their independent spectral/recursion route.

The unavoidable internal mathematics is therefore the source-faithful adaptive selector and ordered FKG kernel, a source-law-correct global return/protected-scale estimate, the finite stopped-power assembly, and the second large-domain resample. What is not needed is a new proof of RSW/FKG, another abstract covariance template, or an external hypothesis stating the desired whole-region coupling/cell result.
