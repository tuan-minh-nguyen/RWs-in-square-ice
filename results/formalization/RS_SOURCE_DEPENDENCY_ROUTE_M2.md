# m2 source-dependency route: second resampling, probability application, and cells

## 0. Scope and bottom line

This is a source/signature review, not a completion claim. I read the original downloaded Ray–Spinka v1 text, the manuscript proof of `prop:local.mixing`, and the native declarations in the requested tree. The mathematical tree reviewed is `.scratch/main-o123-next6-integration` at `83a5527b5eef55e0e086d33ca8c03e7d7acaba29`. Its current child `03925a5176996c69a99e064b1b7ee6c3989c8345` changes only verification artefacts, not mathematical sources, so the line references below are valid in both. No Lean source was edited and no build was run.

**Shortest valid route.**

1. Ray–Spinka Definition 2.1/Theorem 3.1 and Proposition 2.2 can be cited for the finite **per-vertex** local-mixing family and its limiting law. Corollaries 4.2–4.3 and Proposition 4.1 can be cited for their literal essential-loop estimates. None of those theorem statements supplies the manuscript's single whole-$Q_r$ failure event.
2. The finite probability input still needed is a source-faithful coupling with the **protected scale gate**, followed by the iteration giving a genuine power, and then a **second, conditional large-domain resample**. The second resample is elementary but is a separate construction; it is not RS §4.2 Step 3 and is not supplied by `WholeInteriorLimit`.
3. Once that finite input exists, the already verified limit and covariance clients are the right consumers. They preserve one whole-region probability, exact marginals, and first-exterior/whole-second independence. No observation-cardinality factor or per-arrow $1/2$ rate is needed.
4. For the cell mean, the existing fair two-phase `celiso` normalization gives mean defect exactly $d/2$ at $t^2=s^{-1}$, with inverse-flux error zero. The contiguous-grid theorem separately retains the exact phase imbalance $|M_0-M_1|/(2N^2)$. Do not invent another `hmean` premise or identify the two fixed-phase means.
5. Give the coarse-matrix/good-event work to one owner and the fixed-ratio nonperiodic spectral lower bound to an independent owner. `celall/qrate` is downstream of both short and wide comparisons; only its deterministic ladder is already done.

## 1. What the primary RS source actually says

References below use the line numbers of `.scratch/sources/ray-spinka-2004.00028.txt`; printed page numbers are included where useful.

### 1.1 Exact statements that can be cited

* **Definition 2.1, p.3, text lines 128–136.** For $(\mu,D),(\mu',D')$ with $\Lambda_n\subset D\cap D'$, the coupling satisfies (i) independence of $f|_{D\setminus\Lambda_n}$ and the **whole** $f'$, and (ii)
  $$P(f(v)\ne f'(v))\le \rho(n-k)\qquad(0\le k\le n,\ v\in\Lambda_k).$$
  The independence is asymmetric in exactly the way used later. The disagreement estimate is explicitly “for any ... $v\in\Lambda_k$”; it is not a bound on $\bigcup_{v\in\Lambda_k}\{f(v)\ne f'(v)\}$.
* **Proposition 2.2, p.3, lines 141–153.** A locally mixing exhausting sequence converges to a full-plane law, locally mixing with the same rate. Its displayed marginal estimate is
  $$\operatorname{dist}_{TV}((\mu_i)|_{\Lambda_k},(\mu_j)|_{\Lambda_k})\le |\Lambda_k|\rho(n-k),$$
  and the proof says “a union bound” (lines 148–153). Cite it for existence/uniqueness of the limiting law, not for a cardinality-free regional coupling.
* **Theorem 3.1, p.5, lines 253–266.** The family of $(\mu_D^{ij},D)$, $i\ne j$, $D$ finite and simply connected, is locally mixing with a power-law rate. Lines 258–260 also advertise bounded-height-oscillation boundaries. Lines 261–266 give convergence along simply connected $D\uparrow\mathbb Z^2$, independence of $i,j$, colour-permutation invariance and automorphism invariance. These are the right external inputs for the limiting proper-colouring law after the native finite boundary laws have been identified with $\mu_D^{ij}$.
* **Proposition 4.1, p.8, lines 441–448.** This is the essential-loop count tail: (4.1) controls loops intersecting $A_{k,2^a k}$ with no domain assumption; (4.2) controls loops contained in that annulus when $\Lambda_{2^a k}\subset D$. It is an input about essential-loop statistics, not directly a coupling theorem.
* **Corollary 4.2, p.9, lines 459–480.** With $\Lambda_{\Delta k}\subset D$, the probability that $\Lambda_k$ is surrounded by a height-$0\bmod6$ level loop **inside** $\Lambda_{\Delta k}$ is at least $1-C\Delta^{-\alpha}$. The “moreover” part allows finite simply connected $D$ and boundary heights ranging in an interval of size 10. The proof uses the essential-loop random walk, FKG sandwiching and Proposition 4.1. This is the source estimate behind the scale decrement, but its conclusion is still a loop-surrounding-$\Lambda_k$ event.
* **Corollary 4.3, pp.9–10, lines 482–497.** If $\Lambda_k\subset D\not\supset\Lambda_{\Delta k}$, $k\ge K$, $\Delta\ge2$, then the first essential height-$0\bmod6$ loop inside $\Lambda_k$ has height exactly zero with probability at least $c/\sqrt{\log\Delta}$. Its proof uses the one **global** event
  $$\{N\ge2,\ N'\le C\log\Delta\}\quad\text{of mass at least }1/2$$
  (lines 490–497), not a separate mass lower bound for every return history.

These citations avoid reproving RSW/FKG or Proposition 4.1 internally, provided their actual domain, boundary and loop-index hypotheses are instantiated. They do not remove the need to implement the coupling construction that consumes them.

### 1.2 What §4.2 constructs—and what it does not state

The three iteration steps are at RS §4.2, pp.15–16, text lines 813–835:

* **Step 1 (813–817):** explore $|h|$ independently of $h'$ up to the smaller-domain loop $L_i'$.
* **Step 2 (818–824):** use absolute-value FKG to maintain $|h|\ge|h'|$ during a simultaneous vertex-by-vertex exploration until the outermost height-$0\bmod6$ loop for $h$ is found.
* **Step 3 (825–835):** if the two revealed absolute-boundary conditions agree, sample the two interiors from one common law and stop; otherwise explore $|h'|$ alone to its next loop and complete the signs.

“The actual coupling” then handles all vertices in parallel (lines 848–854): all outermost height-$0\bmod6$ loops are found and the recursion runs inside each loop. This is important for the source construction, but the probability proof immediately returns to a fixed $v$:

* exterior/whole-second independence: lines 855–859;
* per-vertex (4.6): lines 860–865;
* early-failure estimate (4.7), conditional exponential scale decrements and Chernoff bound: lines 866–887;
* two-iteration success and geometric decay: lines 888–896;
* the protected relative-domain event (4.8), application of Corollary 4.3, and restoration of absolute domination: lines 897–915.

In particular, lines 860–863 say “good chance to successfully couple any given vertex” and (4.6) is $P(\text{coupling fails for }v)\le C(n-k)^{-\alpha}$. The simultaneous construction does **not** turn that displayed bound into a whole-box estimate.

The proof of Proposition 4.1 has its own Steps 1–3 at lines 733–767. They concern global essential-loop counts, stochastic domination by geometric variables and the domains at which loops are discovered. They should not be confused with the coupling Steps 1–3 above.

## 2. Why the protected whole-region event is indispensable

### 2.1 The cardinality loss in a direct Theorem 3.1 application

Suppose, for simplicity, $t\ge2r$ and the per-vertex power is $C(t-r)^{-\alpha}$. A union bound over $Q_r$ gives only
$$P(\mathfrak c|_{Q_r}\ne\mathfrak c'|_{Q_r})
 \le |Q_r|\,C(t-r)^{-\alpha}
 \le C'(2r+1)^2t^{-\alpha}.$$
The manuscript demands $C(r/t)^\alpha=C r^\alpha t^{-\alpha}$. The union bound retains an observation-cardinality factor, contrary to the explicit no-cardinality-loss requirement. In the relevant regime $0<\alpha<2$ (and a larger exponent can always be weakened to this regime), the normalized extra factor $r^{2-\alpha}$ is unbounded. Adding arrow supports doubles the observation set but does not fix this loss. Applying Hölder after this union bound also retains the cardinality inside the failure mass, so it does not recover `celmix`.

This is precisely why Proposition 2.2's TV union bound and the old per-coordinate native interface are not substitutes for `celcoupl`.

### 2.2 The manuscript's actual repair

The manuscript uses the single-target construction and stops while the common circuit is still large:

* $S_i$, the stopping time $\tau$, and the stopped scale definition are at `paper/main.tex:1531–1540`.
* The conditional decrement and two-iteration success are at `1541–1548`.
* The protected gate is $\zeta:=\inf\{i:2^{S_i}<C_0r\}$ at `1550–1553`; the scale-exhaustion and non-success tails are at `1554–1571`.
* The crucial sentence is at `1572`: “On $\{\tau\le m,\ \tau<\zeta\}$, the common circuit contains $Q_r$ in its interior, where the two colorings agree.”
* Consequently one event bounds the **whole** $Q_r$ disagreement at `1573–1577`.

The smallest finite statement that avoids cardinality loss must therefore include this common-circuit enclosure event and the joint scale/non-success estimate. Corollary 4.3 alone does not include it.

### 2.3 Native source-geometry status

`RaySpinkaCor43SourceGeometry.lean` is useful but not a completed protected statistic:

* `ReturnDyadicGate` (lines 613–617) requires an actual return-index domain containing a box of scale $2^q\ge C_0r$.
* `GoodDyadicScaleCor43History` and its bounded union (631–639) combine the loop-count bound and this return-index gate.
* `probability_sourceDomain_observationBox_firstInsideEnclosing_uniform_lower` (651–670) still takes `hprotected` as a premise on `survivingUniformLaw`.

There is also an applicability boundary in the other review direction, confirmed by the local definitions: `SurvivingExtension` is the subtype on which `genuineEssentialTrace n` has length exactly $n$ (`RaySpinkaGenuineExplorationHistory.lean:362–380`), so `survivingUniformLaw` is uniform on a conditioned surviving fibre. RS Corollary 4.3's $1/2$ event is under the unconditioned current-domain $\phi_D^0$ law (source lines 490–497). One cannot cite Corollary 4.3 as automatically supplying native `hgood` or `hprotected`.

**Smallest client-provable next step for this gap:** either restage the return/sign disintegration on the actual unconditioned current-domain uniform law, or prove an exact weighted law bridge from that law to the surviving fibre. Then prove the compound global event
$$\{\text{bounded outside-loop count}\}\cap\{\text{ReturnDyadicGate at the selected return index}\}$$
with its source-uniform mass; do not split it into unsupported per-history lower bounds. This is additional to, not replaced by, the later second large-domain resample.

## 3. The exact second large-domain resampling

### 3.1 Keep it distinct from RS Step 3

RS Step 3 samples a **common interior** after equal absolute-boundary conditions have been discovered. The manuscript subsequently needs two copies of the **larger-domain** law. That is the separate step at `main.tex:1579–1587`.

Write $X=\mathfrak c_D$, $Y=\mathfrak c_{D'}$, and let $(X,Y)$ be the finite RS coupling. The manuscript samples $Z$ (its $\mathfrak c_D'$) from $\mathcal L(X\mid Y)$, conditionally independently of $X$ given $Y$, and outputs $(X,Z)$. This is not another exploration of $Y$.

### 3.2 Exact properties of $(X,Z)$

The following finite calculation is all that the second stage requires; it does not weaken the needed statement.

1. **Two exact larger-domain marginals.** $X\sim\mu_D^0$, and the conditional resample gives $Z\sim\mu_D^0$.
2. **First-exterior/whole-second independence.** Start with the RS independence of $X|_{D\setminus C}$ and the whole $Y$ (manuscript `eq:mixing.finite.exterior`, lines 1526–1529). For bounded measurable $f,g$,
   $$\begin{aligned}
   E[f(X|_{D\setminus C})g(Z)]
   &=E_Y\bigl(E[f(X|_{D\setminus C})\mid Y]\,E[g(Z)\mid Y]\bigr)\\
   &=E f(X|_{D\setminus C})\,E g(Z).
   \end{aligned}$$
   The first equality is conditional independence given $Y$; the second uses first-exterior/$Y$ independence and $\mathcal L(Z\mid Y)=\mathcal L(X\mid Y)$. This is exactly `eq:mixing.product.law` at `main.tex:1579–1582`.
3. **Whole-region disagreement.** Since $Z$ has the same conditional law as $X$ given $Y$,
   $$\{X|_I\ne Z|_I\}\subset\{X|_I\ne Y|_I\}\cup\{Z|_I\ne Y|_I\},$$
   and both events on the right have the original whole-region failure probability. Hence
   $$P(X|_I\ne Z|_I)\le2P(X|_I\ne Y|_I).$$
   The factor $2$ is harmless and is exactly `main.tex:1583–1586`; there is no sum over $I$.

Thus, if the protected first-stage coupling has failure $\le C_0(r/t)^\alpha$, the second-stage pair has failure $\le2C_0(r/t)^\alpha$ and both coordinates have the larger-domain law.

### 3.3 Passing $D\uparrow\mathbb Z^2$

For fixed $r,t$ and $I,C$, choose finite simply connected $D_n$ with the required even-sublattice circuit boundaries, $Q_t\subset D_n$, $D'\subset D_n$, and $D_n\uparrow\mathbb Z^2$. Let $Q_n=\mathcal L(X_n,Z_n)$ on raw full fields (finite configurations may be padded arbitrarily outside their visible domains). Then:

* both marginals are the same larger-domain law $\mu_{D_n}^0$ and converge to the RS full-plane raw law by Theorem 3.1/Proposition 2.2;
* every fixed coordinate is eventually in $D_n$;
* the independence above holds on $D_n\setminus C$;
* one eventual uniform bound $2C_0(r/t)^\alpha$ holds for `interiorDisagreement I`.

Raw padding outside $D_n$ does not enter any fixed cylinder eventually, and it does not enter the finite independence restriction. Proper support is needed only at the limit, where `properInteriorExteriorCouplingOfRaw` uses the two exact limiting marginal supports separately (`RaySpinkaWholeInteriorLimit.lean:159–219`). There is no need to invent proper extensions of arbitrary raw padded configurations.

The manuscript takes this subsequential limit at `main.tex:1587`. Existing native code packages exactly that weak-limit argument; it does not perform the finite second resampling itself.

## 4. Minimal finite input accepted by the native limit clients

### 4.1 Literal generic input

For fixed $\mu$, exhaustion $D(n)$, removed region $C$, finite observation set $I$ and $\varepsilon$, `nonempty_properInteriorExteriorCoupling` (`RaySpinkaWholeInteriorLimit.lean:226–247`) needs literally:

```lean
Q : ℕ → ProbabilityMeasure ((Lattice → ZMod 3) × (Lattice → ZMod 3))
hfst : Tendsto (fun n => (Q n).map measurable_fst.aemeasurable) atTop
  (𝓝 (μ.map measurable_subtype_coe.aemeasurable))
hsnd : Tendsto (fun n => (Q n).map measurable_snd.aemeasurable) atTop
  (𝓝 (μ.map measurable_subtype_coe.aemeasurable))
hD : ∀ s, ∀ᶠ n in atTop, s ∈ D n
hind : ∀ n, IndepFun
  (fun ω (s : ↥(D n \ C)) => ω.1 s.1) Prod.snd (Q n : Measure _)
hbound : ∀ᶠ n in atTop, (Q n : Measure _).real
  (interiorDisagreement I) ≤ ε
```

Its output is `Nonempty (ProperInteriorExteriorCoupling μ (Set.univ \ C) I ε)`. Here `properInteriorDisagreement I` means $\exists x\in I$ at which the two proper colourings differ (lines 135–146, 149–157).

The lower-level `exists_subseq_interiorExteriorCoupling` (lines 87–120) accepts the analogous possibly different weak limits $\mu,\nu$ and a target exhaustion set $D_0$. It returns a law with `map_fst`, `map_snd`, independence of the first field on $D_0\setminus C$ from **all** of `Prod.snd`, and `disagreement_le`, together with a strictly monotone subsequence converging to that law. The proof uses clopenness of the single event and weak convergence; it does not prove `hfst`, `hsnd`, `hind`, or `hbound`.

### 4.2 Quantitative specialization sufficient for `celcoupl`

Fix $a$, integer radii $r,t$ in the source-admissible large-ratio range, $I=Q_{r+1}(a)$ and $C=Q_{t-1}(a)$. The sufficient finite construction is:

* an initial protected coupling $(X_n,Y)$ of $\mu_{D_n}^0$ and the selected smaller-domain law, with independence of $X_n|_{D_n\setminus C}$ from $Y$ and
  $$P(X_n|_I\ne Y|_I)\le C_0(r/t)^\alpha;$$
* the conditional resample $Z_n$ above, and $Q_n=\mathcal L(X_n,Z_n)$, with constants $2C_0,\alpha$ independent of $n$.

This supplies every argument in §4.1. The extra colour layer from $Q_r$ to $Q_{r+1}$ is required by the arrows. The choice $C=Q_{t-1}$ is what makes arrows based outside $Q_t$ retained; it is stronger than needed if the original finite independence is known outside $Q_t$.

For the base colour-only `celcoupl` statement one may instead take $I=Q_r$ and $C=Q_t$. The manuscript applies it with radii $r+1,t-1$ for arrows (`main.tex:1589–1600`) and needs $t\ge8r$ there; the final $2r\le t<8r$ range is handled by increasing $C_q$ and the trivial covariance bound (`1606–1608`). These ranges should be retained rather than silently claiming the power at $t=2r$.

**What remains internally proved for this specialization:** the actual adaptive source construction, absolute-height domination, global protected scale statistic, two-step success iteration and true power; the finite conditional resampling kernel; and the exact identification of the chosen even-boundary finite native laws and exhaustion with the RS family. Do not package `celcoupl` or `celmix` itself as an extra external hypothesis.

## 5. What `ProperLimitIdentification` and native transport already prove

### 5.1 Proper limit and intended law

`RaySpinkaProperLimitIdentification.lean` provides the following bounded mechanisms:

* `exists_properColoringLimit_of_tendsto_map_val` (105–131): given a weak limit of raw images of exact proper laws, it produces a proper-subtype limit and the exact raw marginal.
* `exists_properColoringLimit_of_tendsto_paddedLaw` (134–147): the varying-domain version additionally needs exact finite-marginal compatibility and eventual domain coverage.
* The general `M7.exists_probabilityMeasure_tendsto_all_padding` (`RaySpinkaLocalMixingLimitM7.lean:438–445`) can construct the raw limit from an actual `LocallyMixing` exhausting sequence. It does not instantiate that premise on proper colourings by itself.
* `balancedLaw_eq_rectangularLaw` (322–327), `coloringLaw_eq_shifted_balancedLaw_of_maxEntropy` (331–339), and `map_environmentOfColoring_eq_balancedModel` (393–402) identify the intended native marginal, but retain the explicit `H : RectangularTorusLimitInput`, `U : MaxEntropyColoringUniquenessInput`, `E : E1.BalancedPlaneLimit`, and `hmax : IsMaxEntropyColoringLaw` inputs.

None of these declarations constructs a finite coupling, proves the protected power, supplies `hind`, or proves `hmax/H/U`. The exact finite-law applicability of Theorem 3.1 must be proved, including the even-sublattice boundary convention used in `main.tex:1522–1525`; it is not a consequence of the general proper-limit theorem.

### 5.2 Arrow supports and `nativeInteriorExteriorCouplingOfColoring`

`RaySpinkaNativeColoringCoupling.lean:31–47` defines
$$\operatorname{arrowColorSupport}(i,x)=\{x,\ x-\operatorname{arrowPrevious}(i)\},$$
where $\operatorname{arrowPrevious}(0)=(0,1)$ (south) and $\operatorname{arrowPrevious}(1)=(1,0)$ (west). The exact identities are at lines 66–103, and agreement on those two colours implies arrow agreement at `108–129`. This matches the manuscript congruences at `main.tex:1589–1593`.

Therefore:

* arrows with $x\in Q_r(a)$ require colours in $Q_{r+1}(a)$;
* if $x\notin Q_t(a)$, both supporting colours lie outside $Q_{t-1}(a)$ (`arrow_support_outsideColorCube`, lines 525–539; retained-arrow conclusion at 549–553).

`nativeInteriorExteriorCouplingOfColoring` (`RaySpinkaWholeInteriorLimit.lean:278–312`) takes `hμ`, sets $K,J,\varepsilon$, a proper coupling $c$, and
```lean
hJK : ∀ q ∈ J, q.2 ∈ K ∧ q.2 - arrowPrevious q.1 ∈ K
```
and returns exact native marginals, retained-arrow/whole-second independence, and one bound on `finiteArrowDisagreement J`. The canonical choice is
$$K=J.\mathrm{biUnion}\ \operatorname{arrowColorSupport},$$
for which `hJK` follows from `mem_arrowColorSupport_self/previous`. There is no probabilistic per-index input.

### 5.3 Conditional Hölder and the actual cumulative-cell client

`abs_covariance_le_of_whole_failure` (`RaySpinkaWholeRegionCovariance.lean:163–263`) requires exact common marginals, `q>2`, `MemLp F q`, `MemLp H q`, independence of $H(z_1)$ and $F(z_2)$, and agreement of $F$ off one event $A$. It proves the factor
$$2\|F\|_q\|H\|_q\,(\gamma A)^{1-2/q}.$$
`abs_covariance_le_of_whole_failure_power` (267–299) takes $\gamma A\le C\rho^\alpha$ and returns
$$2C^{1-2/q}\|F\|_q\|H\|_q\rho^{\alpha(1-2/q)}.$$
This is exactly the conditional-Hölder exponent in `main.tex:1601–1604`; no per-index $1/2$ occurs. To condition on the checkerboard phase, construct the colour coupling independently of $\sigma$ as the manuscript does at `1595`, freeze $\sigma$, and apply the same estimate on the phase fibres. The phase independence/product lift is an application step, not the missing finite power.

The direct native cell consumer is
`normalizedCumulativeCell_signedCovariance_le_of_nativeColoring_whole`
(`RaySpinkaWholeRegionCovariance.lean:356–385`). It retains `hfinite`, cutoff `Ncut`, phase `σ`, cell `U`, offset `θ`, `ν`, `t`, datum `Q`, cell positions `x,y`, the proper coupling and:

* `hsep` (364–367): every arrow in the $y$-observation box belongs to the retained exterior;
* `q>2`, `C≥0`, `r₀/t₀≥0`;
* `hrate` (369–374): for every anchor $z$ adjacent to `cellAnchor U θ x`, the single disagreement event over
  $$\bigl(\operatorname{arrowObservationBox}zR\bigr).\mathrm{biUnion}\ \operatorname{arrowColorSupport},
  \qquad R=\max(U.m,U.n)+1+2^{Ncut}+1,$$
  has mass at most $C(r_0/t_0)^\alpha$.

Its conclusion has exactly $\rho^{\alpha(1-2/q)}$ and the two actual normalized cell $q$-norms. The different anchor boxes can be enclosed in one larger finite $K$ and estimated by event monotonicity; they need not be summed. To feed a `ProperInteriorExteriorCoupling` into `hrate`, rewrite `properInteriorDisagreement K` as `finiteColoringDisagreement K`: `mem_properInteriorDisagreement_iff` and the definitions at `RaySpinkaWholeRegionCovariance.lean:302–350` both say precisely $\exists x\in K$ with different colours. This is only event rewriting, not a probability union bound. A `ProperInteriorExteriorCoupling` can be converted to the older `NativeColoringExteriorCoupling` only for compatibility by `toUnitNativeColoringExteriorCoupling` (`WholeInteriorLimit:249–260`); the quantitative client still uses the whole event, not the discarded unit pointwise rate.

The required $q$-moments are not a reason to reintroduce cardinality loss. `memLp_normalizedUnitCellObservable` is already used by the client. Quantitative even moments come from `coherent_exists_cumulativeOriginalNormalizedValue_even_bound` (`O3ActualCellCoherentSecondMoment.lean:47–56`); one may choose an even integer $q$ and then handle real exponents by the finite-measure exponent monotonicity. `coherent_native_normalizedCellQuadratic_fourth_uniform_unit_bound` (`NativeNormalizedCoarseFourth.lean:126–138`) gives the explicit fourth-moment scale bound
$$(648+32768CL^4)s^4.$$

## 6. Canonical mean defect and the coarse-matrix consumer

### 6.1 Exact evaluation, with no new `hmean`

`cumulativeNormalized_fairMeanCellMatrix_celiso`
(`CumulativeFairResidual.lean:1019–1070`) takes the actual finite-component premise and native reflection, transposition and reversal invariances. It proves $d\ge0$, positivity of the inverse-flux denominator, $\nu\le s$, and
$$M=\operatorname{fixedBandCelisoDiagonal}(s,d),
\qquad s=\operatorname{meanCellInverseFlux}M,\quad d=\operatorname{meanCellDefect}M.$$
This is the fair two-phase matrix, as required by manuscript `celiso` (`main.tex:2394–2410`). In particular, `meanCellDefect_fairPhaseMeanCellMatrix_eq_average_add_covariance` (`CumulativeFairPhaseScaleArithmetic.lean:59–67`) retains the two-phase covariance surplus; the fair defect is not merely an unjustified average of fixed-phase defects.

For this $M$, `normalizedMeanCellErrorBound M t` is defined at `O3ContiguousCellCanonicalMean.lean:363–365` by
$$\max\bigl(|t^2\,\mathrm{PP}_{00}(M)-1|,
 |(t^{-1})^2\,\mathrm{QQ}_{00}(M)-1|\bigr).$$
At the manuscript normalization $t^2=s^{-1}$ (and hence $(t^{-1})^2=s$), the `hM` normalization evaluates it exactly:
$$\max\bigl(|s^{-1}\{s(1+d/2)\}-1|,\ |s\,s^{-1}-1|\bigr)
 =\max(d/2,0)=d/2.$$

`abs_phaseIntegral_cumulativeNormalizedMean_sub_one_le` (448–461) supplies the fair-phase mean bound. `abs_cumulativeNormalizedMean_contiguousGrid_sub_one_le` (465–482) then gives, uniformly for unit data,
$$\left|\text{contiguous-grid normalized mean}-1\right|
 \le \frac d2+\frac{|M_0-M_1|}{2N^2},$$
where $M_\tau$ is the actual fixed-phase `cumulativeCellObservableMean`. The exact grid mean and the sign/parity calculation are at lines 152–288. The second term must be estimated from the existing coherent moments and the chosen large $N$; setting $M_0=M_1$ would be false.

**Smallest client-provable next step:** prove the displayed normalization corollary $\texttt{normalizedMeanCellErrorBound}\ M\ t=d/2$ from the already available `hM`, $t^2=s^{-1}$, $s>0$ and $d\ge0$, and feed it into the literal contiguous-grid second-moment proof. No additional canonical-mean hypothesis is needed.

### 6.2 Why the periodic fixed-phase theorem is not a drop-in replacement

`integral_normalizedCellCoarse_periodicGridAverage_sub_id_sq_le`
(`O3ChangingCellMatrixMixing.lean:176–208`) combines `hbase`, `hmean`, and signed `hfar` into a matrix second-moment estimate. Its `hmean` is for one fixed phase at the common periodic mean. The fair $d/2$ evaluation above is not automatically a bound for that fixed-phase quantity, because the two fixed-phase inverse-flux scales can differ.

The valid client route is therefore the actual **contiguous triadic grid**, with each cell centred at its own phase-dependent mean, use of the signed cumulative covariance theorem for separated cells, the exact fair-plus-imbalance mean formula, and only then finite-matrix polarization. `integral_cumulativeCellObservable_centered_sq_contiguousGrid` (`O3ContiguousCellCanonicalMean.lean:180–216`) already uses that phase-dependent centring. Do not create another generic covariance interface with the same unresolved `hfar/hmean` premises; discharge them in the literal `celnewl2` proof.

## 7. Recommended assignments and exact downstream consumers

### Assignment A — canonical mean, `celnewl2`, `celnewgd`, then `celdec`

This owner should consume the protected finite coupling from the probability direction, not add a conditional replacement for it.

1. **Canonical mean (B1).** Instantiate `cumulativeNormalized_fairMeanCellMatrix_celiso` using the actual native symmetries and evaluate the mean defect as $d/2$. Bound $|M_0-M_1|/(2N^2)$ with the coherent moments at the manuscript scale.
2. **Far covariance (B2).** Apply `normalizedCumulativeCell_signedCovariance_le_of_nativeColoring_whole` to the actual contiguous cells. Prove its geometric `hsep`, use the whole supporting-colour box for `hrate`, and choose $q$ large enough that $\alpha(1-2/q)$ provides the averaging exponent required by manuscript `celavp` (`main.tex:2425–2432` chooses $p=4$, $N_1=100$). The native fourth/higher-moment bounds supply the local and $q$-norm factors.
3. **Actual coarse matrix `celnewl2` (B2).** Polarize the contiguous scalar estimates, with the exact phase imbalance, and add the changed-cutoff terms $H$ and $e_V$ from manuscript `celnewup` (`main.tex:2452–2478`). Reuse `convexCombination_normalizedShearedCellMatrix_le` (`CellShearOperatorBounds.lean:202–214`) and the exact sandwich/operator-norm lemmas `clm_norm_sub_id_le_of_sandwich` and `matrix_l2_norm_sub_one_le_of_sandwich` (`CellShortInterval.lean:333–372, 436–470`). The target remains literally
   $$\left(E\|\bar{\mathbf A}^{-1/2}\mathbf A(V)\bar{\mathbf A}^{-1/2}-I_4\|_{op}^2\right)^{1/2}
   \le C[d+(\log\bar{\mathbf s})^2/\bar{\mathbf s}]$$
   (`main.tex:2480`), not a coarser generic mixing statement.
4. **Good event (B3).** Prove domination on the actual event at `main.tex:2483–2489` and its probability using the high moments, the bound on $e_V$, and the tail following `celregmx`. The manuscript's finite $C\bar{\mathbf s}^{46}$-cell union bound at `2491–2493` is part of this good-event argument; it is unrelated to, and does not justify, a cardinality union bound in the colour coupling.
5. **Consume `celdec`.** `actualCumulative_triadic_celdec_of_cellwise_error` (`O3TriadicCeldecClient.lean:37–99`) still needs exactly `hAfine` (fine-cell domination on `good`, lines 46–66), `hscale` (67), and cellwise `herror` (68–81). Its conclusion retains the square root of the good-event complement probability (94–99). Supply `hAfine` from item 4 and `herror` from item 3, then prove the $\bar{\mathbf s}^{-12}$ good-event probability needed for the short-scale remainder. This instantiates the existing fixed-cutoff theorem; it is not a claim that `celdec` is already unconditional.

The remaining native work is the actual contiguous/changed-cutoff assembly and its constants, not another proof of triadic contraction.

### Assignment B — independent wide-scale spectral lower bound and `celwide`

This can proceed without the colour coupling or Assignment A.

1. Prove the precise fixed-ratio two-circuit logarithmic lower bound in `lem:celwide.variance`: $ch\le V\le Ch$ (`main.tex:2602–2606`). The genuinely missing side is the lower $ch$ over the fixed-ratio family.
2. Reuse `native_initialWindow_secondMoment_circuit_lower` (`O2NativeCelwideVariance.lean:99–132`) only for what it proves: an unregularized initial-window physical-moment lower bound $q_N/2$. The transverse sandwich at `137–166` retains
   $$4\|V\|^2-\tfrac12\int\lambda\,d\nu$$
   on the lower side. Dropping $\int\lambda\,d\nu$, or replacing it by the initial-window lower bound, does not prove `celV`.
3. `exists_native_regularizedCutoff_spectralTrace` and `_transverseSandwich` (`O2NativeCelwideSpectral.lean:77–150`) already construct the actual nonperiodic spectral measure and trace. `NonperiodicSignedCovarianceBudget` supplies signed identities/budgets, but its quantitative `hbudget`/`hskew` inputs are not the missing circuit estimate. The wide owner must prove the two-circuit lower estimate on this actual spectral measure and retain the signed Dirichlet-control terms.
4. After that, complete global weighted corrector gluing, the full moment and spectral budgets, and the final comparison. `cumulativeNormalized_observableCoarse_le_insertedCompetitorEnergy` (`NativeWideCorrectorInsertion.lean:312–333`) is the actual local client: it needs the two admissibility premises `hF` and `hJ` and proves the new-cutoff variational upper bound. It does not do global gluing or prove `celwide`.

Do not assign this owner another covariance template or wait for `celnewl2`; the obstruction is the exact nonperiodic logarithmic lower bound and subsequent wide assembly.

### Assignment C — short comparison, then `celall/qrate`

* `celshort` is downstream of Assignment A. Reuse `CumulativeChangingCellFairInitialEnergy` for the fair initial comparison (including its actual `hK`, radius/crossing, corrected coherent sign, source and geometry inputs) and `CumulativeChangingCellProtectedComparison` for the protected increment identity/bounds. Its exceptional-event probability and complementary rough contribution remain application obligations (`CumulativeChangingCellProtectedComparison.lean:173–200`). Combine these with the completed fixed-cutoff contraction to obtain the exact one-cycle coefficient and logarithmic cutoff increments.
* Only after short and wide comparisons should the recursion owner assemble `celall`: intermediate defect estimates, admissible scale sequence, gap filling, and the uniform complex envelope. Feed the actual one-cycle inputs into `O3ScaleLadder`:
  `hstep`, `hsq_lower`, `hsq_upper`, `hlog_lower`, `hlog_upper`, and the cycle-identification error `herr` used in `O3ScaleLadderClient:18–36`. Do not reprove `celgrow_of_cycle_bounds`, coefficient unboundedness, or dyadic rounding.
* For the real `qrate` rate, `defect_qrate_logQuarter_of_scale_lower` (`O3ScaleLadder.lean:177–199`) requires exactly $r>1$, $c>0$, $C\ge0$, $c\sqrt{\log r}\le s$, and $d\le Cs^{-1/2}$. It yields $d\le Cc^{-1/2}(\log r)^{-1/4}$. The remaining dependency is the actual `celall` defect/scale package, not more deterministic scale algebra.

## 8. Dependency/status table for the coordinator

| Literal target | Native consumer | Exact remaining input/status |
|---|---|---|
| Protected finite coupling | finite $(X_n,Y)$ before resampling | Source-faithful adaptive selector/domination, actual-law return applicability, compound protected gate and true whole-$I$ power. Not supplied by Theorem 3.1 or current `hprotected` premises. |
| `celcoupl` | second-stage $Q_n$, then `nonempty_properInteriorExteriorCoupling` | Conditional large-domain resample plus the preceding finite power; exhaustion/marginal applicability. The weak-limit mechanism is already present. |
| `prop:local.mixing`, `celmix` | `abs_covariance_le_of_whole_failure_power` and arrow supports | Full-plane `celcoupl`, phase-independent product lift, $q>2$ moments and the $2r\le t<8r$ elementary range. No cardinality factor. |
| Native cell covariance | `normalizedCumulativeCell_signedCovariance_le_of_nativeColoring_whole` | Whole supporting-colour `hrate`, geometric `hsep`, and actual $q$-moments. Not a per-arrow rate. |
| Canonical mean | `cumulativeNormalized_fairMeanCellMatrix_celiso` + `abs_cumulativeNormalizedMean_contiguousGrid_sub_one_le` | Evaluate $d/2$ and bound the exact phase imbalance. Fair `celiso` needs actual reflection/transposition/reversal and finite-component inputs. |
| `celnewl2` | contiguous-cell polarization and changed-cutoff sandwich | Discharge actual far covariance, local moments, $H/e_V$ errors and the canonical mean at the manuscript scales. Open. |
| `celnewgd` | good-event definition used for `hAfine` | Actual fine-cell domination and $\bar{\mathbf s}^{-12}$ good-event probability. Open. |
| `celdec` | `actualCumulative_triadic_celdec_of_cellwise_error` | Supply literal `hAfine` and cellwise `herror`; retain good-event complement in the conclusion. |
| `celshort` | fair initial-energy client + completed `celdec` | Protected-event probability, rough complement, and exact one-cycle coefficient/log-cutoff increments. |
| `celwide.variance` | actual nonperiodic spectral measure and signed budgets | Fixed-ratio two-circuit $ch$ lower bound; the current initial-window $q_N/2$ and transverse sandwich are insufficient. |
| `celwide` | spectral/projection budgets + `cumulativeNormalized_observableCoarse_le_insertedCompetitorEnergy` | Global weighted gluing, full budgets and final comparison after `celwide.variance`. |
| `celall` | `O3ScaleLadder` | Actual short/wide cycle increments, scale sequence, intermediate defects, gap filling and complex envelope. |
| `qrate` | `defect_qrate_logQuarter_of_scale_lower` | Completed `celall` scale lower bound and $d\le Cs^{-1/2}$. The final algebraic conversion is already proved. |

This route asserts no completed coupling, covariance estimate, cell recursion, or spectral lower bound. It identifies the exact finite statement consumed by the existing verified clients and avoids replacing that statement with either a cardinal-sum weakening or another unresolved conditional interface.
