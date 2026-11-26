# Ray–Spinka proof and verification ledger (in development)

Source: G. Ray and Y. Spinka, *Proper 3-colorings of $\mathbb Z^2$ are
Bernoulli*, [arXiv:2004.00028v1](https://arxiv.org/abs/2004.00028v1). The
coordinator downloaded that primary version and read both its full text and
TeX source. The user's two Lean candidates were preserved unchanged under
`attachments/`; compilation was done on repaired copies.

This is a statement-level review record. **The whole Ray–Spinka theorem
package is not proved.** “Reviewed” below
means that the coordinator read the mathematical declarations and proof bodies
and independently replayed the candidate, its client and a current-root
aggregate. All public declarations in these independently checked packages used
only `propext`, `Classical.choice` and `Quot.sound` (or fewer). There was no
`sorry`, `admit`, `sorryAx`, custom axiom or `native_decide`. An axiom report alone
is not source fidelity; each entry therefore also records the mathematical
missing inputs.

## Exact current mathematical status

| Original result | Independently replayed fragment | What is still missing |
|---|---|---|
| Definition 2.1 | [`RaySpinkaLocalMixingLimitM7.lean`](../../SquareIce/Probability/RaySpinkaLocalMixingLimitM7.lean), namespace `SquareIce.RaySpinka.M7`, defines `FieldLaw`, `RateFunction`, exact asymmetric outside-independence and pointwise disagreement bounds for arbitrary family pairs. | The integrated `RaySpinkaVisibleRestriction` assembly below is now the common presentation. The deterministic `Fin 3` client is not a proper-colouring model. |
| Proposition 2.2 | [`RaySpinkaLocalMixingLimitM7.lean`](../../SquareIce/Probability/RaySpinkaLocalMixingLimitM7.lean) proves the exact Definition 2.1 interfaces, marginal comparison, Cauchy cylinders and the common all-padding weak limit. [`RaySpinkaLimitCoupling.lean`](../../SquareIce/Probability/RaySpinkaLimitCoupling.lean) constructs both ordered weak-limit couplings and the limit–limit coupling. Their completed assembly [`RaySpinkaVisibleRestriction.lean`](../../SquareIce/Probability/RaySpinkaVisibleRestriction.lean) proves `raySpinka_proposition_2_2`: an actual full probability measure, all-padding convergence and exact local mixing of `range μ ∪ {fullFieldLaw π}` at the same rate. The original visible product types, exact marginals, first-exterior/whole-second independence and every $k\le n$ estimate are retained. | The abstract proposition is proved under its natural rate, local-mixing and domain-exhaustion hypotheses. **Theorem 3.1 is separate:** neither the proper-colouring family’s local mixing nor its probabilistic hypotheses are supplied by the nonconstant deterministic Dirac client. Proper-colouring support, the intended square-ice law and Bernoullicity are not consequences claimed here. |
| Full-plane anchored dictionary in Section 3.1 | Already present in [`HeightColoring.lean`](../../SquareIce/HeightColoring.lean): `existsUnique_height_of_properColoring`, its zero-based specialization and `height_isProperColoring`. | **No new determinant-sized theorem is being reused as proof of the finite probability law, local mixing or Bernoullicity.** |
| Finite alternating-boundary dictionary and uniform pushforward in Section 3.1 | [`FiniteAlternating.lean`](../../.ultramath/smwxfbq6y/m3/SquareIce/RaySpinka/FiniteAlternating.lean) proves `Height01 D ≃ Coloring (squareLatticeModel D 0 1)` for a finite *nonempty and nearest-neighbour connected* `D` whose complement is also nonempty and connected. It proves exact $0/1$ internal-boundary values, external anchor existence, parity (`height01_even_iff` and both directions), and<br>`uniformHeight01Law_map_mod_three` to the existing normalized `squareLatticeUniformLaw`, with exact reciprocal-cardinality point masses. | This part is complete with the source's alternating-boundary normalization. Its finite uniform measure is not a full-plane uniform law. Neither local mixing nor the general one-anchor planar case follows from it alone. |
| General simply connected, one-anchor dictionary in Section 3.1 | [`RaySpinkaGeneralHeight.lean`](../../SquareIce/Probability/RaySpinkaGeneralHeight.lean) proves anchored uniqueness on connected domains, existence iff `ColorCurlFreeOn`, the anchored bijection iff all proper colour circulations vanish, source gradient orientation, plaquette identity, inclusion coherence and parity; **48 declarations**. [`RaySpinkaPuncturedCounterexample.lean`](../../SquareIce/Probability/RaySpinkaPuncturedCounterexample.lean) proves `requested_planar_bridge_is_false` for the literal arbitrary-$D$ assertion, using $D=\mathbb Z^2\setminus\{(0,0)\}$ and circulation $-6$. | Connectivity of both $D$ and $D^c$ is insufficient for infinite $D$. For **finite** $D$, the now integrated [`RaySpinkaFinitePlanarBridge.lean`](../../SquareIce/Probability/RaySpinkaFinitePlanarBridge.lean) proves `colorCurlFreeOn_of_isFiniteSimplyConnected` with no extra hypotheses. Two constructions (`smwxjftsd/m1` and `/m2`) passed independent full replay; the first is canonical in the root and the second supplies an independent suffix-winding proof plus general rectangle clients. The finite one-anchor dictionary is now completed by [`RaySpinkaFinitePlanarDictionary.lean`](../../SquareIce/Probability/RaySpinkaFinitePlanarDictionary.lean): it proves `existsUnique_heightOn_of_isFiniteSimplyConnected`, bijectivity of `heightModThree`, and the anchored height/colouring equivalence. General rectangle APIs support a four-vertex application. No arbitrary-domain assertion or full probabilistic Section 3 theorem is claimed. |
| Corollary 4.2 | [`RaySpinkaCor42Geometry.lean`](../../.ultramath/smwxfbq6y/m8/SquareIce/Probability/RaySpinkaCor42Geometry.lean) proves vertical-shift covariance of genuine essential traces and the deterministic $20/26$ discrete intermediate-value result across any nearest-neighbour connecting path; **24 declarations**. [`RaySpinkaWalkHitting.lean`](../../.ultramath/smwxfbq6y/m4/RaySpinkaWalkHitting.lean) proves avoidance of $3\mathbb Z$ by an arbitrary-start fair sign walk has probability at most $2/2^n=2e^{-n\log2}$; **20 declarations**. | The remaining inputs are full statistical instantiation of the now-proved monotonicity/coupling results, exact ordered triple coupling, source $\times$-loops and planar nesting; Proposition 4.1/RSW and contained-loop lower tails; the independent fair essential signs and loop-count estimates; the separate $\pm26$ range on the bounded-oscillation branch and the final bounded oscillation probability bound. **The paper's `(4.1)` citation for the contained-count deficit is a typo: the required estimate is `(4.2)`.** |
| Corollary 4.3 | [`RaySpinkaReturnWindow.lean`](../../.ultramath/smwxfbq6y/m2/RaySpinkaReturnWindow.lean) proves the parity-corrected short-window argument. [`RaySpinkaCor43ReturnGeometry.lean`](../../.ultramath/smwxfbq6y/m1/SquareIce/Probability/RaySpinkaCor43ReturnGeometry.lean) and [`RaySpinkaCor43SignReturn.lean`](../../.ultramath/smwxfbq6y/m1/SquareIce/Probability/RaySpinkaCor43SignReturn.lean) select the first inside zero-mod-6 loop and show that its integer height is zero under an actual essential-return event; **36 declarations**. [`RaySpinkaWalkHittingClient.lean`](../../.ultramath/smwxfbq6y/m4/RaySpinkaWalkHittingClient.lean) obtains the exact-zero event, not just a return, with probability $\ge1/(2\sqrt{N''})$ in the *fair sign-walk model*. | The actual essential-history conditional i.i.d. sign law; transport to varying $N,N'$; Proposition 4.1 and the event $N\ge2$, $N'\le C\log\Delta$ with probability $\ge1/2$ for sufficiently large $k$; and finally $K,c>0$ for $c/\sqrt{\log\Delta}$. These are not conditional reductions masquerading as the complete corollary. |
| Equation (4.7) | The eight `RaySpinkaEquation47*M5.lean` modules in [`SquareIce/Probability`](../../SquareIce/Probability) prove the stopped/failure geometry, two-annulus conditional estimate, MGF iteration and `measureReal_stopped_failure_le_exp_of_annulus_estimates`, with $K=1+4Ce^c\lambda/(c/4-\lambda)$. Their 65-declaration direct/fresh replay passed. | This is a **bounded conditional decrement theorem**, not (4.7) itself. The two history-conditioned Corollary 4.2 annulus families, certified-loop conversion, genuine stopped exploration and its posterior domain–Markov laws, and final source-statistic/parameter instantiation remain open. RSW/Proposition 4.1 was not assumed. |
| Finite planar Propositions 3.3–3.4, signed fibres and ordered couplings | [`RaySpinkaPlanarFKG.lean`](../../SquareIce/Probability/RaySpinkaPlanarFKG.lean) proves `signedHom_cbc`/`signedHom_fkg` and `absoluteHom_cbc`/`absoluteHom_fkg`, using actual interval boundary order, strict Bpos data, global cross-Holley, literal signed-component weights and arbitrary real increasing observables. It proves `card_adapted_signed_fiber`, `card_signedHom` and `sum_signedHom_absolute`, and constructs `planarAbsoluteOrderedPMF` with exact raw marginals and ordered support on every finite admissible D, including empty and isolated vertices. [`RaySpinkaPlanarAbsoluteLaw.lean`](../../SquareIce/Probability/RaySpinkaPlanarAbsoluteLaw.lean) supplies an additional exact fibre/partition/probability formula; [`AdaptedRawStationaryOrderedCoupling.lean`](../../SquareIce/TorusLimit/AdaptedRawStationaryOrderedCoupling.lean) is the earlier torus mechanism. | **These finite planar CBC/FKG and coupling statements are proved.** Admissibility and ordered boundary conditions remain hypotheses, not missing steps. Height RSW, Proposition 4.1, independent stopped increments, Corollaries 4.2–4.3, full local mixing and square-ice transfer are separate outcomes not claimed here. |
| Equation (4.8) and the $c/2$ two-step estimate | [`RaySpinkaHistoryTwoStepSuccess.lean`](../../.ultramath/smwxg75gx/m3/RaySpinkaHistoryTwoStepSuccess.lean) proves domination transfers exact zero height, exact history/posterior identities and the $c/2$ composition. It specializes the latter to `adaptiveExteriorSecondStage` and the complete adaptive two-stage independent coupling; **22 declarations** including the concrete posterior client. | Its two probability inputs remain genuine required work: controlled-loop mass $\ge1/2$ and universal second-step success mass $\ge c>0$ on every required charged history with the actual essential sign law. No universal $c$, threshold argument or waiting-time estimate was supplied by the bridge. |
| Symmetric-quad crossing mechanism | [`RaySpinkaSymmetricQuadRSW.lean`](../../SquareIce/Probability/RaySpinkaSymmetricQuadRSW.lean) defines admissible finite Hom uniform laws, exact affine/spatial Hom equivalences and transport of genuine paths and probabilities, and proves the symmetric-quad half-bound with level-two reflection and explicit blocking equality. That client is joined by absolute-crossing FKG intersection/complement identities, exact rpow selection from arbitrary finite starting-arc covers, source strip-segment translations, sign-flip comparison and arithmetic under an explicit renormalization recurrence. | **Not full height RSW.** DCHLRR planar blocking Lemma 2.4(i)–(ii), level upgrades, translated-quad geometry, B1/B2 and renormalization are still open. The comparison variant keeps CBC explicit; full Proposition 4.1 and its tails remain unproved. |
| Genuine one-step exploration probability and domain–Markov fragment | [`RaySpinkaGenuineExplorationLawM2.lean`](../../SquareIce/Probability/RaySpinkaGenuineExplorationLawM2.lean) proves exact reflection-invariant interior uniform laws, covariance of the genuine first-child selector under envelope/height-uniqueness inputs, exact conditional fair sign/history factorization, and a fixed-child shell/interior equivalence whose PMF transport gives the domain–Markov posterior. The diamond client realizes both signs and a nontrivial child posterior. | This is **one step under explicit geometric conditions**, not independent successive signs for all stages. General source diagonal-loop envelope/height uniqueness, adaptive outermost saturation, arbitrary-stage posterior identification and the entire initial/stopped exploration remain open. Count tails, RSW, Corollaries 4.2–4.3 and Theorem 3.1 are not inferred. |
| Local planar duality and level-parity obstructions | [`RaySpinkaPlanarDualityM2.lean`](../../SquareIce/Probability/RaySpinkaPlanarDualityM2.lean) formalizes ordinary/×/star relations, threshold shifts, actual segment intersections, common vertices for ordinary/diagonal polylines, and disjointness of ordinary low and diagonal high traces. It also constructs a genuine level-zero obstruction: on actual height01, the strictly positive diagonal crossing fails while the complementary nonpositive ordinary crossing witness exists, so `hdual` at `(1,0)` is invalid. The actual symmetric application needs the corrected `(2,1)` level pair, whose global proof remains open. | The global complementary-path theorem is not proved. Generic `Quad` fields cannot imply the planar blocking statement. This is not the full DCHLRR Lemma 2.4 or RSW, and it is not a counterexample to the original lemma when its parity condition holds. |
| Source diagonal children and conditional finite history | [`RaySpinkaSimpleDiagonalGeometry.lean`](../../SquareIce/Probability/RaySpinkaSimpleDiagonalGeometry.lean) proves pairwise nesting of disjoint eligible simple diagonal children, same-domain height uniqueness and an eligible common envelope. [`RaySpinkaGenuineExplorationHistory.lean`](../../SquareIce/Probability/RaySpinkaGenuineExplorationHistory.lean) extends reflection to arbitrary finite fuel, giving the exact normalized joint law of finite essential-sign products and the probability $(1/2)^n$ of each sign sequence under `StoppedHistoryGeometry`. | The envelope and height uniqueness results preserve the explicit source-simple restriction; see the next row's raw-catalogue correction before applying the catalogue-wide adapter. The arbitrary-fuel law separately needs prefix saturation and suffix descendant geometry plus nonempty survival, and remains a conditional finite-history theorem rather than proof of the fully general stopped/initial exploration, RSW or Theorem 3.1. Arbitrary deeper prefixes and genuine source saturation remain open. |
| Exact initial uniform-law loop posterior | [`RaySpinkaInitialLoopPosterior.lean`](../../SquareIce/Probability/RaySpinkaInitialLoopPosterior.lean) proves exact `Height01 ≃ InteriorExtension` for the zero-boundary circuit, transports the true initial uniform law, and identifies fibre-uniform conditioning on its source outermost event. It threads the complete observation through `revealedLoopChildEquiv` to the existing uniform child interior. A nontrivial six-cone client supplies admissibility and two different child interiors. | The general bridge requires `RevealedFiberStable`; the client discharges one substantive instance but does not prove arbitrary fibre stability or independent successive signs. This is an exact initial-law conditioning theorem, not yet the complete general adaptive posterior or RSW/loop-count estimate. |
| Adaptive shell saturation — raw-catalogue vacuity correction | The accepted countermodel `smwxvbw5q/m3` prepends a circuit head. This preserves all raw `CertifiedLevelLoop` fields, fill, height and eligibility but violates `SimpleDiagonalLoop.dropLast.Nodup`. Therefore root `SimpleDiagonalChildrenOnly parent` is equivalent to having no eligible child and to `genuineOutermostEssentialGeometry? parent = none`. The earlier hS/hselect shell theorems and hS/nonterminal first-prefix theorem are contradictory at the selected child. | The coordinator's earlier acceptance missed this vacuity: **do not use these raw-catalogue forms as a nontrivial source-faithful saturation result.** Specified-competitor geometry and concrete posterior clients are not refuted. This is an encoding obstruction, not a counterexample to Ray–Spinka; the repair requires a source-simple subtype and restricted selector, not weakened simplicity. General adaptive stability, arbitrary prefixes and the full posterior remain open. |
| Source-simple catalogue and shell saturation | [`RaySpinkaSourceSimpleCatalogue.lean`](../../SquareIce/Probability/RaySpinkaSourceSimpleCatalogue.lean) introduces eligible children carrying both eligibility and `SimpleDiagonalLoop`, a finite domain-exhaustive catalogue, stopping and maximum-forced exact domain/height. [`RaySpinkaSourceSimpleSaturation.lean`](../../SquareIce/Probability/RaySpinkaSourceSimpleSaturation.lean) proves specified raw-outermost shell saturation; its actual radius-six/four client discharges that premise and proves selected radius-four domain/height preservation. | This replaces the defective whole-raw-catalogue hypothesis, not raw/source-simple selector equality or a generic raw maximum. It does not prove arbitrary-fuel prefix preservation, general `RevealedFiberStable`, an unconditional posterior or RSW. Cardinality maximization alone is not claimed to imply containment. |
| Finite Ray–Spinka/native alternating-boundary bridge | [`RaySpinkaFiniteNativeLawBridge.lean`](../../SquareIce/Probability/RaySpinkaFiniteNativeLawBridge.lean) maps the actual finite uniform `Height01` law through `arrowOfHeight`, preserves the true origin-colour fibre, identifies `nativeGaugeLaw.map shiftedIceColoring` with the full-plane alternating extension of the Ray–Spinka law, and proves the exact anchored native environment/finite-height-cylinder laws. Its radius-three client has two positive-mass colourings and positive origin-cylinder probability. | This is an actual finite planar wired law equality, not a torus zero-winding/balanced/Gibbs identification. Infinite-volume weak convergence, global colour-shift invariance, matching convergence to the actual balanced/native limit, and subsequent square-ice mixing transfer remain open. |
| DCHLRR interlacing and final arithmetic | [`RaySpinkaDCHLRRInterlacing.lean`](../../SquareIce/Probability/RaySpinkaDCHLRRInterlacing.lean) proves exact strict-path sign reflection, seven alternating achieving-event bounds $1-7q$, and the explicit lower constant $(1/172)^{8C}$ from the final polynomial bridge. | The eight selected-arc bounds, full planar blocking, (4.3)–(4.10), conditional 1/8 bridge and complete translated rectangle/RSW assertion are separate inputs, not supplied by that arithmetic. The $1/172$ conclusion does not follow from $1-7q$ alone. |
| Raw/simple eligible-child comparison and obstruction | [`RaySpinkaRawSimpleCover.lean`](../../SquareIce/Probability/RaySpinkaRawSimpleCover.lean) proves simple raw-outermostness covers all raw children and gives equal raw/source-simple selected domains and exact restricted height, on an inhabited actual remaining shell. [`RaySpinkaRawSimpleCoverObstruction.lean`](../../SquareIce/Probability/RaySpinkaRawSimpleCoverObstruction.lean) constructs an actual full-plane unit-step height with a source-simple near child and a disconnected raw eligible child covering two level-two islands, and proves no source-simple cover exists. `twoIslandHeight01` belongs to actual finite `Height01` support. | The positive bridge is conditional on a **simple raw maximum**; source-only outermostness is not confused with it. The obstruction shows unconditional raw-to-simple covering is false for the raw certificate class, not that the paper's simple-loop construction fails. No raw canonicalization, source-only-to-raw conversion, full posterior or RSW follows. |
| Source-quad crossing-path normalization | [`RaySpinkaSourceQuadPathNormalization.lean`](../../SquareIce/Probability/RaySpinkaSourceQuadPathNormalization.lean) uses actual graph-walk loop erasure and last-start/first-target contact trimming, preserves ordered original edges and both endpoint arcs, and gives the exact corrected `horizontalGe 2` and `verticalLe 1` normalized events. Its clients use actual backtracking high diagonal and genuine low star crossings. | `Nodup` is not claimed to be geometric non-self-crossing for star paths. This is not full source-quad duality, Jordan arc completion or RSW; winding-class placement, boundary returns and ordinary/star/parity contacts remain open. |
| Original coupling in Section 4.2 and Theorem 3.1 | Existing adaptive independence, common-interior fibres, finite return statistics and the bridge above remain useful bounded mechanisms. | Exact finite marginals, asymmetric exterior independence, genuine stopping/exploration, successful common-interior agreement and a **power-law** uniformly over all simply connected finite $D$ and all distinct $(i,j)$. Covariance decay, finite extension positivity and particular configurations are insufficient. |
| Full-plane proper-colouring law and its transfer to square ice | [`FullPlaneColoringIdentificationM7.lean`](../../.ultramath/smwxg75gx/m7/SquareIce/TorusLimit/FullPlaneColoringIdentificationM7.lean), [`ShiftedColoringLawM7.lean`](../../.ultramath/smwxg75gx/m7/SquareIce/TorusLimit/ShiftedColoringLawM7.lean) and [`SquareIceNativeColoringTransferM7.lean`](../../.ultramath/smwxg75gx/m7/SquareIce/TorusLimit/SquareIceNativeColoringTransferM7.lean) give an exact measurable dictionary `Environment × ZMod 3 ≃ᵐ ProperColoring`, prove global colour-shift invariance forces a product with the uniform independent colour, transport the native gauge/translation covariance, and reduce balanced-law identification to fixed height-cylinder equality. **69 declarations**. The raw translation gauge correctly adds the translated vertex's height, rather than keeping a constant colour fibre. | Still needed are a supplied actual balanced limit and its stated interfaces, candidate Ray–Spinka colour-shift invariance, and the **actual anchored-cylinder comparison**. The global identification as Ray–Spinka's intended law is not complete. Nor are finite-volume Gibbs/local-mixing and native-observable mixing transfer supplied. |

## Verification and integration status

- The O1 board `smwxe7ebi` closed with four accepted bounded solutions. The
  arbitrary-real moment theorem has no weakened dyadic carrier: under the
  supplied radius/crossing/E3/E5 interfaces, all real $R,L$ with $1\le R$ and
  every $p\ge1$ have $0\le\int|\mathrm{normalizedBandBetween}|^{2p}
  \le C_p\,J(R,L)^p$. Its replay audited **60 declarations**. This remains
  conditional because the global intended-law interfaces are not discharged.
  It is not a proof of O1, `qip`, `thm:main` or `MainMomentStatement`.
- Independent replays also checked: finite alternating correspondence,
  short-window proof (5 declarations), sign-walk/client (20), general-height
  algebra (48), Corollary 4.2 geometry (24), actual return geometry (36),
  measure-limit half (47), ordered coupling extension (49), and two-step bridge
  (22). Two abandoned downstream directions left bounded artifacts: their
  full-plane dictionary/transport package (**69 declarations**) and
  height-crossing/sign package ([`RaySpinkaHeightRSWMechanisms.lean`](../../.ultramath/smwxg75gx/m6/SquareIce/Probability/RaySpinkaHeightRSWMechanisms.lean),
  **49 declarations**) were read and replayed
  individually by the coordinator. The latter proves ordinary and diagonal
  absolute-crossing bounds under zero-even finite uniform height, not RSW or
  Proposition 4.1. Their direction abandonment/notification failures do not
  count as solved directions and no full corollary completion is inferred.
- The Proposition 2.2 board `smwxfbq6y` ended with eight accepted bounded
  components; those fragments alone did not establish the original-family
  conclusion. The subsequently reviewed complete assembly is recorded above.
- A dependency-awareness defect in `scripts/build_square_ice.py` was confirmed:
  the old mode compared only each module's own timestamp. The repaired script
  records content fingerprints of the entire local dependency cluster and the
  build configuration. A missing or malformed manifest forces recompilation.
  [`tests/test_build_square_ice.py`](../../tests/test_build_square_ice.py)
  passes all **four** tests, including a changed leaf forcing its dependents
  to rebuild while an unrelated sibling remains cached.
- The original Proposition 2.2 board `smwxfbq6y` ended with all eight bounded
  directions accepted; `smwxifai4` then supplied two independently replayed
  assemblies of the complete original-family conclusion. One is integrated;
  the other remains an independent mathematical check, not duplicate code.
- `smwxh6vu6` refuted the arbitrary-domain planar bridge. Its accepted
  countermodel is integrated. Both `smwxjftsd/m1` and `/m2` then proved the
  corrected finite-domain result and passed independent full replay. The m1
  implementation is canonical in the root; m2 is an independent suffix-winding
  proof with rectangle clients, not duplicate integrated code.
- After the 1,089-module / 750-audit baseline gate passed, remote `5073bf0` was
  merged without rewriting history. The resulting checkpoint `c154deb` preserved
  the two remote height/colouring audits and was pushed after those two audits
  compiled. The 46-module assembly gate was **1,135 / 770 / 1,064 aggregate
  imports**, and the 1,137-module gate integrated the planar bridge. The final
  finite-dictionary gate is **1,140 modules, 772 audits, 1,069 aggregate
  imports**, with **17,231 permitted axiom groups**, **155 axiom-free
  declarations**, and only standard axioms. Its logs are
  `BUILD_1140_dependency_aware.log` and `verification/run-1140.log`; it elapsed
  978 seconds and verified unchanged root inputs. The arbitrary finite anchored
  existence/uniqueness and equivalence declarations are therefore integrated,
  not merely independently checked candidates.
- `smwxlvm4u` closed after four independently reviewed accepted packages.
  `m1/d2` proves the finite planar signed/absolute CBC and FKG plus genuine
  ordered couplings, not just an expectation comparison. `m3/d4` proves the
  general planar `2^{k(ξ)}` fibre law; `m2/d1` retains its explicit one-step
  conditional scope and `m4/d3` retains its symmetric-quad scope. All are
  integrated. The overall RSW and stopped-exploration targets were not closed
  by that board, so a separate run `smwxpn24l` is addressing them.
- The full FKG gate is **1,148 modules, 776 audits, 1,077 aggregate imports**,
  with **4,787 unique integrated probes**, **18,087 permitted axiom groups**,
  **175 axiom-free declarations**, and only standard axioms. Its logs are
  `BUILD_1148_dependency_aware.log` and `verification/run-1148.log`; it elapsed
  923 seconds and verified unchanged root inputs. The new module emitted 79
  lint warnings, not proof failures. The preceding combined probability gate
  remains recorded in `ray-spinka-probability-fragments-pass.json`. Its
  successful 1,146-module gate is a prerequisite of, rather than the count for,
  the current 1,148-module checkpoint.
- `smwxpn24l` closed after four accepted submissions, with every scope checked:
  `m1/d2` gives arbitrary-fuel conditional joint essential signs under explicit
  prefix saturation and suffix geometry, not an unbounded unconditional history;
  `m2/d4` proves local intersection and parity countermodels, not full global
  duality; `m3/d3` proves FKG/segment/rpow crossing selection and explicitly
  conditional recurrence arithmetic; `m4/d1` repaired the overwritten client
  and proves the source-only eligible envelope and height uniqueness. Adaptive
  saturation, global blocking, initial-law identification and genuine RSW remain
  open. The combined gate is **1,158 modules, 780 audits, 1,087 imports**, with
  **5,046 unique integrated probes**, **18,569 permitted axiom groups**, **211
  axiom-free declarations** and only standard axioms. Logs:
  `BUILD_1158_dependency_aware.log` and `verification/run-1158.log`; elapsed
  1,007 seconds, with unchanged root inputs.
- `smwxt81o0` closed after four accepted reports, each with an explicit scope:
  first-shell saturation, initial loop conditioning with `RevealedFiberStable`
  visible, conditional DCHLRR interlacing, and a compiled level-(1,0)
  obstruction. The countermodel confirms that corrected level-(2,1), rather
  than the invalid level-zero pair, is the appropriate next target. The
  repaired geometry client's hash is unchanged from its reviewed copy.
- **Fidelity correction (`smwxvbw5q/m3/d4`):** raw-list head duplication
  preserves all eligibility data but destroys source simplicity. This proves
  `SimpleDiagonalChildrenOnly parent` equivalent both to no eligible child and
  to the genuine raw selector stopping. Earlier hS/hselect and hS/nonterminal
  shell/prefix forms are therefore vacuous, as detailed in the table above;
  the earlier bounded coordinator acceptance must not be read as nontrivial
  source-faithful saturation. `smwxvbw5q/m2/d1` separately proved signed-law
  selection/FKG/(4.4) mechanisms with a correct explicit bounded scope. A new
  two-member run `smwxvvotc` addresses the source-simple catalogue repair and
  the distinct finite-volume/full-plane law bridge.
- Also on `smwxvbw5q`: m1/d3 proved global level-(2,1) Jordan-circuit blocking
  through arbitrary path traces and winding, with an authentic source circuit
  and explicit inside/exterior windings. This is not arbitrary quad
  arc-completion or the symmetric RSW application. After rejection of the raw
  all-prefix submission, m4/d2 removed its vacuous family declarations. The
  revision proves strict nesting for two specified simple diagonal loops
  through cardinal separation and shortest blocking paths, with a nonterminal
  source client. Twelve distinct geometry declarations are integrated; its
  duplicate head-duplication explanation is omitted, and no all-prefix or
  stopped-history independence result is claimed.

- The last pair's accepted batch has passed **1,185 modules, 792 audits,
  1,114 aggregate imports**, with **5,545 unique integrated probes**, **19,511
  permitted axiom groups**, **267 axiom-free declarations** and only standard
  logical axioms. Its **2,003** frozen build/audit inputs were unchanged;
  build and audit exited zero in **1082.819 seconds**. See
  `BUILD_1185_dependency_aware.log`, `verification/run-1185.log` and
  `verification/ray-spinka-raw-simple-path-normalization-pass.json`.
  The integration adds 124 distinct direct declarations (reusing, not cloning,
  the 21 canonical source-simple catalogue/saturation declarations). It is
  **not** a proof of raw posterior, arbitrary-fuel prefix stability or RSW.

- The 1,061-second assembly receipt is retained in `ray-spinka-assembly-pass.json`;
  it is superseded by, not contradicting, the latest finite-bridge checkpoint.
- The new 46 modules and 18 standalone audits were preflighted separately,
  including the complete merged audit. No existing mathematical source was
  overwritten. This remains a dependency-aware incremental gate, not an
  independent from-empty-cache rebuild or a release/proof-completion claim.

## Primary mathematical inputs still needing proof or explicit external status

1. **Height RSW/Proposition 4.1:** the appropriate uniform-height crossing,
   nesting and contained/intersecting essential-loop tails. DCHLRR's distinct
   height model must not be silently replaced by finite torus bounds or
   Bernoulli-percolation RSW.
2. **Genuine essential exploration:** literal outermost-loop selector and
   domain–Markov conditional environment, with fair independent increments,
   not just nested loop data.
3. **Uniform coupling estimates:** (4.7), (4.8), the genuine separated-region
   coupling and Theorem 3.1.
4. **Full-plane intended law and square-ice transfer:** identification through
   the actual finite-volume/uniqueness characterization, not by choosing an
   arbitrary translation-invariant or zero-slope-looking stationary law.

These are open native mathematical obligations; none is imported as a Lean
axiom or silently discharged by a conditional theorem.
