# The common square-ice torus limit and the reversible estimate

## Prompt for Open Math OS

Continue the Lean formalization in [tuan-minh-nguyen/RWs-in-square-ice](https://github.com/tuan-minh-nguyen/RWs-in-square-ice) on `main`. Start with `SquareIce/TorusLimit/ReflectedHeightCounting.lean` and its audit. The new theorem `card_pow_le_zeroWindingEnvironment_of_common_boundary` constructs and counts the zero-winding configurations needed for the entropy proof below. It applies on every sufficiently large even side by allowing an even number of additional rows and columns.

Formalize the common weak limit of `torusProbability` along the positive even squares, `balancedProbability`, and `zeroWindingProbability` on the existing `Environment` type. Use the finite cardinality theorem for the lower entropy bound, the at-most-$2N$ unspecified arrows for the opposite estimate, and the existing proper three-colouring transfer in `SquareIceNativeColoringTransferM7.lean`. State the uniqueness of the maximal-entropy proper three-colouring law as a precise sourced input if it is outside the current formalization. Treat DCHLRR Theorem 1.1 for torus distances at least two in the same way. Keep the external inputs explicit in theorem signatures.

Construct `E1.BalancedPlaneLimit` from the complete balanced limit. Apply `zeroWinding_log_height_variance_of_dchlrr_of_cluster` with the identity subsequence and the common law. Then apply `balancedPlane_components_hMinusEnergy_log_growth` on the same `E.model`, using the norm comparisons in `StoppedWalkHeightVariance.lean`. The entropy argument requires neither winding probability to tend to one. At the end, check the exact source and mass in the reversible statement and audit the new declarations with only `propext`, `Classical.choice` and `Quot.sound` allowed. Keep the scope of this pass to the common law and the reversible estimate.

## Verified Lean starting point

The geometric-time identity, its stopped-walk moment bounds and square-axis interchange were integrated before this handoff. See [SMX01INSP_INTEGRATION.md](SMX01INSP_INTEGRATION.md) and [SMX06OR8N_INTEGRATION.md](SMX06OR8N_INTEGRATION.md).

| File | Declaration or use |
| --- | --- |
| [ReflectedHeightBoxes.lean](../../SquareIce/TorusLimit/ReflectedHeightBoxes.lean) | `reflectedBoxHeight_oneLipschitz` checks the increments across box boundaries. The two period theorems, `reflectedBoxHeight_at_interior` and `paddedPeriodicHeight_eq_on_square` check periodicity and recovery. |
| [ReflectedHeightCounting.lean](../../SquareIce/TorusLimit/ReflectedHeightCounting.lean) | `card_pow_le_zeroWindingEnvironment_of_common_boundary` gives the exact cardinality lower bound on the existing zero-winding type. It uses `zeroWindingHeightEquiv` from `TorusHeightFKG.lean`. |
| [ReflectedHeightCountingAudit.lean](../../tests/square_ice/ReflectedHeightCountingAudit.lean) | Checks the main signatures and axioms. Its finite client certifies at least $16$ zero-winding configurations on the side-six torus by making four independent box choices and applying the padding construction. |
| [SquareIceNativeColoringTransferM7.lean](../../SquareIce/TorusLimit/SquareIceNativeColoringTransferM7.lean) | `measurePreserving_nativeColorTranslate_shiftedColoringLaw` and `tendsto_shiftedColoringLaw` give stationarity and passage to weak limits. `shiftedColoringLaw_injective`, in `ShiftedColoringLawM7.lean`, recovers equality of arrow laws from equality of shifted colouring laws. |
| [DCHLRRLogConversion.lean](../../SquareIce/TorusLimit/DCHLRRLogConversion.lean) | `PositiveLogTorusDCHLRRInput` and `zeroWinding_log_height_variance_of_dchlrr_of_cluster` already account for distances zero and one and the eventual agreement of torus and lattice distances. |
| [StoppedWalkHeightVariance.lean](../../SquareIce/TorusLimit/StoppedWalkHeightVariance.lean) | Use `log_one_add_stoppedWalkRadius_le_logL1Distance` and `logL1Distance_le_two_log_one_add_stoppedWalkRadius` after transfer to the common law. |
| [BalancedPlaneReversibleTranspose.lean](../../SquareIce/Analysis/BalancedPlaneReversibleTranspose.lean) | `balancedPlane_components_hMinusEnergy_log_growth` applies the verified geometric-time identity and axis interchange given the full-plane height bounds. |

The new modules and the finite side-six client passed the focused Lean 4.33.1 check with the repository's pinned Mathlib. The audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. The entropy argument and the identification of the three full sequences are proved below in mathematics and are the next Lean work.

## Common weak limit

Let $B_n=\{0,\ldots,n-1\}^2$. Write $C_n$ for the number of proper three-colourings of $B_n$. A colouring determines a unique height with value zero at the origin after subtracting the colour at the origin. Indeed, each nearest-neighbour colour difference has a unique representative in $\{-1,1\}$ modulo $3$. The sum of these representatives around a unit square is even, divisible by $3$ and at most $4$ in absolute value. It is therefore zero. Summing along paths defines the height, and reducing it modulo $3$ and choosing the colour at the origin recovers the colouring. Thus the number of anchored heights of unit absolute increment on $B_{m+1}$ is $C_{m+1}/3$.

The limit

$$h_{\mathrm{top}}=\lim_{n\to\infty}\frac{\log C_n}{n^2}$$

exists. For fixed $m$ we partition $B_n$ into $\lfloor n/m\rfloor^2$ disjoint translates of $B_m$ and a remainder of at most $2mn$ sites. Restriction is injective, so $C_n\le C_m^{\lfloor n/m\rfloor^2}3^{2mn}$. Dividing by $n^2$ after taking logarithms shows that the limsup is at most $\inf_m(\log C_m)/m^2$, which is at most the liminf. Each proper colouring of a box extends to the plane by reflection in the box sides, so this is the topological entropy of the plane colouring space.

### Lower bound on the number of zero-winding configurations

The boundary of $B_{m+1}$ has a perimeter of $4m$ edges. The anchored height on this boundary is determined by its increments read from the origin around the perimeter. There are at most $2^{4m}$ choices. A largest class with common boundary, denoted by $\mathcal B_m$, consequently satisfies

$$|\mathcal B_m|\ge\frac{C_{m+1}}{3\cdot 2^{4m}}.$$

Let $N$ be even and at least $2m$. Write $N=2qm+2k$, where $q=\lfloor N/(2m)\rfloor$ and $0\le k<m$. At each of the $(2q)^2$ positions of an array of boxes of side $m$, choose an element of $\mathcal B_m$. Reflect horizontally for odd horizontal box indices and vertically for odd vertical box indices. The incident boxes use the same boundary values on their shared side. Extending the array periodically in the plane produces a height of period $2qm$ in both directions with unit absolute increments. To extend the period to $N$, we alternate the first two positions along each direction for $2k$ additional steps. We preserve all values in $B_{2qm}$ and return to the first position at the end of the new period. Each chosen box is recovered from its interior values and the prescribed boundary values. The height is zero at the origin and has both periods, so its arrows form a unique zero-winding torus configuration. The Lean counting theorem implements this construction.

Write $Z_N^{00}$, $Z_N^{\mathrm{bal}}$ and $Z_N$ for the counts with both windings zero, with the single balanced condition, and with all windings allowed. We have

$$|\mathcal B_m|^{(2q)^2}\le Z_N^{00}\le Z_N^{\mathrm{bal}}\le Z_N
\le 2^{2N}C_N/3.$$

For the last inequality, the normalized height of the periodic lift restricted to $B_N$ determines all torus arrows except the $N$ using a height difference across each of the two sides of the box. We record these at most $2N$ arrow orientations separately. For fixed $m$ we have $2q/N\to 1/m$ as $N\to\infty$ along even sizes. The liminf of $N^{-2}\log Z_N^{00}$ is at least

$$\frac{\log C_{m+1}-\log 3-4m\log 2}{m^2}.$$

Sending $m\to\infty$, we obtain $N^{-2}\log Z_N^{00}\to h_{\mathrm{top}}$. The other two counts have the same limit.

### Identification by entropy

For any of the three uniform torus laws, sample the periodically lifted arrows, take their normalized height modulo $3$, and add a single independent uniform colour to all sites. Denote the resulting plane colouring law by $\mu_N$ and the colouring by $\eta$. The law is stationary. Translating the arrows translates the height and subtracts the height at the new origin. The uniform shift absorbs this subtraction.

Let $\mathsf H$ denote Shannon entropy with natural logarithms and let $Z_N^{\mathrm{sel}}$ be the count for the chosen law. Given $\eta|_{B_N}$, the arrow configuration can have at most $2^{2N}$ possibilities by the same determination of the arrows inside the box. By the chain rule,

$$\mathsf H_{\mu_N}(\eta|_{B_N})\ge \log Z_N^{\mathrm{sel}}-2N\log 2.$$

Fix $m$. By stationarity and subadditivity of entropy over the disjoint boxes,

$$\mathsf H_{\mu_N}(\eta|_{B_N})\le
\lfloor N/m\rfloor^2\mathsf H_{\mu_N}(\eta|_{B_m})+2mN\log 3.$$

If $\mu$ is a subsequential weak limit, the probabilities of each colouring on $B_m$ converge, and Shannon entropy is continuous on this finite probability simplex. Dividing the two inequalities by $N^2$ and passing to the subsequence, we obtain

$$\frac{1}{m^2}\mathsf H_{\mu}(\eta|_{B_m})\ge h_{\mathrm{top}}.$$

The opposite asymptotic bound follows from $\mathsf H_{\mu}(\eta|_{B_m})\le\log C_m$. Hence $\mu$ has maximal entropy. By uniqueness of the maximal-entropy proper three-colouring law on $\mathbb Z^2$, every such limit is the same. Compactness of the colouring space then gives convergence of each complete sequence. We recover the arrow law by the local map that takes each colour difference to its representative in $\{-1,1\}$ with the height convention above. Thus the three arrow sequences have one common weak limit $\pi$. For uniqueness of the colouring law, see Ray and Spinka, *Proper three-colourings of $\mathbb Z^2$ are Bernoulli*, page 2 and the references cited there. [Paper](https://arxiv.org/abs/2004.00028)

The common law is the full-plane square-ice law in the manuscript. The paragraph following (6) in Duminil-Copin, Kozlowski, Lammers and Manolescu identifies their plane law with the raw torus limit when both side lengths tend to infinity. In particular it identifies the raw even-square diagonal. [Theorem 2.2 and (6)](https://arxiv.org/html/2603.06268v1)

## Application to the reversible response

For each fixed $x,y\in\mathbb Z^2$, the squared height difference is a bounded function of the arrows on any fixed path joining the two faces. Its expectation therefore passes to the common limit along the both-zero-winding sequence. Applying Duminil-Copin, Harel, Laslier, Raoufi and Ray, Theorem 1.1, at torus distances at least two and taking the limit, we obtain some $K>0$ such that

$$K^{-1}\log(1+|x-y|_1)\le
\mathbb E_\pi[(h(x)-h(y))^2]\le K\log(1+|x-y|_1).$$

For distance zero the squared difference is zero, and for distance one it is one. For $d\ge 2$ we use $\log d\le\log(1+d)\le 2\log d$. Arrow reversal preserves $\pi$, so height differences have mean zero. [DCHLRR Theorem 1.1](https://arxiv.org/abs/1911.00092)

In the stopped-walk theorem, the radius is the Euclidean norm. From $|z|_2\le |z|_1\le 2|z|_2$ and $1+2|z|_2\le(1+|z|_2)^2$, we have

$$K^{-1}\log(1+|z|_2)\le
\mathbb E_\pi[(h(z)-h(0))^2]\le 2K\log(1+|z|_2).$$

For $i=1,2$, let $e_i$ be the $i$th lattice step and let $\omega_i(x)\in\{-1,1\}$ record the orientation of the edge from $x$ to $x+e_i$. The original drift has components $\Phi_i(\omega)=(\omega_i(0)+\omega_i(-e_i))/2$. Put $a_i(\lambda)=\langle\Phi_i,(\lambda I-\mathcal S)^{-1}\Phi_i\rangle_{L^2(\pi)}$, where $\mathcal S$ is the symmetric part of the environment generator and $I$ is the identity. Applying `balancedPlane_components_hMinusEnergy_log_growth` with $c=K^{-1}$ and $C=2K$, we obtain

$$\frac{1}{144K}\log(1/\lambda)\le a_i(\lambda)
\le 2K\log(1/\lambda)\quad\text{for }i=1,2,$$

for $0<\lambda\le 1/2$ and $72K\le\log(1/\lambda)$. In Lean the route is to construct the common-law certificate, apply the DCHLRR conversion and the existing norm comparisons, and use the reversible client at this one law.

The remaining nonreversible estimate concerns the actual `massiveResponse`. With $s_i(\lambda)$ the `dualSkewEnergy` for the same source $\Phi_i$ and mass $\lambda$, `two_mul_reversibleEnergy_sq_div_le_massiveResponse` proves the lower comparison $2a_i(\lambda)^2/(a_i(\lambda)+s_i(\lambda))$. For example, $s_i(\lambda)\le C a_i(\lambda)^{3/2}$ would prove the square-root logarithmic lower order by this comparison. The matching nonreversible upper order, changing-cell estimates and quenched limit still require proofs.
