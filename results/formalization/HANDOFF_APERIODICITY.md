# Translation periods of the common square-ice law

## Lean results

Let `H : RectangularTorusLimitInput` be the sourced weak limit of the raw rectangular tori. Let `U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy` be the uniqueness input used to construct the common-limit certificate. We write $\pi$ for the law of that certificate, and $\tau_z$ for lattice translation by $z$. Then

$$
\pi\bigl(\{\omega : \tau_z\omega\ne\omega\text{ for every }z\in\mathbb Z^2\setminus\{0\}\}\bigr)=1.
$$

The theorems for the raw and checkerboard-phase laws require only `H`. The law of `commonLimitCertificate H U` is definitionally `H.law`, so the same theorems apply directly to the common model and its checkerboard-phase extension. See [CommonLimitClient.lean](../../SquareIce/TorusLimit/Bridge/CommonLimitClient.lean).

| File | Declaration | Conclusion |
| --- | --- | --- |
| [PositiveBoxEntropy.lean](../../SquareIce/TorusLimit/Entropy/PositiveBoxEntropy.lean) | `boxTopologicalEntropy_pos` | Proper three-colourings have positive entropy per site. |
| [PeriodicBoxCount.lean](../../SquareIce/TorusLimit/Entropy/PeriodicBoxCount.lean) | `card_periodicBoxColorings_le` | The count of box colourings consistent with a fixed nonzero period is at most exponential in the side length. |
| [PeriodicColoringEntropy.lean](../../SquareIce/TorusLimit/CommonLimit/PeriodicColoringEntropy.lean) | `ae_no_translation_period_of_isMaxEntropyColoringLaw` | Almost every proper colouring has no nonzero translation period. |
| [NativeAperiodicity.lean](../../SquareIce/TorusLimit/CommonLimit/NativeAperiodicity.lean) | `ae_no_translation_period_of_shifted_maxEntropy` | The same conclusion holds for the arrow environment. |
| [RectangularLimitEntropy.lean](../../SquareIce/TorusLimit/Bridge/RectangularLimitEntropy.lean) | `isMaxEntropyColoringLaw_shifted_rectangularLimit` | The existing raw-limit entropy proof is available independently of the reversible estimates. |
| [CommonLimitAperiodicity.lean](../../SquareIce/TorusLimit/Bridge/CommonLimitAperiodicity.lean) | `ae_no_translation_period_rectangularLimit`, `ae_no_augmented_translation_period_rectangularLimit` | The raw rectangular law, hence the common law, and its checkerboard-phase extension have no nonzero translation periods almost surely. |

## Proof

For $n\ge 0$, let $C_n$ be the number of proper three-colourings of $\{0,\ldots,n\}^2$. Write $h_{\mathrm{top}}=\lim_{n\to\infty}(n+1)^{-2}\log C_n$, as in `Entropy/BoxEntropy.lean`. Colour all sites of odd parity by zero. On the even parity class choose between colours one and two independently at the even-even sites and assign colour one at the remaining sites. We have

$$
C_n\ge 2^{(\lfloor n/2\rfloor+1)^2},
\quad h_{\mathrm{top}}\ge \tfrac14\log 2.
$$

Fix $z=(z_1,z_2)\in\mathbb Z^2\setminus\{0\}$. Put $w=|z_1|+|z_2|$ and let $S_n(z)$ be the set of box colourings satisfying $c(x-z)=c(x)$ whenever both sites lie in the box. For each site, repeatedly subtract $z$ while the resulting site remains in the box. The last site is within one of four boundary strips of width $w$. We therefore have $|S_n(z)|\le B_n$, where $B_n=3^{4w(n+1)}$.

Let $p$ be the probability that the full-plane colouring is fixed by $z$, and let $H_n$ be the Shannon entropy of the box law. Its mass $p_n$ on $S_n(z)$ satisfies $p_n\ge p$. Assign reference weights $1/(2B_n)$ on $S_n(z)$ and $1/(2C_n)$ on its complement. Their total is at most one. Using the finite entropy inequality against these weights, we obtain

$$
(n+1)^2 h_{\mathrm{top}}\le H_n
\le p_n\log(2B_n)+(1-p_n)\log(2C_n)
\le \log 2+\log B_n+(1-p)\log C_n .
$$

After division by $(n+1)^2$ and passage to the limit, we have $h_{\mathrm{top}}\le (1-p)h_{\mathrm{top}}$ and hence $p=0$.

For an arrow environment fixed by $z$, let $h_\omega$ be the height normalized at the origin. The translation identity reads $h_\omega(x+z)=h_\omega(x)+h_\omega(z)$. For every $x$ we then have $h_\omega(x+3z)-h_\omega(x)=3h_\omega(z)$. Thus the corresponding colouring modulo three, with any added constant colour, is fixed by $3z\ne 0$. Taking the countable intersection of the probability-one events over all nonzero $z$ proves the assertion for the arrow law. Any translation fixing an environment together with its checkerboard phase also fixes its arrow environment.

## Lean checks

The focused build covered the 134-module dependency closure of `CommonLimitAperiodicity` with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The audit checked full signatures for 21 public and 15 private declarations, including the seven moved declarations. It recorded 35 groups containing only `propext`, `Classical.choice` and `Quot.sound`, and one axiom-free declaration. See [CommonLimitAperiodicityAudit.lean](../../tests/square_ice/CommonLimitAperiodicityAudit.lean).

```bash
lake build SquareIce.TorusLimit.Bridge.CommonLimitAperiodicity
lake env lean tests/square_ice/CommonLimitAperiodicityAudit.lean
```

The following applications were checked with the certificate declarations and their finite-entropy proofs.

```lean
import SquareIce.TorusLimit.Bridge.CommonLimitAperiodicity
import SquareIce.TorusLimit.Bridge.CommonLimitClient

namespace SquareIce.TorusLimit.CommonLimit.Bridge

open MeasureTheory SquareIce Environment InfiniteVolume
open SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy

example (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    ∀ᵐ ω ∂(commonLimitCertificate H U).balancedPlaneLimit.model.π,
      ∀ z : Lattice, z ≠ 0 → translate z ω ≠ ω :=
  ae_no_translation_period_rectangularLimit H

example (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    ∀ᵐ p ∂PhaseAugmented.law (commonLimitCertificate H U).balancedPlaneLimit.model,
      ∀ z : Lattice, z ≠ 0 → PhaseAugmented.augTranslate z p ≠ p :=
  ae_no_augmented_translation_period_rectangularLimit H

end SquareIce.TorusLimit.CommonLimit.Bridge
```

## Prompt for Open Math OS

> Continue on `main` of `tuan-minh-nguyen/RWs-in-square-ice`. Import `SquareIce.TorusLimit.Bridge.CommonLimitAperiodicity` and apply `ae_no_translation_period_rectangularLimit H` and `ae_no_augmented_translation_period_rectangularLimit H` on the exact `commonLimitCertificate H U` law. Use the definitional equality recorded in `commonLimitCertificate_law`.
>
> Work on the restricted flip hypothesis in `CommonRestrictedSignClient.lean`. For each finite set of odd seeds `s` and odd seed `i`, prove that `boundedComponentFlip i.1 i.2` preserves the common law restricted to `GoodSeeds s`. Read `Components/NativeBoundedComponentLocality.lean` for finite witnesses, and `TorusLimit/NativeFlatFamilyLimitFlip.lean` for the existing singleton calculation.
>
> Start on a fixed finite arrow cylinder and a fixed box containing the component whose sign changes. First prove that two arrow patterns on a finite set of edges can be exchanged on a sufficiently large torus if the change in signed outflow at every incident vertex is zero. Apply this involution to the local patterns before and after the component flip. Prove cylinder agreement with the native flip once the component and tested arrows embed without collisions. Use the raw torus limit to transfer the equalities and exhaust the finite-component events by their local witnesses. Use the identity action where the flipped component is infinite. The single full-plane flip can leave the periodic lift range even at a flat singleton, as proved in `NativeTorusEscapeFlatStarObstruction.lean`. The torus involution must perform the periodic extension of the local modification.
>
> Apply `commonLimit_simultaneous_marked_sign_law_of_goodSeeds_native_flips` once the restricted-flip and crossing/radius inputs hold on that same model. Report the exact remaining inputs. Audit each declaration with the repository's pinned Lean and Mathlib.

The restricted-flip identity and the crossing/radius interface on the common law remain open. The changing-cell estimates, the physical response, the current and bracket limits, and the quenched invariance principle also remain open. See [HANDOFF_NEXT_PIVOTAL.md](HANDOFF_NEXT_PIVOTAL.md).
