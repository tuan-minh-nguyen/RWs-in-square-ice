# O1: adaptive maximal-domain search and the actual conditional laws

Base commit `fcc4643b7ea19682ce077de28507321dbfdc27cc`.

This batch connects the actual maximal even-domain search to the previous exact absolute-height observation recursion. All four Lean files are development candidates, not elaborated or audited in the current environment. No production imports, registered theorems, or pinned dependencies are changed. Source: Ray–Spinka, *Proper 3-colorings of Z² are Bernoulli*, arXiv:2004.00028v1, Sections 3.1, 3.2, 4.1 and 4.2, Proposition 4.1 and Corollary 4.2. Their definition of a domain in Section 3.1 is precisely finite simply connected with even internal vertex boundary.

## New modules

- `RaySpinkaOrderedMaximalSearch`: the site selection is from the retained ordered observations. Each charged transition extends both exact marginal fibres and the previous observations. The finite run stops within one more than the unobserved cap cardinality. Every new query is outside the strict interior of every admissible domain of any terminal completion; at success every compatible completion has the same largest domain. The exact-zero boundary is common to both charged posterior laws.
- `RaySpinkaSearchExteriorPosterior`: the signed exterior record is a finite observation of the actual conditioned height carrier. The fibre of that observation is literally equivalent to the normalized uniform interior when the preceding absolute observations are retained outside its strict interior. The posterior identity and the finite mixture identity are explicit PMF statements.
- `RaySpinkaActualOrderedInitialState`: the common finite height bound does not truncate either marginal. The initial high record is masked on unobserved vertices, and the low fibre is the padded smaller height law. Mixing the exact high posteriors reconstructs the full larger law. Composing this with the actual finite search preserves both marginals.
- `RaySpinkaMaximalDomainSelectionFibre`: the largest actual admissible domain is unchanged under modifications of its strict interior. The record consisting of this domain and its signed exterior therefore has exactly the ordinary signed exterior fibre. This removes any extra conditioning from the one-sided fallback selection, and also applies to the initial independent exploration.

## Mathematical point

Let E be the largest admissible domain for h. Suppose g agrees with h outside the strict interior of E. Then E is admissible for g, so its largest admissible domain G contains E. Every boundary vertex of G either lies outside E or belongs to the internal boundary of E. Thus G is also admissible for h, and G⊆E. Therefore G=E. No identification with a particular ordered polygon is required. After revealing the signed exterior, all prior absolute observations outside the strict interior are fixed automatically, and the finite splice bijection identifies the exact normalized uniform interior posterior. In particular there is no extra weight depending on the selected domain.

## Finite regression

Run `python3 check_adaptive.py`. The test enumerates all absolute profiles on the radius-four diamond with zero boundary, weighted by the exact number of signed lifts (the positive-component sign count). It checks the exact quantile transition for all 256 exterior absolute records, the full mixture over those records, both original marginals, and the signed exterior fibres and stability of selected maximal domains under interior splicing. Fractions and integer counts are exact. These checks do not certify the Lean declarations or any asymptotic estimate.

## Remaining work

The 53-module diagnostic for the previous commit was still queued at the last GitHub check, behind the previous full registered audit. No actual elaboration errors from the corrected diagnostic are available yet. The present batch requires Lean replay on the pinned toolchain. The full two-search iteration, normalization and conditional law at every retained state must still be instantiated; the probability estimates must be applied to these actual stopped histories, the finite-to-full-plane limit completed, and E1/E3/E4/E5 connected to the same square-ice law. No completion of O1 is claimed.
