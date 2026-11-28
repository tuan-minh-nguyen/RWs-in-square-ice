# Overall formalisation progress: verified status and a bounded estimate

## Bottom line

After integrating the two reversible geometry boards, a defensible engineering
estimate is **about one quarter of the full paper formalization**, with a broad
**20–30%** range. This is a judgment of useful mathematical coverage under an
explicit weighting, not a computable percentage of a theorem, a probability of
success, or an estimate of time remaining. The remaining model-level and
statistical work is among the hardest parts of the paper.

There is no intrinsic percentage of a proof. Counting source files, lemmas,
axiom reports or solved agent directions would be misleading, especially when
a theorem retains `A → MissingInput → B` as one of its assumptions.

## Verified checkpoint

The canonical **1,509-source / 945-audit** run completed. It reported
**24,787 nonempty permitted-axiom groups** and **360 axiom-free reports**,
using only `propext`, `Classical.choice` and `Quot.sound`. No Lean error or
warning was reported. The frozen input digest is
`75f2961655a40127c9a94181b20e83e1f938052454775d73628b3168fe39bced`.
The build and registry took 2,029 seconds, cache-assisted and not from empty.
Inputs are byte-identical before and after the run. The complete build state
has 1,509 recorded modules. Exact records are
`BUILD_1509_dependency_aware.log`, `verification/run-1509.log`,
`verification/final-1509-gate.json`, and
`verification/source-1509-scan.txt`.

These figures verify source coherence, kernel elaboration and absence of
custom logical assumptions. They do **not** measure mathematical completion.

## The weighting behind the estimate

The weights prioritize the decisive physical gates, not how much code exists
under any one heading.

| Work area | Weight | Coverage judgment | Evidence and leading missing inputs |
|---|---:|---:|---|
| Gate 1: one coherent intended realization | 20% | about 20% | Substantial finite geometry, torus, sign and conditional interfaces exist. Missing: one intended full-plane law with simultaneous balanced/both-zero-winding identification, coherent selected components/signs, parent/external geometry, radius/crossing data and changing-cell dictionaries. |
| Gate 2: changing-cell statistics to physical response | 35% | about 30% | The original-drift geometric-time identity, exact stopped-walk moments, weighted band statistics and covariance/response interfaces are verified. Missing: changing-scale `celiso`/`celshort`/`celwide`/`celall`, omitted-tail and full residual statistics, direct dual-skew control, and `SmallMassMassiveResponseLogBounds`. |
| Gate 3: actual compensated process and QIP | 30% | about 15% | Clock/choice observables, compensated finite segments, some càdlàg and corrector-removal mechanisms exist. Missing: the intended common corrected-natural covariation, normalized bracket and jump limits, actual FCLT and tightness, bounded-horizon corrected-process convergence, quenched/annealed J1, and identity covariance. |
| Gate 4: physical scale and final assembly | 15% | about 35% | Green–Kubo, Tauberian and covariance reductions are strong. Missing: the actual physical scale normalization and its comparison, the needed model/source identifications, integro-differential hypotheses, and their intended physical statistics. |

The weighted sum is about **24.25%**, rounded to **about 25%**. The 20–30%
interval acknowledges that assigning partial credit to genuinely useful, but
conditional, mechanisms is judgmental. Unknown downstream obligations and
interactions make the estimate necessarily coarse.

## What the new boards actually completed

`smx01insp` and `smx02psv3` added the normalized-height source layer, reversible
Neumann/covariance expansion, exact signed original-drift geometric-time
identity, uniform finite-path and stopped-PMF representations, exact stochastic
moments, the $[0,1]$ correction, nonzero row/diagonal coefficient checks, and a
conditional logarithmic transport. They also checked why the fixed derivative
window can fail while a direct three-halves bound holds for the periodic row,
and how support-bounded interchange avoids a false generic Euclidean bound.

For any supplied stationary model $D$ and $\lambda>0$, the exact result has
the form

$$\sum_i a_i(\lambda)
 = \mathbb E[V(S_{N_\lambda})]-q_\lambda,
 \qquad q_\lambda\in[0,1].$$

This is important reusable mathematics. It is not a construction of the
intended model, a proof of its log-height law, an intended direct skew-source
estimate, an upper physical response, a covariation limit, or a moment/QIP
assembly. `prop:height.variance` and the intended-law axis interchange remain
separate named obligations.

## Strict completion status for the user's actual targets

- **Gate 1:** open.
- **Gate 2:** open.
- **Gate 3:** open.
- **Gate 4:** open.
- **Literal `qip`:** unproved, including all three convergence/covariance parts.
- **`MainMomentStatement`:** unproved for the actual physical walk.
- **`thm:main`:** not completed.
- `SmallMassMassiveResponseLogBounds` remains an explicit hypothesis in the
  final reduction interfaces, not a discharged small-mass theorem.

The latest supplied `main-4.tex` specifications of `thm:main` and QIP are being
tracked, not silently replaced by older source versions. Changes of interest
in this manuscript require an updated source-fidelity audit; module completion
alone does not track those additions.

A solved specialist board is therefore not a paper percentage by itself.
Conversely, zero closed pivotal end gates does not mean the verified supporting
mechanisms are worthless: the estimate above credits useful infrastructure,
while attempting to keep the hardest open dependencies visible.

## Primary next obligations

1. Construct and identify the genuinely common intended realization and
   simultaneous component/sign/radius/geometry package.
2. Establish changing-cell/cutoff, full residual-current and omitted-tail
   statistics, then the direct skew and two-sided physical response.
3. Build the actual corrected process/covariation/bracket chain and prove
   normalized tightness/FCLT/J1 and identity covariance.
4. Identify the physical scale and instantiate the final Tauberian/QIP
   assemblies without turning their hypotheses into conclusions.

See [PIVOTAL_GATES.md](PIVOTAL_GATES.md) for the actual completion contracts,
[DEPENDENCIES.md](DEPENDENCIES.md) for retained inputs, and
[SMX01INSP_INTEGRATION.md](SMX01INSP_INTEGRATION.md) for this verified update.
