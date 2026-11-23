# E1/E2: actual torus measures, zero-winding cluster laws, and height variance transfer

This is a **partial solution with an explicit external-probability gap**, not a proof of `thm:main` and not a claim that the DKKLM/DCHLRR theorems have been formalized.

## What is proved

### Actual finite-volume and full-plane objects

- `TorusLimit.lean` defines `periodicLift` from every finite six-vertex torus configuration to the existing full-plane `Environment`, including nonzero-winding configurations. It proves the ice rule, compatibility with translations and global reversal, actual uniform PMF/measures, and invariance of their full-plane pushforwards.
- `EnvironmentCompact.lean` identifies full-plane environments with the closed zero-ice-rule subset of a Boolean product. The induced cylinder topology is compact, Hausdorff, second countable, metrizable, and Borel. Arrow evaluations, translations, and reversal are continuous.
- `TorusWeakLimit.lean` uses Prokhorov compactness to obtain an actual convergent subsequence of uniform torus cylinder laws. Its cluster law is translation- and reversal-invariant and has an explicit convergence certificate; it is not an arbitrary `StationaryModel`.

### The actual zero-winding/DCHLRR sector

- `ZeroWinding.lean` defines zero winding by vanishing signed arrow sums on all rows and columns and proves stability under translations and reversal.
- Every positive even torus has an explicit checkerboard zero-winding configuration; the alternating-sum proof is formal.
- `periodicLift_vertical_period` and `periodicLift_horizontal_period` compute period heights exactly.
- Ice conservation proves the converse propagation from base sums to all rows and columns. Thus `zeroWinding_iff_periodicHeight` is an exact equivalence with the two zero-period conditions for the existing normalized full-plane height.
- `ZeroWindingWeakLimit.lean` constructs normalized uniform measures on this subtype, proves translation/reversal invariance, and obtains a stationary, reversal-invariant weak cluster point of the actual positive even zero-winding torus sequence.

### Height observables and exact finite-volume formulas

- `HeightVariance.lean` proves fixed normalized-height evaluations continuous by expanding them as finite signed sums of arrows. Their squares are bounded continuous observables.
- Fixed height second moments converge along any torus weak cluster subsequence. Eventual lower and upper bounds pass to the limit with the same constants in `log_height_variance_of_cluster` and `zeroWinding_log_height_variance_of_cluster`.
- Reversal invariance implies every fixed height difference has integral zero (`integral_heightDifference_eq_zero`), so these second moments are centered variances.
- `FiniteExpectation.lean` identifies both torus height moments with explicit normalized finite sums over the actual finite configuration types.

## Remaining inputs needed for the paper's `pi` and `prop:height.variance`

1. **Full-limit identification, not just cluster extraction.** The code obtains an even-square, both-zero-winding subsequence. DKKLM Theorem 2.2 is still needed for the full cylindrical-marginal limit and its identification with the paper's `pi`. Formally one must prove uniqueness of all cluster points and the relation between this two-zero-winding route and DKKLM's rectangular, balanced-conditioned and unconditioned routes. Compactness alone does not prove this.
2. **The DCHLRR analytic estimate.** One must supply a uniform `C >= 1` and, for every fixed full-plane `x,y`, the eventual finite-volume bound assumed by `zeroWinding_log_height_variance_of_cluster`. The currently unproved subproblem is exactly the logarithmic second-moment estimate for `zeroWindingHeightSecondMoment`; no substitute stationary measure or variance axiom is introduced.
3. **Small deterministic translation of the literature statement.** DCHLRR uses torus L1 distance and `log ||u-v||_1`; the attached paper uses `log(1+|x-y|)`. One still needs the elementary representative check that fixed planar coordinates agree with their torus representatives eventually, plus adjustment of the logarithm on bounded distances. Reversal already supplies centering.
4. **Remaining lattice isometries.** Translation and global arrow reversal are proved. Full coordinate-swap/reflection invariance is an elementary follow-up, not supplied by this submission.

After inputs 1--3, the compiled transfer results give the stated logarithmic bounds for the actual limiting law. They still would not prove the rest of `thm:main`.

## Verification

Run `./verify.sh` from this member directory. It rebuilds all seven modules in dependency order and then `Audit.lean`. The checked `verification.out` reports only `propext`, `Classical.choice`, and `Quot.sound` for all eleven principal declarations. There are no `sorry`s or custom axioms.

## Sources and licensing

See `GapSources.md` for exact statements and scope. All Lean files here are new constructions against the supplied repository and installed Mathlib; no third-party Lean source was ported. Public papers are used only as mathematical citations, so this submission adds no third-party code license payload.
