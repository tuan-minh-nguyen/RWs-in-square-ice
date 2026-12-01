# Integrated O1/O3 interfaces and two bounded O2 packages

## Review, preservation and current scope

Reviewed and independently reproduced the four submissions named in the title:
`smx4q4xpc/m1`, `smx4q4xpc/m4`, `smx4pw0bs/m1`, and `smx4pw0bs/m2`.
GitHub `main` was fetched before installation:
`40e4e3e0a4864861c85c0e4225175f1f7300ded0`, `up_to_date`.
The accepted worktree remained on `o3-formalisation-repairs`; the dirty root
and suspended O4–O6 material were not touched.

The O2 original `development/` sources are deliberately preserved. Their
reviewed source bytes are now integrated into the corresponding ordinary
`SquareIce/Analysis` modules and imported transitively through the two new
umbrella entry points. This is bounded integration of checked proof content,
not the final promotion/removal of `development/`. No development file was
deleted, and no root build imports `development/` as a second graph.

## O3 fixed-cell expectation and scalar contraction (m1)

Installed `SquareIce/Analysis/O3FinalExpectation.lean`, its literal client and
its registered audit.

The proof establishes the actual `0 ≤ L ≤ 4E` polynomial-cutoff bounds and
common-measure localization on a good event. It keeps both actual global/local
Poincare hypotheses, exact normalized datum, actual dual gradient/flux,
integrand-level H/E stream factor, and real `MemLp` inputs. The good-event flux
estimate is used without changing its source interfaces. The complementary
term is derived by eventwise Cauchy–Schwarz with `μ(Gᶜ)` square-root tail.

The stationary coarse-gap calculation gives `gm − gn`, using exact tile masses,
local expectations and finite-sum integrability. Combining the retained
`gn ≤ 4∫L + 16(gm−gn)`, with `a = 1600 C` and valid Young absorption, derives
the stated one-scale contraction with denominator `K+1/2-d`, positive from
`d < 1/2`, and all three physical error contributions. No numerical smallness,
scale induction, common-law construction or changing-cell conclusion is claimed.
The actual common-law event and its statistics remain to be supplied.

## O1 strict annulus interface (m4)

Installed `SquareIce/Components/ActualStrictAnnulusInterface.lean`, its client
under `SquareIce/Components`, and its registered audit.

The dictionary identifies the literal `CircuitInAnnulus` support at
`floor r + 1`, `floor R` with `latticeRadius ≤ R` and `r < latticeRadius`.
The corrected counter retains the original `alternatingArmNumber` operand,
with no relaxed signs or Jordan nesting fields. Two-orientation failure,
component radius, filled planar radius and protective enclosure clients
preserve their usual scale restrictions and constants. The native positive
circuit is widened only after it has been obtained.

Every probability result still requires the explicit pointwise identification
of the supplied `CrossingArmTails.K` with this strict counter. No counter law,
continuum `AltCircuit₂` equivalence, unrestricted cyclic DKKLM identification,
scale-uniform positive circuit probability or parent/external-boundary result
is established.

## O2 low-frequency/logarithmic package (smx4pw0bs/m1)

Integrated the thirteen required low-frequency development modules plus
`O2QLowEight`, preserving the complete original interfaces apart from the
private proof/arity corrections in `repairs.diff`.

Fresh checks establish the existing positive-mass scalar, stream-gradient and
translation bounds and both authored half-rate corrector theorems. The actual
regularized dyadic band estimates preserve exponent `p=8`, mass `2/T`, resolvent
factor `2`, both physical axes, source minima, absolute summation and right
inverse. The comparison wrapper preserves the manuscript ell/loglog form
and explicit scale inputs, never instantiating them without proof.

The real vertical transposition rewrite was corrected. A direct import of the
authored `O2LowFrequency` is added; finite NNReal/ENNReal 8 casting and exact
specializations make the existing p=8 statements available. The pre-existing
`maxHeartbeats` line was removed after the default-limit proof compiled, not
replaced by another option. Warning-fatal no-op tactics were removed; no
linter suppression was added.

Excluded from this bounded package: full `qlow8` on the real path, the
`v_R,c_n` drift decomposition (including its L² tail), the actual `qtnorm`
scale instantiation, the forward/reversal combined eighth-power path estimate
and `qcur`.

## O2 actual phase-current divergence package (smx4pw0bs/m2)

Integrated `O2DiscreteEighthMoment`, `O2DyadicPathMaximum`,
`O2ActualCurrentMoments` and new `O2ActualPhaseCurrent`.

The last theorem uses a measurable representative of the actual Lp corrector
to define both real forward-difference axes. It proves the pointwise current
divergence/four-translate-Dirichlet dictionary, transports the incident budget
by the real finite-offset phase equivalence (with reversal invariance explicit),
and obtains an annealed bound on the full supremum over `t ∈ [0,T]` of the
Dirichlet occupation's eighth power. The bound is `C*T^4` times that same
field's incident L⁸ budget. It does not assume a bounded current: clipping is
used only in the approximation/Fatou argument. `phaseRect` changes only from
`def` to `abbrev` with the same fields, making reduction transparent without
changing the carrier or offset probabilities.

This provides the Dirichlet component. The scalar massive occupation term,
exact low-frequency/version combination, final manuscript `qlow8`, residual
current and `qcur` remain open. Neither O2 submission discharges the required
common square-ice realization on its own.

## Verification, source scope and audits

Each member's replay was independently rerun, with stale base-head pins
refreshed only after the canonical/base change was identified:

- O3 m1: nine fresh source/client/audit builds; 16 + 5 declarations at its
  upstream audits and 13 new declarations (5 public source, 3 generated public,
  5 private); original literal client statement pinned.
- O1 m4: two fresh full passes, 248-module inventory, two support sources,
  candidate/client/candidate audit and two support audits. Its package has
  18 individually checked declarations, 13 public/generated and five
  canonical-private, plus two generated index-only entries explicitly
  separated. Continuum/unrestricted identification is not a side effect.
- O2 m1: all 14 source modules built twice; all 14 audited, 292 individual
  permitted-axiom reports and eight compiler index-only entries separated.
  Its four `O2QLowEight.olean` files across member and coordinator replays
  have the same hash.
- O2 m2: all four source modules built twice; all four audited, 229 individual
  permitted-axiom reports and 32 generated index-only entries separated.
  The new coherent/divergence input remains the actual path field.

Only `propext`, `Classical.choice` and `Quot.sound` were accepted. Compiler
index-only entries without `ConstantInfo` are explicitly inventoried, not
reported as proved declarations. Stripped scans reject placeholders, custom
axioms, native shortcuts, heartbeat/depth changes and suppression options.

The 22 canonical source/client files (including relocated O1/O3 clients) and
four test audits were then compiled from the installed bytes: all 26 Lean
invocations returned zero and all 26 artifact outputs were regular files.
The leaf check saw the 13-declaration final-O3 inventory and the strict-annulus
18-declaration property directly. The two separately owned dynamic audits
retain their 292/229 reports respectively; these are not a combined global
axiom count. Four distinct new entries were added to the registry, retaining
uniqueness (1,183 registered audits at the checkpoint).

The review harness initially had a dotted-module-to-filepath conversion bug
and an expected-count string that omitted `requiredPublic=5`; these were
corrected rather than treated as proof failures or by weakening audit guards.
One stale-base refusal was preserved. `direct-build-summary.log` contains
the successful record and the actual count of the 26 compiled targets. The
large full-signature audit output is retained locally; its exact code and
review commands remain in the submitted member directories.

## Outstanding gate

Selective installation is verified only as above. Complete whole-tree HLFET,
full registered registry replay, the final changing-scale/O2 assembly and
all principal qip/MainMomentStatement/thm targets remain open. The latest
preceding whole-tree attempt at 0834ca9 failed at `O3FiniteSetMaximum` and
`NativeO3AdjointExtension`, separately owned by `smx4qpiox`. This integration
does not erase those reported build gates.
