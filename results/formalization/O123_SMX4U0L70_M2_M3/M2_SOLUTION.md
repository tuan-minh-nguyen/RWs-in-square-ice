# O2 joint low-frequency occupation bridge

## Result

`private/SquareIce/Analysis/O2ActualJointOccupation.lean` combines the accepted
scalar and current eighth-moment estimates on one common representative of the
actual phase-augmented `L⁸` corrector. It uses the original square-ice
phase/offset clock-and-choice path, not a substitute field or bounded-current
assumption.

Write

- `S(w) = ∫ x, phaseScalarRep D w x ^ 8 ∂law D`;
- `B(w) = ∫ x, phaseCurrentBudget D w x ^ 8 ∂law D`.

The central theorem
`exists_massiveDirichletPhase_occupation_eighth_moment_le` assumes only the
accepted reversal invariance. If `C₀` is the constant supplied by the accepted
phase-current theorem, its conclusion has the explicit combined constant
`C = 128 * (C₀ + 1)` and, for every `w`, start point and `1 ≤ T`, bounds

```
∫⁻ q, ⨆ t : Set.Icc 0 T, ofReal
  ((qfbCurrentOccupation phaseRect (massiveDirichletPhaseObservable D w T)
    q.1 start t q.2)^8)
```

by

```
ENNReal.ofReal (C * (T^4 * B(w) + S(w))).
```

The observable is definitionally

```
massivePhaseScalar D w T a +
  (1/2 : ℝ) * phaseDirichletRep D w (phaseStateOfOffset a).
```

Thus the left side is the eighth power of the whole-horizon occupation of
`T⁻¹ Re w + (1/2) Re(phaseDirichlet w)` on the literal path. The scalar budget
is exactly `S(w)` and the incident budget is exactly `B(w)`, with its accepted
`T⁴` factor. The coefficient `1/2` is in the field itself, not moved into a
formal multiplier.

The actual low-frequency client
`exists_actual_summed_lowFrequency_joint_occupation_bounds` additionally assumes
the existing coherent/crossing/finite-component inputs and reversal invariance.
For every `N` in the accepted range, physical direction, sufficiently large `T`
and every path start, it returns all of the following for the literal summed
regularized native-band forcing `f`, `v = ∑' k, f k` and
`w = 2 • walkResolvent D 8 (2/T) v`:

1. `Summable f`;
2. the exact right-inverse identity
   `T⁻¹ • w + (1/2) • phaseDirichlet D 8 w = v`;
3. the accepted bounds `‖w‖ ≤ K√T * manuscriptEll N T` and
   `‖translateLp ... w - w‖ ≤ K * manuscriptEll N T` on both axes;
4. `(fun x => (v x).re) =ᵐ massiveDirichletPhaseRep D w T`;
5. the joint whole-horizon bound above with the same `B(w)` and `S(w)`.

`ae_massiveDirichletPhaseRep_eq_real` is the independent general a.e. bridge
from any literal massive-resolvent identity to this common representative.
It expands the actual four translates and `4I` of `phaseDirichlet`; no arbitrary
operator factor is introduced.

## Proof outline

1. **One representative.** `potentialRep` is the previously used raw
   `AEMeasurable.mk` representative. `phaseDirichletRep`,
   `phaseCurrentBudget` and `potentialRep` are now public constitutive
   definitions so that the literal joint statement can name them. Their bodies
   are unchanged. `phaseScalarRep` is now visibly `(potentialRep ...).re`, the
   same construction it used before. No accepted occupation theorem statement
   was changed, and their proof semantics remain intact (see the exact diffs
   under `logs/`).
2. **Operator/representative bridge.** Translation invariance transports the
   representative equality through all four physical translations. Standard
   `Lp.coeFn_translateLp`, `Lp.coeFn_add`, `Lp.coeFn_sub` and `Lp.coeFn_smul`
   statements identify the common representative a.e. with the real part of
   `T⁻¹w + (1/2)phaseDirichlet w` in `L⁸`.
3. **Measurable whole-horizon suprema.** On each realized finite-jump path,
   `intervalIntegral.continuousOn_primitive` proves continuity of the time
   occupation on `[0,T]`. A countable dense subset of the time subtype therefore
   gives the same `ENNReal` supremum. Each fixed-time occupation is jointly
   measurable by the accepted theorem, so the whole-horizon supremum is
   measurable in the annealed variable. This permits exact `lintegral` addition;
   no unproved measurability assertion for an uncountable supremum is hidden.
4. **Pointwise combination.** Integral linearity gives occupation additivity.
   The even-power inequality is exactly
   `(a+b)^8 ≤ 2^7(a^8+b^8) = 128(a^8+b^8)`, without sign assumptions on the two
   occupations. The half-Dirichlet occupation is identified with `(1/2)` times
   the accepted Dirichlet occupation, so the accepted current estimate applies
   on the same path. The scalar estimate is used with its unit constant and mass
   cancellation already proved.
5. **Actual instantiation, not assumption.** The low-frequency client destructs
   the accepted summable-series/manuscript-log theorem and the new joint theorem
   separately, then pairs their conclusions for the same `w`. The reversal
   input is not omitted or silently instanced.

## Exact scope and remaining gaps

This is a checked joint component after the low-frequency definitions; it is
**not** a completion of manuscript `qlow8`, `qtnorm`, `qcur`, `qip`,
`MainMomentStatement`, `thm:main`, O2 as a whole, HLFET, or the audit registry.
In particular:

- the result keeps `B(w)` and `S(w)` explicit and does not assert the final
  single `C T⁴ [manuscriptEll]^8` comparison by converting the incident budget
  to the low-frequency gradient norm bound;
- it does not instantiate the separate physical `qtnorm` scale hypotheses;
- it supplies no `v_R,c_n` drift decomposition or `c_n` tail, no residual
  current estimate and no `qcur` conclusion;
- its a.e. identity concerns the common representative; it does not claim a new
  pathwise invariance theorem for an arbitrary alternative representative;
- no full-tree green, complete registry, installation, umbrella import,
  registry registration, development-folder promotion or external-law
  realization is claimed. Coordinator installation and those later gates remain
  outstanding.

## Verification

The accepted development base was initially
`d7622cd71e367e37135160822be84f0f69cb03dd`. It advanced during this run to
`d9e6852b194edea16496bb53fb7438e3687ebc40`, the coordinator-accepted pure-O3
m1 integration. All 17 O2/config/manuscript inputs were rechecked unchanged;
see `SOURCES.md`.

Both `reproduce.sh root` (from the repository root) and
`./reproduce.sh member` (from this directory) passed. Each performs two fresh
passes with canonical source/config/artifact `cp -as --update=none` overlays,
regular target sources and private oleans, a shared empty lock, direct Lean,
and `-DwarningAsError=true`. A fresh review label, for example
`./reproduce.sh coordinator-review`, is also supported from this directory.

Across every pass:

- joint client and three-module dynamic audit compile;
- PhaseCurrent: 21 entries = 11 public/generated + 10 canonical-private;
- ScalarOccupation: 31 entries = 11 public/generated + 20 canonical-private;
- JointOccupation: 18 entries = 10 public/generated + 8 canonical-private;
- 69 individual declaration axiom checks report only subsets of `propext`,
  `Classical.choice`, `Quot.sound`;
- exactly one compiler-index-only entry remains separate:
  scalar `cap._redArg`, which has no `ConstantInfo` and is **not** called an
  axiom-free declaration;
- accepted upstream current audit: four modules, 229 axiom checks and 32
  separately reported compiler-index-only entries;
- accepted scalar audit and literal client: 30 axiom checks and the above one
  index-only entry;
- all eight proof/client/audit sources pass the comment/string-stripped
  forbidden scan;
- all 16 direct builds in each pass succeed warning-fatally.

All three source oleans are byte-identical across both passes and both forms:
`f028771a…` (PhaseCurrent), `82caf6b0…` (ScalarOccupation), and
`e53adf63…` (JointOccupation). Full hashes are in
`logs/{root,member}/summary.txt` and `DELIVERABLES.sha256`.

Original development failures and the first harness failure are retained under
`logs/failures/` and `artifacts/failures/`; they are not used as success
evidence. Full canonical status snapshots and exact O2 status/hash comparisons
are in each reproduction log directory. Unrelated concurrent shared-worktree
changes are recorded rather than misreported as m2 changes.
