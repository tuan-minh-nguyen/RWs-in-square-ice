# Wave 39: exact four-torus frozen classes and finite-support action transference

Baseline: [WAVE38](WAVE38.md), with **414 sources and 233 passing audits**.
This wave adds **14 source modules and nine audit files**, giving **428 sources
and 242 audits**. It includes the seven reviewed accepted directions of
`smwro87ql` and one independently repaired coordinator rescue from its
abandoned transference direction. Board `solved` status is administrative; the
paper's `thm:main`, `celiso`, `celall`, and `qip` remain unproved.

The new audit files contain **172 principal axiom reports**. Integration only
changed module paths except for the one-line orientation repair documented in
[FINITE_TRANSFER_RESCUE](FINITE_TRANSFER_RESCUE.md). Accepted declarations and
all their mathematical premises were preserved.

## Accepted directions

### 1. Exact raw-orbit/action representation (m2/d1)

`InfiniteVolume/MassiveB1A2PhaseRepresentation.lean` uses `Lp.coeFn_tsum` to
prove, simultaneously for all raw indices `n` on an AE set,

  `raw(K, phaseOrbit(v,x), n) =
    (phaseConvolution KLat v) (augTranslate (-n) x)`.

The reindexing keeps exactly the raw `K (n-m)` coefficient and correct negative
translation. The zero-index form and the reversed-conjugate adjoint are
included, as are literal stream-gradient faces 0 and 2 with their separate
plain reflection and signs. Only the supplied `StationaryModel`, `μ>0`,
`[Fact (1≤p)]`, and actual Lp input occur. This is representation, not
strong-Lp transference or `eq:mul1`.

### 2. Literal four-torus frozen class certificates (m5/d2)

Five `Components/FourTorusFrozen*.lean` modules prove, at `fourTarget=(2,0)`
with the empty Unit conditioning cylinder,

* frozen plus `=466`, frozen minus `=68`;
* frozen conditioned class `=534`;
* the complete plus target set `=990`, using the previously certified legal
  conditioned count 456.

Three disjoint first-unequal-neighbour branches have signed counts
`296/0`, `108/40`, and `62/28`. Their generated lists are membership-equivalent
to the actual pruned search-tree branches, with filtered-height subtype
equivalences. Six kernel `decide` duplicate-freedom/length certificates feed
the disjoint-union cardinality assembly; these are not raw `#eval` promoted to
claims and no `native_decide` is used. No general branching/FKG, frozen-class
asymptotic, probability tail, or main-theorem conclusion follows.

### 3. Reflection covariance on the genuine finite-orbit AE band (m1/d3)

`Components/AEReflectionCell.lean` treats the actual AE observable directly,
not the already uninhabitable strong marked-band interface. Exact signed
reflection conjugation of the weighted cell proves fixed/uniform-offset pp and
qq covariance and both mixed zero entries of the two-representative reflection
mean. On the genuine Unit-indexed finite-orbit band, reflection fixes the
defect height and permutes all sixteen sampled environments, preserving the
uniform orbit law. The principal concrete results are
`actualBand_reflectionMean_pp01_zero`, `pp10_zero`, `qq01_zero`, and
`qq10_zero`, for each phase and all positive `N,ν`.

This is not transpose invariance, equal-axis or individual-cell scalarity, a
DKKLM-law identification, or full `celiso`.

### 4. Genuine wired-root estimates (m4/d7)

`TorusLimit/WiredRootedChernoff.lean` proves, for the literal
`sourceSameScaleCount`, the all-scale estimate

  `P(m ≤ N) ≤ E[q^N] / q^m` for `q≥1`,

with the tilted numerator rewritten exactly as the `2^k` weighted profile sum
rather than bounded by an invented independence or cardinality premise.

`TorusLimit/WiredRadiusArmMoment.lean` transports the actual finite-wired arm
tail to the rooted cap radius and gives the capped-power formula at cap `2^N`

  `E R_N^p ≤ 1 + Σ_{k<N} 2^((k+1)p) *
      (if 64≤2^k then P(AbsoluteCutArmTail seed (2^k/8) 4 1) else 1)`.

Infinite-component conventions are retained. No arm-decay estimate, uniform
finite MGF/radius moment, nested external-circuit argument, or infinite-volume
moment theorem has been supplied.

### 5. Raw B2A1 strong bounds at every finite exponent (m8/d5)

`Analysis/B2A1FullRangeLp.lean` proves the literal
`periodicB2A1Kernel μ k = -massiveB1A2Kernel μ (swap k)` and transports raw
convolution exactly through coordinate swap, without changing displacement.
It therefore transfers every finite `1<p<∞` raw strong estimate from B1A2 with
the **same** mass-independent constant, including the explicit three regimes.
The separate index dictionary identifies the actual reflected stream-gradient
B2A1 coefficient with this raw kernel. This is not yet stationary-action
transference or full vector `eq:mul1`, and B1A1/B2A2 remain open.

### 6. Two exact B1A2 stream-gradient vector entries (m6/d6)

`Analysis/StreamGradientB1A2VectorLp.lean` proves the literal row-0 and row-2
coefficient identities: negative faceScale at displacement `(1,0)` and positive
faceScale at `(1,1)` after reflection. Raw reflection, translation and
`finTwoArrowEquiv` preserve every strong-Lp premise. The resulting explicit
bounds hold for every finite `1<p<∞` and `μ>0`, using the exact three-branch
B1A2 constant and an explicit two-row budget `2*faceScale*C_p`. No `64/μ`
factor is introduced. This is two raw vector entries, not full matrix assembly,
`eq:mul1`, `mul2`, `mul3`, or action transference.

### 7. Exact two-step parent scale and reflection law (m7/d4)

`Probability/RaySpinkaTwoStepScale.lean` repairs the relevant old/new
comparison on the existing genuine two-height model. The parent
`diamond 4` has excluded dyadic exponent one; its two children have exponent
zero. First loss is one, second loss zero, and the exact parent-to-grandchild
telescope is one. Positive-total-loss probability and expected loss are one,
and the existing two-height reflection preserves the normalized two-step law.

The earlier statement that the two *enclosed child* exponents were both zero
remains true; the newly recovered parent scale is not a general strict-nesting
theorem. No DKKLM/adaptive filtration, global eligible-child nesting repair,
general conditional decrement, coupling theorem, `celcoupl`, or `celmix` is
claimed from this finite model.

## Coordinator rescue: finite-support L2 action transference

The transference direction d8/m3 ended without a solution, so this is not an
eighth accepted board result. After a single AE-equivalence orientation repair,
`Analysis/ActionTransference.lean` and
`InfiniteVolume/PhaseTwoIndexTransference.lean` independently compile. They
implement exact finite-window square-norm averaging, explicit square windows,
the Foelner limit, and the same raw strong-`(2,2)` constant on the actual
checkerboard-phase action. The final theorem includes AE-defined `MemLp`
representatives; a bounded-cylinder statement directly uses every supplied
`StationaryModel`. [FINITE_TRANSFER_RESCUE](FINITE_TRANSFER_RESCUE.md) gives
proof and verification details.

The retained boundary is essential: this is finite-support L2 transference,
not an untruncated massive-B1A2 action estimate and not full general-p
Coifman--Weiss transference. A strong bound for a full raw kernel does not by
itself give the particular finite-support kernel input needed here, and the
actual operator limit remains to be joined to a suitable approximation.

## Next genuine gaps

1. derive constant-controlled finite-kernel approximants for a literal raw
   channel, join them to the actual phase operator, and extend transference
   beyond L2 without invented mass dependence;
2. close the remaining B1A1/B2A2 raw entries, vector assembly, `eq:mul1`,
   `mul2`, `mul3`, and the genuine `μ^(-1/2)` response;
3. establish the actual DKKLM/Gibbs component and cell laws needed for
   `celiso`, not merely symmetries of a finite orbit;
4. prove large-scale arm decay and adaptive conditional scale loss useful for
   `celshort`, `celwide`, finite-energy comparisons, and `celall`;
5. only then assemble `thm:main` and `qip`.

## Global verification

The retained complete report is `BUILD_428.log`, with **428 built local modules**, and `verification/run-428.log`, with **242 audits and 428 scanned sources**. Every audited declaration uses only `propext`, `Classical.choice`, and `Quot.sound`; the source-placeholder and unsafe-declaration scans passed. The first full pipeline run failed only on four incorrectly qualified frozen-class identifiers in `IntegratedAudit`. After qualifying them through `FourData`, the focused audit passed and the complete replacement audit run succeeded. Only those audit identifiers changed; no theorem statement was edited. The failed pre-repair logs are retained as `IntegratedAudit.pre-repair.log` and `verification/run-428-pre-repair.log`.
