# E2: exact zero-winding torus representative dictionary

## Result and scope

`TorusHeightRepresentatives.lean` supplies the deterministic bridge between
DCHLRR's finite-torus height formulation and the actual measures constructed in
`SquareIce/TorusLimit`. It does **not** prove the logarithmic variance estimate,
DKKLM full-limit uniqueness, or any generic mixing statement.

The module works with the existing `ZeroWindingEnvironment n`,
`periodicLift`, `normalizedHeight`, and
`zeroWindingHeightSecondMoment`. No replacement stationary measure or new
probabilistic hypothesis is introduced.

### Proved declarations

- `vertexRep` is the canonical nonnegative planar section of `vertexMod`, with
  `vertexMod_vertexRep` proving that it is a section.
- `torusHeight` evaluates the periodic lift at that representative.
  `eval_add_zsmul_period` iterates a period over an arbitrary integer multiple;
  `zeroWinding_normalizedHeight_vertexRep` and `torusHeight_vertexMod` then
  prove independence of the planar representative. This uses both zero-winding
  period identities, not just periodicity of arrows.
- `cyclicDistance` is `(a-b).valMinAbs.natAbs`, and `torusL1Distance` sums its
  two coordinates. Thus the distance is the shortest torus `L1` distance.
  `torusL1Distance_vertexMod_of_mem` gives exact componentwise hypotheses for
  agreement with planar distance, and
  `torusL1Distance_vertexMod_eventually` proves that every fixed planar pair
  has equal torus and planar `l1Distance` eventually along side lengths
  `2*(k+1)`.
- `heightSecondFunction_periodicLift_eq_torus` is the exact pointwise local
  observable dictionary. The central theorem
  `zeroWindingHeightSecondMoment_eq_torusHeightSecondAverage` rewrites the
  integrated moment as the normalized sum of descended torus heights over the
  actual zero-winding configurations.
- `abs_normalizedHeight_sub_le` proves the planar `L1` Lipschitz bound from the
  unit-jump property. `abs_torusHeight_sub_le` transports it using signed
  `valMinAbs` representatives. The consequences
  `torusHeightSecondFunction_le` and `torusHeightSecondAverage_le` are
  deterministic quadratic bounds only; they are not presented as logarithmic
  estimates.

## Primary-source normalization

Duminil-Copin--Harel--Laslier--Raoufi--Ray, *Logarithmic variance for the height
function of square-ice*, arXiv:1911.00092v2 (31 January 2022), Theorem 1.1,
states `c log ||u-v||_1 <= phi[(h_u-h_v)^2] <= C log ||u-v||_1` and explicitly
says that the norm is the `L1` distance in `T_n`.

Source checked live: <https://arxiv.org/html/1911.00092v2#S1.Thmthm1>.
Nguyen's attached `main.tex`, `prop:height.variance`, instead uses
`log(1+|x-y|)`. The DCHLRR HTML display has no `1+` or logarithm truncation.
Consequently this submission does not silently identify the displayed source
expression with `Real.log (1+d)` at bounded distances. A consumer must supply
the analytic estimate with an explicitly justified bounded-distance and
regularized-logarithm interface. In particular, no `Real.log 1 = 0` upper-bound
simplification is used here.

## Remaining inputs

1. The genuine DCHLRR analytic logarithmic second-moment estimate for the
   descended torus heights, including its precise bounded-distance/logarithm
   normalization. The quadratic Lipschitz estimate above is not a substitute.
2. If the literature is invoked with a different arrow/height indexing
   convention, that convention must be translated explicitly; no such
   identification is hidden in an assumption here.
3. DKKLM convergence/full-limit uniqueness and the relation between balanced,
   unconditioned, and this both-zero-winding approximation remain outside this
   module. Only the positive even square zero-winding sequence is used.

## Verification

From this directory, run `./verify.sh`. It writes only below this directory.
It rebuilds the seven integrated torus dependencies, the new module, and the
audit without modifying coordinator-owned files.

Checks completed with Lean 4.33.1:

- all seven dependencies compiled successfully (their own pre-existing linter
  warnings only);
- `TorusHeightRepresentatives.lean` compiled successfully with no diagnostics;
- `Audit.lean` exited successfully; its checked output is `audit.out`;
- all 17 principal declarations depend only on `propext`,
  `Classical.choice`, and `Quot.sound`, or a subset thereof;
- no full-tree rebuild was run by this member, since the coordinator's rebuild
  is ongoing.
