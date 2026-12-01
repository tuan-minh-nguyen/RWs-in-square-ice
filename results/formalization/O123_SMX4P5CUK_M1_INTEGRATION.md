# O3 native vertex-extension repair (smx4p5cuk / m1)

## Scope and source

- Accepted only the repair of `SquareIce/InfiniteVolume/NativeO3VertexExtension.lean`,
  its literal client and strengthened audit.
- Coordinator accepted under d2 with bounded scope after independently rerunning
  `.ultramath/smx4p5cuk/m1/reproduce.sh coordinator-resume`; job
  `jmx4puqvi`, exit 0. Log outside the commit: root
  `.scratch/review-smx4p5cuk/m1/coordinator-resume.log`.
- Base before installation: `e6460de6fa06578bd9f1ac8270596478afbeb783`.
- The coordinator fetched GitHub `main` before installation:
  `40e4e3e0a4864861c85c0e4225175f1f7300ded0`, `up_to_date`.
  Fetched branch `o3-formalisation-repairs` is the same e6460de base.

## Mathematical and verification boundary

All 19 existing declaration signatures are byte-identical (11 theorems,
5 definitions, 3 local instances). The literal client applies every theorem
with its literal binders and checks the definitions. This is a proof repair,
not statement weakening or a new construction.

The repaired arguments retain local incidence weights, finite incidence
normalization, the uniform offset average, Jensen transport, joint
environment/phase/offset translation, and the exact `A.toFun` to
`augmentedCellFaceData G U a 0` dictionary. No source, phase, boundary or
moment factor is removed. The client is imported by `SquareIce.lean`.

Two member fresh passes and the coordinator's independent fresh private
replay compiled source, client and audit with `-DwarningAsError=true`.
The strengthened audit checks exactly 34 declarations, including generated
and local-instance declarations; there are no compiler-private ones.
All 34 individual axiom checks use only `propext`, `Classical.choice` and
`Quot.sound`. Comment/string-stripped forbidden scans and before/after
canonical hashes passed. No registry edit was necessary:
`NativeO3VertexExtensionAudit.lean` was already registered.

The installed exact bytes then compiled freshly in the canonical worktree,
including the client and audit. `direct-build.log` records those runs.
A preceding command incorrectly omitted the local library prefix; its
failure is retained in `direct-build.failed-missing-leanpath.log` and two
malformed shell attempts were rejected before execution. Those command
failures are not proof failures.

## Outstanding

No full HLFET, full registered registry replay, development-folder promotion,
O1/O2/O3 or main-theorem completion is claimed. Existing statistical
interfaces and the coarse-rate premise remain hypotheses. The later
localized-cutoff build chain remains under review by smx4p5cuk/m2.
O4–O6 and the unrelated dirty root worktree were not touched.
