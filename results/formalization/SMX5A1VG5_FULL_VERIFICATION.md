# SMX5A1VG5 complete integration verification

## Result

Four accepted packages are integrated with six new source modules and four
registered independent audits. Mathematical source commit:
`720ea08c3abae1aa0baf1a11437bb2371b20ca83`.
The project now has **1954 local module sources and 1225 registered audits**.
Across the four packages, 365 declarations were dynamically audited:
13 actual-cell statistics declarations, 128 mass-zero B2A2 declarations,
23 changing-cell protection declarations and 201 dual-interface declarations.

This is a green integration checkpoint, not a completion claim for O1/O2/O3,
O4, QIP, `MainMomentStatement` or `thm:main`.

## Accepted mathematical scope

- Actual normalized-contraction stationarity and all finite moments on the
  phase-augmented law, without a parity premise; no full scale recursion.
- Literal singular mass-zero B2A2 on all raw l2, with exact displacement signs
  and strong (2,2) constant one; no augmented-action/general-p transference.
- Changing-cell protection and rough response with corrected CoherentE3Input:
  the original legacy-E3 submission was rejected and the corrected revision
  accepted. Strict cut-arm inputs and full celstart/celdec assembly remain.
- Native finite dual-interface even-degree graphs and nonempty simple cycles,
  with literal square-ice AgreementDiagonal edges. This is not the ordered or
  unique external Jordan circuit or its parent relation.

Backward maximal control, same-model qequ/qtail, flattened fine-partition
weakening and genuinely small far covariance ended without solutions.
Changing-cell probabilistic scale iteration and general multiplier
transference remain open.

## Build and registry

Remote `main` and the O1--O3 branch were freshly fetched before this gate:
`40e4e3e0a4864861c85c0e4225175f1f7300ded0` and
`4b98a0c7ced6fcded497016e8f4a590c745a0abb` respectively. The root O4 tree
and remote main were not changed.

The documented two-worker HLFET build was run with the absolute integration
worktree as `--root`, jobs 2 and 14336 MiB admission. It exited 0: all 1954
modules are already valid for this exact cache key (cache-assisted, not cold).
See `BUILD_SMX5A1VG5_FULL_HLFET.log`.

The full batched verifier used jobs 2, batch size 32 and the independent main6
reference directory. It exited 0 in **21m55.24s**:

- **1225 audits, 1954 scanned Lean source files**;
- only `propext`, `Classical.choice` and `Quot.sound`;
- 1026 safe audits in 33 bundles, 199 independently;
- 237 Lean invocations, no bundle replays;
- 864 reference-covered recovered logs byte-identical, with five mismatches
  repaired by independent replay;
- 361 additional audits freshly checked.

The complete 139,553,479-byte final log is
`verification/run-SMX5A1VG5-full.log.xz`, with a short receipt at
`verification/run-SMX5A1VG5-summary.log`.
`SMX5A1VG5_COMPRESSED_LOGS.tsv` records raw/compressed hashes for 15 large logs,
all checked by decompression. `SMX5A1VG5_FULL_VERIFICATION.sha256` has one
entry for every registered audit.

The superseded intermediate run at 1952 modules/1224 audits is retained,
clearly labelled, as `BUILD_SMX5A1VG5_FULL_HLFET_1952.log`,
`verification/run-SMX5A1VG5-full-1952.log.xz`, and
`verification/run-SMX5A1VG5-1952-summary.log`. It is not used as the final
source count or final gate.

## Still required

Actual external boundary/Jordan/parent assembly, backward maximal control,
qequ/qtail, flattened nested transport, small far covariance, changing-cell
scale recursion and general augmented-action transference remain open.
Development cleanup, final cache-free release verification, push to `main`,
and final remote read-back have not been performed.
