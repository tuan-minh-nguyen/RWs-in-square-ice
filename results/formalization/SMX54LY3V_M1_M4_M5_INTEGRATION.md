# SMX54LY3V final-package integration (m1/m4/m5)

## Mathematical scope

- **m1 / O1 contact assembly:** derives the transverse bound from the exact
  `R+B≤24*n` centre relation; constructs clean start/end contact windows in
  both path orientations; preserves the supplied start through canonical
  extraction; and proves a length-two alternating-crossing theorem with real
  odd-tent clients. It also has exact large-radius and shifted-centre
  counterexamples. Contact-window existence and start interlacing remain
  premises. No arbitrary source-count, probability or full O1 result.
- **m4 / O3 far Young input:** periodic transport makes every centered grid
  second moment equal to the base value, and pointwise Young bounds every
  signed centered pair by that value. Instantiating `B=V` discharges the old
  `hfar` shape at the cost of the final `+S₀`; it proves no covariance decay,
  small far term or mixing rate. The native client still takes legacy
  `E3PhysicalComponentSignInput`, so corrected `CoherentE3Input` applicability
  remains an explicit open obligation.
- **m5 / O2 backward fixed time:** exact backward residual/bracket occupation
  normalization and `≤2T` times stationary current energy, with the literal
  coordinate client `≤100*T*Rect.area U*s^8`. The literal backward residual
  and unfinished drift are retained. No uncountable-interval maximal estimate,
  reversed Doob theorem or global O2 conclusion.

All three packages passed independent coordinator reproduction, including full
source/client/audit compilation, dynamic inventories/signatures and standard
axiom checks.

## Source hashes

| File | SHA-256 |
|---|---|
| `ActualCircuitAnnulusContactAssembly.lean` | `5b07179132f9fe97c4e981f876b61d66b209d7f86b13158ded2c33ebb674d832` |
| `ActualCircuitAnnulusContactAssemblyClient.lean` | `007fa78077b286294d5d38cf54c30acaafd737c1af21c0b5b27c5b31141f20f5` |
| `ActualCircuitAnnulusContactAssemblyAudit.lean` | `2763cb3e934ce7d986e3154a9898915ea566714a1e08bcfa5e2381b3f2c6c113` |
| `O3ActualCellSecondMomentFarCS.lean` | `e696b2ea0406afee56cbd349825ae2b1ad15ba9f4bbc10ff2924548bd894ad2c` |
| `O3ActualCellSecondMomentFarCSClient.lean` | `d9836a2a69959fbeed0e07f1a0f7a45163b84251620031db8a7569ac54fd7736` |
| `O3ActualCellSecondMomentFarCSAudit.lean` | `1b089134878fee66a783a61ba287a736397d7afd6079d4720718a174b1020777` |
| `O2BackwardResidualEnergy.lean` | `773df4e51b036a9251108f3c7de4f8bc8c9999ea693740efb1126b0085adf84d` |
| `O2BackwardResidualEnergyClient.lean` | `99de5d52843079f41646620657b0617c165b972289605cf18cd3389cb3f1efa0` |
| `O2BackwardResidualEnergyAudit.lean` | `12e92c11737c375457b56288e7a13b35cc8d70cdddab211c6ea13a4762b30829` |
| `O2BackwardResidualEnergyInventory.lean` | `c03d705fe334cdbcf26f7f26e13fbf14d7c1c9ca4c98e57f74f6f57c5803b017` |

## Integration checks

Added six source modules, four independent audits (m5's signature and dynamic
inventory audits are separate), root imports and unique registry entries.
The incremental build passed with **1935 local modules**. The targeted
verifier selected four of **1214** registered audits, scanned all 1935 local
sources, and reported only `propext`, `Classical.choice` and `Quot.sound`.
One safe audit ran in a bundle and three custom audits ran independently;
no bundle was replayed.

Logs: `BUILD_SMX54LY3V_M1_M4_M5.log`,
`O123_SMX54LY3V_M1_M4_M5_TARGETED.log`, and the four recovered verification
logs. All eight `smx54ly3v` packages are now staged in local integration
commits. Full release verification and manuscript-level O1--O3 completion are
separate, still-open gates.
