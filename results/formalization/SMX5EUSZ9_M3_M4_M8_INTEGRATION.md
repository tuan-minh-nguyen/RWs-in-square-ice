# SMX5EUSZ9 m3/m4/m8 integration

## Review and reproduction

Three submissions were reviewed from their exact source, including every
retained hypothesis and use of the cited inputs. The coordinator independently
reran each reproduction on the submitted bytes. M3's rejected legacy-E3 version
was not installed; only its corrected coherent-E3 revision was reviewed.

The frozen base was `9eadd0d0369cb4ef4abf775ab62bf554d7dd2364`.
The reproduction logs are `SMX5EUSZ9_M{3,4,8}_COORDINATOR_REPLAY.log`.
M3 passed its anti-legacy guard and audited 19 dynamic declarations. M4
freshly rebuilt all 37 source-closure modules and audited two declarations.
M8 freshly rebuilt its main/client/audit files and audited 10 main plus five
client declarations. Only `propext`, `Classical.choice` and `Quot.sound` occur.
The base HEAD/status and source integrity were unchanged; the coordinator also
checked all 1,958 frozen OLean artifacts around the M8 replay.

## m4: joined-cell Moser residual maximum

`CellJoinedMoserResidualMaximum` combines the native dyadic Moser estimate
with the previously unused initial residual estimate. It proves

```text
shift b (f x)^2 <= 2^16 *
  (b + sqrt (128*m^2*beta^2 + 2*R))^2
```

where `R = joinedNormalizedLeftRowMoment U (fun x => shiftPowerDefect 1 b (f x))`.
The exact mean-excess/ordered-pair-oscillation form is also proved. The
square, positive-shift, `m*beta <= b`, uniform bond and one common all-power
joined-generator equation are all retained. No residual is discarded.

This does not identify `joinedGenerator` with the physical stream generator,
prove the physical maximum estimate, or provide changing-cell probabilistic
control of the retained residual. Source SHA-256:
`4ad7b1c498abab391fea22ff8e80593de8cd9ff419e9d73d5829fae3d5641929`;
audit SHA-256: `c3296979ab747b3c8e48e76207d9e1c523fe2cfed7ae8c4e70ec7918e08b5c9f`.

## m3: corrected coherent native `qmom` fourth-moment fragment

`NativeO3QmomFourth` proves horizontal/vertical fourth-power Jensen estimates
with weight one on interior edges and the two original half weights on shared
edges. Finite-range incidence and offset averaging bound their stationary sum
by the literal normalized `Rect.fourthEnergy`.

The new native local-energy chain starts at
`coherent_exists_cumulativeOriginalNormalizedValue_even_bound` under
`CoherentE3Input`, not the rejected unrestricted `E3PhysicalComponentSignInput`
or legacy native moment chain. The actual primal minimizer and its residual
therefore have a joint fourth-energy estimate `C*area U*s^4` under the retained
D/E/hradius/hcross/L, cutoff-scale and datum hypotheses. Square cells give the
`C*r^2*s^8` envelope and either extended residual direction has the same bound.
`CoherentE3Input` and all geometric/statistical hypotheses remain explicit;
the latter envelope uses `1 <= s`, not an identity with the sharper `s^4` bound.
The source and audit SHA-256 are respectively
`07dfebd2b56b236acefb6dad26b0059f0c61e2b1399fd5f3fce24d77bd4b473d` and
`8965cfbd8e9dde63883c58d46d620dd690dd1e06c56f404d9184415834d7eb1f`.

This is not full `qlocal`/`qmom`: current definitions, their completed moments,
`qrate` scale choices, changing-cell comparisons, and the literal `qcur`
truncation assembly remain open for this interface.

## m8: fixed mass-zero B2A2 raw Hilbert duality

`B2A2MassZeroDuality` defines the reversed-conjugate kernel
`conj (periodicB2A2Kernel 0 (-k))` from the literal discontinuous symbol.
It proves its Fourier-coefficient formula, the actual raw adjoint matrix
coefficients, and the convolution/adjoint identity on every raw complex `lp`
vector at exponent two. The bounded Hilbert-basis expansion gives the global
identity without assuming kernel summability. Adjoint norm one, exact basis
pairing and raw strong `(2,2)` constant one on counting measure are checked by
the concrete delta and paper-symbol clients. There are 10 main declarations
(including one generated proof artifact) and five client declarations.

No summability/complement-tail input, stationarity/phase action, norm
approximation, mass limit or augmented-action transference is proved. The
`HasStrongType` conclusion is raw space only and does not generalize to `p != 2`.

## Targeted canonical checks

`BUILD_SMX5EUSZ9_M3_M4_M8.log` records the successful canonical build.
`O123_SMX5EUSZ9_M3_M4_M8_TARGETED.log` independently elaborated all three new
audits, scanning 1,966 source modules with 1,234 registry entries and only the
permitted axioms. The root/import and duplicate-name check therefore passed at
this candidate. The dynamic results are 2, 19, and 10+5 declarations.

One coordinator command initially selected the root workspace instead of this
worktree. It found the old 1,838-module root cache valid and then failed on a
file-absence check; no source was edited. Those diagnostics are preserved as
`*_MISROOT_FAILED.log`, not counted as evidence for the candidate.

A complete two-worker HLFET build and the full 1,234-audit registry are still
required for this fourth-wave candidate. No global O1/O2/O3/QIP/main claim,
main-branch advance, development-folder removal or cache-free release check
is made here.
