# O3PolynomialCutoff accepted repair and fidelity boundary

## Integrated files

- `SquareIce/Analysis/O3PolynomialCutoff.lean`
- `SquareIce/Analysis/O3PolynomialCutoffClient.lean`
- `tests/square_ice/O3PolynomialCutoffAudit.lean`

The literal client is imported by `SquareIce.lean`; the strengthened audit was
already registered by name. Hashes are in `O123_SMX4LSONH_M1_ACCEPTED.sha256`.

## Checked scope

Independent coordinator replay compiled source, all 19 literal client examples,
and the strengthened audit with warnings fatal. All inputs were unchanged,
regular private artifacts were produced, and 48 declarations (41 public/generated
and seven canonical-private) have exact full signatures and individual axiom
reports using only `propext`, `Classical.choice`, and `Quot.sound`.

The statement/formula preservation check covers the polynomial bump/slope,
normalized mean one, boundary zero, bound four, gradient bound 16/L, local
errors 96r/L² and 32r/L, horizontal/vertical tile endpoints, and the literal
tile-restriction interfaces. The private longitudinal anchor helper correctly
retains its required `r>0` premise; no public hypothesis was added.

## Required limitation on interpretation

The authoritative paper remains `paper/main.tex`, SHA-256
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.
At lines 2097-2099 it selects a normalized cutoff whose support has distance at
least `L/4` from the boundary. The polynomial in this package vanishes on the
boundary but can be nonzero immediately inside it. It therefore does **not**
realize that stronger support-distance property.

The accepted scope is the concrete cutoff for the alternative single-scale
product/energy route recorded in `O3_SINGLE_SCALE_PROOF.md`; its normalization,
zero-boundary values, and exact local/global comparison estimates are proved
with the stated constants. It is not verbatim discharge of every cutoff
property chosen in the manuscript, nor a completed `celdec`/full O3 argument.
Later energy/localized/induction results must explicitly establish that their
proof uses only this realized property set or supply the support property
separately.

The separate O3BoundaryFlux direction was abandoned with no submission and is
not accepted. Complete HLFET/registry, QIP, MainMomentStatement and thm:main
remain open.
