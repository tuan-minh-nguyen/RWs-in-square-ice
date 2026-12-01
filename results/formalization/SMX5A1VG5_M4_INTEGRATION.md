# SMX5A1VG5 m4: changing-cell protection and coherent rough response

Accepted scope: a single translated two-orientation circuit protects every face
of a finite rectangular cell and every added dyadic band, using explicit rooted
nearest-neighbour paths and the smallest added scale. Stationarity transports
the strict cut-arm failure bound `2*(r/R)^beta` to the literal
`CumulativeCellConstantBetween`, with no face or level union. Finite-range L2
proofs, coherent raw moments at both cutoffs and indicator Cauchy--Schwarz give
`E[1_Ac |q_N-q_M|] <= sqrt(4*C)*s*sqrt(2)*(r/R)^(beta/2)`, with the literal
observable response and a two-face unit-square client.

The initial version was rejected for using legacy E3. The accepted revision
uses only `CoherentE3Input` and
`coherent_exists_nativeActualCoarse_rawSecondMoment_explicit_bound` at M and N;
the legacy record and fixed-phase legacy moment theorem are absent. The strict
tail record remains a cited input. Full celstart/celdec and actual rough-to-
good-event scale assembly are not claimed.

Verification: corrected reproduction passed with anti-legacy guard and 23
public/generated declarations, only standard axioms and unchanged base inputs.
Canonical build passed with 1952 modules and one new audit (1224 total).

Source SHA-256: `a259b66db07bf8bed49afd9fbbaf2d160ce5987806837ad3422f5bf88319d748`.
Audit SHA-256: `d4254aae6a79da7130ad9c12c49ecdd577f692a0b96a808d86f1fec3ee9c1e6f`.
Base: `4b98a0c7ced6fcded497016e8f4a590c745a0abb`.
Logs: `BUILD_SMX5A1VG5_M4.log`, `O123_SMX5A1VG5_M4_TARGETED.log`, and
`verification/CumulativeChangingCellCircuitTransportAudit.log`.
