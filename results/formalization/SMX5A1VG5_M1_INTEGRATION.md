# SMX5A1VG5 m1: finite dual-interface cycles

Accepted scope: midpoint-matched odd-cell cut edges yield a genuine finite dual
graph with even degree at every vertex and finite support. A finite-tree leaf
contradiction produces a nonempty `SimpleGraph.Walk.IsCycle`, and for every
`BoundedOddComponent` these graph adjacencies are literal `AgreementDiagonal`s.
The concrete singleton odd-cell boundary is the four-edge cycle
(2,0) -> (1,1) -> (0,0) -> (1,-1) -> (2,0), so the construction is nonvacuous.

This is not an ordered or unique external circuit, not a proof of its Jordan
interior/exterior, and not a parent/nesting theorem. The next geometric target
is filled/outside identification with the literal planar external boundary,
followed by Jordan exhaustion and parent reconstruction.

Independent reproduction checked 183+18=201 declarations with only standard
axioms and unchanged base hashes/status. Canonical integration passed with
1954 modules and one new registered audit (1225 total).

Source hashes:
- `45d547225f521e091b8748d2a507ed0bbfe47bb3cd2c7356d1b4802ecb832c6e`;
- client `d7d564496f615c285230b7951187db708a77e53286e47e10b6b7e655f7a134e1`;
- audit `f4ee9216508d5b219257619fe2fa2771f1c14ca27ecbe16701e3f6a2ea97e174`.

Base: `4b98a0c7ced6fcded497016e8f4a590c745a0abb`.
Logs: `BUILD_SMX5A1VG5_M1.log`, `O123_SMX5A1VG5_M1_TARGETED.log`, and
`verification/DualBoundaryCycleAudit.log`.

No global O1 or O1/O2/O3 completion is claimed.
