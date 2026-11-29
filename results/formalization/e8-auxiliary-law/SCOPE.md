# Verification and open obligations

Base commit `878658535b1d7ec0e5be6b2b8539dfba3ccc9c37`. Lean 4.33.1
compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.

The focused check used 98 pinned imported modules and compiled
the four new modules and the audit with `-DwarningAsError=true`. The
dependency build was cache-assisted. All 71 declaration audits
passed. Only `propext`, `Classical.choice` and `Quot.sound` occur.
The comment- and string-stripped scan passed. The SHA-256 digest of the
before-and-after list of imported source and artifact hashes is
`4357385da2684e07d42a42160218223ad8e1bcde293c2736e23c2e8b60eb72eb` in each check.

| Source file | Source SHA-256 | Checked artifact SHA-256 |
| --- | --- | --- |
| `SquareIce/TorusLimit/DKKLMAuxiliary.lean` | `f9f902b3c7aeb00c671e02a828c69c146c62903687f4386e62d79040686e26a0` | `7b17ed7064b797d18ca35abe0feaaac05c8a2c382f4274309b3b2ecb76205427` |
| `SquareIce/TorusLimit/DKKLMAuxiliaryLaw.lean` | `d3d88bc8085ee346efb70ba5774a4c424a09da38c3ea536e3fd29c38a70b53c9` | `56b637fd819957a4205046132bbff767dd264302df6e1f2954cbe394f0d5c507` |
| `SquareIce/TorusLimit/DKKLMSpinProjection.lean` | `5e420857e7f94e39d78f47005f9387280eb8223241851327c27a7f8d488e4803` | `b2f56bf71d640ef96a5f768a77c2fb531e3ae0eb7c8e9dba5bef3ad4166abaa4` |
| `SquareIce/TorusLimit/DKKLMSpinLaw.lean` | `819681cf7b18a0c121697bbe32ea3400a4977eaa56821e24838becb91067ac62` | `42b190995107fed062332809049ee068bd0d6779fbc438fd1fd5cd043f066356` |

The audit source digest is `79855f64a169ac8447f9070e8bdc52593383aa7cbc5d4464f7eb9fac4f55e87f`.
The [audit output](../verification/DKKLMSpinLawAudit.log) digest is
`1a9a88883e81295882c622b99ce1d02d347061201b0dc9b39f188d7bcc32a6a4`. Root imports and the audit registration
are in the commit. The full repository build and serial registry are
pending in a complete checkout.

The definition, support correspondence and finite normalization of the
E8 law are checked. The odd-spin completion count in the proof note
describes the next formal theorem. The conditional FKG and Markov
comparisons and the uniform partial-circuit estimate remain open, as do
the cyclic arm reduction and the subsequent geometric and analytic
gates.
