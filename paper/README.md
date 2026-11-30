# Current paper and synchronization rule

`main.tex` is the canonical tracked LaTeX source. `main.pdf` is generated
from that exact file. This revision is byte-identical to the supplied
`attachments/autoformalise-the-lean-code-rnuv/main-6.tex`.

- `main.tex`: 292,865 bytes, SHA-256
  `84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.
- `main.pdf`: 735,357 bytes and 75 pages, SHA-256
  `e1d64963bae12b641472e4c8f27515cf70fc4d05b1260642b26afcff2d25b6e9`.

## Required for every new paper version

Whenever a newer manuscript is supplied, update **both** `paper/main.tex`
and `paper/main.pdf` on GitHub, not only the local attachment or a handoff
note. Use the following procedure:

1. Preserve the supplied attachment under its versioned VM-local name and
   compare it with the current tracked source. Record substantive theorem or
   proof changes; do not silently overwrite a different paper with the same
   filename.
2. Replace `paper/main.tex` with the new exact source.
3. Rebuild the PDF **from `paper/main.tex`**, using `latexmk -pdf
   -interaction=nonstopmode -halt-on-error`, and place the result at
   `paper/main.pdf`. Do not freeze compilation products in `paper/`.
4. Verify the source hash, PDF metadata/page count, LaTeX diagnostics and
   source-fidelity implications for the formalisation.
5. Run `.github/workflows/checks.yml` locally on the equivalent Lean and
   LaTeX commands before committing. Every push and pull request will also
   display the same checks in the repository's Actions tab.
6. Commit and push the new source and PDF together with the revised source
   notes, then fetch and read back the pushed `main` tip.

Historical attachment names may remain in provenance notes. Current paper
references should point to these tracked files. Synchronizing the manuscript
never promotes `qip`, `thm:main`, `MainMomentStatement` or an external cited
input to a formal Lean proof.

The source-update ledger for this revision, including the substantive changes
in Sections 4 and 6, is
[`PAPER_SOURCE_MAIN6.md`](../results/formalization/PAPER_SOURCE_MAIN6.md).
Earlier `main-5` documents remain provenance, not the latest specification.
