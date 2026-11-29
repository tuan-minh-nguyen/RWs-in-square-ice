# Current paper and synchronization rule

`main.tex` is the canonical tracked LaTeX source. `main.pdf` is generated
from that exact file. This revision is byte-identical to the supplied
`attachments/autoformalise-the-lean-code-rnuv/main-5.tex`.

- `main.tex`: 251,715 bytes, SHA-256
  `d463d5e3069da3b3218beb8cafdcd28d926fff2da280b761100ccfc85117b7b1`.
- `main.pdf`: 667,591 bytes and 62 pages, SHA-256
  `f6f56926d43b9ec0dbf605b8197b91124ecdae5724cc26e4663cf78ded3808df`.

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
5. Commit and push the new source and PDF together with the revised source
   notes, then fetch and read back the pushed `main` tip.

Historical attachment names may remain in provenance notes. Current paper
references should point to these tracked files. Synchronizing the manuscript
never promotes `qip`, `thm:main`, `MainMomentStatement` or an external cited
input to a formal Lean proof.

The source-update ledger for this revision, including the substantive changes
in Sections 3 and 5, is
[`PAPER_SOURCE_MAIN5.md`](../results/formalization/PAPER_SOURCE_MAIN5.md).
