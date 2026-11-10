Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum
LaTeX source of the anonymous submission (LIPIcs format, lipics-v2021 class).

Build
    pdflatex main
    bibtex main
    pdflatex main
    pdflatex main

Files
    main.tex        preamble, title page, abstract; includes the section files
    intro.tex       1  Introduction
    overview.tex    2  Technical overview
    prelim.tex      3  Preliminaries
    structure.tex   4  The structure of pigeonhole instances
    primitives.tex  5  Quantum procedures
    mainproof.tex   6  The algorithm for integer sums
    further.tex     7  Vectors and groups;  8  Discussion and open problems
    appendix.tex    A-E  appendices
    refs.bib        bibliography database
    main.bbl        bibliography as generated for the enclosed PDF
    lipics-v2021.cls, cc-by.pdf, lipics-logo-bw.pdf, orcid.pdf
                    LIPIcs author kit (unchanged)

Notes
  * The class needs the packages of a full TeX distribution (among them soul, fontawesome5,
    and the bibliography style plainurl.bst).  The enclosed PDF was built on a minimal
    installation in which soul.sty and plainurl.bst were replaced by local stand-ins, so the
    formatting of links in the reference list may differ slightly after a rebuild.
  * The document class is used with the options  anonymous  and  \hideLIPIcs  as is usual for
    a double-blind submission.  For a final version remove both and fill in the author block.
  * The supplementary material (Lean file and test programs) is in a separate archive.
