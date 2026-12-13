# PESS algorithm research

[Research index](../../README.md) · [Read the note](research.pdf) · [TeX source](research.tex)

This is a stand-alone mathematical proposal for the worst-case integer problem. The original paper and its Lean development are separate. No formal certification of the new arguments or claim of priority is implied.

* Section 3 proposes an ordinary memory exponent of 0.278070. Section 8 limits one family of cost expressions to at least 0.278069.
* Section 7 proposes a QRACM exponent of 0.2149. Section 9 explains what would need to improve to go further.

The numbering follows [manuscript revision 0056cf9](https://github.com/eybmits/pess-quantum/tree/0056cf9d89dbb14eb7b28289b6b60c8fdbe20d07). The later [ordinary-memory note](../ordinary-memory/README.md) develops a different construction with a proposed exponent of 0.276117.

## Reproducing the checks

Use Python 3.9 or later with assertions enabled. No third-party packages are needed.

    python3 -B certify.py
    python3 -B barrier.py
    python3 -B stress.py
    python3 -B moments.py

The shipped output logs are certificate.txt, barrier.txt, stress.txt and moments.txt. The first two scripts use rational arithmetic for the inequalities. Their final decimal displays are rounded. The other scripts test finite fixtures and do not simulate quantum hardware. The random experiments have a fixed seed. The exact integration in moments.py partitions both rotation circles using the relevant integer frequencies.

Rebuild the note with a standard LaTeX distribution that includes latexmk and Latin Modern.

    latexmk -pdf -interaction=nonstopmode -halt-on-error research.tex
