#!/usr/bin/env python3
"""Rebuild the three vector figures using TeX Live (TikZ and PGFPlots).

The figures reproduce the diagrams in the user-supplied revision, rather than
embedding clipped pages. Run this file from any working directory. Only the
three PDFs are copied back; auxiliary TeX files live in a temporary directory.
"""

from pathlib import Path
import shutil
import subprocess
import tempfile


def main() -> None:
    root = Path(__file__).resolve().parent
    for name in ("balance", "bins", "digits"):
        with tempfile.TemporaryDirectory(prefix=f"pess-{name}-") as work:
            subprocess.run(
                [
                    "pdflatex",
                    "-interaction=nonstopmode",
                    "-halt-on-error",
                    "-output-directory",
                    work,
                    str(root / f"{name}.tex"),
                ],
                check=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            shutil.copyfile(Path(work) / f"{name}.pdf", root / f"{name}.pdf")
            print(f"Built {name}.pdf")


if __name__ == "__main__":
    main()
