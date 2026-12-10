# Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum

[arXiv-PDF](build/PESS_arXiv.pdf) · [Anonyme ICALP-Fassung](build/PESS_ICALP.pdf) · [arXiv-Quellpaket](build/PESS_arXiv_source.tar.gz) · [Metadaten für das arXiv-Formular](build/PESS_arXiv_metadata.txt)

## Inhalt

| Ordner | Was |
|---|---|
| `build/` | PDFs: `PESS_ICALP.pdf` (anonym, LIPIcs, 25 Seiten) und `PESS_arXiv.pdf` (mit Autorennamen, 24 Seiten); beide enthalten die Lean-Quellen als Anhang `pess-lean.zip` |
| `manuscript/` | LaTeX-Quellen beider Fassungen |
| `supplement/worst_case/` | Endliche Prüfungen (`finite_checks.py`) |
| `supplement/lean_without_qracm/` | Lean-4.35-Beweise ohne QRACM für PESS und modulare Summen (Exponenten 9/32 und 9/25), siehe [Zertifikate](supplement/lean_without_qracm/README.md) |
| `supplement/lean_lemmas_3_4_3_5/` | Lean-Datei zu den Lemmata 4.1 und 4.2 (in einer früheren Fassung 3.4 und 3.5, daher der Ordnername) |

Die vollständigen mathematischen Beweise stehen in den Anhängen der PDF. Anhang G beschreibt die Lean-Zertifikate. Die zugehörigen Quellen und Prüfprotokolle sind als Dateianhang in der PDF enthalten.

## Benutzen

Für die PDFs wird TeX Live mit `latexmk`, `pdflatex` und BibTeX benötigt. Das arXiv-Paket benötigt außerdem `pdfinfo`, `pdftotext` und `pdfdetach` aus Poppler.

```sh
pip install -r requirements.txt
make paper   # beide PDFs nach build/
make check   # endliche Prüfungen
make supplement  # eingebetteten Lean-Dateianhang einzeln bauen
make arxiv   # TeX-Quellpaket mit eingebettetem Lean-Dateianhang und Text fürs arXiv-Formular nach build/
```
