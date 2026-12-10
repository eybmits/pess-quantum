# Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum

[arXiv-PDF](build/PESS_arXiv.pdf) · [Anonyme ICALP-Fassung](build/PESS_ICALP.pdf) · [arXiv-Quellpaket](build/PESS_arXiv_source.tar.gz) · [Metadaten für das arXiv-Formular](build/PESS_arXiv_metadata.txt)

## Inhalt

| Ordner | Was |
|---|---|
| `build/` | ICALP-Fassung (anonym) und arXiv-Fassung (mit Autorennamen), jeweils mit dem Lean-Anhang des damaligen PDF-Builds |
| `manuscript/` | LaTeX-Quellen beider Fassungen |
| `supplement/worst_case/` | Endliche Prüfungen (`finite_checks.py`) |
| `supplement/lean_without_qracm/` | Lean-4.35-Zertifikate für PESS und modulare Summen (Exponenten 0,281 und 0,36) sowie Teilbeweise für QRACM, siehe [Zertifikate](supplement/lean_without_qracm/README.md) |
| `supplement/lean_lemmas_3_4_3_5/` | Lean-Datei zu den Lemmata 4.1 und 4.2 (in einer früheren Fassung 3.4 und 3.5, daher der Ordnername) |

Die mathematischen Beweise stehen in den Anhängen der Arbeit. Der aktuelle Stand der Lean-Formalisierung umfasst die Laufzeit- und Korrektheitsbeweise für die Sätze 1.1 und 1.2 sowie den vollständigen Beweis des Samplers aus Satz 2.2 im angegebenen Schaltkreismodell. Bei Satz 1.3 sind beide Erfolgsgarantien und die Ressourcenschranken für den ganzzahligen Fall mit großer Abweichung geprüft. Die noch offenen Beweisschritte und die Befehle zur Reproduktion stehen im [Prüfstand der Lean-Formalisierung](supplement/lean_without_qracm/CHECKPOINT.md).

## Benutzen

Für die PDFs wird TeX Live mit `latexmk`, `pdflatex` und BibTeX benötigt. Das arXiv-Paket benötigt außerdem `pdfinfo`, `pdftotext` und `pdfdetach` aus Poppler.

```sh
pip install -r requirements.txt
make paper   # beide PDFs nach build/
make check   # endliche Prüfungen
make supplement  # eingebetteten Lean-Dateianhang einzeln bauen
make arxiv   # TeX-Quellpaket mit eingebettetem Lean-Dateianhang und Text fürs arXiv-Formular nach build/
```
