# Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum

## Inhalt

| Ordner | Was |
|---|---|
| `build/` | PDFs: `PESS_ICALP.pdf` (anonym, LIPIcs, 25 Seiten) und `PESS_arXiv.pdf` (24 Seiten) |
| `manuscript/` | LaTeX-Quellen beider Fassungen |
| `supplement/certificates/` | Programme, die die Zahlenungleichungen der Anhänge C und E prüfen (`verify.py` startet alle) |
| `supplement/worst_case/` | Endliche Prüfungen (`finite_checks.py`) |
| `supplement/lean_without_qracm/` | Lean-4.35-Beweise ohne QRACM (Exponenten 9/32 und 9/25), siehe README dort |
| `supplement/lean_lemmas_3_2_3_3/` | Lean-Datei zu den Lemmata 3.2 und 3.3 |

## Benutzen

```sh
pip install -r requirements.txt
make paper   # beide PDFs nach build/
make check   # Rechenzertifikate und endliche Prüfungen
```
