# Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum

## Inhalt

| Ordner | Was |
|---|---|
| `build/` | PDFs: `PESS_ICALP.pdf` (anonym, LIPIcs, 24 Seiten) und `PESS_arXiv.pdf` (23 Seiten) |
| `manuscript/` | LaTeX-Quellen beider Fassungen |
| `supplement/worst_case/` | Endliche Prüfungen (`finite_checks.py`) |
| `supplement/lean_without_qracm/` | Lean-4.35-Beweise ohne QRACM (Exponenten 9/32 und 9/25), siehe README dort |
| `supplement/lean_lemmas_3_4_3_5/` | Lean-Datei zu den Lemmata 4.1 und 4.2 (in einer früheren Fassung 3.4 und 3.5, daher der Ordnername) |

## Benutzen

```sh
pip install -r requirements.txt
make paper   # beide PDFs nach build/
make check   # endliche Prüfungen
make supplement  # anonymes Zusatzmaterial als ZIP nach build/
make arxiv   # Upload-Paket für arXiv und Text fürs Formular nach build/
```
