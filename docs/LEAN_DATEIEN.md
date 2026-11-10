# Aktuelle Paper-Dateien und Lean-Artefakte

Die aktuelle Fassung heißt **Sampling the Excess: Faster Quantum Algorithms for Pigeonhole Equal Subset Sum**. Die bereitgestellten Dateien vom 10. November 2026 ersetzen die vorherige Lesefassung.

| Datei oder Pfad | Verwendung |
| --- | --- |
| `outputs/PESS_Complete_Paper.pdf` | Aktuelle neu gebaute anonyme LIPIcs-Fassung |
| `outputs/PESS_ICALP_sources.zip` | Aktive LaTeX-Quellen und offizielle Build-Abhängigkeiten; Einstieg `main.tex` |
| `outputs/PESS_ICALP_supplement.zip` | Anonymes Supplement mit unveränderten Originaldateien und geprüftem Reproduktionsskript |
| `supplement/supplied/` | Originaldateien des neuen anonymen Supplements, unverändert |
| `supplement/reproduce.py` | Begrenzte Reproduktion mit separaten neuen Protokollen |
| `supplement/supplied/lean/PessStructure.lean` | Aktuelle partielle Formalisierung mit Lean 4.24.0 |
| `outputs/PESS_Lean_Formalization.zip` | Unverändertes historisches Lean-4.35-Paket für eine frühere Fassung |
| `outputs/PESS_Lean_Paper_Ergaenzung.zip` | Historische Absatz-Ergänzung vom 26. Oktober; nicht für die neue Fassung übernehmen |

Der `outputs`-Ordner liegt neben dem Repository. Die [Supplement-Anleitung](../supplement/README.md) und der [Prüfbericht](../checks/supplement_validation.json) unterscheiden die mitgelieferten Ergebnisse von tatsächlich neu ausgeführten Prüfungen.

Die neue Lean-Datei behandelt den Rank-Strip, die Carry-Gewichte samt injektiver Abbildung und die angegebenen Kernel-Lifting-Argumente. Nicht formalisiert sind das Stabilitätstheorem, die Existenz des gewählten Carry-Index, die Cores und sämtliche Quantenalgorithmen. Das Paper ist dadurch nicht Ende-zu-Ende zertifiziert.

Die beiden älteren Pakete behalten ihre eigenen Toolchains und ihre ursprüngliche Reichweite. `make certificate` prüft nur die Konsistenz des historischen Lean-4.35-Pakets; `make lean` betrifft die historischen Lean-4.19-Komponenten. Beides ist getrennt vom neuen Kernbibliotheks-Beweis. Details stehen unter [Verifikationsumfang](VERIFICATION.md).

Das anonyme LaTeX-Quellenpaket und das anonyme Supplement sind getrennte Artefakte. Das vollständige Projekt bleibt im vorhandenen privaten Repository. Eine Übernahme oder ein Git-Push ist keine öffentliche Veröffentlichung und keine Konferenzeinreichung.
