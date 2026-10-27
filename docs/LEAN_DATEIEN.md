# Dateien für die minimale Lean-Ergänzung

Die fertigen Dateien werden im bestehenden `outputs`-Ordner neben dem Repository bereitgestellt:

| Datei | Verwendung |
| --- | --- |
| `PESS_Complete_Paper.pdf` | Aktuelle englische Paper-Fassung im LIPIcs-Template; bisheriger Titel und kurzer Absatz zum Lean-Umfang |
| `PESS_ICALP_sources.zip` | Vollständige anonyme LaTeX-Quellen mit offiziellem LIPIcs-Template; Einstieg `main.tex` |
| `PESS_Lean_Formalization.zip` | Unverändertes vom Autor geliefertes Lean-Paket mit Quellen und originalen Prüfprotokollen |
| `PESS_Lean_Paper_Ergaenzung.zip` | Nur der neue LaTeX-Absatz, Einbauhinweis und lokaler Konsistenzbericht |

Das Paper benötigt keine neue Bibliographie oder zusätzlichen Pakete für den Absatz. In einem anderen LaTeX-Projekt `formal_verification.tex` nach dem letzten wissenschaftlichen Abschnitt und vor der AI-Erklärung einbinden. Der Verweis `thm:integer` muss auf den Hauptsatz des Zielprojekts zeigen. Im vorhandenen Projekt ist dies bereits erledigt.

Das Lean-Paket gehört nicht in den TeX-Compilerpfad. Für die Quellenprüfung gelten dessen gepinnte Lean-/mathlib-Versionen; siehe [Formalization README](../formalization/README.md). `make certificate` prüft die mitgelieferten Dateien und Auditdaten, ohne eine neue Lean-Kompilation zu behaupten.

Der Zusatz beansprucht die Integer-/Binärspezifikationen und deren formale Kosten-/Speicherzähler im angegebenen Modell. Er behauptet weder eine vollständige Verifikation aller Paper-Aussagen noch sämtliche Kosten einer kompilierten Maschinenimplementierung.

Die beigefügte Veröffentlichungsanleitung wurde nicht als Auftrag zur öffentlichen Veröffentlichung ausgeführt. Das vollständige Projekt bleibt im vorhandenen privaten Repository; eine neue Lizenz, ein Release oder ein DOI wurde nicht angelegt.

Seit 27. Oktober ist die neu ausgewählte englische Vollfassung das aktive Paper. Die separate Lean-Ergänzung und das Originalpaket vom 26. Oktober bleiben unverändert; ihr Zertifikatsbezug ist weiterhin die dort bezeichnete frühere PDF.
