# Aktuelle Paper-Dateien und erhaltene Lean-Artefakte

Die Ausgabedateien liegen im bestehenden `outputs`-Ordner neben dem Repository:

| Datei | Verwendung |
| --- | --- |
| `PESS_Complete_Paper.pdf` | Aktuelle vollständige ICALP-Fassung: binärer Hauptbeweis, offizielle anonyme LIPIcs-Vorlage, vollständige Anhänge |
| `PESS_ICALP_sources.zip` | Aktive anonyme LaTeX-Quellen einschließlich Abbildung und Template; Einstieg `main.tex` |
| `PESS_Lean_Formalization.zip` | Unverändertes geliefertes Lean-Paket mit Originalquellen und Prüfprotokollen für eine frühere Fassung |
| `PESS_Lean_Paper_Ergaenzung.zip` | Historische Absatz-Ergänzung vom 26. Oktober; nicht Bestandteil des aktuellen Papers |

Seit der Überarbeitung vom 30. Oktober enthält das Paper keinen Lean-Zertifizierungshinweis mehr. Der neue binäre Sortierbeweis und die umgeschriebene Fassung wurden nicht frisch in Lean zertifiziert. Die erhaltenen Pakete bleiben für ihre ursprüngliche Version verfügbar; ihr Bezug auf die damalige PDF und ihre Aussagen werden nicht nachträglich verändert.

Das Lean-Paket gehört nicht in den TeX-Compilerpfad und ist vom anonymen Quellen-ZIP ausgeschlossen. `make certificate` prüft die Konsistenz der gelieferten Dateien und Auditdaten, ohne den Lean-Kernel neu auszuführen. Die Toolchain und die getrennte Reproduktion beschreibt [formalization/README.md](../formalization/README.md).

Das historische Paket formalisiert Integer-/Binärspezifikationen und definierte Operations-/Speicherzähler. Es belegt weder sämtliche Implementierungskosten noch alle sekundären Paper-Ergebnisse. Der Absatz aus der alten Ergänzungs-ZIP sollte daher nicht ungeprüft in die neue Fassung kopiert werden. Details stehen unter [Verifikationsumfang](VERIFICATION.md).

Das vollständige Projekt bleibt im vorhandenen privaten Repository. Die frühere Veröffentlichungsanleitung wurde nicht als Auftrag für ein öffentliches Release, eine neue Lizenz oder einen DOI ausgeführt.
