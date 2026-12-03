# Lean-Beweise für Pigeonhole Equal Subset Sum

Der ganzzahlige Worst-Case-Hauptsatz ohne QRACM hat ein eigenes Lean-Zertifikat für den Exponenten `9/32`. Es behandelt die Originaleingabe, den Erfolg und den Ressourcenverbrauch des hybriden Algorithmus. [Zertifikat und reproduzierbarer Prüflauf](INTEGER_9_32.md)

Für modulares PESS ohne QRACM gilt der end-to-end geprüfte Exponent `9/25`. Der Satz erfasst ursprüngliche signierte Eingabewörter, die Erfolgswahrscheinlichkeit und die Kosten jedes Verlaufs. [Modulares Zertifikat und reproduzierbarer Prüflauf](MODULAR_9_25.md)

Die früheren Endpunkte des Manuskripts stehen in [MainResults.lean](Historical/MainResults.lean), [NoReadOriginal.lean](Historical/NoReadOriginal.lean) und [WindowOriginal.lean](Historical/WindowOriginal.lean). Der [Prüfstand](PRUEFSTAND.md) ordnet sie den vier Sätzen der 29-seitigen Manuskriptfassung und den neueren QRACM-freien Forschungsnotizen zu.

Auch für die frühere QRACM-freie Parameterwahl prüft Lean die Erfolgswahrscheinlichkeit des kombinierten Verfahrens für alle zulässigen Eingaben. Sowohl modular als auch ganzzahlig liefert es mit Wahrscheinlichkeit mindestens `2/3` ein korrektes Paar verschiedener Originalteilmengen. Für den schärferen ganzzahligen Exponenten `0,280908` bleibt die vollständige Ressourcenrechnung offen. [Endpunkte für Originaleingaben](Historical/ModularOriginalRun.lean) · [Kleiner und großer Defizitzweig](Historical/ModularBranchResult.lean) Der Zufallsteil enthält die uniformen lokalen Grenzwertsätze für eine und zwei Gleichungen. [Eindimensionale Aussage](Analysis/RandomLineRates.lean) · [Zweidimensionale Aussage](Analysis/RandomCentralRates.lean)

## Vollständige Prüfung wiederholen

Benötigt werden Lean **4.35.0**, die zugehörige Lake-Version, Python 3 und mathlib im Commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Ein vorhandener Checkout dieser Version mit gebauten Bibliotheken genügt. Von der Wurzel dieses entpackten Pakets aus funktioniert der folgende Aufruf.

```sh
python3 verify.py --mathlib /pfad/zu/mathlib4 --replay --report lokaler-prueflauf.json
```

Für einen neuen mathlib-Checkout können die festgeschriebenen Bibliotheken mit folgenden Befehlen vorbereitet werden. Das Paket enthält die verwendeten lokalen PESS- und QuantumAlg-Quellen in `upstream/`. Zum Prüfen wird kein Zugriff auf das private Paper-Repository benötigt.

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout 56a005855ea17e0b0958f73ec801ae140b0a1679
(cd mathlib4 && lake exe cache get)
python3 verify.py --mathlib ./mathlib4 --replay --report lokaler-prueflauf.json
```

Der Prüfer kompiliert alle lokalen Abhängigkeiten des Sammelmoduls [FullResults.lean](FullResults.lean) in ein neues temporäres Verzeichnis. Er prüft die Lean-Version und den mathlib-Commit, vergleicht die Quelldigests und führt die Axiomenprüfung aus. Mit `--replay` wiederholt die mit Lean ausgelieferte Kernelroutine die Deklarationen der lokalen Beweismodule. Die erlaubten Standardaxiome sind `propext`, `Classical.choice` und `Quot.sound`. Das mitgelieferte [Prüfprotokoll](VERIFICATION.json) enthält die transitiven Axiome der benannten Endpunkte und SHA-256-Digests der geprüften lokalen Quellen. Mit `--jobs 2` lässt sich der parallele Speicherbedarf des Prüfers reduzieren.

## Kombinatorik ohne mathlib prüfen

```sh
python3 verify.py
```

Alternativ sind `lake build` und anschließend `lake env lean AuditCore.lean` möglich. Dieser kleinere Lauf umfasst unter anderem den deterministischen Kurzrelationstest, die Hamming-Abdeckung, den zentrierten Decoder, die dyadischen Blöcke und den Referenzlöser. Für die Hauptsätze zum Quantenalgorithmus ist der vollständige Lauf erforderlich.

## Herkunft

Die neue Spezialisierung und die QRACM-freie modulare Ausführung verwenden Teile des Lean-Artefakts vom 25. Oktober 2026. Dessen eigene [Statusdatei](upstream/STATUS.json) bezeichnet das damalige Manuskript. Das hier geprüfte arXiv-PDF hat SHA-256 `9375799df52e1daf5a99247f33bddb17cdc9981abe52cadce305ce9613e6813e`. Die neuen Dateien sind eine separate Beweisbeilage. Die Lizenzhinweise der übernommenen QuantumAlg-Quellen liegen in [upstream/vendor_licenses](upstream/vendor_licenses).
