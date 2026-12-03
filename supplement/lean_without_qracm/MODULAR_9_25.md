# Modulares PESS in Zeit O*(q^(9/25)) ohne QRACM

Für jede Liste von `n` vorzeichenbehafteten Eingabewörtern und jedes `1 ≤ q < 2ⁿ` liefert derselbe Hybridalgorithmus mit Wahrscheinlichkeit mindestens `2/3` zwei verschiedene Teilmengen der ursprünglichen Indizes mit gleicher Summe modulo `q`. Ein falsches Paar hat Wahrscheinlichkeit null. Für `m = ⌊log₂ q⌋ + 1` ist die Arbeit auf jedem Ausführungsverlauf höchstens `P(m) · q^(9/25)` für ein explizites Polynom `P`. Die Anzahl aktiver Qubits ist polynomial in `m`. Jeder Verlauf hat null kohärente Tabellenzugriffe. Der Satz schließt `q=1`, Zweierpotenzen, wiederholte Eingabewerte und erfolglose Versuche ein. [Öffentlicher Lean-Satz](ModularWorstCase.lean)

## Wie der Exponent entsteht

1. Der Algorithmus liest die ersten `m` Gewichte, reduziert sie modulo `q` und behält ihre Originalindizes. Die beiden ausgegebenen Masken werden wieder in Mengen dieser Indizes umgerechnet. Eingabereduktion, Aufteilung der Liste und Ausgabe sind abgerechnet. [Gezählte Vor- und Nachbereitung](Historical/ModularPrefixWork.lean)
2. Als Größenparameter der bereits formalisierten Suchverfahren dient `v = 32 · ⌈m/25⌉`. Der gemeinsame Exponentialfaktor der beiden Zweige ist `2^k` mit `k = ⌊9v/32⌋ = 9 · ⌈m/25⌉`. Die Wahl liefert zugleich `2^(2m) ≤ 2^v · 2^(2k)`, die für die dichte Suche benötigte Voraussetzung. Für jedes positive `q` gilt `2^k ≤ 512 · q^(9/25)`. [Parameter- und Rundungsbeweis](Historical/ModularWorkBudget.lean)
3. Zuerst laufen der Kurzrelationstest und die Suche mit Excess-Sampling. Ein gemessener Rest wird über gewöhnliche RAM-Adressen dekodiert. Nach einem Fehlschlag folgt die dichte Suche auf der um Vielfache von `q` ergänzten Liste. Der Algorithmus braucht das tatsächliche Defizit nicht zu kennen. Der Beweis benutzt es, um für mindestens einen der beiden Zweige den Erfolg nachzuweisen. [Kleines Defizit](Historical/ModularLowWork.lean) · [Großes Defizit](Historical/ModularDenseWork.lean) · [Ergänzung und Rückführung](Historical/ModularDenseWorkIO.lean)

Diese Ausführung erreicht den Exponenten der Forschungsnotiz mit der neu gerundeten Parameterwahl und den abgerechneten Unterprogrammen des ganzzahligen Beweises. Der ältere modulare Lauf mit festem Blockanteil `0,7195` hat einen eigenen Korrektheitsbeweis.

## Rechenmodell

Die Aussage zählt gewöhnliche RAM-Wortoperationen und die im Hybridmodell spezifizierten nativen Quantengatter. Das Modell erlaubt exakte Rotationen und den Rest eines vorzeichenbehafteten Eingabeworts als skalare Operation. Die Schranke für aktive Qubits lässt gewöhnlichen exponentiellen RAM zu. Die Ausgabe verwendet Indizes im ursprünglichen Array.

## Reproduzieren

Voraussetzungen sind Python 3, Lean 4.35.0 auf dem Suchpfad und ein gebauter mathlib-Checkout mit Commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Im Beweisverzeichnis startet folgender Befehl die Prüfung.

```sh
python3 verify.py --modular --mathlib /pfad/zu/mathlib4 --replay --report lokaler-prueflauf.json
```

Der Prüfer baut die lokalen Abhängigkeiten aus Quellen. Der Axiomaudit lässt ausschließlich `propext`, `Classical.choice` und `Quot.sound` zu. Anschließend wiederholt LeanChecker die Kernelprüfung für die ausgewählten Projektmodule. Das Protokoll identifiziert die geprüften Dateien durch SHA-256. [Axiomaudit](AuditModularWorstCase.lean) · [Prüfprotokoll](MODULAR_9_25_VERIFICATION.json)
