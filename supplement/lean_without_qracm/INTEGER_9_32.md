# Ganzzahliges PESS ohne QRACM

Der Hauptsatz `PESS.IntegerWorstCase.end_to_end` gilt für jede Eingabe aus nichtnegativen Gewichten mit `1 + ∑ aᵢ < 2ⁿ`. Ein einziger Hybridalgorithmus liefert mit Wahrscheinlichkeit mindestens `2/3` zwei verschiedene Indexmengen mit derselben ganzzahligen Summe. Auf jedem Ausführungsverlauf ist seine gezählte Arbeit höchstens `p(n) · 2^(9n/32)` für ein festes Polynom `p`. Die Zahl der aktiven Qubits ist polynomiell in `n`. Die Anzahl der kohärenten Tabellenzugriffe ist auf jedem Verlauf null. [Öffentlicher Hauptsatz](IntegerWorstCase.lean) · [Definition des Algorithmus und seiner Kostenpolynome](Historical/IntegerFairMain.lean)

## Wie der Beweis die Eingabe mit den Ressourcen verbindet

| Schritt | Was Lean prüft |
|---|---|
| Eingabe und Zweigwahl | Der sortierte Zugriff erhält die Originalindizes. Ein gezählter Distanztest bestimmt den Zweig. Bei großer Distanz probiert der Algorithmus höchstens `n+1` berechnete Schlüssel. Bei kleiner Distanz rekonstruiert er ein Originalpaar aus einem modularen Präfix. Eingaben mit `n<32` behandelt eine gezählte direkte Suche. [Eingabetest](Historical/IntegerInputWork.lean) · [Zusammensetzung](Historical/IntegerFairComposition.lean) · [Kleine Eingaben](Historical/IntegerFiniteWork.lean) |
| Excess-Sampling | Die Messung des nativen Excess-Samplers liefert einen Rest. Erst danach sucht der Algorithmus mit klassischen Adressen nach Zeugen. Das Ausführungsmodell zählt die Quantenoperationen, die gewöhnlichen Tabellenoperationen und die begrenzten Wiederholungen. [Gemessener Zweig](Historical/IntegerMeasuredFairExecution.lean) |
| Dichter Schlüssel | Der Algorithmus berechnet die Zahl der Ziehungen aus der sichtbaren Eingabe. Er baut die Tabellen auf, dekodiert die gezogenen Adressen, sortiert Kandidaten und kontrolliert das zurückgegebene Paar. Erfolglose Versuche zählen zum Budget. [Dichter Zweig](Historical/IntegerDenseFairExecution.lean) · [Ganzzahlige Stichprobengröße](Historical/IntegerDrawCount.lean) |
| Klassischer Zufall | Unabhängige faire Bits liefern die Tickets. Eine klassische Ziehung kann nach endlich vielen Versuchen scheitern. Die Analyse erhält die Erfolgswahrscheinlichkeit von mindestens `2/3` auch mit diesen Abbrüchen. Die Primzahl zu einem gezogenen Rang kommt aus dem tatsächlich gesiebten Array. [Tickets](Historical/IntegerRankTickets.lean) · [Primzahlzugriff](Historical/IntegerPrimeRanks.lean) · [Erfolg auf der Originaleingabe](Historical/IntegerFairOriginal.lean) |

## Modell und Reichweite

Der Satz verwendet die Wortoperationen des hybriden Ressourcenmodells und die darin zugelassenen nativen Quantengatter, einschließlich der spezifizierten Rotationen. Die Zeitgrenze gilt auch für Durchläufe, die ohne Zeugen enden. Sie beginnt bei den unsortierten Eingabegewichten. Der Exponent `9/32 = 0,28125` liegt unter dem klassischen Vergleichsexponenten `1/3`. Der Satz begründet einen Vergleich von oberen Worst-Case-Schranken. [Rechnung für die Vor- und Nachbereitung](Historical/IntegerOrdinaryOverhead.lean) · [Ausführungsmodell](upstream/PESS/HybridExecution.lean)

Für jede zulässige Folge von Schlüsselversuchen und Messungen begrenzt derselbe Hauptsatz die modellierten klassischen Puffer auf `s(n) · 2^⌊9n/32⌋` Wörter. Die Rechnung erlaubt sogar, dass Puffer abgeschlossener Versuche und Sortierschritte gleichzeitig belegt bleiben. Für einen dichten Einzelversuch ist die Speicherbelegung mit dem Verlauf verbunden, der den Zeugen erzeugt. Alle diese Layouts passen in ein explizites adressierbares Array mit polynomialer Wortbreite. Einmaliges Initialisieren dieses Arrays kostet einen Schreibzugriff pro Zelle und hält den Zeitexponenten ein. Der globale Speicherbeweis quantifiziert über alle zulässigen Pufferprotokolle. Eine Verfeinerung aller Speicheroperationen des vollständigen Hybridausführungsverlaufs auf einen konkreten Allokator ist offen. [Gesamte Speicherrechnung](Historical/IntegerScratchMemory.lean) · [Adressierbares Array](Historical/IntegerWordArena.lean) · [Tabellen und Wortbreiten](Historical/IntegerPhaseMemory.lean)

## Reproduzieren

Benötigt werden Python 3, Lean 4.35.0 auf dem Suchpfad und ein gebauter mathlib-Checkout auf Commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Aus dem entpackten Beweisverzeichnis führt dieser Befehl den vollständigen Quellenbau, den transitiven Axiomaudit und den zusätzlichen Kernel-Replay der lokalen Beweismodule aus.

```sh
python3 verify.py --headline --mathlib /pfad/zu/mathlib4 --replay --report mein-prueflauf.json
```

Im abgeschlossenen Prüflauf wurden 724 lokale Module aus den Quellen kompiliert. Der Axiomaudit prüfte 73 benannte Sätze, und der zusätzliche Kernel-Replay lief über 166 Projektmodule. Der Audit akzeptiert ausschließlich `propext`, `Classical.choice` und `Quot.sound`. Das Prüfprotokoll enthält die SHA-256-Digests der geprüften Quellen. [Axiomaudit](AuditIntegerHeadline.lean) · [Prüfprotokoll](INTEGER_HEADLINE_VERIFICATION.json)
