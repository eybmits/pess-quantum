# Contributing and technical review

The highest-value contributions are precise checks of a theorem's assumptions,
its proof and the interfaces to external quantum-search and memory theorems.
Please identify the manuscript label, source file and exact step under review.

For a proposed proof repair, explain the issue, give a corrected statement or
argument, and state whether it changes success, time, space or model assumptions.
For a Lean change, preserve explicit hypotheses and report the statement's axiom
dependencies. A new admitted statement or project axiom must not be presented as
verification of an algorithmic step.

Before requesting review:

1. Run the relevant commands in [the reproduction guide](docs/REPRODUCIBILITY.md).
2. Keep `lean/coverage.json`, the statement map and the recorded source evidence
   consistent if mathematical source files change.
3. Update the main article and Supplement together when a shared assumption or
   bound changes. Their files deliberately use common sources and labels.
4. Report whether your checks reran Lean, inspected recorded evidence, checked
   a conventional argument, or reproduced a document build.

No public reuse license has been selected for this research draft. Any licensing
and public-release decision remains with the author.
