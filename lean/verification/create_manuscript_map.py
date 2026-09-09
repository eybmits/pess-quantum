"""Generate a complete statement inventory with explicit manuscript scope.

The crosswalk identifies supporting proof components. A related manuscript
label does not assert that the entire labeled result is formalized.
"""
from pathlib import Path
import json
import re

package = Path(__file__).resolve().parent.parent
coverage = json.loads((package / 'coverage.json').read_text())
# Labels are stable across the combined manuscript and separate Supplement.
roles = {
 'CanonicalMemory': (['lem:implementation','app:memory'],
    'Finite frequency and collision-counter updates, canonical representation, prefix support, and reversible arc semantics.',
    'No integrated reversible implementation, full workspace sparsity, or gate-cost theorem.'),
 'Collision': (['lem:walk','eq:moment','eq:epsilon'],
    'Finite event second-moment inequality and exact fixed-size collision counts.',
    'No quantum walk construction or time bound.'),
 'CollisionBound': (['lem:walk','eq:moment'],
    'Second-moment upper bound for embedded repeated-value groups.',
    'Quantum search and its resource costs are outside the statement.'),
 'CollisionSuccess': (['lem:walk','eq:epsilon'],
    'Actual finite marked-sample fraction at least 1/(56R) under displayed rounded-radius conditions.',
    'The cardinality ratio is formalized; Johnson/MNRS search and a uniform rounding implementation are not.'),
 'Existence': (['thm:main'],
    'Existence of two distinct equal-sum subsets under the pigeonhole promise.',
    'Existence does not formalize the algorithm or its complexity.'),
 'ExponentTransfer': (['prop:transfer','cor:regimes','thm:strong'],
    'Algebraic transfer envelope and parameterized excess-exponent identities.',
    'The input runtime bounds and the algorithms realizing them are not proved here; the actual 7-SUM reduction is outside coverage.'),
 'Exponents': (['thm:ess','thm:main','sec:excess','sec:pess'],
    'Real-variable optimization identities for the modular cost envelope and the 2/7 composition.',
    'No formal assertion that an algorithm has the optimized costs.'),
 'Hashing': (['lem:goodbin','h3:good-bin','h3:joint','app:hashing'],
    'Finite first/second moments and good-small-bin probability/count bounds from explicit numerical hypotheses.',
    'Prime density, divisibility, the actual modular sampler, and deriving those hypotheses from it remain conventional proofs.'),
 'MemoryGate': (['lem:implementation','app:memory'],
    'Addressed-swap involution, finite complex-state transport, norm and data-bit support preservation.',
    'Support counts data bits only; no BLPS theorem or whole-computation intermediate sparsity is formalized.'),
 'ModularDP': (['eq:dp','h3:access'],
    'Signed modular-count semantics and exact rank/unrank inverse and witness properties.',
    'The recursive count is a mathematical specification; its definition alone has no efficient execution guarantee.'),
 'MomentBounds': (['lem:walk','eq:moment','eq:epsilon'],
    'Falling-factorial inclusion inequalities and finite-support moment-to-success implications.',
    'Abstract numerical hypotheses remain explicit; their finite collision instantiation is provided separately in CollisionSuccess.'),
 'Overlap': (['lem:walk','eq:moment'],
    'Exact diagonal, overlapping-pair and disjoint-pair counts for repeated-value fibers.',
    'Combinatorial counts only; no walk implementation.'),
 'Parameters': (['lem:walk','eq:epsilon'],
    'Collision-mean and density estimates from the cubic-radius equation and explicit inequalities.',
    'A ceiling operation or parameter-selection program is not constructed.'),
 'RankSelect': (['lem:implementation','app:memory'],
    'Member/complement rank/select semantics for consistent cached trees, invalid-padding exclusion, and an explicit 2d field-access instrumentation.',
    'The reference tree is dense. Instrumented field accesses are not compiled machine costs or a sparse setup bound.'),
 'TabulatedDP': (['eq:dp','h3:access'],
    'Memoized modular array rows, suffix lookup correctness, and (m+1)p retained logical cells.',
    'Reversible compilation and bit/gate costs of table construction and access are not formalized.'),
 'UniformReflection': (['lem:implementation','app:memory'],
    'Ideal finite complex uniform reflection: linearity, involution and inner-product preservation.',
    'No efficient finite-gate synthesis theorem.'),
 'UniformSetup': (['lem:implementation','app:memory'],
    'Insertion incidence bijection, ambient permutation, normalized amplitude factorization, and conditional inverse-sampler cleanup.',
    'Cleanup requires a supplied linear equivalence and preparation equation; efficient unitary sampler existence and gate synthesis are not proved.'),
 'WitnessVerification': (['lem:implementation','thm:ess','thm:main','app:structural'],
    'Exact witness acceptance and cancellation of common elements; positive weights imply nonempty disjoint witnesses.',
    'Correct verification does not establish the probability or runtime of finding a witness.')
}
statements, modules = [], []
for module in coverage['modules']:
    key = module['module'].split('.')[-1]
    labels, contribution, limitation = roles[key]
    item = {'module': module['module'], 'source': module['source'],
            'theorem_count': module['theorem_count'], 'related_manuscript_labels': labels,
            'supported_component': contribution, 'formalization_boundary': limitation}
    modules.append(item)
    source = (package / module['source']).read_text()
    for theorem in module['theorems']:
        name = theorem.split('.')[-1]
        match = re.search(r'\b(?:theorem|lemma)\s+' + re.escape(name) + r'(?=\s|\()', source)
        if match is None:
            raise ValueError(f'Declaration not located: {theorem}')
        statement = {'theorem': theorem, 'module': module['module'], 'source': module['source'],
                     'source_sha256': module['sha256'],
                     'declaration_line': source[:match.start()].count('\n') + 1,
                     'related_manuscript_labels': labels,
                     'supported_component': contribution, 'formalization_boundary': limitation}
        if name in {'controlled_inverse_cleanup', 'controlled_member_cleanup'}:
            statement['explicit_conditional_interface'] = 'Supplied LinearEquiv sampler and its preparation equation; no sampler construction.'
        statements.append(statement)
result = {'scope': 'Supporting components only. Labels identify related arguments, not fully formalized manuscript theorems.',
          'manuscript_labels_stable_between_main_and_supplement': True,
          'closed_main_algorithm_theorem': None, 'modules': modules, 'statements': statements}
(package / 'manuscript_map.json').write_text(json.dumps(result, indent=2) + '\n')
lines = ['# Manuscript-to-Lean crosswalk', '',
         '**Scope:** these are supporting components. No labeled algorithm theorem is fully formalized.', '',
         'The JSON companion inventories all 236 named statements with exact source paths, source hashes and declaration locations.', '',
         '| Module | Count | Related manuscript labels | Checked component | Boundary |',
         '| --- | ---: | --- | --- | --- |']
for item in modules:
    lines.append('| `' + item['module'].removeprefix('PESS.') + '` | ' + str(item['theorem_count']) +
                 ' | ' + ', '.join('`'+x+'`' for x in item['related_manuscript_labels']) +
                 ' | ' + item['supported_component'] + ' | ' + item['formalization_boundary'] + ' |')
lines += ['', '## Representative statements for readers', '',
          '- `PESS.equal_value_collision_probability`: actual finite marked-fraction bound.',
          '- `PESS.CanonicalMemory.occupied_word_bound`: finite selected-data support bound.',
          '- `PESS.UniformSetup.ambient_insertion_factors`: ambient insertion amplitude identity.',
          '- `PESS.UniformSetup.controlled_member_cleanup`: cleanup conditional on the supplied sampler interface.',
          '- `PESS.TabulatedDP.suffix_lookup_correct`: lookup agrees with modular counts.',
          '- `PESS.RankSelect.bounded_select_valid`: member/complement selection excludes invalid padded indices.',
          '- `PESS.WitnessVerification.verified_positive_witness`: accepted witnesses yield nonempty disjoint equal-sum subsets.',
          '- `PESS.ExponentTransfer.transferEnvelope_bound`: algebraic transfer bound under its displayed real assumptions.', '',
          'Published quantum-search and sparse-memory theorems, number theory, integrated circuit costs and the final algorithm composition remain conventionally proved in the manuscript.']
(package / 'MANUSCRIPT_MAP.md').write_text('\n'.join(lines) + '\n')
print(f'Mapped {len(statements)} statements in {len(modules)} modules.')
