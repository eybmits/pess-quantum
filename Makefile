PYTHON ?= python3

.PHONY: check paper arxiv lean certificate supplement package manifest

# Earlier finite suites retain their historical scope; the new supplement has
# its own checked replay and a separate pinned Lean 4.24 component proof.
check:
	$(PYTHON) checks/check_repository.py
	$(PYTHON) checks/check_lean_certificate.py
	$(PYTHON) checks/check_supplement_evidence.py
	$(PYTHON) checks/test_submission_safety.py
	$(PYTHON) checks/check_binary_structure.py
	$(PYTHON) lean/verification/check_release.py
	$(PYTHON) checks/check_examples.py
	$(PYTHON) checks/check_unified_binning.py
	$(PYTHON) checks/check_simplification.py
	$(PYTHON) checks/check_direct_walk.py
	$(PYTHON) build_arxiv.py --check
	$(PYTHON) supplement/random_inputs/exact_audit.py
	$(PYTHON) supplement/random_inputs/algorithm2_sim.py

paper:
	$(PYTHON) build_paper.py
	$(PYTHON) checks/validate_documents.py
	$(PYTHON) checks/preflight.py --release

# Named arXiv preprint derived from the same sources; never part of the ICALP package.
arxiv:
	$(PYTHON) build_arxiv.py --package

lean:
	cd lean && bash verify.sh
	cd lean && $(PYTHON) verification/check_current.py

package:
	$(PYTHON) checks/package_sources.py
	$(PYTHON) checks/package_supplement.py

supplement:
	$(PYTHON) supplement/reproduce.py $(if $(LEAN),--lean "$(LEAN)")

manifest:
	$(PYTHON) checks/check_repository.py --write-manifest

# Check the supplied Lean 4.35 evidence without recompiling or changing it.
certificate:
	$(PYTHON) checks/check_lean_certificate.py
