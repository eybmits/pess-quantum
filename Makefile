PYTHON ?= python3

.PHONY: check paper lean certificate package manifest

# The binary structure suite covers bounded cases of the current classical reductions.
# Other finite suites remain historical; see docs/VERIFICATION.md.
check:
	$(PYTHON) checks/check_repository.py
	$(PYTHON) checks/check_lean_certificate.py
	$(PYTHON) checks/test_submission_safety.py
	$(PYTHON) checks/check_binary_structure.py
	$(PYTHON) lean/verification/check_release.py
	$(PYTHON) checks/check_examples.py
	$(PYTHON) checks/check_unified_binning.py
	$(PYTHON) checks/check_simplification.py
	$(PYTHON) checks/check_direct_walk.py

paper:
	$(PYTHON) build_paper.py
	$(PYTHON) checks/validate_documents.py
	$(PYTHON) checks/preflight.py --release

lean:
	cd lean && bash verify.sh
	cd lean && $(PYTHON) verification/check_current.py

package:
	$(PYTHON) checks/package_sources.py

manifest:
	$(PYTHON) checks/check_repository.py --write-manifest

# Check the supplied Lean 4.35 evidence without recompiling or changing it.
certificate:
	$(PYTHON) checks/check_lean_certificate.py
