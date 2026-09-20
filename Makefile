PYTHON ?= python3

.PHONY: check paper lean arxiv figure manifest

check:
	$(PYTHON) checks/check_repository.py
	$(PYTHON) lean/verification/check_release.py
	$(PYTHON) checks/check_examples.py
	$(PYTHON) checks/check_unified_binning.py

paper:
	$(PYTHON) build_paper.py
	$(PYTHON) checks/validate_documents.py
	$(PYTHON) checks/preflight.py --release

lean:
	cd lean && bash verify.sh
	cd lean && $(PYTHON) verification/check_current.py

arxiv:
	$(PYTHON) checks/package_arxiv.py

figure:
	$(PYTHON) checks/plot_excess.py

manifest:
	$(PYTHON) checks/check_repository.py --write-manifest
