PYTHON ?= python3

.PHONY: paper check

# Baut build/PESS_ICALP.pdf und build/PESS_arXiv.pdf.
paper:
	$(PYTHON) build_paper.py

# Rechenzertifikate der Anhänge C und E und endliche Prüfungen (etwa eine Minute).
check:
	cd supplement/certificates && $(PYTHON) verify.py
	$(PYTHON) -I supplement/worst_case/finite_checks.py
