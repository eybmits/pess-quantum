PYTHON ?= python3

.PHONY: paper check

# Baut build/PESS_ICALP.pdf und build/PESS_arXiv.pdf.
paper:
	$(PYTHON) build_paper.py

# Endliche Prüfungen (etwa zwei Minuten).
check:
	$(PYTHON) -I supplement/worst_case/finite_checks.py
