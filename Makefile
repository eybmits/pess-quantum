PYTHON ?= python3

.PHONY: paper check supplement

# Baut build/PESS_ICALP.pdf und build/PESS_arXiv.pdf.
paper:
	$(PYTHON) build_paper.py

# Endliche Prüfungen (etwa zwei Minuten).
check:
	$(PYTHON) -I supplement/worst_case/finite_checks.py

# Anonymes Zusatzmaterial für ICALP nach build/PESS_ICALP_supplement.zip.
supplement:
	$(PYTHON) build_supplement.py
