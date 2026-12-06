PYTHON ?= python3

.PHONY: paper check supplement arxiv

# Baut build/PESS_ICALP.pdf und build/PESS_arXiv.pdf.
paper:
	$(PYTHON) build_paper.py

# Endliche Prüfungen (etwa zwei Minuten).
check:
	$(PYTHON) -I supplement/worst_case/finite_checks.py

# Anonymes Zusatzmaterial für ICALP nach build/PESS_ICALP_supplement.zip.
supplement:
	$(PYTHON) build_supplement.py

# Upload-Paket für arXiv nach build/PESS_arXiv_source.tar.gz, mit dem Text fürs Formular.
arxiv: paper
	$(PYTHON) build_arxiv.py
