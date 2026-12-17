PYTHON ?= python3
LEAN ?= lean

.PHONY: check lean-check python-check extras render

check: lean-check python-check

lean-check:
	$(LEAN) -DwarningAsError=true lean/RankCertificates.lean
	$(LEAN) -DwarningAsError=true lean/SignPatterns.lean

python-check:
	$(PYTHON) checks/threshold.py
	$(PYTHON) checks/check_rank_reduction.py

extras:
	$(PYTHON) checks/verify_692907.py

render:
	$(PYTHON) source/render.py
