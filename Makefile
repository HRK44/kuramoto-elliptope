PYTHON ?= python3
LEAN ?= lean
LAKE ?= lake

.PHONY: check cache verify lean-check python-check extras render

check: lean-check python-check

# Request only the mathlib modules used by the proof and their dependencies.
cache:
	$(LAKE) exe cache get $$(sed -n 's/^import \(Mathlib\..*\)/\1/p' Elliptope/*.lean | sort -u)

verify:
	$(LAKE) build
	$(LAKE) env lean -DwarningAsError=true --run checks/Replay.lean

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
