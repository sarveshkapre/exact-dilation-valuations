PYTHON ?= python3
TECTONIC ?= tectonic
SOURCE_DATE_EPOCH ?= 1795737600
MODULES = Certificate EvenColors PartitionSeries SectionBasis StartArithmetic Seven Propagation Seeds StartupSeries StartupWeights StartupFilter StartupResidue StartupRows UniversalSeed Dilation SevenLift PublishedStatements

.PHONY: check lean certificates replay axioms independent fresh paper
check: certificates replay axioms

lean:
	lake build PublishedStatements

certificates:
	$(PYTHON) -B certificates/check.py --check
	$(PYTHON) -B certificates/boundaries.py --check

replay: lean
	@set -e; for module in $(MODULES); do lake env leanchecker -v $$module; done

axioms: lean
	$(PYTHON) -B tools/verify_lean.py

independent: lean
	$(PYTHON) -B tools/verify_lean.py --nanoda

fresh: lean
	lake env leanchecker --fresh -v PublishedStatements

paper:
	SOURCE_DATE_EPOCH=$(SOURCE_DATE_EPOCH) $(TECTONIC) --untrusted manuscript/dilation.tex
