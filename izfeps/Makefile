all: RocqMakefile
	$(MAKE) -f RocqMakefile

RocqMakefile: _RocqProject
	rocq makefile -f _RocqProject -o RocqMakefile

# HTML documentation of the statements (proofs hidden), in html/.
doc: all
	$(MAKE) -f RocqMakefile gallinahtml

clean:
	if [ -f RocqMakefile ]; then $(MAKE) -f RocqMakefile clean; fi
	rm -f RocqMakefile RocqMakefile.conf .RocqMakefile.d
	rm -rf html

.PHONY: all doc clean
