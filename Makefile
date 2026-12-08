# Verified Pruned Report-and-Run (APSP in O(n(n+m))) — build, check and run.
#
#   make           check all proofs, regenerate code/prr.ll, compile and run
#   make proof     check all proofs (this also regenerates code/prr.ll)
#   make generic   check only the weight-generic theories (needs only Isabelle/HOL)
#   make run       compile code/prr.ll with the C driver and run the examples
#   make test      compare the verified code with references on random graphs
#                  (Dijkstra; Bellman-Ford/Floyd-Warshall for signed weights)
#
# Requirements: Isabelle2026 with the AFP 2026 registered as a component, a
# checkout of Isabelle/LLVM with Time (https://github.com/oToToT/isabelle_llvm_time),
# and clang.

ISABELLE  ?= isabelle
LLVM_TIME ?= ../isabelle_llvm_time
CLANG     ?= clang
CFLAGS    ?= -O2
BUILD_OPTS ?= -o threads=4

.PHONY: all proof generic run test clean

all: proof run

llvm_base/thys:
	@test -d "$(LLVM_TIME)/thys" || { echo "Set LLVM_TIME to your isabelle_llvm_time checkout"; exit 1; }
	ln -sfn "$(abspath $(LLVM_TIME))/thys" llvm_base/thys

proof: llvm_base/thys
	$(ISABELLE) build -v $(BUILD_OPTS) -d llvm_base -d thys PRR_Johnson

generic:
	$(ISABELLE) build -v $(BUILD_OPTS) -d thys/generic PRR_Generic

code/prr: code/prr.ll code/prr_driver.c code/lib_isabelle_llvm.c
	$(CLANG) $(CFLAGS) -Wno-override-module -o $@ code/prr.ll code/prr_driver.c code/lib_isabelle_llvm.c

run: code/prr
	@echo "== distance matrix of examples/small.txt (row = source) =="
	./code/prr examples/small.txt
	@echo "== the same graph, checked against Dijkstra =="
	./code/prr --check examples/small.txt
	@echo "== signed weights (Johnson's reweighting) =="
	./code/prr --johnson examples/negative.txt
	./code/prr --johnson --check examples/negative.txt
	./code/prr --johnson examples/negcycle.txt

test: code/prr
	@for args in "1 0 1" "2 3 2" "10 30 3" "40 200 4" "80 160 5" "100 1000 6" "150 3000 7" "200 400 8"; do \
	  ./code/prr --random $$args || exit 1; done
	@for args in "1 0 1" "2 3 2" "10 30 3" "40 200 4" "80 160 5" "100 1000 6" "150 3000 7" "200 400 8"; do \
	  ./code/prr --jrandom $$args || exit 1; done
	@for args in "1 1 1" "3 2 2" "10 8 3" "20 15 4" "40 30 9" "60 40 11" "100 60 12" "50 400 5"; do \
	  ./code/prr --jrandom-any $$args || exit 1; done

clean:
	rm -f code/prr
