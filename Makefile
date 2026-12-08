# Verified Pruned Report-and-Run (APSP in O(n(n+m))): build, check and run.
#
#   make           check all proofs, regenerate code/prr.ll, build, test, run the examples
#   make proof     check all proofs (this also regenerates code/prr.ll)
#   make generic   check only the weight-generic theories (needs only Isabelle/HOL)
#   make build     compile code/prr.ll and the C++20 binding, CLI, tests and benchmark
#   make run       run the CLI on the examples
#   make test      the standalone tests: edge cases, preconditions, and random graphs
#                  compared with the C++20 references in cpp/include/prr/reference.hpp
#   make bench     time the verified code against the references
#
# Requirements: Isabelle2026 with the AFP 2026 registered as a component, a
# checkout of Isabelle/LLVM with Time (https://github.com/oToToT/isabelle_llvm_time),
# and clang (any C++20 compiler for the C++ part; clang for the .ll file).

ISABELLE   ?= isabelle
LLVM_TIME  ?= ../isabelle_llvm_time
BUILD_OPTS ?= -o threads=4

CLANG    ?= clang
CXX      := $(if $(filter default,$(origin CXX)),clang++,$(CXX))
OPT      ?= -O2
CXXFLAGS ?= $(OPT) -std=c++20 -Wall -Wextra -Wpedantic
CPPFLAGS += -Icpp/include -Icpp/common
BENCH_ARGS ?=

B := build
LIB_OBJS := $(B)/prr_llvm.o $(B)/prr.o
HEADERS  := cpp/include/prr/prr.hpp

.PHONY: all proof generic build run test bench clean

all: proof test run

llvm_base/thys:
	@test -d "$(LLVM_TIME)/thys" || { echo "Set LLVM_TIME to your isabelle_llvm_time checkout"; exit 1; }
	ln -sfn "$(abspath $(LLVM_TIME))/thys" llvm_base/thys

proof: llvm_base/thys
	$(ISABELLE) build -v $(BUILD_OPTS) -d llvm_base -d thys PRR_Johnson

generic:
	$(ISABELLE) build -v $(BUILD_OPTS) -d thys/generic PRR_Generic

# The verified code.
$(B)/prr_llvm.o: code/prr.ll
	@mkdir -p $(B)
	$(CLANG) $(OPT) -Wno-override-module -c -o $@ $<

# The binding.
$(B)/prr.o: cpp/src/prr.cpp $(HEADERS)
	@mkdir -p $(B)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -c -o $@ $<

$(B)/prr: cpp/tools/prr_cli.cpp $(LIB_OBJS) $(HEADERS)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -o $@ $< $(LIB_OBJS)

$(B)/prr_test: cpp/tests/prr_test.cpp $(LIB_OBJS) $(HEADERS) cpp/include/prr/reference.hpp cpp/common/random_graphs.hpp
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -o $@ $< $(LIB_OBJS)

$(B)/prr_bench: cpp/bench/prr_bench.cpp $(LIB_OBJS) $(HEADERS) cpp/include/prr/reference.hpp cpp/common/random_graphs.hpp
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -o $@ $< $(LIB_OBJS)

build: $(B)/prr $(B)/prr_test $(B)/prr_bench

run: $(B)/prr
	@echo "== distance matrix of examples/small.txt (row = source) =="
	./$(B)/prr examples/small.txt
	@echo "== signed weights (Johnson's reweighting) =="
	./$(B)/prr --johnson examples/negative.txt
	./$(B)/prr --johnson examples/negcycle.txt

test: $(B)/prr_test
	./$(B)/prr_test

bench: $(B)/prr_bench
	./$(B)/prr_bench $(BENCH_ARGS)

clean:
	rm -rf $(B)
