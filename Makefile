# Verified Pruned Report-and-Run (APSP in O(n(n+m))): check, build and run.
#
#   make            check the proofs, generate the LLVM code, build, test, run the examples
#   make proof      check the proofs; this writes build/generated/prr.ll and prr.h
#   make generic    check only the weight-generic theories, including the Section 6
#                   variations (needs only Isabelle/HOL)
#   make build      compile the generated code, the C++20 binding, CLI, tests and benchmark
#   make run        run the CLI on the examples
#   make test       the standalone tests (edge cases, preconditions, random graphs
#                   compared with the reference implementations in cpp/testing)
#   make bench      time the verified code against the references
#   make bench-variants
#                   PR&R against its variations from Section 6 of the paper (time and
#                   operation counts)
#   make clean      remove the compiled C++ (keeps the generated LLVM code)
#   make distclean  remove all of build/
#
# Requirements: Isabelle2026 with the AFP 2026 registered as a component, a checkout of
# Isabelle/LLVM with Time (https://github.com/oToToT/isabelle_llvm_time), clang, and a
# C++20 compiler.

ISABELLE   ?= isabelle
LLVM_TIME  ?= ../isabelle_llvm_time
BUILD_OPTS ?= -o threads=4

CLANG    ?= clang
CXX      := $(if $(filter default,$(origin CXX)),clang++,$(CXX))
OPT      ?= -O2
CXXFLAGS ?= $(OPT) -std=c++20 -Wall -Wextra -Wpedantic
CPPFLAGS += -Icpp/include -Icpp/testing -I$(GEN) -MMD -MP
BENCH_ARGS ?=

B   := build
GEN := $(B)/generated
OBJ := $(B)/obj

THEORIES := $(shell find thys -name '*.thy' -o -name ROOT -o -name ROOTS)
LIB      := $(B)/prr_llvm.o $(OBJ)/src/prr.o
TESTING  := $(patsubst cpp/%.cpp,$(OBJ)/%.o,$(wildcard cpp/testing/*.cpp cpp/testing/reference/*.cpp))

.PHONY: all proof generic build run test bench bench-variants clean distclean

all: test run

# --- Isabelle -------------------------------------------------------------------------

thys/llvm_base/thys:
	@test -d "$(LLVM_TIME)/thys" || { echo "Set LLVM_TIME to your isabelle_llvm_time checkout"; exit 1; }
	ln -sfn "$(abspath $(LLVM_TIME))/thys" $@

# export_llvm writes the code while PRR_Export is checked, so an up-to-date session
# would not write it again: -c rebuilds the last session (about a minute); sessions whose
# theories did not change are not checked again.
$(GEN)/prr.ll $(GEN)/prr.h &: $(THEORIES) | thys/llvm_base/thys
	@mkdir -p $(GEN)
	$(ISABELLE) build -v $(BUILD_OPTS) -c -d thys PRR_Export
	@touch $(GEN)/prr.ll $(GEN)/prr.h

proof: $(GEN)/prr.ll

generic:
	$(ISABELLE) build -v $(BUILD_OPTS) -d thys/generic -d thys/variants PRR_Generic PRR_Variants

# --- C++ ------------------------------------------------------------------------------

$(B)/prr_llvm.o: $(GEN)/prr.ll
	$(CLANG) $(OPT) -Wno-override-module -c -o $@ $<

$(OBJ)/src/prr.o: $(GEN)/prr.h

$(OBJ)/%.o: cpp/%.cpp
	@mkdir -p $(@D)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -c -o $@ $<

$(B)/prr: $(OBJ)/tools/prr_cli.o $(LIB)
	$(CXX) $(CXXFLAGS) -o $@ $^

$(B)/prr_test: $(OBJ)/tests/prr_test.o $(TESTING) $(LIB)
	$(CXX) $(CXXFLAGS) -o $@ $^

$(B)/prr_bench: $(OBJ)/bench/prr_bench.o $(TESTING) $(LIB)
	$(CXX) $(CXXFLAGS) -o $@ $^

-include $(shell find $(OBJ) -name '*.d' 2>/dev/null)

build: $(B)/prr $(B)/prr_test $(B)/prr_bench

run: $(B)/prr
	@echo "== distance matrix of examples/small.txt (row = source) =="
	./$(B)/prr examples/small.txt
	@echo "== signed weights =="
	./$(B)/prr examples/negative.txt
	./$(B)/prr examples/negcycle.txt

test: $(B)/prr_test
	./$(B)/prr_test

bench: $(B)/prr_bench
	./$(B)/prr_bench $(BENCH_ARGS)

bench-variants: $(B)/prr_bench
	./$(B)/prr_bench --variants $(BENCH_ARGS)

clean:
	rm -rf $(OBJ) $(B)/prr_llvm.o $(B)/prr $(B)/prr_test $(B)/prr_bench

distclean:
	rm -rf $(B)
