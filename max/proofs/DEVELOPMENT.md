# Checking a Lean change

From this directory, use the pinned Lean toolchain and the external build storage
configured for the checkout. Export `TMPDIR` as an absolute path on the
mounted volume without a colon. The audit and regression scripts create
temporary directories there. Supply one or more **module names**. For example, to list
the local modules affected by changes to dyadic evaluation and exchange, then build them,

```sh
lean --run ProofImpact.lean Max.Arithmetic.DyadicEvaluation Max.Arithmetic.DyadicExchange
lean --run ProofImpact.lean --build Max.Arithmetic.DyadicEvaluation Max.Arithmetic.DyadicExchange
```

[ProofImpact](ProofImpact.lean) parses source headers with Lean, follows reverse imports
under Max and JordanPick, and includes the named modules themselves. The list goes to
stdout. Counts and Lake elapsed time go to stderr. With `--build`, Lake also writes
its normal output and resolves the forward dependencies. Its exit status is propagated.
A changed leaf can still require a large uncached build.

The diamond and Whitney fan certificates can each need several GB of memory.
The planner lists their serial prerequisites on stderr. It builds these one at
a time in import order before submitting the remaining targets to Lake. Before a
full build, populate the serial caches and then build both libraries.

```sh
lean --run ProofImpact.lean --build Max.Remeshing.SimplexBernsteinDiamondThreeQuartersBounds Max.Whitney.WhitneyFanSpace &&
  lake build Max JordanPick
```

Include every changed module. For generated code, check the extraction profile first
and include the regenerated modules. The graph describes the current source tree only.
Use the full build after moving or deleting modules, changing toolchains,
dependencies or build settings, or changing the library roots. The graph does not track
non-import dependencies such as files read by metaprograms. Check those generators,
axioms of consequential theorems, and the affected executable contracts separately.

## Axiom checks

After a successful build, audit the built modules you depend on. For example,

```sh
lake build Max.Arithmetic.DyadicDefect Max.Arithmetic.DyadicTwelve &&
  lake env sh audit-axioms.sh Max.Arithmetic.DyadicDefect Max.Arithmetic.DyadicTwelve
```

The audit checks theorem and axiom declarations, including private ones, in
each named module. It follows their dependencies through imported modules and
fails on axioms beyond `propext`, `Classical.choice` and `Quot.sound`. An unused
axiom in an import only matters if that import is itself selected. A module
with no such declarations contributes zero to the count. When several
imports provide proofs under the same name, the audit checks dependencies of
every version. To isolate an unexpected dependency, audit independent modules
separately. Each unexpected axiom is reported with a path. The audit reads
the built Lean artifacts. It cannot detect stale artifacts or establish
that a theorem states the intended contract.

Run `sh test-proof-impact.sh` and `sh test-proof-axioms.sh` here for the
planner and axiom audit regression tests.
