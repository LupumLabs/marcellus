# Measuring verification work

Run these from the repository root with the pinned Lean toolchain available.

```sh
python3 proofs/import_report.py
python3 proofs/import_report.py Navier.Source.Types Navier.Arithmetic.Register
python3 proofs/import_report.py --json > /tmp/navier-imports.json
python3 proofs/import_report.py --source head --strict
python3 proofs/import_report.py --source index --strict --affected Navier.Arithmetic.IntegerGram
python3 -m unittest proofs.test_import_report
(cd proofs && lake build Navier.CyclicTail.AnalysisAudit Navier.Semantics.FreeSurfaceAnalysisAudit)
```

The report gives direct and transitive **importers** of each module, excluding
the module itself. The default table lists the top twenty. Lean parses the
working-tree headers of the Git-indexed files under `proofs/Navier/`. Stage new
sources before comparing counts. A missing local import makes the graph
incomplete. The report names every missing module and its direct importers.
Use `--strict` to make these gaps fail a check. It checks the entire graph
even when the displayed rows are filtered. `--affected` lists the named
modules and all their direct and indirect importers. For a deletion, inspect
the old closure at HEAD and check the new graph separately.

## Which sources count?

| `--source` | Membership | Contents |
| --- | --- | --- |
| `working` (default) | Git index | Local files, including unstaged edits |
| `index` | Tree produced by `git write-tree` | Staged blobs, excluding intent-to-add entries |
| `head` | HEAD tree | Committed blobs |

For integration, run the strict check on the candidate index. For a partial
commit, run it inside the isolated candidate worktree. A whole-index pass
could depend on a file excluded from that commit. After landing, run the
HEAD check. The two snapshot modes use a temporary directory and one Git
batch reader. They reject symlink sources and bypass checkout filters.
Writing the index tree stores Git objects without staging or committing files.

This is a header check for `Navier.*` under `proofs/Navier/`. It uses the
active checkout's Lean parser. It does not elaborate proofs, inspect build
artifacts, verify external packages or cover top-level executable roots.
Build the affected consumers, including any entry points, with Lake.

The counts describe potential invalidation. Time the actual dependent targets
to assess a change. Compare the same toolchain, job count, cache state and
machine load. Keep cold builds and warm rebuilds separate.

For a correctness boundary, import the protected roots together in a dedicated
Lean audit module and call `Navier.Evidence.checkImports` with the disallowed
module prefixes. This checks the complete elaborated environment, including
external packages. Keep extraction-specific implications in separate modules
that import both the analytic result and the generated code.

## Plan a candidate

```sh
python3 -B proofs/import_report.py --plan
python3 -B proofs/import_report.py --plan --source head --base HEAD~2 --json
```

Planning compares the entire HEAD tree with the Git index by default. For
a committed candidate, specify its base explicitly. The plan records both
tree IDs, so check them before using the result in a clean checkout of the
candidate. For a partial commit, plan inside the isolated candidate. The
planner never executes the suggested checks. Each JSON check has a working
directory relative to the repository and an argument vector. No shell
evaluation is needed.

Exit 0 means the changes were classified under the current rules. Exit 1
requires review, even if some checks could be planned. Exit 2 indicates a
failed read, invalid graph or invocation. A nonzero result must never be
used to narrow verification. A plan does not establish that any test passed.

The planner includes top-level Lean files in addition to `Navier.*`. It
computes both import closures separately, including removed names in the
old tree. The frontier contains the affected candidate modules with no
affected importer. Building these covers the remaining affected modules.
[VerificationFrontier.lean](Navier/Analysis/VerificationFrontier.lean)
proves this least-cover property for finite acyclic graphs. It also proves
agreement on retained nodes when membership and edge changes are flagged.
The implementation checks that agreement and tests all four-node ordered
DAGs. The theorems assume complete graphs and change flags. They do not
certify the parser, Lake, the Python implementation or the policy below.

[The planning rules](verification_plan.py) add executable links, the
standalone inverse replay, the routed potential fixture, the capture
ledger, and the Rust tests that read the Stokes records. A Lean source change
under `Stokes3Analytic` schedules fresh elaboration of all three source scans.
Those audits read files and directory listings outside the import graph.
Keep this policy aligned with `lakefile.toml`, top-level roots and any
new compile-time IO. Arbitrary file reads and external package state are
not discoverable from import headers.

Generated files, packaged functions and handwritten witnesses can be
pinned together. The planner flags whole capture and historical profile
families for review, including some unpinned neighbors. A successful
`merci` check covers its manifest only. Check the owning replay script
and historical pins separately. Changes reaching a native replay CLI
also need the acceptance suite and a new, empty receipt directory.

Capture, toolchain, general Rust and unclassified changes need separate
review. Workspace test suggestions are only a starting point for features,
standalone crates, historical profiles and trusted capture comparisons.
The active checkout supplies the parser and planning code. Retain clean
builds and independent verification at release boundaries.

## Reproduce a boundary check

Use a clean checkout of the revision being measured. Record the revision,
toolchain versions, local cache state and wall time for each command. Run the
same Lake command twice to separate work needed on the first pass from
up-to-date validation. A first pass with a populated cache is still warm.

```sh
git rev-parse HEAD
(cd proofs && lean --version)
time merci capture check --all --verify-profiles --repo-root "$PWD" --manifest "$PWD/proofs/capture.toml"
cd proofs
time env LEAN_NUM_THREADS=4 lake build Navier.Arithmetic.LimbAudit Navier.Semantics.FreeSurfaceAnalysisAudit Navier.CyclicTail.AnalysisAudit
time env LEAN_NUM_THREADS=4 lake build HomPolyLedger Navier.CyclicTail.Evidence
```

Use the trusted verifier and pinned tool bundle described in `capture.toml`.
The timing example assumes a trusted checkout. For independent verification
of a candidate, keep `--repo-root` on the candidate and pass `--manifest`
from a separately trusted checkout.
Extraction compares generated bytes. The import audits enforce dependency
boundaries. The ledgers check theorem statements, premises and axioms.
Historical source profiles also pin authored bytes. To replay one, use its
original source revision and supplier layout. A successful extraction alone
does not validate those pins.

## Combined mathematical inventory

[Catalogue.lean](Navier/Evidence/Catalogue.lean) combines the audited
[Fourier](Navier/Evidence/Fourier.lean), [peak times and gauges](Navier/Evidence/Peak.lean)
and [Hall radius](Navier/Evidence/Hall.lean) collections. Build each alone
for a local snapshot, or build the catalogue to check shared labels and
reductions. The peak and Hall collections stay on the analytic side of
the capture boundary.

In the Hall collection, `Threshold.exact_radius` requires an obstruction,
a realization and four domain conditions. The concrete `minimum_radius`
supplies those inputs and retains only the restriction on K. The inventory
guards the selected physical definitions and proof interfaces. Build
`Navier.Hall.Audit` to check the separate import constraint.

```sh
cd proofs
lake build Navier.Evidence.Catalogue Navier.Evidence.ObligationsRegression
lake env lean --stdin <<'LEAN'
import Navier.Evidence.Catalogue
run_cmd Lean.Elab.Command.liftTermElabM do
  IO.println (← Navier.Evidence.reviewedCatalogue).graph.compress
LEAN
```

The JSON groups claims and selected definition hashes by collection.
Each claim lists top-level proof inputs and direct references to other
selected claims in `uses`. Each obligation lists distinct consumers and
the total number of binder occurrences. Two endpoints in one theorem
can consume the same schema twice. A label shared by two collections
must agree in role and proposition schema. High use counts tell us where
a common estimate might help. They do not count independent open problems.

A `reductions` entry identifies an original claim, an omitted binder and
a second proved claim. Lean checks the retained classifications, the
residual statement up to definitional equality, and a direct reference
to the original. This establishes the reduced endpoint without requiring
the omitted input from the caller. It does not infer that a particular
argument supplied inside the proof is the only possible one.

The compactness, gauge, complexity and peak time finiteness claims share
strict contraction at 7/10. The log peak is strongly convex on the open rate
interval in `ratePeak_strongConvex` under the numerical terminal cap.
The 1.017 envelope bound and both uniqueness routes use the stronger
`PeakNodes` observations. The abstract sector route requires positivity,
inclusion, a local certificate, height and both exclusions. The fixed
sector route uses 19 rival nodes, two interior heights, two outer
interval tests, local curvature bounds and an open rate interval.
The [measured route](Navier/CyclicTail/Capture/MeasuredPeak.lean) retains
the grid, rivals, heights, interval tests and rate restriction. It derives
both local curvature bounds and the slope from [center actions and one
hyperplane cap](Navier/CyclicTail/PeakCenter.lean) on the deleted fixed
sector. Both measured vectors must lie in that sector. The lattice
[supplies the derivative caps](Navier/CyclicTail/PeakDerivatives.lean).
This route uses the captured strict comparison, so its premise
snapshot belongs to [CyclicTail/Evidence.lean](Navier/CyclicTail/Evidence.lean).
The [analysis audit](Navier/CyclicTail/AnalysisAudit.lean) covers branch
selection, the measurement transfer and the Hall modal theorems without
importing either capture.
The crossing reduction concerns a different metric test and supplies
neither terminal observation.

## Hall cycle certificates

For every live real mode in [HallModal](Navier/Analysis/HallModal.lean)
require **0 < s ≤ 1**, set h = s² and use one positive rate λ for all modes.
[HallTrial](Navier/Analysis/HallTrial.lean) divides one polynomial gain g of
degree at most d, with d ≥ 1 and g(0) = 0, by 2λh.
With α = g − 1 and γ = 7/5 − g, the
[captured comparison](Navier/HomPolyCapture/Meaning/Hall.lean) checks

```text
ceil(15g²) ceil(4γ + hα) < 64 floor(λhα) floor(λhγ).
```

Each row uses four unsigned 256-bit words at one positive dyadic scale.
The left factors are upper bounds and the right factors are lower bounds
for the scaled quantities. Valid enclosures and strict acceptance at every
live mode imply both open gain margins, strict residual positivity and the
storage window. A failed comparison can reflect rounding alone.

The mode range matters. At s = 4, λ = 1 and g(h) = 3h/40, unit-scale
rounding gives 22 × 4 < 64 × 3 × 3. Yet the residual on (0,1,0,0) is
1/5 − (15/4)(3/80)² × 49 < 0.

[HallRule](Navier/Analysis/HallRule.lean) uses a different argument for
exclusion. Given the degree bound on the magnetic coupling, a signed rule
at degree ⌊R/2⌋ + 1 gives the weighted necessary rate bound.
[HallObstruction](Navier/Analysis/HallObstruction.lean) includes the
eight-site trace contradiction to inferring radius two from a perfect
degree-two scalar fit. These results start at normalized modal symbols.
The physical construction below handles the two-degree witness separately.

Use a finite sample of distinct nonzero nodes and closed bands sharing
a common point. With at least d+1 nodes the [one-knot exchange](Navier/Analysis/HallFrontier.lean)
proves finite dual attainment at degree at most d. With at most d nodes,
`arbitrary_origin` realizes every missing value, so extrapolation has no
finite maximum. The [zero-at-origin gain criterion](Navier/Analysis/HallFrontierGain.lean)
covers both cases when the common point is positive.
For the open Hall band and d ≥ 1, a divided
trial at some common positive rate exists exactly when every d+1-node
Lagrange rule has variation above six. This does not prescribe the rate.

To certify a [weighted optimum](Navier/Analysis/HallFrontierWeighted.lean),
use positive costs aᵢ and the quotient t of a d+1-node rule with W > 6.
Check aᵢ ≤ 2t everywhere. Interpolate t − aᵢ at positive knots and −t
at negative knots. Membership in [−t,t − aᵢ] at every node is equivalent
to positive surplus and a quotient at most t for every reproducing rule.
Strict slack away from the knots forces uniqueness of the weights.
The obstruction uses d = ⌊R/2⌋ + 1. The divided construction at radius
2d uses its own degree d.

### The 1,200-site rate cap

[HallRadius442](Navier/Analysis/HallRadius442.lean) separates the
degree budgets at radius 442. The degree-221 interpolant A and the
degree-222 Chebyshev series B both vanish at zero. Set g = 0.51A + 0.49B,
q = 1.0026A and b = 0.9995A. With λ = 720000, the even polynomials are
u = g/(2λh) and z = u − (q+b)/(8λ). The odd symbols multiply s by the
polynomials q/(4λh) and −b/(4λh). All three divisions are exact.

[HallRadiusModal](Navier/Analysis/HallRadiusModal.lean) splits the residual
into two symmetric blocks. For each block, round the diagonals down to
unsigned words a and b and the absolute cross term up to r on one dyadic
grid. The [captured test](Navier/HomPolyCapture/Meaning/HallRadius.lean)
compares r² < ab with zero shifts. Strict acceptance forces positive
diagonals and determinant. To obtain `Realized`, `certified442` also needs
the interpolation data, the coefficient sum, enclosures for the same
polynomials at every sample and absolute entry bounds of 1/20.
The Rust fixtures test the rounded comparison only.

Conversely, `no_weak_441` excludes the weak modal inequalities for every
positive rate up to 720000 if the degree-221 support has 222 distinct
positive squared nodes, minimum at most 1/30000 and variation at most
6.001. This exclusion needs just the magnetic polynomial degree bound
and allows the other three entries to vary arbitrarily by mode.
This modal implication takes the support and numerical enclosures as inputs.

### Physical Hall storage

[HallStencil](Navier/Analysis/HallStencil.lean) uses circular site distance
on the original cycle. Let C be the centered first difference and H = −C².
Even entries are polynomials in H. Odd entries use C times a polynomial
in H, with transposition reversing the sign. The degrees above give a
symmetric storage matrix on four fields with radius at most 442.

The [live subspace](Navier/Analysis/HallStencilLive.lean) has zero sums on
both parities of each field. The residual uses the actual ambient output.
[HallStencilLift](Navier/Analysis/HallStencilLift.lean) sums over both real
quadratures via Parseval, with the velocity phase chosen so the speed
is nonnegative. Live inputs have no zero-speed component.
[HallStencil442](Navier/Analysis/HallStencil442.lean) folds every positive
speed on 1,200 sites to sin(πj/600) for 1 ≤ j ≤ 300. On those samples
`strict442` turns `Realized` into strict physical residual and storage
inequalities for all nonzero live inputs, together with live preservation.

For any physical strict law A at rate λ > 0,
[HallRate](Navier/Analysis/HallRate.lean) gives a law at every μ ≥ λ
with the same radius bound. With t = λ/μ take tA + (1−t)(6/5)I.
Skew symmetry leaves the rate term unchanged and the penalty scales by t².
This transfer uses no periodicity of the coefficients of A.

### Exact radius for a range of budgets

The physical [trace tests](Navier/Analysis/HallNecessityTrace.lean)
require only symmetry on live fields and a nonnegative residual there.
An arbitrary weak matrix may couple frequencies or send live inputs out
of the live space. Test the four fields separately in two quadratures,
then reflect the angle. The [extracted polynomial](Navier/Analysis/HallNecessitySymbol.lean)
retains even offsets and has degree at most ⌊R/2⌋ by support.
On the 1,200-site cycle take θ = 2πj/1200 for integer j with sin θ ≠ 0.
For the polynomial value u at h = sin²(θ), the traces give

```text
1 + (15/8)u² ≤ 2λhu ≤ 7/5.
```

At R ≤ 441 the gain 2λhu has degree at most 221. On any 222 distinct
indices j in 1 through 300 take the extrapolation weights w at zero.
[HallNecessity441](Navier/Analysis/HallNecessity441.lean) proves

```text
75 ∑ max(wᵢ,0)/hᵢ² ≤ 32 λ² (W − 6).
```

[HallThreshold](Navier/Analysis/HallThreshold.lean) pairs the strict reverse
test at an upper cap (clamping negative surplus to zero) with strict
construction at a lower rate. For each intermediate budget the weak
problem at some positive rate up to budget and the strict problem at
budget are both feasible exactly for R ≥ 442. The witness even has full
ambient symmetry.

[certified_interval](Navier/HomPolyCapture/Meaning/HallThreshold.lean)
remains available for receipts built from the original interpolant.
Its premises include the support, the coefficient sum and the enclosures.

### Closed Hall replay

[minimum_radius](Navier/Hall/Exact.lean) proves the physical result at
K × 600² for 2 ≤ K ≤ 18. The range of K is its only hypothesis. It
does not assume external numerical evidence or an extraction result.
It concerns 1,200 sites and gives no conclusion above the upper cap.

* [Sample](Navier/Hall/Sample.lean) starts from bounds on π and the sine
  and cosine remainders. Sixteen doublings give the first angle. Addition
  checks cover the grid through sample 299. Sample 300 is exact.
* [Gain](Navier/Hall/Gain.lean) uses 1 − Tₖ(1 − 2h) = 2 sin²(kθ) at
  h = sin² θ. Each term vanishes at zero. This lets us supply two fixed
  [dyadic polynomials](Navier/Hall/Witness.lean) directly. Reproducing
  the interpolation used to discover them is unnecessary.
* [Replay](Navier/Hall/Replay.lean) folds the harmonics onto that grid,
  encloses both polynomial values and checks every residual block. The
  final operands have 30 fractional bits. The kernel checks ten groups
  of 30 rows to bound the size of each reduction.
* [Lower](Navier/Hall/Lower.lean) uses all 222 weights for the variation
  bound W ≤ 6.0001383. The positive terms at nodes 1 and 3 alone give
  an inverse moment of at least 2,480,236,000. These suffice for the
  strict reverse comparison at 6,480,000.

The [Hall audit](Navier/Hall/Audit.lean) checks the import boundary and
regressions for the first live mode, negative lower differences and zero
speed. Run the independent proof from the repository root.

```sh
(cd proofs && lake build Navier.Hall.Audit)
```

[HallProduct](Navier/HomPolyCapture/Meaning/HallProduct.lean) proves
that the existing extracted strict comparator at zero shifts accepts
exactly when the square is smaller than the product, for arbitrary
four-limb operands. [HallReplay](Navier/HomPolyCapture/Meaning/HallReplay.lean)
proves the same physical threshold through that comparator. Both
derivations share the grid, gains, enclosures and lower obstruction.

The planner schedules a differential test after building the rows.
The [exporter](../crates/navier-arith/tests/fixtures/hall_rows.lean)
streams all 300 rows to the compiled Rust checker for 600 comparisons.
This tests the current executable separately from the captured semantics.
It cannot certify extraction freshness.

```sh
(cd proofs && lake build Navier.HomPolyCapture.Meaning.HallReplay)
(cd proofs && lake env cargo test -p navier-arith --test hall_modal -- --include-ignored)
```

## Fourier claim inventory

Build the audited claims and print the live report from the repository root.
The checked snapshot is in [Evidence/Fourier.lean](Navier/Evidence/Fourier.lean).
The last section groups consumers by obligation.

```sh
python3 -B proofs/import_report.py --source head --strict Navier.Evidence.Fourier
cd proofs
lake build Navier.Evidence.Fourier Navier.Evidence.ObligationsRegression \
  Navier.Arithmetic.FourierInverseAudit Navier.CyclicTail.AnalysisAudit
lake env lean --stdin <<'LEAN'
import Navier.Evidence.Fourier
run_cmd Lean.Elab.Command.liftTermElabM do
  Lean.logInfo (← Navier.Evidence.Fourier.report)
LEAN
```

| Endpoint | What the caller still supplies |
| --- | --- |
| `physicalInverse_of_scan` | A size- and header-checked archive. Its own weighted row and column maxima must pass the strict residual and inclusive inverse comparisons. The result concerns the finite normalized Jacobian only. |
| `OrbitBlock.shear_metric_finite` | A common metric in the radius-four class and the rational full-image moment certificate for a witness field. |
| `shear_metric_strict` | A separate candidate with cutoff at least five, self-adjointness, identity exterior, checker symmetry, scale, Schur margin and crossing bounds. |
| `shear_metric_strict_of_core` | The same candidate, scale and Schur test. Checker reflection supplies the crossing bound at the common cutoff. |
| `cyclic_tail_reduced` | 57 outer, 6 late, 1 terminal and 71 fine operator bounds, plus an independent forward polynomial witness. |
| `peak_optimizers_compact` | Only strict terminal contraction. The stronger cap 0.993 also suffices for the separate strict convexity result. |
| `PeakNodes.stability_window` | Coarse observations, the forward witness and a positive tolerance. The gain tolerance obtained is existential. |

The reduced grid uses the analytic first node, the late bound at 22/40
and the fine observations at multiples of four in the interior. This
removes 19 obligations from the original 76 + 6 + 1 + 71. The coarse and
refined routes are alternatives. Do not add their requirements together.

For each promoted theorem, list **every top-level proof binder** in order,
including implicit proofs. Classify it as a domain restriction, bound,
witness or replay. These roles are reviewed judgments. Lean checks the
binders and compares each reused label's proposition over its used parameters.
A shared label counts occurrences. Two endpoints of a cell can have the
same schema and still require separate numerical bounds.

`uses` lists direct proof references within the selection. Read the composed
theorem's premises to see what remains after applying a supplier. Parameters
can themselves contain proofs. Direct structure arguments show constructor
fields and a fingerprint. The nested count follows the conjunction and let
rules in [Audit.lean](Navier/Evidence/Audit.lean). Inspect the theorem for
other conditions inside its conclusion. Definition fingerprints cover only
selected bodies. Neither a fingerprint nor a successful external experiment
discharges a premise.

For a fresh build, start from the committed sources with an empty Navier
build directory and the pinned sibling Minerva checkout from
`proofs/lake-manifest.json`. Record any reused external package caches.
The two import audits reject extraction dependencies in the analytic
closures. The inventory itself also imports bridges. Verify captured Rust
separately with the trusted toolchain above.

### Finite inverse fixture

From the repository root, replay the archived cutoff-two candidate and
a negative control in Lean. This only requires the pure integer scan and
the archived matrix. The mathematical interpretation has its own audit.

```sh
cd proofs
lake build Navier.Arithmetic.FourierInverseAudit
lake env lean --run SteadyInverseCheck.lean../crates/navier-arith/tests/fixtures/_finite_inverse_i32.bin
```

The executable uses [sparse replay](Navier/Arithmetic/FourierStencilReplay.lean).
The [stencil](Navier/Arithmetic/FourierStencil.lean) emits the diagonal, then
up to three entries for each of six signed shifts. It skips the origin,
out-of-cube waves and zero coefficients. The audit checks the corner and
origin cases, a full 19-entry column and 4,164 nonzeros across the matrix.
[Coefficient bounds](Navier/Arithmetic/FourierStencilBounds.lean) hold for
every column. `FourierStencil.check_eq` proves agreement with the original
archive check for every decoded input, including rejection.

The 553,552-byte file starts with the little-endian cutoff, dimension and
fixed-point denominator. The payload is a row-major 372 by 372 signed
32-bit matrix. The regression checks all four exact maxima, then replaces
the first numerator with the minimum signed word and requires the residual
gate to fail. Neither run adds an axiom or proves acceptance of these bytes
in the kernel.
