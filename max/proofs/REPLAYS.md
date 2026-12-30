# Exact replay fixtures

These checks use fixed discrete models. A successful replay establishes
the stated result for the supplied mesh, loads, denominators and witness.
Check the assumptions in each section before applying a result to another
model. Run Rust commands from the Max root and Lean builds from `proofs/`
unless the command changes directory. The [proof guide](README.md)
describes the pinned extraction tools.

## Certify joint covariance from two baths

`TwoBathFrame::register` checks a real-rational orthogonal four-port
reference in a fixed power-normalized basis. Supply signed column numerators
over a positive common denominator. Both row and column order are exterior 0,
exterior 1, cold bath, hot bath. Registration requires an invertible
bath-to-exterior block `L0`.

Supply ordered bath variances and a symmetric hot Gram `P` in the
reference bath coordinates to `TwoBathFrame::certify`. The checker
requires trace one and determinant zero. The receipt borrows the frame
and binds the original words. It returns both exterior Grams
`L0 (I - P) L0ᵀ` and `L0 P L0ᵀ` and their variance-weighted
covariance as exact signed `[00, 01, 11]` entries.

Every receipt admits a real orthogonal completion and a complex unitary
completion with Gaussian-rational amplitudes. Both retain the signed
exterior-input columns of the reference. The receipt decides separately
whether a real orthogonal completion with rational entries exists. This
requires the first diagonal of `P` to be a rational square, including zero.
The covariance model assumes centered, uncorrelated bath inputs. Applying
the model to a specific device requires evidence of its bath coupling,
normalization, and input statistics. Run the controls with
`cargo test --locked --lib replay::two_bath_covariance::`.

## Verify exact cancellation across exteriors

`ExteriorCancellationModel::new` borrows the complete original defect and
scalar target from an assembled model. Each original row has a vertex or
seam owner and an exclusive end in the flat array of nonzero coefficients.
The row ends partition the array, including empty rows. Every stencil is
in strictly increasing original column order. The model and the proposed
factor have independent positive common denominators and signed 32-bit
numerators.

`verify_cancellation` takes decoded factor weights keyed by original row
ID. It checks the actual row owners against the admitted region and the
identity `W D = T` on every column used by the selected stencils or target.
In particular, a retained row can read an original state column outside
the retained region. A successful check makes `T y_hat - W (D y_hat - b)`
exact for every `y_hat` and every compatible load `b = D y`, including at
rank loss. The caller supplies the original equation and preserves the
meaning of its row IDs when reusing a witness across exteriors.

Each model stencil has at most 64 nonzero entries. A replay accepts up to 64
factor entries and at most 64 nonzero entries across the selected stencils and
target, counting each stencil separately. Replay borrows its inputs and reads
the selected rows directly. Model admission visits the whole supplied model.
Run `cargo test --locked --lib replay::exterior_cancellation::` for the controls and
`merci capture check exterior-cancellation` from a source checkout for the
Charon/Aeneas capture check.

## Verify local tail bounds on attenuating exterior paths

`ExteriorPositivePath::new` uses the same original stencil tables to
admit the entire path. Each vertex has three physical coordinates in
both directories. The constructor checks the owner and complete stencil
of every row, the retained prefix, and the scalar target. A signed edge
of magnitude at most `1/2` leads to the next active coordinate. Active
and weak coordinates can exchange places away from the root. A weak
coefficient can reach zero, changing the physical kernel.

At model scale `s`, the active row has diagonal `s` and numerator
`-edge` at the next active column, with just the diagonal at the last
vertex. The dummy row has diagonal `s`. The weak row has diagonal
`weak` when nonzero and is empty at zero. Every row is owned by its
vertex. The root is unswapped and has `weak = s`, and the target reads
half the original root a coordinate.

`verify_prefix` checks a prepared witness for one to sixteen retained
vertices. It reads one vertex record and one weight per retained vertex,
plus the active port switch at the first omitted vertex. The same
witness can be replayed on any admitted completion with that prefix,
halo switch, and coefficient scale. The weights start at `1/2` and
follow the signed edge recurrence. For `h` retained vertices the receipt
gives certified squared upper bounds of `1/(3 * 4^h)` for the tail and
`1/3` for evaluation, both in the full original Euclidean residual norm.
The exact gains for a particular path can be smaller.
The tail bound concerns corrections to the target for compatible loads.

Replay requires exact weights that fit as `i64` numerators over one
positive `u64` denominator. Admission can succeed for a prefix whose
weights need a wider denominator. For example, at coefficient scale 32
with unit edge numerators the minimum weight denominator is `2^61` for
13 retained vertices and `2^66` for 14.

`evaluate` takes numerators in full original row order and reads only the
retained active rows. Its exact integer result uses the product of the witness
weight denominator and the residual denominator. Run `cargo test --locked --lib replay::exterior_positive_path::` for the replay controls. The
`exterior-cancellation` extraction includes path admission, prefix replay,
gain accessors, and evaluation.

## Verify sparse rotation and reset polygons

`RotationResetPolygon::register` checks the complete rotation, reset,
and squared energy matrices in `(x, y, t)` coordinates. The rotation
damps the planar block by `1 - 2^-b` and preserves `t`. The reset sends
the state to `(0, 0, t + x/4)`. The admitted energy is `x² + y² + t²`.

`verify` takes decoded vertices and one sparse convex row per vertex
at the registered damping precision. Each row uses one to three vertex
IDs. For a vertex `(x, y)` at precision `b`, its row must reproduce
`(1 - 2^-b) * (3x + 4y, -4x + 3y) / 5`, the transpose of the registered
damped planar rotation applied to that vertex. Exact arithmetic checks
both coordinates, the convex weights, the reset anchor, and the
radius-1/4 disk. Success certifies a sharp squared energy gain of `17/16`
for every finite word of the two actions.

The profile covers precision through 32, up to 4096 vertices, and up to
128-bit vertex words and 320-bit weight words. Replay uses fixed scratch
space. Run `cargo test --locked --lib replay::rotation_polygon::` for the controls. In
a source checkout, the Registered sparse polygon replay in Rust section of
`proofs/README.md` describes the Charon/Aeneas capture and the Lean soundness
theorem.

## Verify exact work and curl

`WorkCurlSystem::new` registers borrowed work equations `T v = b` and
curl equations `C v = c` in the same column order. Pass each block as
row-major `i32` coefficients and one `i32` right-hand side per row.
Multiply each rational equation and its right-hand side by the same
positive denominator before registration. Each block accepts up to 64
rows with up to 64 shared columns. Empty blocks and zero columns are valid.
The caller assembles the tables in its physical mesh and orientation.

`check_primal` verifies every row for a vector of `i64` numerators
over one positive `u64` denominator. `check_dual` verifies two sets
of signed `i64` row weights on the registered equations. The combined
column sum must be zero and the combined right-hand-side pairing must be
nonzero. A successful dual check proves that the registered equations
have no rational solution. An error identifies a shape or the failed
witness check. Both actions use exact `i128` arithmetic without allocation.

The bipyramid tests independently split the axial edge of an affine
tetrahedral mesh. At source and target fractions `5/8` and `7/8`, the two
axial probes admit a curl-free one-third gradient. The signed axial difference
and one equatorial probe admit an exact dual obstruction for the same target
curl. Run `cargo test --locked --lib replay::work_curl::`. With the pinned tools,
`merci capture check work-curl` replays the captured verdict kernels and `cd
proofs && lake build Max.Whitney.WorkCurlBipyramid` checks their fixture
verdicts.

## Verify a quantitative curl budget

`CurlBudgetSystem::new` registers signed work `T v = b` and a factored
curl Gram `C^T diag(w) C / m` in one edge order. The work table uses
positive row clearing. Each curl component is an integer row with a
positive weight numerator `w[i]` over the common positive denominator
`m`. When clearing a curl row by `h`, divide its weight by `h^2`.
The supplied measure and orientation define the physical units.

`check_primal` checks `T x = d b` and the image `p = C x` of a
rational candidate `x / d`. It admits the witness at equality with the
squared budget. `check_adjoint` checks `r = C q` and
`C^T diag(w) r = T^T y` on every edge for an integral lift `q` and
signed multiplier `y`. With `E = sum(w[i] r[i]^2) > 0`, it excludes the
budget only if `(y^T b)^2 / (m E)` strictly exceeds the squared limit.
This bounds all fields satisfying the registered work, including any
kernel correction. A refused witness leaves that conclusion uncertified.

The system borrows up to 64 rows per table and 64 common columns.
Coefficients and curl image numerators use `i32`. Edge and multiplier
numerators use `i64`. Weight numerators and positive scales use `u32`.
Unrepresentable cross products return `ComparisonOutOfRange`.

On the axial bipyramid split at `1/3` and `2/3`, the two signed work rows
force minimum squared curl `3920400/345989`. The verifier excludes curl budget
`3` and admits `7/2`. Run `cargo test --locked --lib replay::curl_budget::`. With the
pinned tools, `merci capture check curl-budget` recaptures both verdict
kernels, and `cd proofs && lake build Max.Whitney.CurlBudgetBipyramid` checks
their physical conclusions.

## Freeze signed work across transfers

`FrozenWorkSource::new` borrows the original source coefficients `a` and
the signed cross Gram `G` for a fixed, ordered test basis. The caller
supplies the physical assembly and orientation. Register up to 64 source
coordinates and 64 tests, with row-major `i32` Gram numerators and `i64`
source and moment numerators. Each table or vector has its own positive
`u32` denominator.

`check_receipt` verifies every entry of `m = G a`. The receipt borrows the
checked moments and the original registration. Carry that receipt with
each new native field. Evaluation requires its originating registration
and takes `i32` test coefficients in the declared order over a positive
`u32` denominator. It returns exact signed work `d^T m` as an unreduced
`i128/u64` fraction. Every bound and evaluation uses the supplied basis
and units.

The bipyramid fixture changes the split from `1/3` to `1/2` to `2/3`. It
checks both sides of each native mass equation and keeps evaluating the same
receipt across the chain, including a signed test whose native work reverses
sign. Run `cargo test --locked --lib replay::frozen_work::`. With the pinned tools,
`merci capture check frozen-work` checks the captured kernels and `cd proofs
&& lake build Max.Fracture.FrozenWorkBipyramid` checks their physical replay.

## Check a curl budget against frozen work

`ReceiptCurlBudgetSystem::new` uses a checked receipt from the expected
original registration to set the target work. Supply integer coefficients
in the receipt's declared test order, with each physical row already
multiplied by its positive integer scale. The constructor applies those
same scales to the original moments and reports the first fractional or
out-of-range RHS. The curl metric uses the same target trial columns. The
caller supplies both physical assemblies.

The three-split bipyramid keeps all five original signed work rows. The
final native projection fails the first of them. A target that realizes
the frozen work meets squared curl budget `212`, and an equilibrated
adjoint excludes `211` for every target realizing that work. The trial
basis uses the curl-free all-ones edge vector divided by fifteen as its
first vector and keeps the other four inward edge vectors. This keeps
the exact witnesses within the existing word widths.

Run `cargo test --locked --lib replay::receipt_curl::`. From the checkout root with the
pinned tools, `merci capture check frozen-work curl-budget receipt-curl`
recaptures the receipt, RHS clearing, and budget kernels. Run `cd proofs &&
lake build Max.Whitney.ReceiptCurlBipyramid` from the checkout root to check
their physical composition.

## Check a rational ellipsoid of frozen work

`ReceiptEllipsoidCurlSystem::new` checks that the original signed receipt
belongs to the declared source and equals `b₀ + Lz` at a supplied parameter
inside `zᵀDz ≤ 1`. Rows follow the source test order. The caller supplies
the physical work map `T` and the curl component map `C` with its positive
diagonal weights `W`. The parameter metric uses a unit upper triangular
factor and positive diagonal weights.

`check_reachability` checks an affine lift of the whole frame through
`T`. The checked lift supports admission by a weighted-square factor,
strict exclusion by an equilibrated direction and support solve, or mixed
feasibility by witnesses at two parameters. A range obstruction certifies
that some datum is unreachable. Budget values bound squared
curl in the supplied physical metric.

Supply each row-major table or vector as nonempty chunks of signed
`i64` numerators with local positive `u64` denominators. The dimension
limit is 64, with one extra column for the center and up to 65 rows in
its augmented upper factor. Checked 128-bit arithmetic can return
`ArithmeticOutOfRange` even for a mathematically valid certificate.

Run `cargo test --locked --lib replay::ellipsoid_curl::`. The Whitney controls check
the original oriented edge work, closed admission, strict exclusion, and mixed
feasibility. At the rank-three sharp budget `17/6`, Rust rejects two proposed
rational upper witnesses and accepts a rational witness at budget `3`. The
Lean hard-case theorem shows why every rational multiplier fails at `17/6`.

From the checkout root, use the pinned tools and run `merci capture check
frozen-work ellipsoid-curl` to check the captured receipt kernel and the
rational checks called by the Rust verifier. In `proofs`, build
`Max.Whitney.EllipsoidCurlCapturedControls` for the replay and
`Max.Whitney.EllipsoidCurlWhitneyVerdict` for near-neutral admission at
`121/150`, strict exclusion at `1/2`, and mixed feasibility at `27/50`. These
proofs use the captured receipt scan and checked word operations. The physical
conclusions use signed work and curl assembly premises for the supplied
tables.

## Verify a sharp reciprocal gradient defect

Register the two affine residual blocks with
`ReciprocalGradientSystem::new`. The objective is the sum of `w (L F - b)^2`
over the forward and reverse rows. Each block takes up to 64 rows and both
blocks share up to 64 columns. Coefficients and right-hand sides use
row-major `i32` data with one positive rational `u64/u64` weight per row.
If a row is multiplied by a factor `h` to clear its denominators, divide
its weight by `h^2`.

For physical assembly, use the forward gradient commutator and the reverse
commutator with the physical mass adjoints. In rational mass-orthogonal
coordinates, one can use the signed work matrix `X = M_target F` as the
unknown and reconstruct the reverse action as `M_source^-1 X^T`.
Weight each squared entry of a commutator by its output mass divided by
its input mass, then account for the row clearing. The caller supplies
this assembly, including the prescribed scalar transfer and orientation.

`check_minimum` verifies a candidate with a common positive `u32`
denominator `d`, exact `i32` residual numerators `r = L x - d b`, and
`i64` weighted residual numerators `z` with `w r = z / lambda` for a
positive `u32` denominator `lambda`. It checks the combined `L^T z = 0`
and returns the exact minimum as the unreduced fraction
`sum(r z) / (d^2 lambda)`. The normal equations suffice even with free
columns. The verifier borrows the tables, uses bounded integer arithmetic,
and reports which validation or equation failed.

The two physical controls keep all five edges in each frame. The `1/3` to
`1/2` split has minimum squared defect `13225/39168`. The `1/3` to `2/3`
reflection has zero defect. Run `cargo test --locked --lib replay::reciprocal_gradient::`. With the pinned tools, run `merci capture check
reciprocal-gradient` to check the captured kernel and `cd proofs && lake build
Max.Whitney.ReciprocalGradientBipyramid` to check the two verdicts and their
physical sharpness.

## Verify Whitney curl budgets across two patches

`WhitneyPatchCurlSystem::new` checks a common refinement of two affine
tetrahedral meshes. It verifies face-to-face separation within each mesh,
keeps the declared directed edge order, and partitions the target cells between
two nonempty patches. Unlisted edge coefficients are zero. The geometric
checks can refuse pairs that lack the required separating facet.

`WhitneyPatchSource::new` binds the original coefficients and signed Gram to
the physical declaration, including the exact test combinations and positive
tick length. Check the receipt through `source.frozen_work()`. Admission uses
the frozen declaration and checks that the receipt comes from that source.
It integrates the signed Whitney cross Gram from the refinement and compares
every entry with the original Gram.
The target work rows and unweighted physical squared-curl metric come from the
owned target cells. Edge coefficients represent oriented line integrals. For
physical tick length `h`, the work Gram scales by `h` and the curl Gram by `1/h`
relative to their tick-coordinate values.

The global and patch primal methods check the original work and a closed
squared-curl budget. The patch method also checks equality on shared edges.
Adjoint checks require a common work covector. Local adjoints use one reaction
in the shared edge order, with its opposite on the right. Strict exclusion
requires a squared work pairing strictly larger than the budget times the
adjoint energy. At zero energy the strict test requires a nonzero pairing.

The adjoint contract is the same here and on chains, trees and seam graphs.
Local adjoint fields need not agree on shared edges. In the submitted field
coordinates of a patch, with curl Gram `A`, work map `W`, trace map `T`,
adjoint `z`, common covector `y` indexed by work rows and `r` the signed sum
of the patch's incident reactions in its trace order, replay checks
`Az = Wᵀy + Tᵀr`. The strict comparison must also hold. `Balanced.excludes` in
`Max.Whitney.WhitneyPatchGraphSoundness` proves that, with positive semidefinite local
curl forms, these conditions exclude every global field with the original work
and squared curl at most the budget. Only the primal checks trace agreement.

`check_charts` prepares reusable stationary lifts. Let `H` stack the full
trace and original work rows, `P` select retained rows, `L` lift retained
coordinates, and `A` be the local curl Gram. Replay checks `PL = I`,
`H = HLP`, and `LᵀA = (LᵀAL)P`. Reduced witnesses then use the stored
trace, work, and energy tables. Full patch and global replay remain available
when a proposed chart fails or exceeds the arithmetic range.

The fixed profile admits at most 64 cells per mesh, 128 overlap pieces,
64 edges per basis, and 64 test rows. Witness entries use `i64` numerators
with positive `u64` denominators. An arithmetic range error leaves the
budget decision open.

Run `cargo test --locked --lib replay::whitney_patch_curl::` for the independently
split bipyramid. In the five-edge target span, global, patch, and reduced
witnesses admit squared curl `140625/11858` at equality and certify strict
exclusion at `140624/11858`. The two local fields have four coordinates each.
Their checked charts have three each and require two 4 by 3 lifts at
preparation. The same global field uses five coordinates. The three shared
reaction entries and one work multiplier are additional to either patch
adjoint payload.

From the checkout root, `merci capture check tetrahedral frozen-work
ellipsoid-curl` checks the pinned translations. Build
`Max.Whitney.WhitneyPatchBipyramidReplay` and
`Max.Whitney.WhitneyPatchBipyramidAdjointReplay` in Lean to check the captured
arithmetic, the weak-curl threshold in the registered span, and the signed
interface reactions. Rust tests exercise admission and all three replay paths.

## Verify Whitney curl budgets across a chain

`WhitneyPatchChainGeometry` declares the same affine meshes, common refinement
and directed edge frames, with a dense, nonempty sequence of target cell
owners. `WhitneyPatchChainSource::new` binds the original signed Gram and
coefficients to this declaration. Check a receipt through that source's
`frozen_work()` and pass it to `WhitneyPatchChainCurlSystem::new`. Admission
checks the overlap, every cross-Gram entry and the running-intersection
condition. An active edge must occur on a contiguous interval of patches.
The checker derives these occurrences from admitted cell incidences.

Submit one field slice per patch in the order returned by `patch_edges`.
The primal checks agreement on each adjacent seam, the sum of the original
signed work and the closed squared-curl budget. The adjoint uses one work
covector and a reaction on each seam in `seam_edges` order. An interior
patch receives its outgoing reaction minus its incoming reaction. A spine
shared by several seams occupies one row in each incident patch trace.
The chain stores local forms and seam lists.

`check_charts` accepts one `WhitneyChartEvidence` per patch and checks the
same completeness and stationarity identities as the two-patch verifier.
Chart trace coordinates come from the union returned by `patch_trace_edges`.
The checked charts replay reduced fields and the same receipt and reactions.
A chain can have one patch or empty seams. The profile allows up to 64
patches and 64 cells per mesh, 128 overlap pieces, and 64 selected edges
and work rows. Arithmetic range failure leaves the budget decision open.

### Four-patch chain

The chain splits opposite ends of a four-tetrahedron fan in the source and
target meshes. Each mesh has five cells, with six certified overlap pieces.
The same directed spine edge crosses all three seams. The full and reduced
chain paths check the original signed work `1/320` with a single receipt.
The two-patch prefix/suffix cuts provide a separate control. The exact
threshold in the registered eight-edge target span is `65347/3279827360`.
Swapping the middle owners creates a gap on a selected target edge.

| Patch | Full width | Trace rank | Work rank | Work rank beyond trace | Chart width |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 4 | 2 | 1 | 1 | 3 |
| 1 | 3 | 3 | 1 | 0 | 3 |
| 2 | 3 | 3 | 1 | 0 | 3 |
| 3 | 4 | 2 | 1 | 1 | 3 |

Six independent seam equalities reduce the broken full width from 14 to 8
and the broken chart width from 12 to 6. The single aggregate work constraint
has rank one on both matched spaces. The endpoint charts need a work
coordinate beyond their trace. Reusing the source coefficient words in the
target frame would give work `109/160`, which fails the frozen constraint.

The exact oracle reports maximum numerator/denominator bit lengths for
individual operations and ordered sum prefixes. Chart identity checks reach
`15/18` bits after reduction and `17/18` before reduction. Projecting and
lifting the witness reaches `29/39` and `33/41`. The receipt checks reach
`10/11` reduced and `12/12` in checked integer words. The full and reduced
chain paths each reach `46/64` bits in both measurements. The
two-patch prefix/suffix cuts peak at `47/64` in left-then-right row order.
The measurements cover the fixture's certificate arithmetic. Geometry
assembly and witness construction have separate costs.

Run `cargo test --locked --lib replay::whitney_patch_chain::`. After checking the
`tetrahedral` and `ellipsoid-curl` captures above, build
`Max.Whitney.WhitneyPatchChainPhysicalReplay` in Lean. The replay runs the
captured support scan, strided dot products, carried energy accumulator and
signed stationarity checks on the four full and reduced blocks. It binds them
to the original receipt and proves the exact threshold for the physical weak
curl.

## Verify Whitney curl budgets across a patch tree

`WhitneyPatchTreeGeometry` pairs a chain declaration with one parent per
nonroot patch. Patch 0 is the root and every parent precedes its child, so
the links form one tree. Seam `i - 1` joins patch `i` to its parent and holds
their shared edges, possibly none. `WhitneyPatchTreeSource::new` binds the
original signed Gram and coefficients. Check a receipt through that source's
`frozen_work()` and pass it to `WhitneyPatchTreeCurlSystem::new`. Admission
first bounds the patch count at 64 and refuses a malformed parent list by
patch. It then applies the chain's receipt, geometry, ownership and
cross-Gram checks. The patches containing each active edge
must induce a connected subtree. The checker counts the members that are the
root or lack their parent and accepts at most one.

A patch trace is the union of its parent seam and all child seams. The primal
checks agreement on every seam, the original signed work and the closed
squared-curl budget. The adjoint takes one reaction per seam in `seam_edges`
order. A reaction acts positively on the parent and negatively on the child,
so each patch balances its child reactions minus its parent reaction. Charts,
reduced replay and bounds are those of the chain. Parents `[0, 1, ..., n - 2]`
reproduce the chain's seams, traces and verdicts. Once the patch-count and
parent checks pass, they also reproduce its errors, wrapped in
`WhitneyPatchTreeError::Patches` with tree seam indices. A path of more than
64 patches reports `PatchCount` even with a foreign receipt.

The completeness theorems give the converse of `Balanced.excludes` for the
adjoint contract of the two-patch section. Over any ordered field, on a glued
cover with finitely many patches and seams, finite patch supports and positive
semidefinite patch energies, every true exclusion at a nonnegative budget has
a balanced certificate
(`WhitneyPatchGraphCompleteness.balanced_exclusion_iff`, with
`Tree.exclusion_iff` on an admitted rooted tree and `Chain.exclusion_iff` on a
chain with interval occurrences). On a glued cover with finitely many patches
and seams, every unreachable work has a separator (`unreachable_iff`). The
rational case is the one a Rust witness lives in. `Physical.exclusion_iff` is
the real-valued statement on a certified mesh with a glued seam graph, where
feasibility ranges over target fields in the span of the registered edge
basis. All of these are existence results in exact arithmetic and do not bound
certificate words. A failed check, whether a
rejected primal (`TraceMismatch`), a rejected adjoint (`PatchEquilibrium`,
`AdjointDoesNotExclude`) or an arithmetic or allocation failure, leaves the
feasibility question open.

### Branching four-patch tree

A central target tetrahedron carries one tetrahedron on each of three faces.
The source splits one outer cell and the target splits another, with six
certified overlap pieces. Patch 1 is the hub, with parents `[0, 1, 1]`.
Target edges 0, 1 and 2 are its spokes. Each lies on the hub and two outer
patches, and edge 2 lies on both children of the hub. Every seam has two
edges. Edge 1 lies on patches 0, 1 and 3, a gap in patch order, so the chain
constructor refuses this ownership with `RunningIntersection { edge: 1 }`.
The full and reduced tree paths check the original signed work `23/720` with
a single receipt. They admit squared curl `70127/1736656` at equality and
exclude `70126/1736656` strictly. Each of the three arc cuts gives the same
threshold through the two-patch verifier.

| Patch | Parent | Full width | Trace rank | Work rank beyond trace | Chart width |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | root | 4 | 2 | 1 | 3 |
| 1 | 0 | 3 | 3 | 0 | 3 |
| 2 | 1 | 4 | 2 | 1 | 3 |
| 3 | 1 | 4 | 2 | 1 | 3 |

Six independent seam equalities reduce the broken full width from 15 to the
nine-edge target span and the broken chart width from 12 to 6. The hub trace
fills its frame, so a hub chart with a work coordinate exceeds its width.
Reusing the source coefficient words in the target frame would give work
`-47/1080`. The full tree path reaches `39/44` bits after and before
reduction. The reduced tree path reaches `37/43` and `43/44`, and the arc
cuts peak at `39/44`.

Run `cargo test --locked --lib -- replay::whitney_patch_tree:: replay::whitney_patch_tree_cuts::`. After checking the `whitney-tree`, `frozen-work`,
`tetrahedral` and `ellipsoid-curl` captures, build
`Max.Whitney.WhitneyPatchTreePhysicalReplay` in Lean. The replay runs the
captured parent scan and top count on the declared parents and every edge's
patch occurrences. It then runs the strided dot products, carried energy
accumulator and signed stationarity checks on the four full and reduced
blocks. Each hub force adds the child reactions in seam order before
subtracting the parent reaction. The target mesh is not convex, so each
exterior facet is separated from every cell by a facet plane. The replay binds
these checks to the original receipt and proves the exact threshold for
physical weak curls in the registered nine-edge target span. Fields outside
that span, such as nodal gradients, are not covered.

## Verify Whitney curl budgets across a seam graph

`WhitneyPatchGraphGeometry` pairs a chain declaration with declared seams
`[left, right]`, `left < right < patch_count`, in strictly increasing
lexicographic order. The checker computes each seam's edges as those its two
patches share, possibly none. `WhitneyPatchGraphSource::new` binds the
original signed Gram and coefficients. Check a receipt through that source's
`frozen_work()` and pass it to `WhitneyPatchGraphCurlSystem::new`. Admission
bounds the patch count at 64 and the seam count at 2016 before reading a
seam, and refuses a reversed, out-of-range, repeated or unordered pair by
seam. The checker requires this canonical order. The Lean gluing theorems
hold for any seam list, including repeated pairs. The checker then applies the chain's receipt, geometry, ownership and cross-Gram checks. For
each active edge, every patch containing it except the least needs a declared
seam from a smaller patch containing it. This scan is sufficient for
connected occurrences. Other connected seams can fail the scan. Seams `[0, 2]` and `[1, 2]` join an
edge on all three patches through patch 2, yet patch 1 has no seam from patch
0 and is refused. Adding `[0, 1]` repairs it.

A patch trace is the union of its incident seams. The
primal checks agreement on every declared seam, the original signed work and
the closed squared-curl budget, so a passing witness glues to one global field
within the budget. For exclusion, the adjoint takes one work covector and
one reaction per seam in `seam_edges` order, positive on the lower patch and
negative on the higher. Each patch balances its lower-end reactions minus its
higher-end reactions, each summed in seam order and joined by one
subtraction, and the squared pairing must strictly exceed the budget times
the adjoint energy. Every declared seam adds
one reaction entry, of width zero when its patches share no edge. A redundant
seam adds self-stresses only when it closes a cycle on a shared edge. It
preserves the exact feasibility threshold.
A witness written in the changed reaction coordinates can still overflow in
checked replay, because each patch sums its reactions in seam order before
cancelling, even when the net patch forces agree. Rooted
parents give the sorted pairs `(parent, child)`. On them the scan agrees with
the tree's top count and the force order is the tree's children-then-parent
order, so trees and chains keep their seams, traces, reactions and verdicts.

### Cyclic three-wedge ball

Target wedges `abc0c1`, `abc1c2` and `abc0c2` about the axis `ab` fill the
bipyramid with `a, b = (0, 0, ∓1)`, `c0 = (1, 0, 0)`, `c1 = (0, 1, 0)` and
`c2 = (-1, -1, 0)`. The source cuts the same ball along `c0c1c2` into two
cells, with six certified overlap pieces. Each wedge is a patch and every pair
of wedges shares an axis face, so the face seams form a 3-cycle. The single
test `f = M⁻¹Ae(c0c1)` has denominator 33 in the full ten-edge target space.
The source gives frozen work 1, while its words on the same target edges give
`13/3`. The conforming minimum is `E(1) = 3/4`.

No rooted tree on the wedges has running intersection. The tree constructor
refuses all twelve tested registrations, six wedge labelings under two parent
arrays, which cover all nine rooted trees on the three wedges. With all three
seams the full and reduced graph paths admit squared curl `3/4` at equality
and exclude
`2/4` and `3221225468/4294967292` strictly. The scan refuses each two-seam
list. Without seam `02`, the wedge-0 gradient at `c0` scaled to unit work has
zero curl and agrees on seams `01` and `12`, so those two arcs alone would
admit budget 0. Added to the conforming adjoint, the same gradient breaks
seam `02` but keeps balance and energy, and still excludes both budgets below
`3/4`. Flipping one reaction sign still fails balance.

| Patch | Full width | Trace width | Work rank beyond trace | Chart width |
| --- | ---: | ---: | ---: | ---: |
| 0 | 6 | 5 | 1 | 6 |
| 1 | 6 | 5 | 0 | 5 |
| 2 | 6 | 5 | 0 | 5 |

Nine seam equalities have rank eight, since the axis lies on all three seams
and carries one self-stress. They reduce the broken full width from 18 to the
ten target edges and the broken chart width from 16 to 8. Adding `(1, -1, 1)`
to the axis reactions in seam order keeps both verdicts, since patch 2 reads
both of its higher seams there. With `(1, -1, 2)` patch 1 fails balance. The
full and reduced graph paths reach `30/31` bits after reduction and `32/33`
before, set by the comparison at the tight budget.

Run `cargo test --locked --lib -- replay::whitney_patch_graph:: replay::whitney_patch_graph_trees:: replay::whitney_patch_graph_cuts::`. After checking the
`whitney-graph` capture, build `Max.Whitney.WhitneyPatchGraphReplay` in Lean.
With seam words of equal length, as `graph.rs` builds them (checked by
inspection), `Max.Whitney.WhitneyGraphKernelSoundness` proves that the
captured declaration scan cannot fail and returns `None` if and only if every
pair is ordered, below the patch count and strictly increasing, and otherwise
`Some` of the least failing seam. After that `None`, the captured
earlier-neighbor scan cannot fail. On words recording a Lean seam list and one
entry per patch it accepts an edge if and only if its occurrences pass
`EarlierNeighbors`, so passing scans give `Glued`. The replay runs both scans
on the face seams and every edge's occurrences, proves the face seams `Glued`,
and shows each two-seam list refused at its first failing edge. It proves the
nonconforming adjoint above balanced, unmatched on seam `02`, and excluding
`2/4` and `3221225468/4294967292` through `Balanced.excludes`, in full
coordinates only.

The `whitney-verdict` capture covers the shared chain, tree and graph witness
decoders and verdict loops. From `proofs/`, run `max-proof-extract check
frozen-work ellipsoid-curl whitney-verdict --repo-root ..` then `lake build
Max.Whitney.WhitneyWitness Max.Arithmetic.CheckedRefinementRefusal`. On
registered tables and the original receipt, the proofs give the first returned
shape, allocation or verdict failure and its payload. The adjoint adds lower
and higher reactions in separate seam-order sums before one subtraction. The
verdict decides the exact word-level predicate when arithmetic completes.
Checked arithmetic refusal leaves the budget decision open.

## Verify a bounded planar Whitney remap

`PlanarWhitneyRemap::register` accepts a conforming planar mesh of two
through sixteen counterclockwise triangles on integral grid ticks. The
triangles must connect through full edges, and each boundary vertex must
have exactly two incident boundary edges. Registration bisects one
boundary edge at its midpoint, inherits the parent's cellwise constant
material, and assembles the exact electric Whitney masses. The
magnetic flux sum uses both child fluxes in the parent orientation. Inherited
magnetic weights and equal child areas make this sum contractive.

Each edge is oriented from the smaller vertex ID to the larger one. The
maximum face-dual distance of an unchanged edge's incident cells gives its
write release layer. Even at a seam, an edge copies if one incident cell lies
beyond the requested radius. Both boundary subedges and the new median point
toward the appended midpoint.

Submit the two projected detail columns and the writable correction `T` in
original coarse edge order. Replay checks the original mass residual, the
original face circulations of both tables, all protected rows, and the full
two-detail gain inequality. The nonnegative excess `e` bounds squared
physical gain by `1 + e`. A successful check returns a writer borrowing its
registration and owning its accepted correction. Its `apply` method evaluates
the exact old-edge trace plus `T` times the extracted details. Uncorrected
unchanged rows retain their rational words. Exact arithmetic and output
width failures return an error before exposing a result.

A failed candidate budget check leaves open whether another map passes at
the same radius. The radius-one fan regression exercises its optimum at
`8/25` excess and the combined-detail PSD check. Run
`cargo test --locked --lib replay::whitney_remesh::` for the native controls.

### Replay an annulus vacuum time edge

On a registered annulus, `verify_loop_time_edge` checks preservation of the
literal counterclockwise inner-boundary integral on the coarse return.
`verify_harmonic_time_edge` checks preservation of the original-mass
projection coefficient onto the unit-circulation harmonic field. Submit
both meshes' representatives for the harmonic check. They must have zero
curl and zero mass pairing with every nodal gradient. The two entry points
return distinct writers and observation types.

Both writers retain the original curl, signed flux and squared gain
guarantees. They also check coarse Gauss charge against inherited nodal
tests by testing the mass image of the write's two deviations from
projection. Submit exact before and after fine fields and a positive
duration in `PlanarVacuumStep`. The writer checks both vacuum midpoint
equations in the registered masses before returning the coarse field.
Midpoint conserves energy and harmonic amplitude. Literal loop circulation
can evolve during the step. The composed squared gain is at most
`1 + excess`.

The nonclosed replay starts with an injected harmonic electric field and
a magnetic wave on the two fine children. Its harmonic amplitude stays at
`1` while the literal loop reading changes from `1` to `44/53`. The two
checked writers preserve their respective readings on return. Run
`cargo test --locked --lib replay::whitney_remesh_period::` for these controls.

### Capture two reads of the original annulus history

`PlanarWhitneyRemap::verify_loop_observation` prepares the signed inner
loop at capture and after one positive rational vacuum midpoint step.
Supply the original-mass projected columns and a fine electric wave in
the registered edge order. Replay checks both projection columns, their
signed curl, and the normalized wave. Let `p` be the fine face vector
with `+1` on the first child, `−1` on the appended child, and zero
elsewhere. On a curl-admitted split, solve `M_e v = Cᵀ M_b p` using
the original fine masses and signed fine curl `C`. Divide `v` by its
signed first-child curl to get `w`. Replay requires `C w = p` and
`M_e w = (wᵀ M_e w / (pᵀ M_b p)) Cᵀ M_b p`.

Declare the fine Gauss pairing against the inserted vertex's nodal
gradient. Together with the coarse projection it fixes the original
fine Gauss datum. Capture checks this pairing and the input's original
energy budget. It retains the physical coarse projection and zero, one,
or two additional scalars. A single retained combination uses weights in
current, future order. Weights `[1, 0]` preserve the current loop exactly
when it sees the hidden wave. Two coordinates give both reads exactly.

`CapturedPlanarLoop::read` checks a supplied coarse arrival against the
declared midpoint equations on the lifted endpoints. It returns estimates
of the two original fine loop integrals and a bound on the sum of their
squared errors in loop units. The joint bound uses the original energy
remaining after the coarse, stationary Gauss, and retained observation
charges. A stale endpoint, insufficient energy budget, excessive joint
error, or exact arithmetic failure returns a typed error.

### Replay a declared midpoint word

`PlanarWhitneyRemap::verify_loop_word` uses the same projection and wave
witnesses for a chronological word of at most 64 positive rational durations.
Declare a nonempty, strictly increasing set of prefix lengths. Prefix zero
reads the capture, including for an empty word. One retained combination
takes one weight per declared prefix. The plan owns its schedule and binds
it to the registered original reference.

Capture charges the coarse projection, stationary Gauss contribution, and
any retained coordinate once against the original energy budget. Let `L` be
the remaining budget and `H` the two-mode original mass. For the residual read
rows `q_j` at the declared prefixes, capture checks that
`squared_tolerance * H - L * Σ_j q_jᵀ q_j` is positive semidefinite.
This two-by-two check includes the cross term for any number of declared
prefixes. Both hidden coordinates give exact reads.

Supply one coarse arrival per duration to `CapturedPlanarLoopWord::read`.
Replay checks every lifted midpoint from its actual predecessor before
returning signed estimates in declaration order. The bound covers the
sum of squared errors over those estimates on the original fine word.
Preparation, capture, and replay may refuse exact arithmetic outside the
supported width. Schedule storage and replay work grow with the word even though
capture adds at most two field-dependent scalars.

### Refresh the fixed PEC square projection

`VerifiedPlanarPecSquareBank` checks a two-row encoder for the unit square
with eight counterclockwise fine triangles and PEC electric boundary data.
The electric tensor is the identity and the magnetic coefficient is one.
With consistent masses `M_e` and `M_b` and signed curl `C_f`, the original
midpoint generator is `[[0, M_e⁻¹ C_fᵀ M_b], [-C_f, 0]]` and the energy
norm is `sqrt(eᵀ M_e e + bᵀ M_b b)`.

The chart uses the pullback of those masses and encodes zero Gauss charge
at the center and zero total signed flux. The three output rows read the
projected oriented coarse diagonal, lower-right signed flux, and
upper-left signed flux in that order and in fixed units.

The checker binds the chart mass and inverse, generator invariance, and
original-energy skew identity. It checks the reconstruction residual,
generator defect, and observed covariance using symmetric diagonal
dominance, and requires the covariance to commute with the reduced skew
generator. The two encoder rows and all three reconstruction rows have
fixed sizes.

Capture checks the original energy radius and keeps the exact coarse
projection and two field scalars. `replay` starts from those two values
on every call and returns signed estimates after each positive midpoint
step. For a prefix of elapsed time `t`, the Euclidean error of the three
components is at most `radius * (reconstruction_bound + t * defect_bound)`.
Use `coarse()` for the exact initial projection. Replaying an empty word
returns an empty vector. Replay uses at most 64 steps and the actual elapsed
duration determines the error budget. Checked exact arithmetic may refuse
a wide intermediate. The return values have signed 128-bit numerators and
positive 128-bit denominators.

## Admit a remesh step certificate

`ledger_step::verify` admits one remesh step in active coordinates. A `Step`
holds the Gram table `G` of the active fields, the Gram table `D` of their
target residuals, the read `h` of each residual, a positive weight `a`, a
nonnegative coefficient `c`, and a factor `L`, `d` with unit lower-triangular
`L`. Every table carries `i128` numerators over one `NonZeroU64`
denominator, and square tables are row-major. The dimension runs from 1 to
`MAX_DIMENSION`, which is 8. Zero denominators, a nonpositive weight and a
negative coefficient cannot be represented.

With `W = 2c D - a h hᵀ - G/a`, replay requires every pivot to be
nonnegative and every row of `E = W - L diag(d) Lᵀ` to satisfy
`E[i][i] >= Σ_{j≠i} |E[i][j]|`. Symmetric `G` and `D` make `E` symmetric.
A symmetric dominant `E` and `L diag(d) Lᵀ` with `d >= 0` are positive
semidefinite, so acceptance means that `W` is positive semidefinite. An
exact factorization is the case `E = 0`, and the dominance slack lets a
producer round `L` and `d` to small denominators. Only `verify` constructs
an `Admitted`, which keeps the checked step and its coefficient. The caller supplies the link
between the tables `G`, `D` and `h` and a particular mesh pair.

Replay checks the dimension first. Next come the lengths of `G`, `D`, `h`, `L` and `d`, the symmetry of `G` and then of `D`, the unit
pattern of `L`, the pivot signs, and the rows of `E`. Within a row an
overflow is reported before dominance, and a refuted row ends replay.
`Error` separates malformed input, refutation of the certificate, and
resource refusal. Replay clears denominators in signed 512-bit words without
allocating and refuses any intermediate of magnitude `2^512` or more. The
denominator multipliers take at most 448 bits, so an arithmetic refusal can
occur only while computing a row of `E`.

`src/replay/ledger_step.rs` admits the three nontrivial steps of the diamond
remesh word with coefficients `1247/10000`, `11/100` and `397/10000`, using
factors rounded to multiples of `2^-24`, and a constructed step of dimension
8. For a deterministic corpus of small constructed and perturbed steps, it checks
`a (h·u)² + uᵀGu/a <= 2c uᵀDu` at every point `u` of `{-2, ..., 2}^n` for
each admitted step. Run `cargo test --locked --lib replay::ledger_step::` for these
cases and the refutation and refusal controls. In a source checkout, the
Remesh step certificate replay section of `proofs/README.md` describes the
hand-written Lean model of the checker, its soundness theorem and the
Charon/Aeneas capture of `verify` and the accessors of `Admitted`. The
capture binds each `NonZeroU64` read to the projection of a `u64` value that
carries a proof that it is nonzero, after checking the pinned getter and the
inner niche layout. It reads `rust-src` from the pinned nightly sysroot to
check the transparent outer `NonZero` declaration. Its `verify_spec` shows
that the extracted `verify` returns the model's verdict on the decoded step,
error for error, and `verify_accessors` shows that the accessors of an
accepted result return the checked step, its coefficient and its dimension.
Its `pairCertificate_of_verify` keeps the span, Gram, residual and read
relations as hypotheses. With the pinned tools,
`max-proof-extract check ledger-step` recaptures `verify` from a source
checkout.
