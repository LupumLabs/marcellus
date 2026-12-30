# Side: design of the Lean formalisation of T1

T1: coplanar sites, two marked sites with nonpositive charges, every other site positive and
strictly on one side of the line through the marked sites. Then the equilibria with weights of
nonpositive sum at which the potential has a negative second derivative on the plane form a
subsingleton. This file plans the library files under `Offplane/Side/` that prove it, so that
they can be written in parallel. `DERIV.md` derives every formula; `README.md` lists the
numerical checks.

## 0. The result and the state of the design

Eighteen files are planned, all in `proofs/Max/Hypotheses/PolyMax/Offplane/Side/`. Seventeen
of them have an axiom stub in `Offplane/Side/Stub/` (definitions in full, statements as axioms,
141 axioms in all), each built by name. The eighteenth, `Count.lean`, is the last file of
the DAG. It is written and proved against the stubs, and it compiles with
`-DwarningAsError=true`. Its final statements, in the namespace
`Max.Hypotheses.PolyMax.Offplane.Side`:

```lean
theorem one_sided (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0)
    (other : ∃ j, j ≠ k ∧ j ≠ l) {c : ℝ × ℝ} (c1 : 0 ≤ c.1) (c2 : 0 ≤ c.2) :
    {x ∈ light p (charges q k l c) | ∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 →
      iteratedFDeriv ℝ 2 (potential (charges q k l c) p) x ![w, w] < 0}.Subsingleton

theorem crest_any (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) (hk : q k ≤ 0) (hl : q l ≤ 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0)
    (other : ∃ j, j ≠ k ∧ j ≠ l) :
    {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0}.Subsingleton
```

`one_sided` is `Chart.one_sided` without the hypothesis `support` (and without the redundant
`kl' : k ≠ l`). `crest_any` has the shape of `Offplane.three_crest_any`, and `crest_encard`
bounds the cardinality by 1. `#print axioms` of the three gives `propext`, `Classical.choice`,
`Quot.sound` and fourteen stub axioms: `baseKernel_pairing`, `cloud_nonneg`,
`crest_of_support`, `index_ne`, `place_level`, `potential_charges`, `ratio_pos`,
`swept_curve`, `swept_defect`, `swept_edge`, `tilt_surj`, `tipKernel_pairing`,
`wall_certificate`, `wall_curve`. So the stubs suffice, and the statements that the assembly
uses are these fourteen. The other stub statements serve the files in between.

How each stub statement was checked before any author starts:

* `Support`, `Place`, `Charge`, `Crest` (49 statements, 13 definitions): each stub statement
  was elaborated as an instance of the proved theorem of `Chart.lean`, and each definition
  against its source by `rfl` (`CheckChart.lean` in the external scratch directory
  `/Volumes/helio-clytie/scratch/max/tmp/max.Jh6YyWjE`: the body of `Chart.lean` followed by
  one `example : type_of% @Side.name := @Chart.name` per statement; no error).
* `Kernel`, `Loewner`, `Source` (33 statements, 10 definitions): the same against `Full.lean`
  (`CheckCore.lean`, same directory; no error).
* `Unit`: eight of its thirteen statements were proved against the stubs (section 4.8 gives
  the proofs). Of the other five, the two derivatives along a line and the two bounds were
  sampled, and `newton_pos` is immediate.
* `Wall`, `Certificate`, `Sweep/*`, `Cloud`: every identity and inequality that can be sampled
  was sampled by the Lean `Float` programs of this directory in a generic frame (‖p l - p k‖
  and ‖e‖ arbitrary, the sweep for points off the plane), and the final statements
  `certificate`, `link_form_nonneg`, `support` of `Count` were sampled end to end. `README.md`
  maps each statement to its check and lists the statements with no check (continuity,
  integrability, surjectivity).

## 1. Rules for the authors

* One author per file `Offplane/Side/<Name>.lean`, namespace
  `Max.Hypotheses.PolyMax.Offplane.Side` (`Max.Hypotheses.PolyMax.Offplane.Side.Sweep` for the
  four files of coordinate integrals, see 3). The file imports the stubs
  `Max.Hypotheses.PolyMax.Offplane.Side.Stub.<Dep>` of the files it depends on, never its own
  stub (a file and its stub declare the same names and cannot be imported together).
* The definitions are copied from the stub unchanged. The theorems are the axioms of the stub
  with `theorem` for `axiom`: same names, same binders in the same order, same statements.
  Section 4 lists them. More lemmas are welcome, private or with a docstring.
* If a statement turns out to be wrong or too weak, change the stub and this file first, and
  rebuild `Max.Hypotheses.PolyMax.Offplane.Side.Count`, which must keep compiling.
* A hypothesis that a proof does not reference is an error under `-DwarningAsError=true` (the
  linter of unused variables). The planned statements carry only hypotheses that the planned
  proofs use: for instance `balance_wall` and `tilt_surj` have no ‖v‖ = 1, `edge_continuous`
  has neither ‖v‖ = 1 nor the plane of the sites, `atoms_ratio` and `defect_wall` ask nothing
  of z'. Where a hypothesis only keeps a denominator from vanishing (`abs_push_le`,
  `abs_bend_le`, `poisson_continuous`, the `hh` of `quartic_integrableOn`), the planned proof
  uses it; if yours does not, follow the plan or drop the hypothesis in the stub, in this file
  and at the call sites first.
* Check a file with `cd proofs && lake env lean -DwarningAsError=true <file>`, build it with
  `lake build Max.Hypotheses.PolyMax.Offplane.Side.<Name>`. Never a bare `lake build`.
* Style of the library: a module docstring in prose; every docstring names every hypothesis of
  its statement in each sentence; lines of at most 100 characters; no em dash; no trailing
  space; one final newline; no `sorry`, no `axiom`; `set_option autoImplicit false`; specific
  Mathlib modules, never `import Mathlib` (the sources import all of Mathlib, so each port has
  to find its imports; the imports of the stub are the starting point).
* When the seventeen files compile against the stubs: in every file of `Offplane/Side/` replace
  `Offplane.Side.Stub.` by `Offplane.Side.` in the import lines, delete `Offplane/Side/Stub/`,
  build `Max.Hypotheses.PolyMax.Offplane.Side.Count` and print the axioms of `one_sided`,
  `crest_any`, `crest_encard`: only `propext`, `Classical.choice`, `Quot.sound` may remain.
  Then, in the gated slice that moves the result into the library, add the aggregator
  `Offplane/Side.lean`, the paragraph of `POLYMAX.md`, and update the scratch `README.md`
  files that call (GK) and T1 "Paper".

## 2. The files and the DAG

| File | Role | Source, difficulty | Statements | Lines | Imports (Side) |
| --- | --- | --- | --- | --- | --- |
| `Support` | Lemma A | port of Chart, easy | 3, 1 def | 130 | none |
| `Place` | coordinates, chart, Cramer | port of Chart, easy | 27, 9 defs | 470 | none |
| `Charge` | charge map, region, derivatives | port of Chart, easy | 16, 3 defs | 420 | Place |
| `Crest` | T1 from the support inequality | port of Chart, easy | 3 | 190 | Charge, Support |
| `Kernel` | kernels, master identity | port of Full, easy | 13, 7 defs | 230 | none |
| `Loewner` | positivity of four kernels | port of Full, easy | 16, 3 defs | 420 | Kernel |
| `Source` | Theorem A, pairings | port of Full, easy | 4 | 200 | Loewner |
| `Unit` | unit charge, sums over sites | new, easy | 13, 7 defs | 230 | Charge |
| `Wall` | wall, distances, Stewart, edges | new, medium | 14, 4 defs | 330 | Place |
| `Certificate` | one charge on the wall | new, medium | 5, 1 def | 330 | Unit, Wall, Source |
| `Sweep/Line` | integral on the half-line | new, medium | 4 | 280 | none |
| `Sweep/Mix` | double integral in s, t | new, hard | 1 | 280 | Sweep/Line |
| `Sweep/Gauss` | exponentials, Gaussians | new, medium | 6 | 260 | none |
| `Sweep/Plane` | sweep in coordinates | new, hard | 2 | 380 | Sweep/Gauss, Sweep/Mix |
| `Sweep/Point` | sweep of the potential | new, hard | 6, 1 def | 330 | Unit, Wall, Sweep/Plane |
| `Sweep/Push` | sweep of field and Hessian | new, hard | 4 | 330 | Sweep/Point |
| `Cloud` | sweep of the configuration | new, medium | 4, 1 def | 320 | Sweep/Push |
| `Count` | certificate, (GK), T1 | written | 7, 1 def | 231 | Certificate, Cloud, Crest |

Lines are estimates for the finished file with docstrings. No file is planned over 500 lines.

```
Support      : library only
Place        : library only
Charge       : Place
Crest        : Charge, Support
Kernel       : Mathlib only
Loewner      : Kernel
Source       : Loewner
Unit         : Charge
Wall         : Place
Certificate  : Unit, Wall, Source
Sweep/Line   : Mathlib only
Sweep/Mix    : Sweep/Line
Sweep/Gauss  : Mathlib only
Sweep/Plane  : Sweep/Gauss, Sweep/Mix
Sweep/Point  : Unit, Wall, Sweep/Plane
Sweep/Push   : Sweep/Point
Cloud        : Sweep/Push
Count        : Certificate, Cloud, Crest

layer 0: Support  Place  Kernel  Sweep/Line  Sweep/Gauss
layer 1: Charge  Wall  Loewner  Sweep/Mix
layer 2: Crest  Unit  Source  Sweep/Plane
layer 3: Certificate  Sweep/Point
layer 4: Sweep/Push
layer 5: Cloud
layer 6: Count
```

Against the stubs all seventeen files can be written at once. A file of layer n imports only
files of lower layers. The longest chain of real imports has seven files: Sweep/Line,
Sweep/Mix, Sweep/Plane, Sweep/Point, Sweep/Push, Cloud, Count.

Three groups meet only in `Count`: the port of `Chart.lean` (Support, Place, Charge, Crest),
the port of `Full.lean` with the wall (Kernel, Loewner, Source, Unit, Wall, Certificate), and
the sweep (Sweep/*, Cloud). The second and the third share `Place`, `Charge`, `Unit` and
`Wall`, which hold definitions and elementary facts.

## 3. Choices

* Scope of the sweep. `Sweep/Point` and `Sweep/Push` state the sweep for a point s of space
  strictly below the wall and a point x of space strictly above it, for the potential
  (`swept_newton`), the field (`swept_push`) and the second derivative (`swept_bend`) of a
  unit charge, along any direction. This costs nothing: the proof passes through coordinates
  of space anyway. They are two files, the transport of the coordinate integral to space and
  the two differentiations under the integral, so that neither comes near 600 lines and two
  authors can share the hardest part.
  `Cloud` packages the sweep of the whole configuration in the three statements the assembly
  needs (`swept_defect`, `swept_curve`, `swept_edge`), each with its integrability, so that
  `Count` has no measure theory beyond `integral_mono` and finite sums.
* Scope of the certificate. `Certificate.wall_certificate` is Theorem A at one point of the
  wall, in terms of `edge`, `ratio`, `defect`: the assembly multiplies it by the density and
  integrates.
* No inverse of the chart and no derivative in the chart. The charge map of a unit charge
  (`balance`) is defined by the rule of Cramer at the point, exactly as the library's
  `chargeAt`, and the Hessian in the chart is replaced by the second derivative in space of
  the balanced potential (`curve`). `DERIV.md` 3.3 explains why these are the gradient and the
  Hessian in the chart. So the derivative lemmas of `Wall32.lean` are not ported; only its
  algebra is reused (4.10).
* Route (a) for the sweep, Gaussian subordination, with m = t/s for the task's λ = s/(s + t)
  (`DERIV.md` 5.3). Everything is Tonelli for nonnegative functions, Gaussian and Gamma
  integrals of Mathlib, and one explicit antiderivative. Route (b) needs the semigroup law,
  which is the same computation.
* Sub-namespace `Side.Sweep` for `Sweep/Line`, `Sweep/Mix`, `Sweep/Gauss`, `Sweep/Plane`:
  their statements are integrals of real variables with no sites and no geometry, and names
  such as `kernel_integral` or `gauss_integral` mean nothing in `Side`. `Sweep/Point` and
  `Sweep/Push` are about sites and the wall and are in `Side`.
* The wall is parametrised like the plane: `wall σ` is `place` with v for e. The density
  `poisson` is with respect to dσ and contains the area factor ‖p l - p k‖ / 2.
* General lengths: ‖p l - p k‖ and ‖e‖ are arbitrary, as in `Chart.lean` (the paper
  normalises them to 2 and 1).
* Names. `newton`, `push`, `bend` are the potential, the field component and the second
  derivative of a unit charge; `gauge` the pair of inverse distances of a point of space;
  `balance` the charge map of a unit charge; `defect`, `curve` its defect and the second
  derivative of its balanced potential; `atoms`, `edge`, `ratio`, `tilt` the objects of
  Stewart; `poisson`, `cloud` the densities of the sweep; `link` the edge weights of the
  configuration.

## 4. The files

In each block below the code is the content of the planned file after its imports and module
docstring: the stub with `theorem` for `axiom`. Every `theorem` is followed by `:= by` and a
proof in the real file.

### 4.1 `Support.lean` (port)

Purpose: a map F from an open set K whose values pair with the derivative of a chart u to give
the derivative of P, and which satisfies the support inequality on K, is injective on K
(Lemma A), and its form for the pairing `dot` of ℝ × ℝ.

Imports: `Max.Hypotheses.PolyMax.Offplane.Three.Line`,
`Mathlib.Analysis.Calculus.FDeriv.Bilinear`, `Mathlib.Analysis.Calculus.LocalExtr.Basic`.

Source: `Scratch/Maxima/Bridge/Chart.lean` (the copy in the tree of `Chart.lean` of
`max.EqVEivMQ`), section `Support` (lines 111 to 163: `injOn_of_support_pairing`) and lines
345 to 379 (`dotB`, `dotB_apply`, `injOn_of_support`). Not ported: `concave_le_tangent`,
`strictConcave_lt_tangent`, `grad_injOn_of_strictConcave`, `injOn_of_support_inner`,
`mean_le_tangent`, `mean_eq_tangent`, `elevated_concave` (parts 1a and 1c of the source: the
route through concavity is not used).

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side

open Set Line

set_option autoImplicit false

section Pairing

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Lemma A for a pairing. Let K be an open set of a real normed space E, B a continuous
bilinear pairing of G and H that is nondegenerate on the right (a vector of H paired to zero
with every vector of G is zero), and P : E → ℝ, F : E → G, u : E → H maps with derivatives
P' x, F' x, u' x at each point x of K. Suppose u is injective on K; at each x of K the
critical relation P' x v = B (F x) (u' x v) holds for all v, and F' x is surjective; and the
support inequality P y - B (F x) (u y) ≤ P x - B (F x) (u x) holds for all x, y of K. Then
F is injective on K. -/
theorem injOn_of_support_pairing {K : Set E} (opn : IsOpen K) (B : G →L[ℝ] H →L[ℝ] ℝ)
    (nondeg : ∀ d : H, (∀ w : G, B w d = 0) → d = 0)
    {P : E → ℝ} {F : E → G} {u : E → H} {P' : E → (E →L[ℝ] ℝ)} {F' : E → (E →L[ℝ] G)}
    {u' : E → (E →L[ℝ] H)}
    (hP : ∀ x ∈ K, HasFDerivAt P (P' x) x) (hF : ∀ x ∈ K, HasFDerivAt F (F' x) x)
    (hu : ∀ x ∈ K, HasFDerivAt u (u' x) x) (inj : InjOn u K)
    (crit : ∀ x ∈ K, ∀ v, P' x v = B (F x) (u' x v))
    (surj : ∀ x ∈ K, Function.Surjective (F' x))
    (support : ∀ x ∈ K, ∀ y ∈ K, P y - B (F x) (u y) ≤ P x - B (F x) (u x)) :
    InjOn F K

end Pairing

/-- The product `Line.dot` as a continuous bilinear map. -/
noncomputable def dotB : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The value of `dotB` on c and w is `Line.dot c w`. -/
theorem dotB_apply (c w : ℝ × ℝ) : dotB c w = dot c w

/-- Lemma A in the plane of parameters. Let K be an open set of `ℝ × ℝ` and P : ℝ × ℝ → ℝ,
F, u : ℝ × ℝ → ℝ × ℝ maps with derivatives P' z, F' z, u' z at each point z of K. Suppose
u is injective on K; at each z of K the critical relation P' z w = dot (F z) (u' z w) holds
for all w, and F' z is surjective; and the support inequality
P z' - dot (F z) (u z') ≤ P z - dot (F z) (u z) holds for all z, z' of K. Then F is
injective on K. -/
theorem injOn_of_support {K : Set (ℝ × ℝ)} (opn : IsOpen K) {P : ℝ × ℝ → ℝ}
    {F u : ℝ × ℝ → ℝ × ℝ} {P' : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ)}
    {F' u' : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))}
    (hP : ∀ z ∈ K, HasFDerivAt P (P' z) z) (hF : ∀ z ∈ K, HasFDerivAt F (F' z) z)
    (hu : ∀ z ∈ K, HasFDerivAt u (u' z) z) (inj : Set.InjOn u K)
    (crit : ∀ z ∈ K, ∀ w, P' z w = dot (F z) (u' z w))
    (surj : ∀ z ∈ K, Function.Surjective (F' z))
    (support : ∀ z ∈ K, ∀ z' ∈ K, P z' - dot (F z) (u z') ≤ P z - dot (F z) (u z)) :
    Set.InjOn F K

end Max.Hypotheses.PolyMax.Offplane.Side
```

### 4.2 `Place.lean` (port)

Purpose: the charges with two replaced, the coordinates `place` of the plane, the chart, the
positive potential, the rule of Cramer, and the algebra of the plane.

Imports: `Max.Hypotheses.PolyMax.Offplane.Hessian`,
`Max.Hypotheses.PolyMax.Offplane.Three.Line`, and the Mathlib modules the proofs need.

Source: `Scratch/Maxima/Bridge/Chart.lean`, the definitions of lines 380 to 427 (without
`chargeAt`, `charge`, `region`), the section `Elementary facts` (446 to 655) and the section
`Linear algebra in the plane` (656 to 833). Changes:

* `upper` becomes `upperHalf`, `perp_zero` becomes `eq_zero_of_perp`, `indep` becomes
  `gram_indep`, `cramer` becomes `cramer_eq`.
* New: `index_ne (kl : p k ≠ p l) : k ≠ l` (`fun h => kl (h ▸ rfl)`).
* `charges_each` becomes public and `potential_charges` uses it in place of its local `each`
  (the reviewer's duplication).
* The lemmas about indices take `ne : k ≠ l` (it was called `kl`, the name of `p k ≠ p l`).
* Docstrings for `stepL_apply`, `place_eq`, `hasFDerivAt_place` (missing in the source).

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge Line
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e x : Space} {b : ℝ} {k l : Fin n}

/-- The charges q with the charge at site k replaced by -c.1 and that at site l by -c.2. -/
def charges (q : Fin n → ℝ) (k l : Fin n) (c : ℝ × ℝ) : Fin n → ℝ :=
  Function.update (Function.update q k (-c.1)) l (-c.2)

/-- The point of coordinates z: the midpoint of sites k and l, plus z.1 times half the
displacement from site k to site l, plus z.2 times e. Site k has coordinates (-1, 0) and
site l has coordinates (1, 0). -/
def place (p : Fin n → Space) (k l : Fin n) (e : Space) (z : ℝ × ℝ) : Space :=
  (1 / 2 : ℝ) • (p k + p l) + (z.1 / 2) • (p l - p k) + z.2 • e

/-- The vector of `place` for a direction w of the coordinates. -/
def step (p : Fin n → Space) (k l : Fin n) (e : Space) (w : ℝ × ℝ) : Space :=
  (w.1 / 2) • (p l - p k) + w.2 • e

/-- The linear part of `place`. -/
def stepL (p : Fin n → Space) (k l : Fin n) (e : Space) : (ℝ × ℝ) →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((1 / 2 : ℝ) • (p l - p k)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e

/-- The open upper half-plane of the coordinates. -/
def upperHalf : Set (ℝ × ℝ) :=
  {z | 0 < z.2}

/-- The chart u: the inverse distances of the point of coordinates z from sites k and l. -/
def chart (p : Fin n → Space) (k l : Fin n) (e : Space) (z : ℝ × ℝ) : ℝ × ℝ :=
  (1 / dist (place p k l e z) (p k), 1 / dist (place p k l e z) (p l))

/-- The positive potential P: the potential of the charges with zero at sites k and l, at
the point of coordinates z. -/
def pot (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (e : Space) (z : ℝ × ℝ) : ℝ :=
  potential (charges q k l 0) p (place p k l e z)

/-- The first coefficient of G in the basis A, B, by the rule of Cramer for the Gram
matrix. -/
def cramerA (G A B : Space) : ℝ :=
  (⟪G, A⟫ * ‖B‖ ^ 2 - ⟪G, B⟫ * ⟪A, B⟫) / (‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2)

/-- The second coefficient of G in the basis A, B, by the rule of Cramer for the Gram
matrix. -/
def cramerB (G A B : Space) : ℝ :=
  (⟪G, B⟫ * ‖A‖ ^ 2 - ⟪G, A⟫ * ⟪A, B⟫) / (‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2)

/-! ## Elementary facts -/

/-- Distinct sites k and l have distinct indices. -/
theorem index_ne (kl : p k ≠ p l) : k ≠ l

/-- The linear part of `place` takes the direction w to `step w`. -/
theorem stepL_apply (w : ℝ × ℝ) : stepL p k l e w = step p k l e w

/-- The point of coordinates z is the midpoint of sites k and l plus the linear part of
`place` at z. -/
theorem place_eq (z : ℝ × ℝ) :
    place p k l e z = (1 / 2 : ℝ) • (p k + p l) + stepL p k l e z

/-- The point of the coordinates has the derivative `stepL` at every z. -/
theorem hasFDerivAt_place (z : ℝ × ℝ) : HasFDerivAt (place p k l e) (stepL p k l e) z

/-- The point of coordinates z minus site k. -/
theorem place_sub_left (z : ℝ × ℝ) :
    place p k l e z - p k = ((z.1 + 1) / 2) • (p l - p k) + z.2 • e

/-- The point of coordinates z minus site l. -/
theorem place_sub_right (z : ℝ × ℝ) :
    place p k l e z - p l = ((z.1 - 1) / 2) • (p l - p k) + z.2 • e

/-- The inner product of two combinations of p l - p k and e, for e orthogonal to
p l - p k. -/
theorem inner_combo (perp : ⟪e, p l - p k⟫ = 0) (α β α' β' : ℝ) :
    ⟪α • (p l - p k) + β • e, α' • (p l - p k) + β' • e⟫ =
      α * α' * ‖p l - p k‖ ^ 2 + β * β' * ‖e‖ ^ 2

/-- The squared norm of α (p l - p k) + β e, for e orthogonal to p l - p k. -/
theorem norm_combo_sq (perp : ⟪e, p l - p k⟫ = 0) (α β : ℝ) :
    ‖α • (p l - p k) + β • e‖ ^ 2 = α ^ 2 * ‖p l - p k‖ ^ 2 + β ^ 2 * ‖e‖ ^ 2

/-- With every site in the plane ⟪v, ·⟫ = b and e orthogonal to v, the point of every
coordinates is in the plane. -/
theorem place_level (level : ∀ j, ⟪v, p j⟫ = b) (hve : ⟪v, e⟫ = 0) (z : ℝ × ℝ) :
    ⟪v, place p k l e z⟫ = b

/-- For e orthogonal to p l - p k, the inner product of e with the point of coordinates z
minus site k is z.2 ‖e‖². -/
theorem place_side (perp : ⟪e, p l - p k⟫ = 0) (z : ℝ × ℝ) :
    ⟪e, place p k l e z - p k⟫ = z.2 * ‖e‖ ^ 2

/-- For e nonzero and orthogonal to p l - p k, the point of coordinates z of the upper
half-plane is neither site k nor site l. -/
theorem place_ne_marked (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) : place p k l e z ≠ p k ∧ place p k l e z ≠ p l

/-- For distinct sites k and l and e nonzero and orthogonal to p l - p k, the chart is
injective on the upper half-plane: two circles about sites k and l meet in at most one
point on each side of the line through them. -/
theorem chart_injOn (kl : p k ≠ p l) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) :
    Set.InjOn (chart p k l e) upperHalf

/-- For distinct indices k and l, the charge at site j with -c.1 at site k and -c.2 at site l
is the charge with zero at both, minus c.1 if j is k, minus c.2 if j is l. -/
theorem charges_each (ne : k ≠ l) (c : ℝ × ℝ) (j : Fin n) :
    charges q k l c j = charges q k l 0 j - (if j = k then c.1 else 0) -
      (if j = l then c.2 else 0)

/-- The charge at site k is -c.1, for distinct indices k and l. -/
theorem charges_left (ne : k ≠ l) (c : ℝ × ℝ) : charges q k l c k = -c.1

/-- The charge at site l is -c.2. -/
theorem charges_right (c : ℝ × ℝ) : charges q k l c l = -c.2

/-- The charge at a site j other than k and l is unchanged. -/
theorem charges_other {j : Fin n} (jk : j ≠ k) (jl : j ≠ l) (c : ℝ × ℝ) :
    charges q k l c j = q j

/-- For distinct indices k and l, the potential of the charges with -c.1 at site k and -c.2
at site l is the positive potential minus c.1 over the distance to site k and c.2 over the
distance to site l. -/
theorem potential_charges (ne : k ≠ l) (c : ℝ × ℝ) (x : Space) :
    potential (charges q k l c) p x =
      potential (charges q k l 0) p x - c.1 / dist x (p k) - c.2 / dist x (p l)

/-- For distinct indices k and l, the field of the charges with -c.1 at site k and -c.2 at
site l is the field of the charges with zero there, minus c.1 / r_k³ times x - p k and
c.2 / r_l³ times x - p l. -/
theorem field_charges (ne : k ≠ l) (c : ℝ × ℝ) (x : Space) :
    field p (charges q k l c) x = field p (charges q k l 0) x -
      (c.1 / dist x (p k) ^ 3) • (x - p k) - (c.2 / dist x (p l) ^ 3) • (x - p l)

/-- With all sites in the plane ⟪v, ·⟫ = b, the field at a point x of the plane is orthogonal
to v. -/
theorem field_perp {q' : Fin n → ℝ} (level : ∀ j, ⟪v, p j⟫ = b) (on : ⟪v, x⟫ = b) :
    ⟪v, field p q' x⟫ = 0

/-- The vector `step w` is orthogonal to v, for e orthogonal to v and the sites in the
plane ⟪v, ·⟫ = b. -/
theorem step_perp (level : ∀ j, ⟪v, p j⟫ = b) (hve : ⟪v, e⟫ = 0) (w : ℝ × ℝ) :
    ⟪v, step p k l e w⟫ = 0

/-- The vector `step w` is zero only for w zero, for distinct sites k, l and e nonzero and
orthogonal to p l - p k. -/
theorem step_ne_zero (kl : p k ≠ p l) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    {w : ℝ × ℝ} (hw : w ≠ 0) : step p k l e w ≠ 0

/-! ## Linear algebra in the plane -/

/-- In the plane orthogonal to a unit vector v, a vector R orthogonal to two vectors A, B of
nonzero Gram determinant is zero. -/
theorem eq_zero_of_perp (hv : ‖v‖ = 1) {R A B : Space} (vR : ⟪v, R⟫ = 0) (vA : ⟪v, A⟫ = 0)
    (vB : ⟪v, B⟫ = 0) (RA : ⟪R, A⟫ = 0) (RB : ⟪R, B⟫ = 0)
    (gram : ‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2 ≠ 0) : R = 0

/-- Two vectors A, B of nonzero Gram determinant are linearly independent: a combination
a A + c B that vanishes has a = 0 and c = 0. -/
theorem gram_indep {A B : Space} (gram : ‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2 ≠ 0) {a c : ℝ}
    (h : a • A + c • B = 0) : a = 0 ∧ c = 0

/-- A vector G of the plane orthogonal to the unit vector v, with A and B in that plane of
nonzero Gram determinant, is `cramerA G A B` times A plus `cramerB G A B` times B. -/
theorem cramer_eq (hv : ‖v‖ = 1) {G A B : Space} (vG : ⟪v, G⟫ = 0) (vA : ⟪v, A⟫ = 0)
    (vB : ⟪v, B⟫ = 0) (gram : ‖A‖ ^ 2 * ‖B‖ ^ 2 - ⟪A, B⟫ ^ 2 ≠ 0) :
    G = cramerA G A B • A + cramerB G A B • B

/-- The Gram determinant of the displacements of the point of z from sites k and l is
z.2² ‖p l - p k‖² ‖e‖², for e orthogonal to p l - p k. -/
theorem gram_place (perp : ⟪e, p l - p k⟫ = 0) (z : ℝ × ℝ) :
    ‖place p k l e z - p k‖ ^ 2 * ‖place p k l e z - p l‖ ^ 2 -
        ⟪place p k l e z - p k, place p k l e z - p l⟫ ^ 2 =
      z.2 ^ 2 * ‖p l - p k‖ ^ 2 * ‖e‖ ^ 2

/-- The Gram determinant at the point of coordinates z of the upper half-plane is positive,
for distinct sites k, l and e nonzero and orthogonal to p l - p k. -/
theorem gram_pos (kl : p k ≠ p l) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) :
    0 < ‖place p k l e z - p k‖ ^ 2 * ‖place p k l e z - p l‖ ^ 2 -
        ⟪place p k l e z - p k, place p k l e z - p l⟫ ^ 2

/-- For a unit vector v, distinct sites k, l and e nonzero and orthogonal to v and to
p l - p k, every point x of the plane ⟪v, ·⟫ = b of the sites is the point of some
coordinates. -/
theorem place_surj (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) (on : ⟪v, x⟫ = b) :
    ∃ z, place p k l e z = x

end
end Max.Hypotheses.PolyMax.Offplane.Side
```

### 4.3 `Charge.lean` (port)

Purpose: the charge map, the region, the equivalences "equilibrium iff charge map" and "crest
iff region", and the derivatives: the critical relation and J^T DF = H.

Imports: `Max.Hypotheses.PolyMax.Offplane.Side.Place` and the Mathlib modules the proofs need.

Source: `Scratch/Maxima/Bridge/Chart.lean`, the definitions `chargeAt`, `charge`, `region`
(429 to 445), the section `(i) equilibria and (ii) crests` (834 to 903) and the section
`Derivatives` (904 to 1167). Changes:

* `differentiableAt` becomes `maps_differentiableAt`.
* The redundant `kl' : k ≠ l` is dropped from `equilibrium_iff`, `crest_iff_region`,
  `hessian_eq`, `fderiv_charge_injective`: use `index_ne kl` in the proofs.
* The redundant `away` is dropped from `crest_iff_region`: it is `(mem_iff.mp eq).1`.
* A docstring for `chargeAt_differentiableAt`.

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge Line Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e x : Space} {b : ℝ} {k l : Fin n}

/-- The charge map at a point x of space. With A = x - p k, B = x - p l and G the field of
the charges with zero at sites k and l, the coefficients of G in the basis A, B by the rule
of Cramer, multiplied by the cubed distances from x to sites k and l. -/
def chargeAt (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (x : Space) : ℝ × ℝ :=
  (cramerA (field p (charges q k l 0) x) (x - p k) (x - p l) * dist x (p k) ^ 3,
    cramerB (field p (charges q k l 0) x) (x - p k) (x - p l) * dist x (p l) ^ 3)

/-- The charge map F of the coordinates: `chargeAt` at the point of coordinates z. -/
def charge (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (e : Space) (z : ℝ × ℝ) :
    ℝ × ℝ :=
  chargeAt p q k l (place p k l e z)

/-- The region K: the coordinates z of the upper half-plane whose point is no site and at
which, for the charges `charge z` at sites k and l, the weights have negative sum and the
fold is positive. -/
def region (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (e : Space) : Set (ℝ × ℝ) :=
  {z | 0 < z.2 ∧ (∀ j, place p k l e z ≠ p j) ∧
    ∑ j, weight p (charges q k l (charge p q k l e z)) (place p k l e z) j < 0 ∧
      0 < fold p (charges q k l (charge p q k l e z)) (place p k l e z)}

/-! ## Equilibria and crests -/

/-- For a unit vector v, distinct sites k, l in the plane ⟪v, ·⟫ = b of all the sites, and e
nonzero and orthogonal to v and to p l - p k, let z be coordinates of the upper half-plane
whose point is no site. That point is an equilibrium of the charges with -c.1 at site k and
-c.2 at site l exactly when the charge map at z is c. -/
theorem equilibrium_iff (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    {z : ℝ × ℝ} (hz : z ∈ upperHalf) (away : ∀ j, place p k l e z ≠ p j) (c : ℝ × ℝ) :
    place p k l e z ∈ equilibria (charges q k l c) p ↔ charge p q k l e z = c

/-- For a unit vector v, distinct sites k, l in the plane ⟪v, ·⟫ = b of all the sites, and e
nonzero and orthogonal to v and to p l - p k, let z be coordinates of the upper half-plane
whose point is an equilibrium of the charges with -c.1 at site k and -c.2 at site l. The
second derivative of their potential is negative on every nonzero vector orthogonal to v
exactly when z is in the region. -/
theorem crest_iff_region (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) {c : ℝ × ℝ}
    (eq : place p k l e z ∈ equilibria (charges q k l c) p) :
    (∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 →
      iteratedFDeriv ℝ 2 (potential (charges q k l c) p) (place p k l e z) ![w, w] < 0) ↔
        z ∈ region p q k l e

/-! ## Derivatives -/

/-- The potential of fixed charges is twice continuously differentiable at a point x that is
not a site. -/
theorem potential_contDiffAt {q' : Fin n → ℝ} (away : ∀ j, x ≠ p j) :
    ContDiffAt ℝ 2 (potential q' p) x

/-- The charge map of space is differentiable at a point x that is no site and at which the
displacements from sites k and l have nonzero Gram determinant. -/
theorem chargeAt_differentiableAt (away : ∀ j, x ≠ p j)
    (gram : ‖x - p k‖ ^ 2 * ‖x - p l‖ ^ 2 - ⟪x - p k, x - p l⟫ ^ 2 ≠ 0) :
    DifferentiableAt ℝ (chargeAt p q k l) x

/-- The inverse distance to a point a has, at a point y other than a, the derivative minus
the inner product with (y - a) / |y - a|³. -/
theorem inv_hasFDerivAt {a y : Space} (h : y ≠ a) :
    HasFDerivAt (fun t => 1 / dist t a) (-innerSL ℝ ((1 / dist y a ^ 3) • (y - a))) y

/-- The positive potential has, at coordinates z whose point is no site, the derivative minus
the inner product of the field of the positive charges with `step`. -/
theorem pot_hasFDerivAt {z : ℝ × ℝ} (away : ∀ j, place p k l e z ≠ p j) :
    HasFDerivAt (pot p q k l e)
      ((-innerSL ℝ (field p (charges q k l 0) (place p k l e z))).comp (stepL p k l e)) z

/-- The chart has, at coordinates z whose point is neither site k nor site l, the derivative
whose components are minus the inner products of (x - p k) / r_k³ and (x - p l) / r_l³ with
`step`. -/
theorem chart_hasFDerivAt {z : ℝ × ℝ} (hk : place p k l e z ≠ p k)
    (hl : place p k l e z ≠ p l) :
    HasFDerivAt (chart p k l e)
      (((-innerSL ℝ ((1 / dist (place p k l e z) (p k) ^ 3) •
          (place p k l e z - p k))).comp (stepL p k l e)).prod
        ((-innerSL ℝ ((1 / dist (place p k l e z) (p l) ^ 3) •
          (place p k l e z - p l))).comp (stepL p k l e))) z

/-- The point of the coordinates is a twice continuously differentiable function of them. -/
theorem place_contDiff : ContDiff ℝ 2 (place p k l e)

/-- The chart is twice continuously differentiable at coordinates z whose point is neither
site k nor site l. -/
theorem chart_contDiffAt {z : ℝ × ℝ} (hk : place p k l e z ≠ p k)
    (hl : place p k l e z ≠ p l) : ContDiffAt ℝ 2 (chart p k l e) z

/-- For distinct sites k, l and e nonzero and orthogonal to p l - p k, the positive
potential, the chart and the charge map are differentiable at the coordinates z of the upper
half-plane whose point is no site. -/
theorem maps_differentiableAt (kl : p k ≠ p l) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    {z : ℝ × ℝ} (hz : z ∈ upperHalf) (away : ∀ j, place p k l e z ≠ p j) :
    DifferentiableAt ℝ (pot p q k l e) z ∧ DifferentiableAt ℝ (chart p k l e) z ∧
      DifferentiableAt ℝ (charge p q k l e) z

/-- The critical relation. For a unit vector v, distinct sites k, l in the plane ⟪v, ·⟫ = b
of all the sites, e nonzero and orthogonal to v and to p l - p k, and coordinates z of the
upper half-plane whose point is no site, the derivative of the positive potential along w is
the product of the charge map with the derivative of the chart along w. -/
theorem pot_fderiv (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) (away : ∀ j, place p k l e z ≠ p j) (w : ℝ × ℝ) :
    fderiv ℝ (pot p q k l e) z w =
      dot (charge p q k l e z) (fderiv ℝ (chart p k l e) z w)

/-- The derivative identity J^T DF = H. For a unit vector v, distinct sites k, l in the plane
⟪v, ·⟫ = b of all the sites, e nonzero and orthogonal to v and to p l - p k, and coordinates
z of the upper half-plane whose point is no site, the second derivative along the
coordinates, at z, of the potential of the charges `charge z` on the directions w and w' is
the product of the derivative of the charge map along w with the derivative of the chart
along w'. -/
theorem hessian_eq (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    {z : ℝ × ℝ} (hz : z ∈ upperHalf) (away : ∀ j, place p k l e z ≠ p j) (w w' : ℝ × ℝ) :
    iteratedFDeriv ℝ 2
        (fun y => potential (charges q k l (charge p q k l e z)) p (place p k l e y)) z
          ![w, w'] =
      dot (fderiv ℝ (charge p q k l e) z w) (fderiv ℝ (chart p k l e) z w')

/-- The second derivative along the coordinates of a function f of space that is twice
continuously differentiable at the point of z is its second derivative at that point along
the vectors `step` of the directions. -/
theorem hessian_place (f : Space → ℝ) (z w w' : ℝ × ℝ)
    (hf : ContDiffAt ℝ 2 f (place p k l e z)) :
    iteratedFDeriv ℝ 2 (fun y => f (place p k l e y)) z ![w, w'] =
      iteratedFDeriv ℝ 2 f (place p k l e z) ![step p k l e w, step p k l e w']

/-- For a unit vector v, distinct sites k, l in the plane ⟪v, ·⟫ = b of all the sites and e
nonzero and orthogonal to v and to p l - p k, the derivative of the charge map is injective
at every z of the region. -/
theorem fderiv_charge_injective (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ region p q k l e) : Function.Injective (fderiv ℝ (charge p q k l e) z)

/-- The charge at a fixed site j is a continuous function of the pair c of marked charges. -/
theorem charges_continuous (j : Fin n) : Continuous fun c : ℝ × ℝ => charges q k l c j

/-- For distinct sites k, l and e nonzero and orthogonal to p l - p k, the region is
open. -/
theorem region_open (kl : p k ≠ p l) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) :
    IsOpen (region p q k l e)

end
end Max.Hypotheses.PolyMax.Offplane.Side
```

### 4.4 `Crest.lean` (port)

Purpose: under the support inequality on the region the charge map is injective there, so the
crests form a subsingleton; with `Twin.Count.apart_side` every light point is on the side of e.

Imports: `Max.Hypotheses.PolyMax.Offplane.Side.Charge`,
`Max.Hypotheses.PolyMax.Offplane.Side.Support`,
`Max.Hypotheses.PolyMax.Offplane.Twin.Count.Scale`.

Source: `Scratch/Maxima/Bridge/Chart.lean`, section `(iv)` (1168 to 1313): `charge_injOn`,
`crest_subsingleton`, `one_sided`. Changes: `one_sided` becomes `crest_of_support` (the name
`one_sided` goes to the unconditional theorem of `Count`); `kl'` is dropped from the three.
Not ported: `support_of_concave`.

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge Lone Line
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e x : Space} {b : ℝ} {k l : Fin n}

/-- Lemma A for the charge map. For a unit vector v, distinct sites k, l in the plane
⟪v, ·⟫ = b of all the sites and e nonzero and orthogonal to v and to p l - p k, suppose the
support inequality on the region: for z, z' in the region, the potential of the charges
`charge z` is at the point of z' at most its value at the point of z. Then the charge map is
injective on the region. -/
theorem charge_injOn (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (support : ∀ z ∈ region p q k l e, ∀ z' ∈ region p q k l e,
      potential (charges q k l (charge p q k l e z)) p (place p k l e z') ≤
        potential (charges q k l (charge p q k l e z)) p (place p k l e z)) :
    Set.InjOn (charge p q k l e) (region p q k l e)

/-- For a unit vector v, distinct sites k, l in the plane ⟪v, ·⟫ = b of all the sites and e
nonzero and orthogonal to v and to p l - p k, suppose the support inequality on the region:
for z, z' in the region, the potential of the charges `charge z` is at the point of z' at
most its value at the point of z. Then for every pair c at most one equilibrium of the
charges with -c.1 at site k and -c.2 at site l, with weights of nonpositive sum, in the
plane ⟪v, ·⟫ = b and strictly on the side of e of the line through sites k and l, has
second derivative of the potential negative on every nonzero vector orthogonal to v. -/
theorem crest_subsingleton (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (support : ∀ z ∈ region p q k l e, ∀ z' ∈ region p q k l e,
      potential (charges q k l (charge p q k l e z)) p (place p k l e z') ≤
        potential (charges q k l (charge p q k l e z)) p (place p k l e z))
    (c : ℝ × ℝ) :
    {x ∈ light p (charges q k l c) | ⟪v, x⟫ = b ∧ 0 < ⟪e, x - p k⟫ ∧
      ∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 →
        iteratedFDeriv ℝ 2 (potential (charges q k l c) p) x ![w, w] < 0}.Subsingleton

/-- One-sided configurations, given the support inequality. Let v be a unit vector, the sites
lie in the plane ⟪v, ·⟫ = b, sites k and l be distinct, e be nonzero and orthogonal to v and
to p l - p k, every other site carry a positive charge and lie strictly on the side of -e
of the line through sites k and l, and some other site exist. Suppose the support inequality
on the region: for z, z' in the region, the potential of the charges `charge z` is at the
point of z' at most its value at the point of z. Then for every pair c of nonnegative
numbers at most one equilibrium of the charges with -c.1 at site k and -c.2 at site l has
weights of nonpositive sum and second derivative of the potential negative on every nonzero
vector orthogonal to v. -/
theorem crest_of_support (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0)
    (other : ∃ j, j ≠ k ∧ j ≠ l)
    (support : ∀ z ∈ region p q k l e, ∀ z' ∈ region p q k l e,
      potential (charges q k l (charge p q k l e z)) p (place p k l e z') ≤
        potential (charges q k l (charge p q k l e z)) p (place p k l e z))
    {c : ℝ × ℝ} (c1 : 0 ≤ c.1) (c2 : 0 ≤ c.2) :
    {x ∈ light p (charges q k l c) | ∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 →
      iteratedFDeriv ℝ 2 (potential (charges q k l c) p) x ![w, w] < 0}.Subsingleton

end
end Max.Hypotheses.PolyMax.Offplane.Side
```

### 4.5 `Kernel.lean` (port)

Purpose: the polynomials and the two kernels of the certificate of one source, the identity
that writes the defect as four quadratic forms, and its nonnegativity given the positivity of
four kernels.

Imports: `Mathlib.Algebra.BigOperators.Field`,
`Mathlib.Algebra.Order.BigOperators.Ring.Finset`, `Mathlib.Data.Real.Basic`,
`Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.Ring`, and
`Mathlib.Tactic.LinearCombination` if the proofs use it.

Source: `Scratch/Maxima/Support/Core.lean` (the copy in the tree of `lean/Full.lean` of
`max.XqJaaw2x`, namespace `GKCore` there), lines 34 to 169. Renames: `h2`, `h3`, `S5`, `S33`
become `hom2`, `hom3`, `hom4`, `numer`; `A1`, `A2` become `baseKernel`, `tipKernel`;
`S5_pos`, `S5_mul_sub`, `h3_mul_sub`, `h2_mul_sub` become `hom4_pos`, `hom4_mul_sub`,
`hom3_mul_sub`, `hom2_mul_sub`; `core_identity` becomes `numer_identity`; `A1_nonneg`,
`A2_nonneg`, `A1_eq`, `A2_eq` become `baseKernel_nonneg`, `tipKernel_nonneg`,
`baseKernel_eq`, `tipKernel_eq`; `kernelA_inv`, `kernelG_inv` become `hom3_inv`,
`square_inv`; `LoewnerPSD` with fields `k0`, `k1`, `k2`, `k3` becomes `Loewner` with fields
`one`, `two`, `three`, `four`. `master_identity`, `master_nonneg` keep their names. Not
ported: `pairing_nonneg`.

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side

set_option autoImplicit false

/-- t² + t s + s², the quotient of t³ - s³ by t - s. -/
def hom2 (t s : ℝ) : ℝ :=
  t ^ 2 + t * s + s ^ 2

/-- t³ + t² s + t s² + s³, the quotient of t⁴ - s⁴ by t - s. -/
def hom3 (t s : ℝ) : ℝ :=
  t ^ 3 + t ^ 2 * s + t * s ^ 2 + s ^ 3

/-- t⁴ + t³ s + t² s² + t s³ + s⁴, the quotient of t⁵ - s⁵ by t - s. -/
def hom4 (t s : ℝ) : ℝ :=
  t ^ 4 + t ^ 3 * s + t ^ 2 * s ^ 2 + t * s ^ 3 + s ^ 4

/-- The numerator of the kernel of the defect of one source: a polynomial in the nodes t, s
and in u. -/
def numer (t s u : ℝ) : ℝ :=
  t ^ 3 * s ^ 3 + u * (t ^ 2 * s ^ 2 * (t + s)) + u ^ 2 * (t * s * hom2 t s) + u ^ 3 * hom3 t s

/-- The kernel paired with the edge weights at the base point, as a function of two ratios
x and y. -/
noncomputable def baseKernel (x y : ℝ) : ℝ :=
  (x - y) ^ 2 * (x + y) * (2 * x ^ 2 + x * y + 2 * y ^ 2) / (2 * hom4 x y)

/-- The kernel paired with the edge weights at the tip, as a function of two ratios x and
y. -/
noncomputable def tipKernel (x y : ℝ) : ℝ :=
  (x - y) ^ 2 * (x ^ 2 + 3 * x * y + y ^ 2) / (2 * hom4 x y)

/-- For positive t and s, `hom4 t s` is positive. -/
theorem hom4_pos {t s : ℝ} (ht : 0 < t) (hs : 0 < s) : 0 < hom4 t s

/-- `hom4 t s` times t - s is t⁵ - s⁵. -/
theorem hom4_mul_sub (t s : ℝ) : hom4 t s * (t - s) = t ^ 5 - s ^ 5

/-- `hom3 t s` times t - s is t⁴ - s⁴. -/
theorem hom3_mul_sub (t s : ℝ) : hom3 t s * (t - s) = t ^ 4 - s ^ 4

/-- `hom2 t s` times t - s is t³ - s³. -/
theorem hom2_mul_sub (t s : ℝ) : hom2 t s * (t - s) = t ^ 3 - s ^ 3

/-- The identity behind the certificate, for all real t, s and u:
u⁵ hom3 - u⁴ hom4 + t⁴ s⁴ = (t - u) (s - u) numer. -/
theorem numer_identity (t s u : ℝ) :
    u ^ 5 * hom3 t s - u ^ 4 * hom4 t s + t ^ 4 * s ^ 4 = (t - u) * (s - u) * numer t s u

/-- For positive x and y the kernel of the base point is nonnegative. -/
theorem baseKernel_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ baseKernel x y

/-- For positive x and y the kernel of the tip is nonnegative. -/
theorem tipKernel_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ tipKernel x y

/-- For positive x and y the kernel of the base point is x + y minus twice
(5/4) x y hom3 / hom4. -/
theorem baseKernel_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    baseKernel x y = x + y - 2 * ((5 / 4) * (x * y * hom3 x y) / hom4 x y)

/-- For positive x and y the kernel of the tip is 1/4 + 1/4 minus twice
(5/4) x² y² / hom4. -/
theorem tipKernel_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    tipKernel x y = 1 / 4 + 1 / 4 - 2 * ((5 / 4) * (x ^ 2 * y ^ 2) / hom4 x y)

/-- For positive x and y, x y hom3 / hom4 at x, y is hom3 / hom4 at the inverses. -/
theorem hom3_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * y * hom3 x y / hom4 x y = hom3 x⁻¹ y⁻¹ / hom4 x⁻¹ y⁻¹

/-- For positive x and y, x² y² / hom4 at x, y is the same expression at the inverses. -/
theorem square_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ 2 * y ^ 2 / hom4 x y = x⁻¹ ^ 2 * y⁻¹ ^ 2 / hom4 x⁻¹ y⁻¹

variable {ι : Type*} [Fintype ι]

/-- The defect of one source as a quadratic form. For positive nodes t i, real weights c i
and a real τ, τ⁵ times the form of hom3 / hom4 in c, minus τ⁴ times the squared sum of c,
plus the form of t⁴ t⁴ / hom4 in c, is the form of numer / hom4 in the vector
c i (t i - τ). -/
theorem master_identity (t c : ι → ℝ) (τ : ℝ) (ht : ∀ i, 0 < t i) :
    τ ^ 5 * (∑ i, ∑ j, c i * c j * (hom3 (t i) (t j) / hom4 (t i) (t j))) -
        τ ^ 4 * (∑ i, c i) ^ 2 +
        ∑ i, ∑ j, c i * c j * (t i ^ 4 * t j ^ 4 / hom4 (t i) (t j)) =
      ∑ i, ∑ j, (c i * (t i - τ)) * (c j * (t j - τ)) *
        (numer (t i) (t j) τ / hom4 (t i) (t j))

/-- The four kernels 1 / hom4, (t + s) / hom4, hom2 / hom4 and hom3 / hom4 are positive
semidefinite on the nodes t. -/
structure Loewner (t : ι → ℝ) : Prop where
  /-- The kernel 1 / hom4 is positive semidefinite on the nodes. -/
  one : ∀ v : ι → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * (1 / hom4 (t i) (t j))
  /-- The kernel (t + s) / hom4 is positive semidefinite on the nodes. -/
  two : ∀ v : ι → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * ((t i + t j) / hom4 (t i) (t j))
  /-- The kernel hom2 / hom4 is positive semidefinite on the nodes. -/
  three : ∀ v : ι → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * (hom2 (t i) (t j) / hom4 (t i) (t j))
  /-- The kernel hom3 / hom4 is positive semidefinite on the nodes. -/
  four : ∀ v : ι → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * (hom3 (t i) (t j) / hom4 (t i) (t j))

/-- For positive nodes t i on which the four kernels are positive semidefinite, real weights
c i of any sign and τ ≥ 0: τ⁵ times the form of hom3 / hom4 in c, minus τ⁴ times the squared
sum of c, plus the form of t⁴ t⁴ / hom4 in c, is nonnegative. -/
theorem master_nonneg (t c : ι → ℝ) (τ : ℝ) (ht : ∀ i, 0 < t i) (hτ : 0 ≤ τ)
    (hL : Loewner t) :
    0 ≤ τ ^ 5 * (∑ i, ∑ j, c i * c j * (hom3 (t i) (t j) / hom4 (t i) (t j))) -
        τ ^ 4 * (∑ i, c i) ^ 2 +
        ∑ i, ∑ j, c i * c j * (t i ^ 4 * t j ^ 4 / hom4 (t i) (t j))

end Max.Hypotheses.PolyMax.Offplane.Side
```

### 4.6 `Loewner.lean` (port)

Purpose: the divided differences of x ↦ x ^ p for 0 < p < 1 are positive semidefinite, by the
integral of Mathlib for x ^ p; hence the four kernels, the master inequality, and the pairing
of a divided difference with a nonnegative graph form.

Imports: `Max.Hypotheses.PolyMax.Offplane.Side.Kernel`,
`Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation`,
`Mathlib.Analysis.SpecialFunctions.Pow.Deriv`, `Mathlib.Tactic.LinearCombination` (the
imports of the source in the tree).

Source: `Scratch/Maxima/Support/Core.lean`, lines 180 to 426 and 507 to 575. Renames:
`gramIntegrand`, `cst`, `gram` become `dividedIntegrand`, `powerConst`, `divided`; `cst_pos`,
`gramIntegrand_nonneg`, `integrableOn_gramIntegrand`, `gram_mul_sub`, `gram_psd`,
`gram_le_gram`, `gram_self`, `gram_eq_div`, `gram_k3`, `gram_k0`, `gram_pairing` become
`powerConst_pos`, `dividedIntegrand_nonneg`, `integrableOn_dividedIntegrand`,
`divided_mul_sub`, `divided_psd`, `divided_le_divided`, `divided_self`, `divided_eq_div`,
`divided_four`, `divided_one`, `divided_pairing`; `loewnerPSD` becomes `loewner`.
`rpowIntegrand_sub`, `rpow_fifth`, `rpow_fifth_sub_one`, `master` keep their names.

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side

open MeasureTheory Set Real

set_option autoImplicit false

/-- The integrand t ^ p / ((t + x) (t + y)) whose integral over t > 0 gives the divided
difference of the power p at x and y. -/
noncomputable def dividedIntegrand (p x y t : ℝ) : ℝ :=
  t ^ p * ((t + x)⁻¹ * (t + y)⁻¹)

/-- The constant of the integral representation of the power p: the integral over t > 0 of
`rpowIntegrand₀₁ p t 1`. -/
noncomputable def powerConst (p : ℝ) : ℝ :=
  ∫ t in Ioi 0, rpowIntegrand₀₁ p t 1

/-- The divided difference of the power p at x and y as an integral: the integral over
t > 0 of `dividedIntegrand p x y t`, divided by `powerConst p`. -/
noncomputable def divided (p x y : ℝ) : ℝ :=
  (powerConst p)⁻¹ * ∫ t in Ioi 0, dividedIntegrand p x y t

variable {p : ℝ}

/-- For 0 < p < 1 the constant `powerConst p` is positive. -/
theorem powerConst_pos (hp : p ∈ Ioo (0 : ℝ) 1) : 0 < powerConst p

/-- For x, y ≥ 0 and t > 0 the integrand `dividedIntegrand p x y t` is nonnegative. -/
theorem dividedIntegrand_nonneg {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    0 ≤ dividedIntegrand p x y t

/-- For x, y ≥ 0 and t > 0 the difference of `rpowIntegrand₀₁ p t` at x and y is x - y times
`dividedIntegrand p x y t`. -/
theorem rpowIntegrand_sub {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    rpowIntegrand₀₁ p t x - rpowIntegrand₀₁ p t y = (x - y) * dividedIntegrand p x y t

/-- For 0 < p < 1, x ≥ 0 and y > 0 the integrand `dividedIntegrand p x y` is integrable over
t > 0. -/
theorem integrableOn_dividedIntegrand (hp : p ∈ Ioo (0 : ℝ) 1) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 < y) : IntegrableOn (dividedIntegrand p x y) (Ioi 0)

/-- For 0 < p < 1 and positive x, y, `divided p x y` times x - y is x ^ p - y ^ p. -/
theorem divided_mul_sub (hp : p ∈ Ioo (0 : ℝ) 1) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    divided p x y * (x - y) = x ^ p - y ^ p

/-- For 0 < p < 1 the kernel `divided p` is positive semidefinite on every finite family of
positive nodes x i. -/
theorem divided_psd (hp : p ∈ Ioo (0 : ℝ) 1) {ι : Type*} [Fintype ι] (x v : ι → ℝ)
    (hx : ∀ i, 0 < x i) : 0 ≤ ∑ i, ∑ j, v i * v j * divided p (x i) (x j)

/-- For 0 < p < 1 the kernel `divided p` decreases in each variable on the positive reals:
for positive x' ≤ x and y' ≤ y, `divided p x y ≤ divided p x' y'`. -/
theorem divided_le_divided (hp : p ∈ Ioo (0 : ℝ) 1) {x y x' y' : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hx' : 0 < x') (hy' : 0 < y') (h1 : x' ≤ x) (h2 : y' ≤ y) :
    divided p x y ≤ divided p x' y'

/-- For 0 < p < 1 and x > 0, on the diagonal `divided p x x` is the derivative p x ^ (p - 1)
of the power p. -/
theorem divided_self (hp : p ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : 0 < x) :
    divided p x x = p * x ^ (p - 1)

/-- For t > 0 and a natural number m, the power m / 5 of t⁵ is t ^ m. -/
theorem rpow_fifth {t : ℝ} (ht : 0 < t) (m : ℕ) : (t ^ 5) ^ ((m : ℝ) / 5) = t ^ m

/-- For t > 0 and a natural number m, the power m / 5 - 1 of t⁵ is t ^ m / t⁵. -/
theorem rpow_fifth_sub_one {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (t ^ 5) ^ ((m : ℝ) / 5 - 1) = t ^ m / t ^ 5

/-- For 0 < p < 1 and positive t, s, let N be a real with N (t - s) = (t⁵) ^ p - (s⁵) ^ p
and, if t = s, N = p (t⁵) ^ (p - 1) hom4 t t. Then `divided p` at t⁵ and s⁵ is
N / hom4 t s. -/
theorem divided_eq_div (hp : p ∈ Ioo (0 : ℝ) 1) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (N : ℝ)
    (hN : N * (t - s) = (t ^ 5) ^ p - (s ^ 5) ^ p)
    (hdiag : t = s → N = p * (t ^ 5) ^ (p - 1) * hom4 t t) :
    divided p (t ^ 5) (s ^ 5) = N / hom4 t s

/-- For positive t and s, `divided (4/5)` at t⁵ and s⁵ is hom3 / hom4. -/
theorem divided_four {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    divided (((4 : ℕ) : ℝ) / 5) (t ^ 5) (s ^ 5) = hom3 t s / hom4 t s

/-- For positive t and s, `divided (1/5)` at t⁵ and s⁵ is 1 / hom4. -/
theorem divided_one {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    divided (((1 : ℕ) : ℝ) / 5) (t ^ 5) (s ^ 5) = 1 / hom4 t s

/-- On positive nodes t i the four kernels 1 / hom4, (t + s) / hom4, hom2 / hom4 and
hom3 / hom4 are positive semidefinite. -/
theorem loewner {ι : Type*} [Fintype ι] (t : ι → ℝ) (ht : ∀ i, 0 < t i) : Loewner t

/-- The master inequality. For positive nodes t i, real weights c i of any sign and τ ≥ 0:
τ⁵ times the form of hom3 / hom4 in c, minus τ⁴ times the squared sum of c, plus the form of
t⁴ t⁴ / hom4 in c, is nonnegative. -/
theorem master {ι : Type*} [Fintype ι] (t c : ι → ℝ) (τ : ℝ) (ht : ∀ i, 0 < t i)
    (hτ : 0 ≤ τ) :
    0 ≤ τ ^ 5 * (∑ i, ∑ j, c i * c j * (hom3 (t i) (t j) / hom4 (t i) (t j))) -
        τ ^ 4 * (∑ i, c i) ^ 2 +
        ∑ i, ∑ j, c i * c j * (t i ^ 4 * t j ^ 4 / hom4 (t i) (t j))

/-- For 0 < p < 1, positive nodes x i, multipliers m i and weights W whose graph form
∑ W i j (d i - d j)² is nonnegative for every d: the sum over i, j of
W i j (m i² divided(x i, x i) + m j² divided(x j, x j) - 2 m i m j divided(x i, x j)) is
nonnegative. -/
theorem divided_pairing (hp : p ∈ Ioo (0 : ℝ) 1) {ι : Type*} [Fintype ι] (x m : ι → ℝ)
    (hx : ∀ i, 0 < x i) (W : ι → ι → ℝ)
    (hQ : ∀ d : ι → ℝ, 0 ≤ ∑ i, ∑ j, W i j * (d i - d j) ^ 2) :
    0 ≤ ∑ i, ∑ j, (W i j * m i ^ 2 * divided p (x i) (x i) +
      W i j * m j ^ 2 * divided p (x j) (x j) +
        -2 * W i j * m i * m j * divided p (x i) (x j))

end Max.Hypotheses.PolyMax.Offplane.Side
```

### 4.7 `Source.lean` (port)

Purpose: Theorem A, the certificate of one source with atoms of any sign, and the pairing of
the two kernels with a nonnegative graph form.

Imports: `Max.Hypotheses.PolyMax.Offplane.Side.Loewner`.

Source: `Scratch/Maxima/Support/Core.lean`, lines 427 to 502 (`defect_nonneg`, the private
`clear_powers`, `source_certificate`) and 576 to 641 (`A1_pairing`, `A2_pairing`, renamed
`baseKernel_pairing`, `tipKernel_pairing`). Not ported: `swap3`, `gk_abstract` (the assembly
integrates instead of summing over finitely many sources).

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side

set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

/-- The defect of one source in the ratios, cleared of denominators. For positive ratios ρ i,
real weights c i of any sign and τ ≥ 0 with τ² ∑ c = ∑ c ρ⁻²: τ⁵ times (∑ c) (∑ c ρ) minus
half the form of the base kernel in c, minus τ⁴ (∑ c)², minus half the form of the tip kernel
in the weights c ρ⁻², is nonnegative. -/
theorem defect_nonneg (ρ c : ι → ℝ) (τ : ℝ) (hρ : ∀ i, 0 < ρ i) (hτ : 0 ≤ τ)
    (hτ2 : τ ^ 2 * ∑ i, c i = ∑ i, c i * (ρ i)⁻¹ ^ 2) :
    0 ≤ τ ^ 5 * ((∑ i, c i) * (∑ i, c i * ρ i) -
          (1 / 2) * ∑ i, ∑ j, c i * c j * baseKernel (ρ i) (ρ j)) -
        τ ^ 4 * (∑ i, c i) ^ 2 -
        (1 / 2) * ∑ i, ∑ j, c i * c j * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 * tipKernel (ρ i) (ρ j))

/-- The certificate of one source. For positive ratios ρ i and real weights c i of any sign
with l₁ = ∑ c > 0 and l₂ = ∑ c ρ⁻² > 0: half the form of the base kernel in c over √l₁⁵,
plus half the form of the tip kernel in the weights c ρ⁻² over √l₂⁵, is at most
(∑ c ρ) / √l₁³ - 1 / √l₂. -/
theorem source_certificate (ρ c : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (h1 : 0 < ∑ i, c i) (h2 : 0 < ∑ i, c i * (ρ i)⁻¹ ^ 2) :
    (1 / 2) * (∑ i, ∑ j, c i * c j * baseKernel (ρ i) (ρ j)) / Real.sqrt (∑ i, c i) ^ 5 +
        (1 / 2) *
          (∑ i, ∑ j, c i * c j * ((ρ i)⁻¹ ^ 2 * (ρ j)⁻¹ ^ 2 * tipKernel (ρ i) (ρ j))) /
            Real.sqrt (∑ i, c i * (ρ i)⁻¹ ^ 2) ^ 5 ≤
      (∑ i, c i * ρ i) / Real.sqrt (∑ i, c i) ^ 3 -
        1 / Real.sqrt (∑ i, c i * (ρ i)⁻¹ ^ 2)

/-- For positive ratios ρ i and weights W whose graph form ∑ W i j (d i - d j)² is
nonnegative for every d, the sum of W i j times the base kernel at ρ i, ρ j is
nonnegative. -/
theorem baseKernel_pairing (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (W : ι → ι → ℝ)
    (hQ : ∀ d : ι → ℝ, 0 ≤ ∑ i, ∑ j, W i j * (d i - d j) ^ 2) :
    0 ≤ ∑ i, ∑ j, W i j * baseKernel (ρ i) (ρ j)

/-- For positive ratios ρ i and weights W whose graph form ∑ W i j (d i - d j)² is
nonnegative for every d, the sum of W i j times the tip kernel at ρ i, ρ j is
nonnegative. -/
theorem tipKernel_pairing (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (W : ι → ι → ℝ)
    (hQ : ∀ d : ι → ℝ, 0 ≤ ∑ i, ∑ j, W i j * (d i - d j) ^ 2) :
    0 ≤ ∑ i, ∑ j, W i j * tipKernel (ρ i) (ρ j)

end Max.Hypotheses.PolyMax.Offplane.Side
```

### 4.8 `Unit.lean` (new)

Purpose: the potential, the field and the second derivative of a unit charge; its charge map
by the rule of Cramer; its defect and the second derivative of its balanced potential; and
the potential, the charge map, the defect and the second derivative of the configuration as
sums over the sites.

Imports: `Max.Hypotheses.PolyMax.Offplane.Side.Charge` (it brings `Offplane.hessian_self` of
`Offplane/Lone/Form.lean` and `inv_hasFDerivAt`).

Plan: `DERIV.md` section 3. The eight identities are proved below. `newton_hasDerivAt` is
`inv_hasFDerivAt` composed with the line; `push_hasDerivAt` is the product rule on
push = ⟪y - s, ξ⟫ newton³; the bounds are Cauchy and Schwarz.

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge Line
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {e : Space} {k l : Fin n}

/-- The potential at x of a unit charge at s: the inverse of the distance. -/
def newton (s x : Space) : ℝ :=
  1 / dist x s

/-- The component along ξ of the field at x of a unit charge at s: the inner product of
x - s with ξ over the cubed distance. -/
def push (s x ξ : Space) : ℝ :=
  ⟪x - s, ξ⟫ / dist x s ^ 3

/-- The second derivative along ξ, at x, of the potential of a unit charge at s. -/
def bend (s x ξ : Space) : ℝ :=
  3 * ⟪x - s, ξ⟫ ^ 2 / dist x s ^ 5 - ‖ξ‖ ^ 2 / dist x s ^ 3

/-- The inverse distances of a point x of space from sites k and l. -/
def gauge (p : Fin n → Space) (k l : Fin n) (x : Space) : ℝ × ℝ :=
  (1 / dist x (p k), 1 / dist x (p l))

/-- The charge map at x of a unit charge at s. With A = x - p k and B = x - p l, the
coefficients of the field (x - s) / |x - s|³ in the basis A, B by the rule of Cramer,
multiplied by the cubed distances from x to sites k and l. -/
def balance (p : Fin n → Space) (k l : Fin n) (s x : Space) : ℝ × ℝ :=
  (cramerA ((1 / dist x s ^ 3) • (x - s)) (x - p k) (x - p l) * dist x (p k) ^ 3,
    cramerB ((1 / dist x s ^ 3) • (x - s)) (x - p k) (x - p l) * dist x (p l) ^ 3)

/-- The defect of a unit charge at s from x to x': its potential at x, plus the product of
its charge map at x with the difference of the inverse distances of x' and x from sites k
and l, minus its potential at x'. -/
def defect (p : Fin n → Space) (k l : Fin n) (s x x' : Space) : ℝ :=
  newton s x + dot (balance p k l s x) (gauge p k l x' - gauge p k l x) - newton s x'

/-- The second derivative along ξ, at x, of the potential of a unit charge at s together with
the charges at sites k and l, opposite to its charge map at x, that balance it at x. -/
def curve (p : Fin n → Space) (k l : Fin n) (s x ξ : Space) : ℝ :=
  bend s x ξ - (balance p k l s x).1 * bend (p k) x ξ - (balance p k l s x).2 * bend (p l) x ξ

/-- The chart at z is the pair of inverse distances of the point of coordinates z. -/
theorem chart_eq (z : ℝ × ℝ) : chart p k l e z = gauge p k l (place p k l e z)

/-- The potential of charges Q at a point x is the sum over the sites of the charge times the
potential of a unit charge at the site. -/
theorem potential_eq_sum (Q : Fin n → ℝ) (x : Space) :
    potential Q p x = ∑ j, Q j * newton (p j) x

/-- The component along ξ of the field of charges Q at a point x is the sum over the sites of
the charge times that of a unit charge at the site. -/
theorem field_inner (Q : Fin n → ℝ) (x ξ : Space) :
    ⟪field p Q x, ξ⟫ = ∑ j, Q j * push (p j) x ξ

/-- At a point x that is no site, the second derivative along ξ of the potential of charges Q
is the sum over the sites of the charge times that of a unit charge at the site. -/
theorem hessian_eq_sum {x : Space} (away : ∀ j, x ≠ p j) (Q : Fin n → ℝ) (ξ : Space) :
    iteratedFDeriv ℝ 2 (potential Q p) x ![ξ, ξ] = ∑ j, Q j * bend (p j) x ξ

/-- The charge map at x of a unit charge at s through the components of its field along
x - p k and x - p l. -/
theorem balance_eq (s x : Space) :
    balance p k l s x =
      ((push s x (x - p k) * ‖x - p l‖ ^ 2 - push s x (x - p l) * ⟪x - p k, x - p l⟫) /
          (‖x - p k‖ ^ 2 * ‖x - p l‖ ^ 2 - ⟪x - p k, x - p l⟫ ^ 2) * dist x (p k) ^ 3,
        (push s x (x - p l) * ‖x - p k‖ ^ 2 - push s x (x - p k) * ⟪x - p k, x - p l⟫) /
          (‖x - p k‖ ^ 2 * ‖x - p l‖ ^ 2 - ⟪x - p k, x - p l⟫ ^ 2) * dist x (p l) ^ 3)

/-- The charge map at a point x of space is the sum over the sites of the charge with zero at
sites k and l times the charge map at x of a unit charge at the site. -/
theorem chargeAt_eq_sum (x : Space) :
    chargeAt p q k l x = ∑ j, charges q k l 0 j • balance p k l (p j) x

/-- The positive potential at z, plus the product of the charge map at z with the difference
of the chart at z' and z, minus the positive potential at z', is the sum over the sites of
the charge with zero at sites k and l times the defect of a unit charge at the site from the
point of z to the point of z'. -/
theorem defect_sum (z z' : ℝ × ℝ) :
    pot p q k l e z + dot (charge p q k l e z) (chart p k l e z' - chart p k l e z) -
        pot p q k l e z' =
      ∑ j, charges q k l 0 j * defect p k l (p j) (place p k l e z) (place p k l e z')

/-- For distinct indices k and l and a point x that is no site, the second derivative along ξ
of the potential of the charges with the opposite of the charge map of x at sites k and l is
the sum over the sites of the charge with zero at sites k and l times `curve` of a unit
charge at the site. -/
theorem curve_sum (ne : k ≠ l) {x : Space} (away : ∀ j, x ≠ p j) (ξ : Space) :
    iteratedFDeriv ℝ 2 (potential (charges q k l (chargeAt p q k l x)) p) x ![ξ, ξ] =
      ∑ j, charges q k l 0 j * curve p k l (p j) x ξ

/-- Along the line τ ↦ x + τ ξ, at a parameter t whose point is not s, the potential of a
unit charge at s has derivative minus the component of its field along ξ. -/
theorem newton_hasDerivAt {s x ξ : Space} {t : ℝ} (h : x + t • ξ ≠ s) :
    HasDerivAt (fun τ : ℝ => newton s (x + τ • ξ)) (-push s (x + t • ξ) ξ) t

/-- Along the line τ ↦ x + τ ξ, at a parameter t whose point is not s, the component along ξ
of the field of a unit charge at s has derivative minus the second derivative of its
potential along ξ. -/
theorem push_hasDerivAt {s x ξ : Space} {t : ℝ} (h : x + t • ξ ≠ s) :
    HasDerivAt (fun τ : ℝ => push s (x + τ • ξ) ξ) (-bend s (x + t • ξ) ξ) t

/-- At a point x other than s the potential of a unit charge at s is positive. -/
theorem newton_pos {s x : Space} (h : x ≠ s) : 0 < newton s x

/-- At a point x other than s the component along ξ of the field of a unit charge at s is at
most ‖ξ‖ over the squared distance in absolute value. -/
theorem abs_push_le {s x : Space} (h : x ≠ s) (ξ : Space) :
    |push s x ξ| ≤ ‖ξ‖ / dist x s ^ 2

/-- At a point x other than s the second derivative along ξ of the potential of a unit charge
at s is at most 4 ‖ξ‖² over the cubed distance in absolute value. -/
theorem abs_bend_le {s x : Space} (h : x ≠ s) (ξ : Space) :
    |bend s x ξ| ≤ 4 * ‖ξ‖ ^ 2 / dist x s ^ 3

end
end Max.Hypotheses.PolyMax.Offplane.Side
```

Proofs of eight statements, compiled against the stubs (to restyle; `chart_eq` is `rfl`):

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge Line
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {e : Space} {k l : Fin n}

-- chart_eq
example (z : ℝ × ℝ) : chart p k l e z = gauge p k l (place p k l e z) := rfl

-- potential_eq_sum
example (Q : Fin n → ℝ) (x : Space) :
    potential Q p x = ∑ j, Q j * newton (p j) x := by
  simp only [potential, Kelvin.potential, newton, mul_one_div]

-- field_inner
example (Q : Fin n → ℝ) (x ξ : Space) :
    ⟪field p Q x, ξ⟫ = ∑ j, Q j * push (p j) x ξ := by
  simp only [field, weight, push, sum_inner, real_inner_smul_left]
  exact sum_congr rfl fun j _ => by ring

-- hessian_eq_sum
example {x : Space} (away : ∀ j, x ≠ p j) (Q : Fin n → ℝ) (ξ : Space) :
    iteratedFDeriv ℝ 2 (potential Q p) x ![ξ, ξ] = ∑ j, Q j * bend (p j) x ξ := by
  rw [hessian_self away, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [bend, weight]
  ring

-- balance_eq
example (s x : Space) :
    balance p k l s x =
      ((push s x (x - p k) * ‖x - p l‖ ^ 2 - push s x (x - p l) * ⟪x - p k, x - p l⟫) /
          (‖x - p k‖ ^ 2 * ‖x - p l‖ ^ 2 - ⟪x - p k, x - p l⟫ ^ 2) * dist x (p k) ^ 3,
        (push s x (x - p l) * ‖x - p k‖ ^ 2 - push s x (x - p k) * ⟪x - p k, x - p l⟫) /
          (‖x - p k‖ ^ 2 * ‖x - p l‖ ^ 2 - ⟪x - p k, x - p l⟫ ^ 2) * dist x (p l) ^ 3) := by
  simp only [balance, cramerA, cramerB, push, real_inner_smul_left]
  congr 2 <;> ring

-- chargeAt_eq_sum
example (x : Space) :
    chargeAt p q k l x = ∑ j, charges q k l 0 j • balance p k l (p j) x := by
  simp only [chargeAt, balance, cramerA, cramerB, field, weight, sum_inner,
    real_inner_smul_left]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
    rw [sum_mul, sum_mul, ← sum_sub_distrib, sum_div, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
    rw [sum_mul, sum_mul, ← sum_sub_distrib, sum_div, sum_mul]
    exact sum_congr rfl fun j _ => by ring

-- defect_sum
example (z z' : ℝ × ℝ) :
    pot p q k l e z + dot (charge p q k l e z) (chart p k l e z' - chart p k l e z) -
        pot p q k l e z' =
      ∑ j, charges q k l 0 j * defect p k l (p j) (place p k l e z) (place p k l e z') := by
  simp only [pot, charge, chargeAt_eq_sum, potential_eq_sum, defect, chart_eq, dot,
    Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sum_mul,
    ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

-- curve_sum
example (ne : k ≠ l) {x : Space} (away : ∀ j, x ≠ p j) (ξ : Space) :
    iteratedFDeriv ℝ 2 (potential (charges q k l (chargeAt p q k l x)) p) x ![ξ, ξ] =
      ∑ j, charges q k l 0 j * curve p k l (p j) x ξ := by
  rw [hessian_eq_sum away]
  have split (c : ℝ × ℝ) (g : Fin n → ℝ) : ∑ j, charges q k l c j * g j =
      ∑ j, charges q k l 0 j * g j - c.1 * g k - c.2 * g l := by
    have each (j : Fin n) : charges q k l c j * g j = charges q k l 0 j * g j -
        (if j = k then c.1 * g k else 0) - (if j = l then c.2 * g l else 0) := by
      rw [charges_each ne c j]
      by_cases hk : j = k
      · subst hk
        simp [ne]
        ring
      · by_cases hl : j = l
        · subst hl
          simp [hk]
          ring
        · simp [hk, hl]
    rw [sum_congr rfl fun j _ => each j, sum_sub_distrib, sum_sub_distrib]
    simp
  rw [split, chargeAt_eq_sum]
  simp only [curve, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_sub, sum_sub_distrib, sum_mul]
  congr 1
  · congr 1
    exact sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun j _ => by ring

end
end Max.Hypotheses.PolyMax.Offplane.Side
```

### 4.9 `Wall.lean` (new)

Purpose: the wall, the distances in the frame of the plane, the wall and the normal, the
identity of Stewart, the ratios, and the continuity and the bound of the edge weights along
the wall.

Imports: `Max.Hypotheses.PolyMax.Offplane.Side.Place`.

Plan: `DERIV.md` section 2. First a private lemma for ‖α • d + β • e + γ • v‖²; the three
distance lemmas, `lift_side` and `stewart` are then `ring` after rewriting. `lift_surj` is
`place_surj` after removing the component along v. `edge_bound` follows the constants κ and M
of `DERIV.md` 2.6. `edge_continuous` gets its positive distance from `ne_wall` and
`place_side`, not from the distance formula, so it has no ‖v‖ = 1. `atoms_ratio` holds for
any z'.

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {v e : Space} {b : ℝ} {k l : Fin n}

/-- The point of the wall of coordinates σ: the midpoint of sites k and l, plus σ.1 times
half the displacement from site k to site l, plus σ.2 times v. -/
def wall (p : Fin n → Space) (k l : Fin n) (v : Space) (σ : ℝ × ℝ) : Space :=
  (1 / 2 : ℝ) • (p k + p l) + (σ.1 / 2) • (p l - p k) + σ.2 • v

/-- The three atoms of the point of the wall of coordinates σ at a point x: (1 - σ.1) / 2
times the squared distance from x to site k, (1 + σ.1) / 2 times the squared distance from x
to site l, and (σ.1² - 1) ‖p l - p k‖² / 4 + σ.2². -/
def atoms (p : Fin n → Space) (k l : Fin n) (x : Space) (σ : ℝ × ℝ) : Fin 3 → ℝ :=
  ![(1 - σ.1) / 2 * dist x (p k) ^ 2, (1 + σ.1) / 2 * dist x (p l) ^ 2,
    (σ.1 ^ 2 - 1) * ‖p l - p k‖ ^ 2 / 4 + σ.2 ^ 2]

/-- The edge weight of atoms i and j of the point of the wall of coordinates σ at a point x:
the product of the two atoms over the fifth power of the distance from x to that point of
the wall. -/
def edge (p : Fin n → Space) (k l : Fin n) (v x : Space) (σ : ℝ × ℝ) (i j : Fin 3) : ℝ :=
  atoms p k l x σ i * atoms p k l x σ j / dist x (wall p k l v σ) ^ 5

/-- The three ratios of a base point x and a tip x': the distance from x to site k over that
from x' to site k, the same for site l, and 1. -/
def ratio (p : Fin n → Space) (k l : Fin n) (x x' : Space) : Fin 3 → ℝ :=
  ![dist x (p k) / dist x' (p k), dist x (p l) / dist x' (p l), 1]

/-! ## The frame of the plane, the wall and the normal -/

/-- The point of the wall is a continuous function of its coordinates. -/
theorem wall_continuous : Continuous (wall p k l v)

/-- The point of coordinates z, lifted by t v, minus the point of the wall of coordinates
σ. -/
theorem lift_sub_wall (z : ℝ × ℝ) (t : ℝ) (σ : ℝ × ℝ) :
    place p k l e z + t • v - wall p k l v σ =
      ((z.1 - σ.1) / 2) • (p l - p k) + z.2 • e + (t - σ.2) • v

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b and e orthogonal to v and to
p l - p k, the squared distance from the point of coordinates z lifted by t v to the point
of the wall of coordinates σ. -/
theorem dist_lift_wall_sq (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (hve : ⟪v, e⟫ = 0)
    (perp : ⟪e, p l - p k⟫ = 0) (z : ℝ × ℝ) (t : ℝ) (σ : ℝ × ℝ) :
    dist (place p k l e z + t • v) (wall p k l v σ) ^ 2 =
      ((z.1 - σ.1) / 2) ^ 2 * ‖p l - p k‖ ^ 2 + z.2 ^ 2 * ‖e‖ ^ 2 + (t - σ.2) ^ 2

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b and e orthogonal to v and to
p l - p k, the squared distance from the point of coordinates z to the point of the wall of
coordinates σ. -/
theorem dist_place_wall_sq (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (hve : ⟪v, e⟫ = 0)
    (perp : ⟪e, p l - p k⟫ = 0) (z σ : ℝ × ℝ) :
    dist (place p k l e z) (wall p k l v σ) ^ 2 =
      ((z.1 - σ.1) / 2) ^ 2 * ‖p l - p k‖ ^ 2 + z.2 ^ 2 * ‖e‖ ^ 2 + σ.2 ^ 2

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b and e orthogonal to v and to
p l - p k, the squared distance between the points of coordinates z and z₀ lifted by t v
and t₀ v. -/
theorem dist_lift_sq (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (hve : ⟪v, e⟫ = 0)
    (perp : ⟪e, p l - p k⟫ = 0) (z z₀ : ℝ × ℝ) (t t₀ : ℝ) :
    dist (place p k l e z + t • v) (place p k l e z₀ + t₀ • v) ^ 2 =
      ((z.1 - z₀.1) / 2) ^ 2 * ‖p l - p k‖ ^ 2 + (z.2 - z₀.2) ^ 2 * ‖e‖ ^ 2 + (t - t₀) ^ 2

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b, distinct sites k, l and e
nonzero and orthogonal to v and to p l - p k, every point x of space is the point of some
coordinates lifted by a multiple of v. -/
theorem lift_surj (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) (x : Space) :
    ∃ (z : ℝ × ℝ) (t : ℝ), place p k l e z + t • v = x

/-- For e orthogonal to v and to p l - p k, the inner product of e with the point of
coordinates z lifted by t v, minus site k, is z.2 ‖e‖². -/
theorem lift_side (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (z : ℝ × ℝ) (t : ℝ) :
    ⟪e, place p k l e z + t • v - p k⟫ = z.2 * ‖e‖ ^ 2

/-- For e orthogonal to v and to p l - p k, the inner product of e with y - p k over ‖e‖ is
at most the distance from y to every point of the wall. -/
theorem height_le_dist (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (y : Space)
    (σ : ℝ × ℝ) : ⟪e, y - p k⟫ / ‖e‖ ≤ dist y (wall p k l v σ)

/-- For e orthogonal to v and to p l - p k, a point y with ⟪e, y - p k⟫ ≠ 0 is no point of
the wall. -/
theorem ne_wall (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) {y : Space}
    (off : ⟪e, y - p k⟫ ≠ 0) (σ : ℝ × ℝ) : y ≠ wall p k l v σ

/-! ## Stewart and the ratios -/

/-- The identity of Stewart. For a unit vector v, the sites in the plane ⟪v, ·⟫ = b and e
orthogonal to v and to p l - p k, the three atoms of the point of the wall of coordinates σ
at the point of coordinates z sum to the squared distance between the two points. -/
theorem stewart (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (hve : ⟪v, e⟫ = 0)
    (perp : ⟪e, p l - p k⟫ = 0) (z σ : ℝ × ℝ) :
    ∑ i, atoms p k l (place p k l e z) σ i =
      dist (place p k l e z) (wall p k l v σ) ^ 2

/-- For e nonzero and orthogonal to p l - p k and z, z' in the upper half-plane, the three
ratios of the points of z and z' are positive. -/
theorem ratio_pos (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z z' : ℝ × ℝ}
    (hz : z ∈ upperHalf) (hz' : z' ∈ upperHalf) (i : Fin 3) :
    0 < ratio p k l (place p k l e z) (place p k l e z') i

/-- For e nonzero and orthogonal to p l - p k, z in the upper half-plane and any z', an atom
at the point of z times the inverse square of the ratio of the points of z and z' is the
atom at the point of z'. -/
theorem atoms_ratio (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) (z' σ : ℝ × ℝ) (i : Fin 3) :
    atoms p k l (place p k l e z) σ i *
        (ratio p k l (place p k l e z) (place p k l e z') i)⁻¹ ^ 2 =
      atoms p k l (place p k l e z') σ i

/-! ## The edge weights along the wall -/

/-- For e nonzero and orthogonal to v and to p l - p k and z in the upper half-plane, each
edge weight at the point of z is a continuous function of the coordinates σ of the point of
the wall. -/
theorem edge_continuous (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    {z : ℝ × ℝ} (hz : z ∈ upperHalf) (i j : Fin 3) :
    Continuous fun σ => edge p k l v (place p k l e z) σ i j

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b, distinct sites k, l, e nonzero
and orthogonal to v and to p l - p k, and z in the upper half-plane, each edge weight at the
point of z is bounded over the wall. -/
theorem edge_bound (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) (i j : Fin 3) :
    ∃ C : ℝ, ∀ σ, |edge p k l v (place p k l e z) σ i j| ≤ C

end
end Max.Hypotheses.PolyMax.Offplane.Side
```

### 4.10 `Certificate.lean` (new, algebra of `Wall32.lean`)

Purpose: a unit charge at a point of the wall seen from a point of the upper half of the
plane: its charge map, its defect and the second derivative of its balanced potential in
closed form, Theorem A at that point, and the surjectivity of `tilt`.

Imports: `Max.Hypotheses.PolyMax.Offplane.Side.Unit`,
`Max.Hypotheses.PolyMax.Offplane.Side.Wall`, `Max.Hypotheses.PolyMax.Offplane.Side.Source`.

Plan: `DERIV.md` section 4. The algebra is that of `Scratch/Maxima/Support/Wall.lean` (the
copy in the tree of `lean/Wall32.lean` of `max.JT447p3q`): `euler_alg` is `defect_wall`,
`W_ab_alg` and `W_ac_alg` are the entries of `wall_curve`. Its `HasDerivAt` lemmas are not
ported (section 3). Everything rests on the identity
x - wall σ = λ_k • (x - p k) + λ_l • (x - p l) - σ.2 • v and on `stewart`; after
`balance_wall` (which does not use ‖v‖ = 1) each statement is `field_simp` and a
`linear_combination` of Stewart. `defect_wall` takes any z': `DERIV.md` 4.3 gives a compiled
proof of its scalar identity that never divides by a distance from the point of z'.
`wall_certificate` is `source_certificate` at `atoms` and `ratio` with `atoms_ratio`,
`ratio_pos`, `stewart` at z and at z', and `defect_wall`.

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge Line
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {v e : Space} {b : ℝ} {k l : Fin n}

/-- The three numbers of a direction ξ at a point x: the inner product of x - p k with ξ over
the squared distance from x to site k, the same for site l, and 0. -/
def tilt (p : Fin n → Space) (k l : Fin n) (x ξ : Space) : Fin 3 → ℝ :=
  ![⟪x - p k, ξ⟫ / dist x (p k) ^ 2, ⟪x - p l, ξ⟫ / dist x (p l) ^ 2, 0]

/-- For distinct sites k, l in the plane ⟪v, ·⟫ = b of all the sites, e nonzero and
orthogonal to v and to p l - p k, and z in the upper half-plane, the charge map at the point
of z of a unit charge at the point of the wall of coordinates σ. -/
theorem balance_wall (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l) (hve : ⟪v, e⟫ = 0)
    (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ} (hz : z ∈ upperHalf)
    (σ : ℝ × ℝ) :
    balance p k l (wall p k l v σ) (place p k l e z) =
      ((1 - σ.1) / 2 * dist (place p k l e z) (p k) ^ 3 /
          dist (place p k l e z) (wall p k l v σ) ^ 3,
        (1 + σ.1) / 2 * dist (place p k l e z) (p l) ^ 3 /
          dist (place p k l e z) (wall p k l v σ) ^ 3)

/-- For a unit vector v, distinct sites k, l in the plane ⟪v, ·⟫ = b of all the sites, e
nonzero and orthogonal to v and to p l - p k, z in the upper half-plane and any z', the
defect of a unit charge at the point of the wall of coordinates σ from the point of z to the
point of z' is the sum of the atoms at z times the ratios, over the cubed distance from the
point of z, minus the inverse distance from the point of z'. -/
theorem defect_wall (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) (z' σ : ℝ × ℝ) :
    defect p k l (wall p k l v σ) (place p k l e z) (place p k l e z') =
      (∑ i, atoms p k l (place p k l e z) σ i *
          ratio p k l (place p k l e z) (place p k l e z') i) /
          dist (place p k l e z) (wall p k l v σ) ^ 3 -
        1 / dist (place p k l e z') (wall p k l v σ)

/-- The certificate of one point of the wall. For a unit vector v, distinct sites k, l in the
plane ⟪v, ·⟫ = b of all the sites, e nonzero and orthogonal to v and to p l - p k, and z, z'
in the upper half-plane: half the sum of the edge weights at the point of z times the base
kernel at the ratios, plus half the sum of the edge weights at the point of z' times the tip
kernel at the ratios, is at most the defect of a unit charge at the point of the wall of
coordinates σ from the point of z to the point of z'. -/
theorem wall_certificate (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z z' : ℝ × ℝ}
    (hz : z ∈ upperHalf) (hz' : z' ∈ upperHalf) (σ : ℝ × ℝ) :
    1 / 2 * ∑ i, ∑ j, edge p k l v (place p k l e z) σ i j *
          baseKernel (ratio p k l (place p k l e z) (place p k l e z') i)
            (ratio p k l (place p k l e z) (place p k l e z') j) +
        1 / 2 * ∑ i, ∑ j, edge p k l v (place p k l e z') σ i j *
          tipKernel (ratio p k l (place p k l e z) (place p k l e z') i)
            (ratio p k l (place p k l e z) (place p k l e z') j) ≤
      defect p k l (wall p k l v σ) (place p k l e z) (place p k l e z')

/-- For a unit vector v, distinct sites k, l in the plane ⟪v, ·⟫ = b of all the sites, e
nonzero and orthogonal to v and to p l - p k, z in the upper half-plane and a direction ξ
orthogonal to v: `curve` at the point of z along ξ of a unit charge at the point of the wall
of coordinates σ is -3/2 times the graph form of the edge weights at the three numbers of
ξ. -/
theorem wall_curve (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) (σ : ℝ × ℝ) {ξ : Space} (hξ : ⟪v, ξ⟫ = 0) :
    curve p k l (wall p k l v σ) (place p k l e z) ξ =
      -(3 / 2) * ∑ i, ∑ j, edge p k l v (place p k l e z) σ i j *
        (tilt p k l (place p k l e z) ξ i - tilt p k l (place p k l e z) ξ j) ^ 2

/-- For the sites in the plane ⟪v, ·⟫ = b, distinct sites k, l, e nonzero and orthogonal to
v and to p l - p k, and z in the upper half-plane: for any three reals d there is a
direction ξ orthogonal to v whose three numbers at the point of z have the differences of
d. -/
theorem tilt_surj (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l) (hve : ⟪v, e⟫ = 0)
    (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ} (hz : z ∈ upperHalf)
    (d : Fin 3 → ℝ) :
    ∃ ξ : Space, ⟪v, ξ⟫ = 0 ∧ ∀ i j,
      tilt p k l (place p k l e z) ξ i - tilt p k l (place p k l e z) ξ j = d i - d j

end
end Max.Hypotheses.PolyMax.Offplane.Side
```

### 4.11 `Sweep/Line.lean` (new)

Purpose: the integral over μ > 0 of 2 / (h² μ⁴ + (A + h² + c²) μ² + c²) and its form in
m = μ².

Imports: `Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral` is what the stub
imports; the file needs `Mathlib.MeasureTheory.Integral.IntegralEqImproper`,
`Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv`,
`Mathlib.Analysis.SpecialFunctions.Sqrt`.

Plan: `DERIV.md` 5.4: the factorization h² (μ² + a²)(μ² + b²), the antiderivative with two
arctangents when A + (h - c)² > 0 and with one when it is 0,
`integral_Ioi_of_hasDerivAt_of_nonneg'`, then `integral_comp_rpow_Ioi` with p = 2.

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side.Sweep

open MeasureTheory Set Real

set_option autoImplicit false

/-- For A ≥ 0 and positive c, h the function 2 / (h² μ⁴ + (A + h² + c²) μ² + c²) of μ is
integrable over the positive half-line. -/
theorem quartic_integrableOn {A c h : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hh : 0 < h) :
    IntegrableOn (fun μ : ℝ => 2 / (h ^ 2 * μ ^ 4 + (A + h ^ 2 + c ^ 2) * μ ^ 2 + c ^ 2))
      (Ioi 0)

/-- For A ≥ 0 and positive c, h the integral over μ > 0 of
2 / (h² μ⁴ + (A + h² + c²) μ² + c²) is π / (c √(A + (h + c)²)). -/
theorem quartic_integral {A c h : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hh : 0 < h) :
    ∫ μ in Ioi (0 : ℝ), 2 / (h ^ 2 * μ ^ 4 + (A + h ^ 2 + c ^ 2) * μ ^ 2 + c ^ 2) =
      π / (c * Real.sqrt (A + (h + c) ^ 2))

/-- For A ≥ 0 and positive c, h the function 1 / (√m ((1 + m) (c² + m h²) + m A)) of m is
integrable over the positive half-line. -/
theorem root_integrableOn {A c h : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hh : 0 < h) :
    IntegrableOn
      (fun m : ℝ => 1 / (Real.sqrt m * ((1 + m) * (c ^ 2 + m * h ^ 2) + m * A))) (Ioi 0)

/-- For A ≥ 0 and positive c, h the integral over m > 0 of
1 / (√m ((1 + m) (c² + m h²) + m A)) is π / (c √(A + (h + c)²)). -/
theorem root_integral {A c h : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hh : 0 < h) :
    ∫ m in Ioi (0 : ℝ), 1 / (Real.sqrt m * ((1 + m) * (c ^ 2 + m * h ^ 2) + m * A)) =
      π / (c * Real.sqrt (A + (h + c) ^ 2))

end Max.Hypotheses.PolyMax.Offplane.Side.Sweep
```

### 4.12 `Sweep/Mix.lean` (new)

Purpose: the double integral in s and t left by the two representations by exponentials.

Imports: `Max.Hypotheses.PolyMax.Offplane.Side.Sweep.Line`,
`Mathlib.MeasureTheory.Function.JacobianOneDim`, `Mathlib.MeasureTheory.Measure.Prod`,
`Mathlib.Analysis.SpecialFunctions.ImproperIntegrals`.

Plan: `DERIV.md` 5.3: at fixed s the substitution t = s m, the exchange of the integrals, the
integral of exp(-(s E)) in s, and `root_integral`. All in `ℝ≥0∞`.

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side.Sweep

open MeasureTheory Set Real

set_option autoImplicit false

/-- For A ≥ 0 and positive c, h the integral over s > 0 and t > 0 of
√s / √t / (s + t) exp(-(s c² + t h² + s t / (s + t) A)), as a lower integral of a nonnegative
function, is π / (c √(A + (h + c)²)). -/
theorem mix_lintegral {A c h : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hh : 0 < h) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.sqrt s / Real.sqrt t / (s + t) *
          Real.exp (-(s * c ^ 2 + t * h ^ 2 + s * t / (s + t) * A))) =
      ENNReal.ofReal (π / (c * Real.sqrt (A + (h + c) ^ 2)))

end Max.Hypotheses.PolyMax.Offplane.Side.Sweep
```

### 4.13 `Sweep/Gauss.lean` (new)

Purpose: the inverse cube and the inverse of a square root as integrals of exponentials, and
the integral over the plane of a product of two Gaussians.

Imports: `Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral`,
`Mathlib.MeasureTheory.Integral.Prod`, `Mathlib.Analysis.SpecialFunctions.Gamma.Basic`,
`Mathlib.MeasureTheory.Group.Integral`.

Plan: `DERIV.md` 5.1 and 5.2.

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side.Sweep

open MeasureTheory Set Real

set_option autoImplicit false

/-- For r > 0 the function √s exp(-(s r)) of s is integrable over the positive half-line. -/
theorem sqrt_mul_exp_integrableOn {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => Real.sqrt s * Real.exp (-(s * r))) (Ioi 0)

/-- For r > 0 the integral over s > 0 of √s exp(-(s r)) is √π / (2 √r³). -/
theorem sqrt_mul_exp_integral {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), Real.sqrt s * Real.exp (-(s * r)) =
      Real.sqrt π / (2 * Real.sqrt r ^ 3)

/-- For r > 0 the function exp(-(t r)) / √t of t is integrable over the positive
half-line. -/
theorem exp_div_sqrt_integrableOn {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => Real.exp (-(t * r)) / Real.sqrt t) (Ioi 0)

/-- For r > 0 the integral over t > 0 of exp(-(t r)) / √t is √π / √r. -/
theorem exp_div_sqrt_integral {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(t * r)) / Real.sqrt t = Real.sqrt π / Real.sqrt r

/-- For δ > 0, s > 0 and t ≥ 0 and points a, b of the plane, the product of the Gaussians
exp(-s ((δ w.1 - a.1)² + (w.2 - a.2)²)) and exp(-t ((δ w.1 - b.1)² + (w.2 - b.2)²)) is an
integrable function of w. -/
theorem gauss_integrable {δ s t : ℝ} (hδ : 0 < δ) (hs : 0 < s) (ht : 0 ≤ t) (a b : ℝ × ℝ) :
    Integrable (fun w : ℝ × ℝ =>
      Real.exp (-(s * ((δ * w.1 - a.1) ^ 2 + (w.2 - a.2) ^ 2) +
        t * ((δ * w.1 - b.1) ^ 2 + (w.2 - b.2) ^ 2))))

/-- For δ > 0, s > 0 and t ≥ 0 and points a, b of the plane, the integral over w of the
product of the Gaussians exp(-s ((δ w.1 - a.1)² + (w.2 - a.2)²)) and
exp(-t ((δ w.1 - b.1)² + (w.2 - b.2)²)) is π / (δ (s + t)) times
exp(-(s t / (s + t)) ((a.1 - b.1)² + (a.2 - b.2)²)). -/
theorem gauss_integral {δ s t : ℝ} (hδ : 0 < δ) (hs : 0 < s) (ht : 0 ≤ t) (a b : ℝ × ℝ) :
    ∫ w : ℝ × ℝ, Real.exp (-(s * ((δ * w.1 - a.1) ^ 2 + (w.2 - a.2) ^ 2) +
        t * ((δ * w.1 - b.1) ^ 2 + (w.2 - b.2) ^ 2))) =
      π / (δ * (s + t)) *
        Real.exp (-(s * t / (s + t) * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)))

end Max.Hypotheses.PolyMax.Offplane.Side.Sweep
```

### 4.14 `Sweep/Plane.lean` (new)

Purpose: the sweep in coordinates: the kernel of Poisson of a half-space integrates the
inverse distance to the inverse distance.

Imports: `Max.Hypotheses.PolyMax.Offplane.Side.Sweep.Gauss`,
`Max.Hypotheses.PolyMax.Offplane.Side.Sweep.Mix`.

Plan: `DERIV.md` 5.5: the two representations of 5.1 pointwise in w, Tonelli, `gauss_integral`,
`mix_lintegral`; integrability from the finiteness of the lower integral.

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side.Sweep

open MeasureTheory Set Real

set_option autoImplicit false

/-- For positive δ and c and a point a of the plane, the inverse cube of
√((δ w.1 - a.1)² + (w.2 - a.2)² + c²) is an integrable function of w. -/
theorem kernel_integrable {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (a : ℝ × ℝ) :
    Integrable (fun w : ℝ × ℝ =>
      1 / Real.sqrt ((δ * w.1 - a.1) ^ 2 + (w.2 - a.2) ^ 2 + c ^ 2) ^ 3)

/-- The sweep in coordinates. For positive δ, c, h and points a, b of the plane, the integral
over w of δ c / (2π) over the cube of √((δ w.1 - a.1)² + (w.2 - a.2)² + c²) and over
√((δ w.1 - b.1)² + (w.2 - b.2)² + h²) is 1 / √((a.1 - b.1)² + (a.2 - b.2)² + (c + h)²). -/
theorem kernel_integral {δ c h : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hh : 0 < h) (a b : ℝ × ℝ) :
    ∫ w : ℝ × ℝ, δ * c / (2 * π) /
        Real.sqrt ((δ * w.1 - a.1) ^ 2 + (w.2 - a.2) ^ 2 + c ^ 2) ^ 3 /
        Real.sqrt ((δ * w.1 - b.1) ^ 2 + (w.2 - b.2) ^ 2 + h ^ 2) =
      1 / Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 + (c + h) ^ 2)

end Max.Hypotheses.PolyMax.Offplane.Side.Sweep
```

### 4.15 `Sweep/Point.lean` (new)

Purpose: the density `poisson` of the sweep of a point of space onto the wall, its sign,
continuity and integrability, and the sweep of the potential of a unit charge.

Imports: `Max.Hypotheses.PolyMax.Offplane.Side.Unit`,
`Max.Hypotheses.PolyMax.Offplane.Side.Wall`,
`Max.Hypotheses.PolyMax.Offplane.Side.Sweep.Plane`.

Plan: `DERIV.md` 5.6: coordinates of space by `lift_surj`, the distances of 2.1,
`kernel_integrable` and `kernel_integral`; `poisson_mul_integrable` is `Integrable.bdd_mul`.

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {v e s x : Space} {b : ℝ} {k l : Fin n}

/-- The density on the coordinates σ of the wall of the sweep of a unit charge at s: half
the distance between sites k and l, times the distance -⟪e, s - p k⟫ / ‖e‖ from s to the
wall, over 2π times the cubed distance from s to the point of the wall. -/
def poisson (p : Fin n → Space) (k l : Fin n) (e v s : Space) (σ : ℝ × ℝ) : ℝ :=
  ‖p l - p k‖ / 2 * (-⟪e, s - p k⟫ / ‖e‖) / (2 * Real.pi * dist s (wall p k l v σ) ^ 3)

/-- For a point s with ⟪e, s - p k⟫ ≤ 0 the density of its sweep is nonnegative. -/
theorem poisson_nonneg (below : ⟪e, s - p k⟫ ≤ 0) (σ : ℝ × ℝ) : 0 ≤ poisson p k l e v s σ

/-- For e orthogonal to v and to p l - p k and a point s with ⟪e, s - p k⟫ < 0, the density
of the sweep of s is a continuous function of the coordinates of the wall. -/
theorem poisson_continuous (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0)
    (below : ⟪e, s - p k⟫ < 0) : Continuous (poisson p k l e v s)

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b, distinct sites k, l, e nonzero
and orthogonal to v and to p l - p k, and a point s with ⟪e, s - p k⟫ < 0, the density of
the sweep of s is integrable over the coordinates of the wall. -/
theorem poisson_integrable (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) : Integrable (poisson p k l e v s)

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b, distinct sites k, l, e nonzero
and orthogonal to v and to p l - p k, and a point s with ⟪e, s - p k⟫ < 0: the density of
the sweep of s times a continuous bounded function g of the coordinates of the wall is
integrable. -/
theorem poisson_mul_integrable (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) {g : ℝ × ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (bound : ∀ σ, |g σ| ≤ C) : Integrable (fun σ => poisson p k l e v s σ * g σ)

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b, distinct sites k, l, e nonzero
and orthogonal to v and to p l - p k, a point s with ⟪e, s - p k⟫ < 0 and a point x with
0 < ⟪e, x - p k⟫: the density of the sweep of s times the potential at x of a unit charge at
the point of the wall is integrable. -/
theorem newton_integrable (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫) :
    Integrable (fun σ => poisson p k l e v s σ * newton (wall p k l v σ) x)

/-- The sweep of the potential. For a unit vector v, the sites in the plane ⟪v, ·⟫ = b,
distinct sites k, l, e nonzero and orthogonal to v and to p l - p k, a point s with
⟪e, s - p k⟫ < 0 and a point x with 0 < ⟪e, x - p k⟫: the integral over the wall of the
density of the sweep of s times the potential at x of a unit charge at the point of the wall
is the potential at x of a unit charge at s. -/
theorem swept_newton (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫) :
    ∫ σ, poisson p k l e v s σ * newton (wall p k l v σ) x = newton s x

end
end Max.Hypotheses.PolyMax.Offplane.Side
```

### 4.16 `Sweep/Push.lean` (new)

Purpose: the sweep of the field and of the second derivative of the potential of a unit
charge, along any direction of space.

Imports: `Max.Hypotheses.PolyMax.Offplane.Side.Sweep.Point`,
`Mathlib.Analysis.Calculus.ParametricIntegral`.

Plan: `DERIV.md` section 6: `hasDerivAt_integral_of_dominated_loc_of_deriv_le` along a line,
twice, with the bounds 4 ‖ξ‖/h² and 32 ‖ξ‖²/h³ times `poisson`; the first use differentiates
`swept_newton`, the second `swept_push`. A private lemma for the points x + τ • ξ with
|τ| < h/(2 (‖ξ‖ + 1)) (they stay above the wall, at distance at least h/2 from it) serves
both.

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {v e s x : Space} {b : ℝ} {k l : Fin n}

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b, distinct sites k, l, e nonzero
and orthogonal to v and to p l - p k, a point s with ⟪e, s - p k⟫ < 0, a point x with
0 < ⟪e, x - p k⟫ and a direction ξ: the density of the sweep of s times the component along
ξ of the field at x of a unit charge at the point of the wall is integrable. -/
theorem push_integrable (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫) (ξ : Space) :
    Integrable (fun σ => poisson p k l e v s σ * push (wall p k l v σ) x ξ)

/-- The sweep of the field. For a unit vector v, the sites in the plane ⟪v, ·⟫ = b, distinct
sites k, l, e nonzero and orthogonal to v and to p l - p k, a point s with
⟪e, s - p k⟫ < 0, a point x with 0 < ⟪e, x - p k⟫ and a direction ξ: the integral over the
wall of the density of the sweep of s times the component along ξ of the field at x of a
unit charge at the point of the wall is that of a unit charge at s. -/
theorem swept_push (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫) (ξ : Space) :
    ∫ σ, poisson p k l e v s σ * push (wall p k l v σ) x ξ = push s x ξ

/-- For a unit vector v, the sites in the plane ⟪v, ·⟫ = b, distinct sites k, l, e nonzero
and orthogonal to v and to p l - p k, a point s with ⟪e, s - p k⟫ < 0, a point x with
0 < ⟪e, x - p k⟫ and a direction ξ: the density of the sweep of s times the second
derivative along ξ of the potential at x of a unit charge at the point of the wall is
integrable. -/
theorem bend_integrable (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫) (ξ : Space) :
    Integrable (fun σ => poisson p k l e v s σ * bend (wall p k l v σ) x ξ)

/-- The sweep of the second derivative. For a unit vector v, the sites in the plane
⟪v, ·⟫ = b, distinct sites k, l, e nonzero and orthogonal to v and to p l - p k, a point s
with ⟪e, s - p k⟫ < 0, a point x with 0 < ⟪e, x - p k⟫ and a direction ξ: the integral over
the wall of the density of the sweep of s times the second derivative along ξ of the
potential at x of a unit charge at the point of the wall is that of a unit charge at s. -/
theorem swept_bend (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ⟪e, s - p k⟫ < 0) (above : 0 < ⟪e, x - p k⟫) (ξ : Space) :
    ∫ σ, poisson p k l e v s σ * bend (wall p k l v σ) x ξ = bend s x ξ

end
end Max.Hypotheses.PolyMax.Offplane.Side
```

### 4.17 `Cloud.lean` (new)

Purpose: the density of the sweep of the configuration and the three statements the assembly
needs.

Imports: `Max.Hypotheses.PolyMax.Offplane.Side.Sweep.Push`.

Plan: `DERIV.md` section 7: first the sweep of `defect` and of `curve` for one point of space
below the wall (through `balance_eq`, which writes `balance` with two values of `push`), then
finite sums with `defect_sum` and `curve_sum`.

```lean
namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge Line MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e : Space} {b : ℝ} {k l : Fin n}

/-- The density on the coordinates σ of the wall of the sweep of the configuration: the sum
over the sites of the charge with zero at sites k and l times the density of the sweep of the
site. -/
def cloud (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (e v : Space) (σ : ℝ × ℝ) : ℝ :=
  ∑ j, charges q k l 0 j * poisson p k l e v (p j) σ

/-- With every site other than k and l carrying a positive charge and lying strictly on the
side of -e of the line through sites k and l, the density of the sweep of the configuration
is nonnegative. -/
theorem cloud_nonneg (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0) (σ : ℝ × ℝ) :
    0 ≤ cloud p q k l e v σ

/-- The sweep of the defect. Let v be a unit vector, the sites lie in the plane ⟪v, ·⟫ = b,
sites k and l be distinct, e be nonzero and orthogonal to v and to p l - p k, and every other
site lie strictly on the side of -e of the line through sites k and l. For z, z' in the upper
half-plane the density of the sweep times the defect of a unit charge at the point of the
wall, from the point of z to the point of z', is integrable, and its integral is the positive
potential at z, plus the product of the charge map at z with the difference of the chart at
z' and z, minus the positive potential at z'. -/
theorem swept_defect (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0) {z z' : ℝ × ℝ}
    (hz : z ∈ upperHalf) (hz' : z' ∈ upperHalf) :
    Integrable (fun σ => cloud p q k l e v σ *
        defect p k l (wall p k l v σ) (place p k l e z) (place p k l e z')) ∧
      ∫ σ, cloud p q k l e v σ *
          defect p k l (wall p k l v σ) (place p k l e z) (place p k l e z') =
        pot p q k l e z + dot (charge p q k l e z) (chart p k l e z' - chart p k l e z) -
          pot p q k l e z'

/-- The sweep of the second derivative. Let v be a unit vector, the sites lie in the plane
⟪v, ·⟫ = b, sites k and l be distinct, e be nonzero and orthogonal to v and to p l - p k,
and every other site lie strictly on the side of -e of the line through sites k and l. For z
in the upper half-plane and a direction ξ the density of the sweep times `curve` at the
point of z along ξ of a unit charge at the point of the wall is integrable, and its integral
is the second derivative along ξ, at the point of z, of the potential of the charges with
the opposite of the charge map of z at sites k and l. -/
theorem swept_curve (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) (ξ : Space) :
    Integrable (fun σ => cloud p q k l e v σ *
        curve p k l (wall p k l v σ) (place p k l e z) ξ) ∧
      ∫ σ, cloud p q k l e v σ * curve p k l (wall p k l v σ) (place p k l e z) ξ =
        iteratedFDeriv ℝ 2 (potential (charges q k l (charge p q k l e z)) p)
          (place p k l e z) ![ξ, ξ]

/-- Let v be a unit vector, the sites lie in the plane ⟪v, ·⟫ = b, sites k and l be distinct,
e be nonzero and orthogonal to v and to p l - p k, and every other site lie strictly on the
side of -e of the line through sites k and l. For z in the upper half-plane the density of
the sweep times each edge weight at the point of z is integrable over the wall. -/
theorem swept_edge (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) (i j : Fin 3) :
    Integrable (fun σ => cloud p q k l e v σ * edge p k l v (place p k l e z) σ i j)

end
end Max.Hypotheses.PolyMax.Offplane.Side
```

### 4.18 `Count.lean` (assembly, written)

Purpose: the certificate of the configuration, the nonnegative graph form on the region, the
support inequality (GK), and T1.

Imports: `Max.Hypotheses.PolyMax.Offplane.Side.Certificate`,
`Max.Hypotheses.PolyMax.Offplane.Side.Cloud`, `Max.Hypotheses.PolyMax.Offplane.Side.Crest`
(their stubs for now).

The file is in the tree. Its statements:

```lean
/-- The edge weight of atoms i and j of the configuration at a point x: the integral over the
wall of the density of the sweep times the edge weight of the point of the wall. -/
def link (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (e v x : Space) (i j : Fin 3) : ℝ :=
  ∫ σ, cloud p q k l e v σ * edge p k l v x σ i j

/-- For a family g of functions on the wall indexed by two atoms, each integrable, and reals
a i j, the sum of g i j times a i j is integrable and its integral is the sum of the
integrals of g i j times a i j. -/
private theorem integral_form {g : ℝ × ℝ → Fin 3 → Fin 3 → ℝ}
    (hg : ∀ i j, Integrable (fun σ => g σ i j)) (a : Fin 3 → Fin 3 → ℝ) :
    Integrable (fun σ => ∑ i, ∑ j, g σ i j * a i j) ∧
      ∫ σ, ∑ i, ∑ j, g σ i j * a i j = ∑ i, ∑ j, (∫ σ, g σ i j) * a i j

/-- The certificate. Let v be a unit vector, the sites lie in the plane ⟪v, ·⟫ = b, sites k
and l be distinct, e be nonzero and orthogonal to v and to p l - p k, and every other site
carry a positive charge and lie strictly on the side of -e of the line through sites k and
l. For z, z' in the upper half-plane, half the sum of the edge weights of the configuration
at the point of z times the base kernel at the ratios of the two points, plus half the sum
of those at the point of z' times the tip kernel at the ratios, is at most the positive
potential at z, plus the product of the charge map at z with the difference of the chart at
z' and z, minus the positive potential at z'. -/
theorem certificate (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0)
    {z z' : ℝ × ℝ} (hz : z ∈ upperHalf) (hz' : z' ∈ upperHalf) :
    1 / 2 * ∑ i, ∑ j, link p q k l e v (place p k l e z) i j *
          baseKernel (ratio p k l (place p k l e z) (place p k l e z') i)
            (ratio p k l (place p k l e z) (place p k l e z') j) +
        1 / 2 * ∑ i, ∑ j, link p q k l e v (place p k l e z') i j *
          tipKernel (ratio p k l (place p k l e z) (place p k l e z') i)
            (ratio p k l (place p k l e z) (place p k l e z') j) ≤
      pot p q k l e z + dot (charge p q k l e z) (chart p k l e z' - chart p k l e z) -
        pot p q k l e z'

/-- Let v be a unit vector, the sites lie in the plane ⟪v, ·⟫ = b, sites k and l be distinct,
e be nonzero and orthogonal to v and to p l - p k, and every other site lie strictly on the
side of -e of the line through sites k and l. For z in the region the edge weights of the
configuration at the point of z have a nonnegative graph form: for any three reals d the sum
of the edge weights times (d i - d j)² is nonnegative. -/
theorem link_form_nonneg (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0) {z : ℝ × ℝ}
    (hz : z ∈ region p q k l e) (d : Fin 3 → ℝ) :
    0 ≤ ∑ i, ∑ j, link p q k l e v (place p k l e z) i j * (d i - d j) ^ 2

/-- The support inequality. Let v be a unit vector, the sites lie in the plane ⟪v, ·⟫ = b,
sites k and l be distinct, e be nonzero and orthogonal to v and to p l - p k, and every other
site carry a positive charge and lie strictly on the side of -e of the line through sites k
and l. For z, z' in the region, the potential of the charges `charge z` is at the point of
z' at most its value at the point of z. -/
theorem support (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0) :
    ∀ z ∈ region p q k l e, ∀ z' ∈ region p q k l e,
      potential (charges q k l (charge p q k l e z)) p (place p k l e z') ≤
        potential (charges q k l (charge p q k l e z)) p (place p k l e z)

/-- One-sided configurations. Let v be a unit vector, the sites lie in the plane
⟪v, ·⟫ = b, sites k and l be distinct, e be nonzero and orthogonal to v and to p l - p k,
every other site carry a positive charge and lie strictly on the side of -e of the line
through sites k and l, and some other site exist. Then for every pair c of nonnegative
numbers at most one equilibrium of the charges with -c.1 at site k and -c.2 at site l has
weights of nonpositive sum and second derivative of the potential negative on every nonzero
vector orthogonal to v. -/
theorem one_sided (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0)
    (other : ∃ j, j ≠ k ∧ j ≠ l) {c : ℝ × ℝ} (c1 : 0 ≤ c.1) (c2 : 0 ≤ c.2) :
    {x ∈ light p (charges q k l c) | ∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 →
      iteratedFDeriv ℝ 2 (potential (charges q k l c) p) x ![w, w] < 0}.Subsingleton

/-- Let v be a unit vector, the sites lie in the plane ⟪v, ·⟫ = b, sites k and l be distinct
and carry charges q k ≤ 0 and q l ≤ 0, e be nonzero and orthogonal to v and to p l - p k,
every other site carry a positive charge and lie strictly on the side of -e of the line
through sites k and l, and some other site exist. Then at most one equilibrium has weights of
nonpositive sum and second derivative of the potential negative on the nonzero vectors
orthogonal to v. -/
theorem crest_any (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) (hk : q k ≤ 0) (hl : q l ≤ 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0)
    (other : ∃ j, j ≠ k ∧ j ≠ l) :
    {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0}.Subsingleton

/-- Let v be a unit vector, the sites lie in the plane ⟪v, ·⟫ = b, sites k and l be distinct
and carry charges q k ≤ 0 and q l ≤ 0, e be nonzero and orthogonal to v and to p l - p k,
every other site carry a positive charge and lie strictly on the side of -e of the line
through sites k and l, and some other site exist. Then the equilibria with weights of
nonpositive sum and second derivative of the potential negative on the nonzero vectors
orthogonal to v number at most one. -/
theorem crest_encard (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) (hk : q k ≤ 0) (hl : q l ≤ 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) (below : ∀ j, j ≠ k → j ≠ l → ⟪e, p j - p k⟫ < 0)
    (other : ∃ j, j ≠ k ∧ j ≠ l) :
    {x ∈ light p q | ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0}.encard ≤ 1
```

## 5. The reviewer's style items

The review of `Chart.lean` (`max.DM8sVN6I`) found it sound and listed style items. Where each
is settled:

| Item | Settled in |
| --- | --- |
| four lemmas without a docstring (`stepL_apply` and three more) | stubs of 4.2, 4.3 |
| redundant `kl' : k ≠ l` | dropped (4.3, 4.4); `index_ne` (4.2) |
| redundant `away` in `crest_iff_region` | dropped (4.3) |
| generic names `differentiableAt`, `indep`, `cramer`, `perp_zero`, `upper` | renamed (4.2, 4.3) |
| `charges_each` repeats the local `each` of `potential_charges` | 4.2 |
| part 1 (concavity) is not used by the main line | not ported (4.1) |
| one file of 1290 lines | four files (4.1 to 4.4) |

The names of `Full.lean` (`h2`, `S5`, `A1`, `gram`, `cst`, `k0`) are replaced by descriptive
ones (4.5 to 4.7), and its statements get docstrings that name every hypothesis (the stubs
have them).

## 6. What stays in Scratch

`Scratch/Maxima/Bridge/Chart.lean` (with its part 1 on concavity and `support_of_concave`),
`Scratch/Maxima/Support/Core.lean` (with `pairing_nonneg`, `swap3`, `gk_abstract`) and
`Scratch/Maxima/Support/Wall.lean` (with the derivatives in the chart) stay as they are: they
are the record of round two. This directory keeps `DESIGN.md`, `DERIV.md`, `README.md` and the
three `Float` programs.
