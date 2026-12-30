# Side: design of the Lean formalisation of T1 (M ≤ 1 for one-sided configurations)

Fifteenth session (19 December 2026). Round two proved (GK) and T1 for one-sided
configurations on paper, with the algebra of one source in Lean (`../Support/`) and T1
conditional on (GK) in Lean (`../Bridge/`). This directory is the design of the complete
formalisation: eighteen files under `Offplane/Side/` of the library, to be written in
parallel against axiom stubs. Nothing here is proved beyond what is said below; the stubs are
axioms and the programs are evidence.

* `DESIGN.md`: the planned files, their definitions and statements in Lean, the DAG, the
  source to port or the proof plan of each file, and the rules for the authors.
* `DERIV.md`: every formula the files need, with signs and constants: the frame and Stewart,
  the charge map of a unit charge by the rule of Cramer, a unit charge on the wall, the sweep
  (every integral and the antiderivative), the bounds for differentiating under the integral,
  the assembly.
* `Quadrature.lean`, `WallCheck.lean`, `SweepCheck.lean`: Lean `Float` programs that sample
  the planned statements.

In the library tree, not yet part of the gated library:

* `Offplane/Side/Stub/`: seventeen modules, one per planned file that another file imports,
  with the definitions in full and the statements as axioms (141 axioms).
* `Offplane/Side/Count.lean`: the last file, proved against the stubs: the certificate of the
  configuration (`certificate`), the nonnegative graph form on the region
  (`link_form_nonneg`), the support inequality (`support`, (GK)) and T1 (`one_sided`,
  `crest_any`, `crest_encard`).

## Sources

* `/Volumes/helio-clytie/scratch/max/tmp/max.XqJaaw2x` (prover of round two; `REPORT.txt` is
  `../Support/reports/Support.txt`, `lean/Full.lean` is `../Support/Core.lean`) and
  `max.JT447p3q` (its verifier; `lean/Wall32.lean` is `../Support/Wall.lean`).
* `/Volumes/helio-clytie/scratch/max/tmp/max.EqVEivMQ` (`Chart.lean`, now
  `../Bridge/Chart.lean`) and its review `max.DM8sVN6I`.
* This design ran in `/Volumes/helio-clytie/scratch/max/tmp/max.Jh6YyWjE`: the binaries and
  the logs of the programs, the Lean checks `CheckChart.lean`, `CheckCore.lean`,
  `CheckUnit.lean`, `Ax.lean` named below, and the template `design.tpl.md` with the script
  `gen_design.pl` that fills the code blocks of `DESIGN.md` from the stubs.

## Lean

From `proofs/`, with the scratch environment of `AGENTS.md`:

    lake build Max.Hypotheses.PolyMax.Offplane.Side.Count
    lake env lean -DwarningAsError=true Max/Hypotheses/PolyMax/Offplane/Side/Count.lean

The first builds the seventeen stubs and the assembly (3043 jobs, no error); the second is
silent. `#print axioms` of `one_sided`, `crest_any`, `crest_encard` (`Ax.lean`) gives
`propext`, `Classical.choice`, `Quot.sound` and the stub axioms `baseKernel_pairing`,
`cloud_nonneg`, `crest_of_support`, `index_ne`, `place_level`, `potential_charges`,
`ratio_pos`, `swept_curve`, `swept_defect`, `swept_edge`, `tilt_surj`, `tipKernel_pairing`,
`wall_certificate`, `wall_curve`.

## What backs each stub statement

| Stub | Statements | Backed by |
| --- | --- | --- |
| `Support`, `Place`, `Charge`, `Crest` | 49 | Lean: instances of the theorems of `Chart.lean` |
| `Kernel`, `Loewner`, `Source` | 33 | Lean: instances of the theorems of `Full.lean` |
| `Unit` | 13 | Lean proofs of 8; `WallCheck` for 11; `newton_pos` immediate |
| `Wall` | 14 | `WallCheck` for 10 |
| `Certificate` | 5 | `WallCheck` for all |
| `Sweep/Line` | 4 | `Quadrature` for the two integrals |
| `Sweep/Mix` | 1 | `Quadrature` |
| `Sweep/Gauss` | 6 | `Quadrature` for the three integrals |
| `Sweep/Plane` | 2 | `Quadrature`; the mass of the kernel in `SweepCheck` |
| `Sweep/Point` | 6 | `SweepCheck` for `swept_newton`, the mass and the sign |
| `Sweep/Push` | 4 | `SweepCheck` for `swept_push` and `swept_bend` |
| `Cloud` | 4 | `SweepCheck`: the sign, the two integrals, `swept_edge` through `link` |

Lean checks (files in `max.Jh6YyWjE`, each compiled with `lake env lean` from `proofs/`, no
error):

* `CheckChart.lean`: the body of `Chart.lean`, then `example : @Side.d = @d := rfl` for each of
  the 13 definitions of the four stubs and `example : type_of% @Side.name := @name` for each of
  their 49 statements (with the dropped hypotheses supplied: `kl'` is `fun h => kl (h ▸ rfl)`,
  the `away` of `crest_iff_region` is `(mem_iff.mp eq).1`).
* `CheckCore.lean`: the same with the body of `Full.lean` for the 10 definitions and the 33
  statements of `Kernel`, `Loewner`, `Source`.
* `CheckUnit.lean`: proofs against the stubs of `chart_eq`, `potential_eq_sum`, `field_inner`,
  `hessian_eq_sum`, `balance_eq`, `chargeAt_eq_sum`, `defect_sum`, `curve_sum`, compiled with
  `-DwarningAsError=true`. They are copied in section 4.8 of `DESIGN.md`.
* `LintTest2.lean`: the scalar identities behind `defect_wall` and `atoms_ratio`, with and
  without the hypotheses that the distances from the point of z' are nonzero. Both forms
  compile, so the two statements take any z' (`DERIV.md` 2.5 and 4.3); `WallCheck` samples
  them for z' in the upper half-plane.

A hypothesis that a proof does not reference is an error under `-DwarningAsError=true`, so
the new statements were pruned of hypotheses that their planned proofs do not use
(`DESIGN.md` section 1).

Statements with no check, all qualitative: `wall_continuous`, `lift_surj`, `ne_wall`,
`edge_continuous` (`Wall`); `newton_pos` (`Unit`); the six integrability statements of
`Sweep/Line`, `Sweep/Gauss`, `Sweep/Plane` (the programs find finite integrals);
`poisson_continuous`, `poisson_integrable`, `poisson_mul_integrable`, `newton_integrable`
(`Sweep/Point`); `push_integrable`, `bend_integrable` (`Sweep/Push`); the integrability halves
of `swept_defect`, `swept_curve` and `swept_edge` (`Cloud`). `DERIV.md` argues each one.

## Programs

The three programs transcribe the definitions of the stubs. Each identity is reported as the
largest relative difference of its two sides over the samples, each inequality as its least
margin. Compile from `proofs/`, for example

    lake env lean -c $TMPDIR/wallCheck.c Max/Hypotheses/PolyMax/Scratch/Maxima/Side/WallCheck.lean
    $HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin/leanc -O2 $TMPDIR/wallCheck.c \
      -o $TMPDIR/wallCheck

and likewise `quadrature` from `Quadrature.lean` and `sweepCheck` from `SweepCheck.lean`.

### `Quadrature.lean`: the integrals of `Sweep/Line`, `Sweep/Gauss`, `Sweep/Mix`, `Sweep/Plane`

`quadrature SEED N PANELS`. Random A in [0, 20], c, h in [e^-2.5, e^1.5] for the line
integrals and in [0.4, 2] for the double integrals, δ in [0.3, 3], points a, b in
[-1.5, 1.5]². Runs `quadrature 1 40 100` and `quadrature 2 40 200` (logs `quadrature.log`):

| Statement | seed 1, 100 panels | seed 2, 200 panels |
| --- | --- | --- |
| `quartic_integral` | 4.73e-14 | 1.52e-15 |
| `root_integral` | 4.73e-14 | 1.52e-15 |
| `quartic_integral` at A = 0, h = c | 9.35e-16 | 1.50e-15 |
| `sqrt_mul_exp_integral` | 1.50e-15 | 2.00e-15 |
| `exp_div_sqrt_integral` | 3.40e-16 | 2.92e-16 |
| `gauss_integral` | 1.03e-15 | 1.16e-15 |
| `mix_lintegral` | 3.47e-14 | 1.22e-15 |
| `kernel_integral` | 7.01e-16 | 8.44e-16 |
| antiderivative of `DERIV.md` 5.4: factorization of the quartic | 1.65e-15 | 1.06e-14 |
| antiderivative: derivative by central differences | 1.87e-8 | 5.16e-8 |
| antiderivative: limit at infinity | 2.69e-14 | 3.72e-14 |

### `WallCheck.lean`: `Unit`, `Wall`, `Certificate`

`wallCheck SEED N`. A sample is a random frame (‖p l - p k‖ in [0.5, 3], ‖e‖ in [0.4, 2.5],
v of either sign), three more sites on the side of -e with charges in [0.2, 3], z and z' in
[-3, 3] × [0.2, 2.5], σ in [-4, 4] × [-3, 3], heights in [-2, 2], points and directions of
space. Runs `wallCheck 1 200000` and `wallCheck 2 200000` (log `wallCheck2.log`):

| Statement | seed 1 | seed 2 |
| --- | --- | --- |
| `lift_sub_wall` | 2.15e-15 | 1.39e-15 |
| `dist_lift_wall_sq` | 1.25e-14 | 1.71e-14 |
| `dist_place_wall_sq` | 1.45e-14 | 1.82e-14 |
| `dist_lift_sq` | 1.59e-14 | 1.80e-14 |
| `lift_side` | 6.60e-14 | 1.48e-13 |
| `stewart` | 3.31e-14 | 7.01e-14 |
| `atoms_ratio` | 3.82e-16 | 3.67e-16 |
| `balance_wall` | 3.00e-10 | 4.42e-10 |
| `defect_wall` | 6.83e-11 | 2.07e-10 |
| `wall_curve` | 1.34e-9 | 1.30e-9 |
| `tilt_surj` (ξ built by the rule of Cramer) | 7.33e-13 | 5.04e-13 |
| `balance_eq` | 3.31e-10 | 5.02e-10 |
| `potential_eq_sum` | 8.48e-13 | 3.48e-11 |
| `field_inner` | 5.37e-11 | 7.76e-11 |
| `chargeAt_eq_sum` | 3.11e-9 | 2.22e-9 |
| `defect_sum` | 2.89e-12 | 9.35e-12 |
| `hessian_eq_sum` against second differences | 1.82e-7 | 1.29e-7 |
| `curve_sum` against second differences | 4.40e-7 | 3.76e-7 |
| `newton_hasDerivAt` against central differences | 2.56e-11 | 2.70e-11 |
| `push_hasDerivAt` against central differences | 1.53e-10 | 1.57e-10 |
| field of the charges of the charge map (`equilibrium_iff`) | 4.55e-14 | 6.66e-14 |
| `height_le_dist`, least margin | 2.41e-5 | 6.53e-6 |
| `wall_certificate`, least margin | 7.51e-16 | 1.94e-16 |
| `abs_push_le`, least margin | 2.15e-6 | 7.20e-6 |
| `abs_bend_le`, least margin | 1.99e-3 | 1.43e-3 |
| `ratio_pos`, least ratio | 3.07e-2 | 2.69e-2 |
| `edge_bound`, largest \|edge\| √(1 + \|σ\|²), σ up to 10⁶ | 3.78e6 | 1.14e6 |
| samples with a negative atom | 161427 | 161300 |

The differences near 1e-9 are rounding in samples where the Gram determinant or a sum of
atoms cancels; the identities of differences are limited by the finite differences. No
inequality fails. The row of `edge_bound` is taken over points σ of the wall of size up to
10⁶: the product stays below the M² κ^(-5/2) of `DERIV.md` 2.6, which is large when sites k
and l are close, so the edge weights are bounded (they decay like 1/|σ|).

The margin of `wall_certificate` is relative to the sum of the sizes of the terms of both
sides. It is tiny when the three ratios are within a few percent of each other (z' near z):
there both sides vanish to second order and agree to higher order, so the certificate is
tight; the margin never came out negative.

### `SweepCheck.lean`: `Sweep/Point`, `Sweep/Push`, `Cloud`, and `Count` end to end

`sweepCheck SEED NPOINT NCLOUD PANELS POINTS`. A point sample is a random frame, a point s of
space at distance in [0.4, 2] below the wall and a point x of space at distance in [0.4, 2]
above it, both off the plane of the sites, and a direction of space. A configuration sample
is a frame, three positive sites below with charges in [0.3, 3], and two points of the upper
half-plane, taken in the region when 4000 candidates contain two points of it. Runs (logs
`sweepCheck.log`, `sweepCheck1b.log`, `sweepCheck1c.log`); the first three columns are the
same samples at three resolutions:

| Statement | `1 40 40 100 200` | `1 40 40 200 400` | `1 40 0 400 800` | `2 20 20 200 400` |
| --- | --- | --- | --- | --- |
| mass of `poisson` | 7.01e-14 | 6.79e-14 | 1.63e-13 | 6.79e-14 |
| `swept_newton` | 4.16e-10 | 9.70e-13 | 3.17e-14 | 2.10e-14 |
| `swept_push` | 1.03e-6 | 3.07e-9 | 5.35e-13 | 2.84e-14 |
| `swept_bend` | 3.97e-5 | 1.11e-7 | 1.94e-10 | 4.60e-14 |
| `swept_defect` | 2.06e-10 | 5.58e-15 | | 1.58e-16 |
| `swept_curve` against the sum of `bend` | 1.04e-9 | 2.11e-14 | | 6.05e-15 |
| `swept_curve` against second differences | 2.14e-8 | 2.14e-8 | | 5.39e-10 |
| `wall_curve` with `swept_curve` | 5.53e-10 | 2.97e-14 | | 1.08e-14 |
| `cloud_nonneg`, least density met | 4.70e-4 | 4.70e-4 | | 7.79e-4 |
| `certificate`, least margin | 4.07e-7 | 4.07e-7 | | 9.31e-8 |
| `link_form_nonneg`, least eigenvalue over trace | 6.98e-3 | 6.98e-3 | | 1.00e-2 |
| `support`, least margin | 4.43e-5 | 4.43e-5 | | 6.36e-5 |
| pairs in the region | 34 of 40 | 34 of 40 | | 20 of 20 |

The differences of the sweeps fall with the resolution as quadrature errors do (the worst
samples have s and x far apart along the wall and close to it), and reach rounding. The
second differences limit one row. `certificate`, `link_form_nonneg` and `support` are the
statements of `Count.lean`, sampled with `link` computed by quadrature: they hold with
positive margins on every sample.
