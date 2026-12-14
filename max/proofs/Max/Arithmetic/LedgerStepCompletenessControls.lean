import Max.Arithmetic.LedgerStepCompleteness

/-!
# Refusals and controls for the remesh step checker

Write `t = 3 ^ 42`, `u = 3 ^ 41` and `s = 2 ^ 64 + 1 = 18446744073709551617`. The refusal
fixtures `tiny`, `singular` and `order` have dimension 2 and weight `a = 1`, and `tiny_tables`,
`singular_tables` and `order_tables` check the 2 × 2 criteria for `0 ≺ D ⪯ G`, under which `G`,
`D` and `h` can be realized as Gram data of a family; that realization is not formalized here.
`tiny_definite` and `order_definite` check that their `W` is positive definite.

Refusals for every factor. The model `Table` takes any positive denominator, while the public
Rust `Square` and `Vector` take a `NonZeroU64`, below `2 ^ 64`. The refusals bound the relevant
factor denominator by a number above `2 ^ 64`, so they cover every factor of the public type.
* `tiny` decodes to `W = t⁻¹ [[1, 2], [2, 5]]`, positive definite with a first row that is not
  diagonally dominant (`tiny_definite`). `tiny_refused`: for every `L` and `d` whose pivot
  denominator is below `t`, `check` does not accept. In the proof, the first pivot is a multiple
  of the inverse pivot denominator and at most `W 0 0 = t⁻¹`, hence zero, and then row 0 of `W`
  would have to be dominant (`entry_le_of_check`). `tiny_wide_accepted`: `tinyWide`, with the
  pivot denominator `t` outside the public type, carries the exact factor
  `L = [[1, 0], [2, 1]]`, `d = (t⁻¹, t⁻¹)`, so `E = 0`, and is accepted.
  `tiny_multiple_accepted`: `tinyMultiple` decodes to `t W = [[1, 2], [2, 5]]` and is accepted
  with `L = [[1, 0], [2, 1]]`, `d = (1, 0)`, which leave `E = [[0, 0], [0, 1]]`.
* `singular` decodes to `W = [[s, 1], [1, 1/s]]`, singular with kernel vector `(1, -s)`.
  `singular_refused`: for every `L` and `d` whose lower denominator is below `s`, `check` does
  not accept. In the proof, acceptance would force `E = 0` (`excess_eq_zero_of_kernel`), so
  `d 0 = s` and `L 1 0 = 1/s`, which needs a lower denominator divisible by `s`.
  `rounded_singular_accepted` is the counterpart: `roundedSingular` decodes to a singular `W` of
  dimension 3 with the exact factor `L 1 0 = 1/4`, `d = (3/2, 3/2, 0)`, and the rounded factor
  `L = I`, `d = (1, 1, 0)` leaves a nonzero dominant residual and is accepted. `W` annihilates
  the third coordinate vector, and its leading 2 × 2 block is positive definite, so its kernel is
  spanned by that vector, which has zero entries.
* `order` decodes to `W = [[u⁻¹, 3⁻²²], [3⁻²², 3⁻²]]`, positive definite (`order_definite`).
  `order_refused`: for every factor whose pivot denominator is below `u`, `check` does not
  accept. `orderSwapped` has the tables of `order` with the two coordinates exchanged
  (`order_swapped_form`), and `order_swapped_accepted` accepts it with
  `L = [[1, 0], [3⁻²⁰, 1]]`, `d = (1/9, 0)`, which leave `E = [[0, 0], [0, 2 · 3⁻⁴²]]`.

Controls by kernel evaluation, for these fixtures.
* `monoStep` has `G = [[2, 3], [3, 7]]`, `D = [[2, 3], [3, 6]]`, `h = (1, 1)`, `c = 1`,
  `L = [[1, 0], [2, 1]]`, `d = (1, 0)`, so `W = [[1, 2], [2, 4]] = L diag(d) Lᵀ`.
  `mono_accepted`, `mono_raised` and `mono_refactored`: accepted at `c = 1` with `E = 0`,
  rejected in row 0 at `c = 2` with the same factor, and accepted at `c = 2` with `d = (3, 2)`,
  which leave `E = [[2, 2], [2, 2]]`. `D` is positive definite and not diagonally dominant.
* `negativeResidual` has dimension 1, `D = -1`, `G = 0`, `h = 0` and `c = 0`.
  `negative_residual_accepted`: accepted at `c = 0` with `L = 1`, `d = 0`, rejected in row 0 at
  `c = 1`. `negative_residual_form`: the form at `c = 1` is not positive semidefinite, so
  `formAt_posSemidef_of_le` needs its hypothesis on `D`.
* `zeroReadOne` and `zeroReadWide` differ only in the denominator of the zero read, `1` against
  `2 ^ 64 - 1`, and decode to the same rational tables (`zero_read_decodes`).
  `zero_read_accepted` and `zero_read_overflow`: the first is accepted and the second is refused
  with `overflow`, because the read denominator enters the clearing multiplier squared.
-/

namespace Max.LedgerStepReplay

open Matrix

set_option autoImplicit false

section Tiny

/-- The tables `G`, `D`, `h`, `a`, `c` of a step with `W = 3 ^ (-42) [[1, 2], [2, 5]]`: `a = 1`,
`h = 0` and `c = 2 ^ 62 / 3 ^ 21`, with the factor `L = I`, `d = 0`. -/
def tiny : Step where
  dimension := 2
  gram := ⟨[11946952361683090663, 5447160649656629710, 5447160649656629710,
    13617901624141574275], 1⟩
  residual := ⟨[141729450508370570471, 64620922753716422524, 64620922753716422524,
    161552306884291056310], 10460353203⟩
  read := ⟨[0, 0], 1⟩
  weightNumerator := 1
  weightDenominator := 1
  coefficientNumerator := 4611686018427387904
  coefficientDenominator := 10460353203
  lower := ⟨[1, 0, 0, 1], 1⟩
  pivots := ⟨[0, 0], 1⟩

/-- For this fixture: `W = 3 ^ (-42) [[1, 2], [2, 5]]`, with `3 ^ 42 = 109418989131512359209`. -/
theorem tiny_form : tiny.form (K := ℚ) =
    !![1 / 109418989131512359209, 2 / 109418989131512359209;
      2 / 109418989131512359209, 5 / 109418989131512359209] := by
  decide +kernel

/-- For this fixture: `0 < W 0 0`, `0 < det W` and `W 0 0 < |W 0 1|`, so `W` is positive definite
and its first row is not diagonally dominant. -/
theorem tiny_definite :
    let W : Matrix (Fin 2) (Fin 2) ℚ := tiny.form (K := ℚ)
    0 < W 0 0 ∧ 0 < W 0 0 * W 1 1 - W 0 1 * W 1 0 ∧ W 0 0 < |W 0 1| := by
  decide +kernel

/-- For this fixture: `0 < D 0 0`, `0 < det D`, `0 ≤ (G - D) 0 0`, `0 ≤ (G - D) 1 1` and
`0 ≤ det (G - D)`, so `0 ≺ D ⪯ G`. -/
theorem tiny_tables :
    let G := tiny.gram.square (K := ℚ) 2
    let D := tiny.residual.square (K := ℚ) 2
    0 < D 0 0 ∧ 0 < D 0 0 * D 1 1 - D 0 1 * D 1 0 ∧ 0 ≤ G 0 0 - D 0 0 ∧ 0 ≤ G 1 1 - D 1 1 ∧
      0 ≤ (G 0 0 - D 0 0) * (G 1 1 - D 1 1) - (G 0 1 - D 0 1) * (G 1 0 - D 1 0) := by
  decide +kernel

/-- For every lower table `lower` and every pivot table `pivots` whose denominator is below
`3 ^ 42`, in particular for every factor of the public type, `check` does not accept the tables of
`tiny` with that factor, although its `W` is positive definite. -/
theorem tiny_refused (lower pivots : Table)
    (grid : (pivots.denominator : ℕ) < 109418989131512359209) :
    check { tiny with lower := lower, pivots := pivots } ≠ .ok () := by
  intro accepted
  have form : ({ tiny with lower := lower, pivots := pivots } : Step).form (K := ℚ) =
      !![1 / 109418989131512359209, 2 / 109418989131512359209;
        2 / 109418989131512359209, 5 / 109418989131512359209] := tiny_form
  have bound := entry_le_of_check accepted ⟨0, by show 0 < 2; omega⟩ ⟨1, by show 1 < 2; omega⟩
    rfl (by
    rw [form]
    have : ((pivots.denominator : ℕ) : ℚ) < 109418989131512359209 := by exact_mod_cast grid
    change (1 / 109418989131512359209 : ℚ) * ((pivots.denominator : ℕ) : ℚ) < 1
    linarith) (by simp [Fin.ext_iff])
  rw [form] at bound
  change |(2 / 109418989131512359209 : ℚ)| ≤ 1 / 109418989131512359209 at bound
  norm_num at bound

/-- The tables of `tiny` with the factor `L = [[1, 0], [2, 1]]`, `d = (3 ^ (-42), 3 ^ (-42))`, whose
pivot denominator `3 ^ 42` the public type cannot hold. -/
def tinyWide : Step :=
  { tiny with lower := ⟨[1, 0, 2, 1], 1⟩, pivots := ⟨[1, 1], 109418989131512359209⟩ }

/-- For this fixture: the factor of `tinyWide` is exact, `E = 0`, and `check` accepts. -/
theorem tiny_wide_accepted : tinyWide.excess (K := ℚ) = 0 ∧ check tinyWide = .ok () := by
  decide +kernel

/-- A step with `W = [[1, 2], [2, 5]]`: `G = 11 I`, `D = (W + G) / 2`, `h = 0`, `a = c = 1`, and
the factor `L = [[1, 0], [2, 1]]`, `d = (1, 0)`. -/
def tinyMultiple : Step where
  dimension := 2
  gram := ⟨[11, 0, 0, 11], 1⟩
  residual := ⟨[12, 2, 2, 16], 2⟩
  read := ⟨[0, 0], 1⟩
  weightNumerator := 1
  weightDenominator := 1
  coefficientNumerator := 1
  coefficientDenominator := 1
  lower := ⟨[1, 0, 2, 1], 1⟩
  pivots := ⟨[1, 0], 1⟩

/-- For this fixture: the decoded `W` is `3 ^ 42` times that of `tiny`, the factor leaves the
residual `E = [[0, 0], [0, 1]]`, and `check` accepts. -/
theorem tiny_multiple_accepted :
    tinyMultiple.form (K := ℚ) = (109418989131512359209 : ℚ) • tiny.form ∧
      tinyMultiple.excess (K := ℚ) = !![0, 0; 0, 1] ∧ check tinyMultiple = .ok () := by
  decide +kernel

end Tiny

section Singular

/-- The tables of a step with `W = [[s, 1], [1, 1/s]]` for `s = 2 ^ 64 + 1`: `a = 1`,
`h = (1, 2)` and `c = 2 ^ 60 / 274177`, with `D` over `67280421310721`, where
`s = 274177 * 67280421310721`, and the factor `L = I`, `d = 0`. -/
def singular : Step where
  dimension := 2
  gram := ⟨[4611686018427387902, 2305843009213693949, 2305843009213693949,
    4611686018427387899], 1⟩
  residual := ⟨[184467440737095516170, 18446744073709551617, 18446744073709551617,
    36893488147419103226], 67280421310721⟩
  read := ⟨[1, 2], 1⟩
  weightNumerator := 1
  weightDenominator := 1
  coefficientNumerator := 1152921504606846976
  coefficientDenominator := 274177
  lower := ⟨[1, 0, 0, 1], 1⟩
  pivots := ⟨[0, 0], 1⟩

/-- For this fixture: `W = [[s, 1], [1, 1/s]]` with `s = 2 ^ 64 + 1`. -/
theorem singular_form : singular.form (K := ℚ) =
    !![18446744073709551617, 1; 1, 1 / 18446744073709551617] := by
  decide +kernel

/-- For this fixture: `0 ≺ D ⪯ G` by the criteria of `tiny_tables`. -/
theorem singular_tables :
    let G := singular.gram.square (K := ℚ) 2
    let D := singular.residual.square (K := ℚ) 2
    0 < D 0 0 ∧ 0 < D 0 0 * D 1 1 - D 0 1 * D 1 0 ∧ 0 ≤ G 0 0 - D 0 0 ∧ 0 ≤ G 1 1 - D 1 1 ∧
      0 ≤ (G 0 0 - D 0 0) * (G 1 1 - D 1 1) - (G 0 1 - D 0 1) * (G 1 0 - D 1 0) := by
  decide +kernel

/-- The kernel vector `(1, -s)` of the `W` of `singular`. -/
def singularKernel : Fin 2 → ℚ := ![1, -18446744073709551617]

/-- For this fixture: `W (1, -s) = 0`, no entry of `(1, -s)` is zero, and the two absolute values
differ. -/
theorem singular_kernel : singular.form (K := ℚ) *ᵥ singularKernel = 0 ∧
    (∀ i, singularKernel i ≠ 0) ∧ ∀ i j, i ≠ j → |singularKernel i| ≠ |singularKernel j| := by
  decide +kernel

/-- For every lower table `lower` whose denominator is below `2 ^ 64 + 1`, in particular for every
factor of the public type, and every pivot table, `check` does not accept the tables of
`singular` with that factor. -/
theorem singular_refused (lower pivots : Table)
    (grid : (lower.denominator : ℕ) < 18446744073709551617) :
    check { singular with lower := lower, pivots := pivots } ≠ .ok () := by
  intro accepted
  set t : Step := { singular with lower := lower, pivots := pivots }
  have form : t.form (K := ℚ) = !![18446744073709551617, 1; 1, 1 / 18446744073709551617] :=
    singular_form
  obtain ⟨kernel, support, distinct⟩ := singular_kernel
  obtain ⟨-, exact⟩ := excess_eq_zero_of_kernel (s := t) (v := singularKernel) accepted kernel
    support distinct
  let i : Fin t.dimension := ⟨0, by show 0 < 2; omega⟩
  let j : Fin t.dimension := ⟨1, by show 1 < 2; omega⟩
  have diag := congrFun (congrFun exact i) i
  have off := congrFun (congrFun exact i) j
  rw [factor_first_row accepted i i rfl] at diag
  rw [factor_first_row accepted i j rfl] at off
  rw [lower_square_of_check accepted i i le_rfl, if_pos rfl, mul_one, form] at diag
  rw [form] at off
  change (18446744073709551617 : ℚ) = t.pivots.vector t.dimension i at diag
  change (1 : ℚ) = t.pivots.vector t.dimension i * t.lower.square t.dimension j i at off
  rw [← diag] at off
  have value : t.lower.square (K := ℚ) t.dimension j i =
      (lower.at (1 * 2 + 0) : ℚ) / ((lower.denominator : ℕ) : ℚ) := rfl
  rw [value] at off
  have pos : (0 : ℚ) < ((lower.denominator : ℕ) : ℚ) := by positivity
  have integer : lower.at (1 * 2 + 0) * 18446744073709551617 = ((lower.denominator : ℕ) : ℤ) := by
    have : (lower.at (1 * 2 + 0) : ℚ) * 18446744073709551617 = ((lower.denominator : ℕ) : ℚ) := by
      field_simp at off
      linarith
    exact_mod_cast this
  have upper : ((lower.denominator : ℕ) : ℤ) < 18446744073709551617 := by exact_mod_cast grid
  have lower_pos : (0 : ℤ) < ((lower.denominator : ℕ) : ℤ) := by positivity
  rcases lt_trichotomy (lower.at (1 * 2 + 0)) 0 with neg | zero | positive
  · nlinarith
  · rw [zero, zero_mul] at integer
    omega
  · nlinarith

/-- The tables of a step with `W = L diag(3/2, 3/2, 0) Lᵀ`, where `L` is unit lower with the single
nonzero subdiagonal entry `L 1 0 = 1/4`: `G = 6 I`, `D = (W + G + h hᵀ) / 2` with `h = (1, 1, 0)`,
`a = c = 1`, and the rounded factor `L = I`, `d = (1, 1, 0)`. -/
def roundedSingular : Step where
  dimension := 3
  gram := ⟨[6, 0, 0, 0, 6, 0, 0, 0, 6], 1⟩
  residual := ⟨[272, 44, 0, 44, 275, 0, 0, 0, 192], 64⟩
  read := ⟨[1, 1, 0], 1⟩
  weightNumerator := 1
  weightDenominator := 1
  coefficientNumerator := 1
  coefficientDenominator := 1
  lower := ⟨[1, 0, 0, 0, 1, 0, 0, 0, 1], 1⟩
  pivots := ⟨[1, 1, 0], 1⟩

/-- For this fixture: `W` has that exact factorization and annihilates the third coordinate, so it
is singular. The rounded factor is not exact: it leaves the residual
`E = [[1/2, 3/8, 0], [3/8, 19/32, 0], [0, 0, 0]]`, with row slacks `1/8`, `7/32` and `0`, and
`check` accepts it. So without a kernel vector of full support with pairwise distinct absolute
values, the conclusion `E = 0` of `excess_eq_zero_of_kernel` can fail. -/
theorem rounded_singular_accepted :
    roundedSingular.form (K := ℚ) = !![1, 0, 0; 1 / 4, 1, 0; 0, 0, 1] *
        diagonal ![3 / 2, 3 / 2, 0] * (!![1, 0, 0; 1 / 4, 1, 0; 0, 0, 1])ᵀ ∧
      roundedSingular.form (K := ℚ) *ᵥ ![0, 0, 1] = 0 ∧
      roundedSingular.excess (K := ℚ) = !![1 / 2, 3 / 8, 0; 3 / 8, 19 / 32, 0; 0, 0, 0] ∧
      check roundedSingular = .ok () := by
  decide +kernel

end Singular

section Order

/-- The tables of a step with `W = [[3 ^ (-41), 3 ^ (-22)], [3 ^ (-22), 3 ^ (-2)]]`: `a = 1`,
`h = (1, 1)` and `c = 2 ^ 62 / 3 ^ 20`, with `D` over `3 ^ 21`, and the factor `L = I`, `d = 0`. -/
def order : Step where
  dimension := 2
  gram := ⟨[17394113011339720372, 861906546160901078, 861906546160901078,
    17421924958503465414], 1⟩
  residual := ⟨[68783457754028997665, 3408332029757990613, 3408332029757990613,
    68893437601322596539], 10460353203⟩
  read := ⟨[1, 1], 1⟩
  weightNumerator := 1
  weightDenominator := 1
  coefficientNumerator := 4611686018427387904
  coefficientDenominator := 3486784401
  lower := ⟨[1, 0, 0, 1], 1⟩
  pivots := ⟨[0, 0], 1⟩

/-- For this fixture: `W = [[3 ^ (-41), 3 ^ (-22)], [3 ^ (-22), 3 ^ (-2)]]`, with
`3 ^ 41 = 36472996377170786403` and `3 ^ 22 = 31381059609`. -/
theorem order_form : order.form (K := ℚ) =
    !![1 / 36472996377170786403, 1 / 31381059609; 1 / 31381059609, 1 / 9] := by
  decide +kernel

/-- For this fixture: `0 < W 0 0` and `0 < det W`, so `W` is positive definite. -/
theorem order_definite :
    let W : Matrix (Fin 2) (Fin 2) ℚ := order.form (K := ℚ)
    0 < W 0 0 ∧ 0 < W 0 0 * W 1 1 - W 0 1 * W 1 0 := by
  decide +kernel

/-- For this fixture: `0 ≺ D ⪯ G` by the criteria of `tiny_tables`. -/
theorem order_tables :
    let G := order.gram.square (K := ℚ) 2
    let D := order.residual.square (K := ℚ) 2
    0 < D 0 0 ∧ 0 < D 0 0 * D 1 1 - D 0 1 * D 1 0 ∧ 0 ≤ G 0 0 - D 0 0 ∧ 0 ≤ G 1 1 - D 1 1 ∧
      0 ≤ (G 0 0 - D 0 0) * (G 1 1 - D 1 1) - (G 0 1 - D 0 1) * (G 1 0 - D 1 0) := by
  decide +kernel

/-- For every lower table and every pivot table whose denominator is below `3 ^ 41`, in particular
for every factor of the public type, `check` does not accept the tables of `order` with that
factor, although its `W` is positive definite. -/
theorem order_refused (lower pivots : Table)
    (grid : (pivots.denominator : ℕ) < 36472996377170786403) :
    check { order with lower := lower, pivots := pivots } ≠ .ok () := by
  intro accepted
  have form : ({ order with lower := lower, pivots := pivots } : Step).form (K := ℚ) =
      !![1 / 36472996377170786403, 1 / 31381059609; 1 / 31381059609, 1 / 9] := order_form
  have bound := entry_le_of_check accepted ⟨0, by show 0 < 2; omega⟩ ⟨1, by show 1 < 2; omega⟩
    rfl (by
    rw [form]
    have : ((pivots.denominator : ℕ) : ℚ) < 36472996377170786403 := by exact_mod_cast grid
    change (1 / 36472996377170786403 : ℚ) * ((pivots.denominator : ℕ) : ℚ) < 1
    linarith) (by simp [Fin.ext_iff])
  rw [form] at bound
  change |(1 / 31381059609 : ℚ)| ≤ 1 / 36472996377170786403 at bound
  norm_num at bound

/-- The tables of `order` with the two coordinates exchanged, and the factor
`L = [[1, 0], [3 ^ (-20), 1]]`, `d = (1/9, 0)`. -/
def orderSwapped : Step where
  dimension := 2
  gram := ⟨[17421924958503465414, 861906546160901078, 861906546160901078,
    17394113011339720372], 1⟩
  residual := ⟨[68893437601322596539, 3408332029757990613, 3408332029757990613,
    68783457754028997665], 10460353203⟩
  read := ⟨[1, 1], 1⟩
  weightNumerator := 1
  weightDenominator := 1
  coefficientNumerator := 4611686018427387904
  coefficientDenominator := 3486784401
  lower := ⟨[3486784401, 0, 1, 3486784401], 3486784401⟩
  pivots := ⟨[1, 0], 9⟩

/-- For this fixture: the decoded `W` of `orderSwapped` is that of `order` with both coordinates
exchanged. -/
theorem order_swapped_form :
    orderSwapped.form (K := ℚ) =
      (order.form (K := ℚ)).submatrix (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1) := by
  decide +kernel

/-- For this fixture: the factor of `orderSwapped` is not exact; it leaves the residual
`E = [[0, 0], [0, 2 * 3 ^ (-42)]]`, with `2 * 3 ^ (-42) = 2 / 109418989131512359209`, and `check`
accepts it. -/
theorem order_swapped_accepted :
    orderSwapped.excess (K := ℚ) = !![0, 0; 0, 2 / 109418989131512359209] ∧
      check orderSwapped = .ok () := by
  decide +kernel

end Order

section Coefficient

/-- `G = [[2, 3], [3, 7]]`, `D = [[2, 3], [3, 6]]`, `h = (1, 1)`, `a = c = 1`,
`L = [[1, 0], [2, 1]]`, `d = (1, 0)`. -/
def monoStep : Step where
  dimension := 2
  gram := ⟨[2, 3, 3, 7], 1⟩
  residual := ⟨[2, 3, 3, 6], 1⟩
  read := ⟨[1, 1], 1⟩
  weightNumerator := 1
  weightDenominator := 1
  coefficientNumerator := 1
  coefficientDenominator := 1
  lower := ⟨[1, 0, 2, 1], 1⟩
  pivots := ⟨[1, 0], 1⟩

/-- For this fixture: the factor is exact at `c = 1`, `E = 0`, and `check` accepts. -/
theorem mono_accepted : monoStep.excess (K := ℚ) = 0 ∧ check monoStep = .ok () := by
  decide +kernel

/-- For this fixture: with the same factor, `check` rejects in row 0 at `c = 2`. -/
theorem mono_raised : check { monoStep with coefficientNumerator := 2 } = .error (.notDominant 0) :=
  by decide +kernel

/-- For this fixture: at `c = 2` the factor with `d = (3, 2)` leaves the residual
`E = [[2, 2], [2, 2]]`, and `check` accepts it. -/
theorem mono_refactored :
    ({ monoStep with coefficientNumerator := 2, pivots := ⟨[3, 2], 1⟩ } : Step).excess (K := ℚ) =
        !![2, 2; 2, 2] ∧
      check { monoStep with coefficientNumerator := 2, pivots := ⟨[3, 2], 1⟩ } = .ok () := by
  decide +kernel

/-- Dimension 1, `D = -1`, `G = 0`, `h = 0`, `a = 1`, `c = 0`, `L = 1`, `d = 0`. -/
def negativeResidual : Step where
  dimension := 1
  gram := ⟨[0], 1⟩
  residual := ⟨[-1], 1⟩
  read := ⟨[0], 1⟩
  weightNumerator := 1
  weightDenominator := 1
  coefficientNumerator := 0
  coefficientDenominator := 1
  lower := ⟨[1], 1⟩
  pivots := ⟨[0], 1⟩

/-- For this fixture: accepted at `c = 0`, rejected in row 0 at `c = 1` with the same factor. -/
theorem negative_residual_accepted :
    check negativeResidual = .ok () ∧
      check { negativeResidual with coefficientNumerator := 1 } = .error (.notDominant 0) := by
  decide +kernel

/-- For this fixture: the form at `c = 0` is positive semidefinite and the form at `c = 1` is
not. -/
theorem negative_residual_form :
    (negativeResidual.formAt (0 : ℚ)).PosSemidef ∧ ¬ (negativeResidual.formAt (1 : ℚ)).PosSemidef :=
  by
  constructor
  · have zero : (0 : ℚ) = negativeResidual.coefficient := by
      simp [Step.coefficient, negativeResidual]
    rw [zero]
    exact posSemidef_of_check negative_residual_accepted.1
  · intro psd
    have value : star (fun _ => (1 : ℚ)) ⬝ᵥ (negativeResidual.formAt (1 : ℚ) *ᵥ fun _ => 1) = -2 :=
      by decide +kernel
    have := psd.dotProduct_mulVec_nonneg (fun _ => 1)
    linarith

end Coefficient

section Encoding

/-- Dimension 1, `G = 0`, `D = 2 ^ 127 - 1`, `h = 0` over `1`, `a = c = 2 ^ 64 - 1`, and the
factor `L = 1`, `d = 0`, written over the denominator `2 ^ 64 - 1`. -/
def zeroReadOne : Step where
  dimension := 1
  gram := ⟨[0], 1⟩
  residual := ⟨[170141183460469231731687303715884105727], 1⟩
  read := ⟨[0], 1⟩
  weightNumerator := 18446744073709551615
  weightDenominator := 1
  coefficientNumerator := 18446744073709551615
  coefficientDenominator := 1
  lower := ⟨[18446744073709551615], 18446744073709551615⟩
  pivots := ⟨[0], 18446744073709551615⟩

/-- `zeroReadOne` with the zero read over `2 ^ 64 - 1`. -/
def zeroReadWide : Step := { zeroReadOne with read := ⟨[0], 18446744073709551615⟩ }

/-- For these fixtures: the decoded `G`, `D`, `h`, `a`, `c`, `L` and `d` agree. -/
theorem zero_read_decodes :
    zeroReadOne.gram.square (K := ℚ) 1 = zeroReadWide.gram.square 1 ∧
      zeroReadOne.residual.square (K := ℚ) 1 = zeroReadWide.residual.square 1 ∧
      zeroReadOne.read.vector (K := ℚ) 1 = zeroReadWide.read.vector 1 ∧
      zeroReadOne.weight (K := ℚ) = zeroReadWide.weight ∧
      zeroReadOne.coefficient (K := ℚ) = zeroReadWide.coefficient ∧
      zeroReadOne.lower.square (K := ℚ) 1 = zeroReadWide.lower.square 1 ∧
      zeroReadOne.pivots.vector (K := ℚ) 1 = zeroReadWide.pivots.vector 1 := by
  decide +kernel

/-- For this fixture: `check` accepts `zeroReadOne`. -/
theorem zero_read_accepted : check zeroReadOne = .ok () := by decide +kernel

/-- For this fixture: `check` refuses `zeroReadWide` with `overflow`. -/
theorem zero_read_overflow : check zeroReadWide = .error .overflow := by decide +kernel

end Encoding

end Max.LedgerStepReplay

/-- info: 'Max.LedgerStepReplay.tiny_refused' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.tiny_refused

/-- info: 'Max.LedgerStepReplay.singular_refused' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.singular_refused

/-- info: 'Max.LedgerStepReplay.order_refused' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.order_refused

/-- info: 'Max.LedgerStepReplay.tiny_wide_accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.tiny_wide_accepted

/-- info: 'Max.LedgerStepReplay.tiny_multiple_accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.tiny_multiple_accepted

/-- info: 'Max.LedgerStepReplay.order_swapped_accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.order_swapped_accepted

/-- info: 'Max.LedgerStepReplay.mono_raised' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.mono_raised

/-- info: 'Max.LedgerStepReplay.negative_residual_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.negative_residual_form

/-- info: 'Max.LedgerStepReplay.zero_read_overflow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.zero_read_overflow

/-- info: 'Max.LedgerStepReplay.rounded_singular_accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepReplay.rounded_singular_accepted
