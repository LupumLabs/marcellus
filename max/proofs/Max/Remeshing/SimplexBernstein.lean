import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplex Bernstein certificates

A bivariate polynomial is a list of rows: entry `b` of row `a` is the coefficient of `x^a z^b`,
and `eval P x z` evaluates rational data at real points. `InTriangle x z` is the closed triangle
`0 ≤ x`, `0 ≤ z`, `x + z ≤ 1`. `form n T x z y` is `∑ T i j x^i z^j y^(n-i-j)`, with exponents
truncated at zero.

`simplexPow d` is the table of `(x+z+y)^d` (`form_simplexPow`), and its entry `(i, j)` is
`d.choose (i + j) * (i + j).choose i` (`entry_simplexPow`). By `sum_basis` the functions
`d.choose (i + j) * (i + j).choose i * x^i z^j y^(d-i-j)` with `i + j ≤ d` sum to `(x+z+y)^d` for
all real `x`, `z`, `y`. `homogenize d N` is computed by additions and by multiplications with
entries of these tables, and its form equals `N` at every point with `x + z + y = 1`, for every
`d` (`form_homogenize`). `bernstein d P` clears the denominators of `P` to `N / D` and lists
`F i j / (D * S i j)` for `i + j ≤ d`, where `F = homogenize d N` and `S = simplexPow d`.
`Fits d P` says that row `a` of `P` has at most `d + 1 - a` entries and that there are at most
`d + 1` rows. Under `Fits d P`, at every point with `x + z + y = 1`, `eval_eq_bernstein` expands
`P` in the functions above with these coefficients.

Under `Fits d P`, `le_eval_of_bernstein` shows that if every entry of `bernstein d P` is at least
`m`, then `m ≤ P` on the closed triangle. `certify d P m` is `true` when every entry of
`m.den F - m.num D S` is nonnegative, including the entries with `i + j > d`; for every `d`,
`le_eval_of_certify` turns `certify d P m = true` into `m ≤ P` on the closed triangle, with no
degree hypothesis. `certifyAffine d e L1 L2 P m` is `true` when `0 < e`, `Fits d P`, and the same
test passes for the exact integer substitution of the forms
`affine L e x z = (L.1 + L.2.1 x + L.2.2 z) / e`; then `le_eval_affine_of_certify` gives
`m ≤ P (affine L1 e x z) (affine L2 e x z)` on the closed triangle. For `0 < e` and `Fits d P`,
`le_eval_affine_of_bernstein` gives the same from a lower bound `m` on every entry of the table
`bernsteinAffine d e L1 L2 P`. With `e = 4` and the forms of `s = x/4`, `t = (x + z)/4`,
`le_eval_param` gives `m ≤ P(s, t)` on `0 ≤ s ≤ t ≤ 1/4`; with the forms of `s = -1/4 + x/2`,
`t = -1/4 + (x + z)/2`, `le_eval_signed` gives it on `-1/4 ≤ s ≤ t ≤ 1/4`.
`le_eval_param_of_bernstein` and `le_eval_signed_of_bernstein` give the same under `Fits d P` from
a lower bound on every entry of the table. If `certify d (ofUnivariate p) m` is `true`,
`le_rowEval_of_certify` gives `m ≤ p` on `[0, 1]`.
-/

namespace Max.SimplexBernstein

set_option autoImplicit false

variable {α : Type*}

/-! ## Ragged tables -/

/-- Pointwise sum of two rows, the shorter padded with zeros. -/
def addRow [Add α] : List α → List α → List α
  | [], s => s
  | a :: r, [] => a :: r
  | a :: r, b :: s => (a + b) :: addRow r s

/-- Pointwise sum of two tables. -/
def add [Add α] : List (List α) → List (List α) → List (List α)
  | [], U => U
  | r :: T, [] => r :: T
  | r :: T, s :: U => addRow r s :: add T U

/-- Every entry multiplied by `c` on the left. -/
def smul [Mul α] (c : α) (T : List (List α)) : List (List α) :=
  T.map (List.map (c * ·))

/-- Multiplication by `x`: the rows move down by one. -/
def shiftX (T : List (List α)) : List (List α) := [] :: T

/-- Multiplication by `z`: every row moves right by one. -/
def shiftZ [Zero α] (T : List (List α)) : List (List α) := T.map (0 :: ·)

/-- Entry `j` of a row, zero past its end. -/
def rowAt [Zero α] : List α → ℕ → α
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: r, j + 1 => rowAt r j

/-- Entry `(i, j)` of a table, zero outside it. -/
def entry [Zero α] : List (List α) → ℕ → ℕ → α
  | [], _, _ => 0
  | r :: _, 0, j => rowAt r j
  | _ :: T, i + 1, j => entry T i j

/-- The shape of data of total degree at most `n`: row `a` has at most `n + 1 - a` entries and
there are at most `n + 1` rows. -/
def Fits : ℕ → List (List α) → Prop
  | _, [] => True
  | n, r :: T => r.length ≤ n + 1 ∧ (n = 0 → T = []) ∧ Fits (n - 1) T

instance decidableFits [DecidableEq α] : ∀ (n : ℕ) (T : List (List α)), Decidable (Fits n T)
  | _, [] => isTrue trivial
  | n, r :: T =>
    haveI := decidableFits (n - 1) T
    inferInstanceAs (Decidable (r.length ≤ n + 1 ∧ (n = 0 → T = []) ∧ Fits (n - 1) T))

/-! ## Evaluation -/

/-- `∑ r j z^j`. -/
def rowEval [Semiring α] (f : α →+* ℝ) : List α → ℝ → ℝ
  | [], _ => 0
  | c :: r, z => f c + z * rowEval f r z

/-- `∑ P a b x^a z^b` through the ring map `f`. -/
def evalWith [Semiring α] (f : α →+* ℝ) : List (List α) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | r :: P, x, z => rowEval f r z + x * evalWith f P x z

/-- Evaluation of rational data. -/
noncomputable def eval (P : List (List ℚ)) (x z : ℝ) : ℝ := evalWith (Rat.castHom ℝ) P x z

/-- The closed standard triangle. -/
def InTriangle (x z : ℝ) : Prop := 0 ≤ x ∧ 0 ≤ z ∧ x + z ≤ 1

/-- `∑ r j z^j y^(n-j)`, with truncated exponents. -/
def rowForm [Semiring α] (f : α →+* ℝ) : ℕ → List α → ℝ → ℝ → ℝ
  | _, [], _, _ => 0
  | n, c :: r, z, y => f c * y ^ n + z * rowForm f (n - 1) r z y

/-- `∑ T i j x^i z^j y^(n-i-j)`, with truncated exponents. -/
def form [Semiring α] (f : α →+* ℝ) : ℕ → List (List α) → ℝ → ℝ → ℝ → ℝ
  | _, [], _, _, _ => 0
  | n, r :: T, x, z, y => rowForm f n r z y + x * form f (n - 1) T x z y

section Algebra

variable [CommRing α] (f : α →+* ℝ)

theorem rowEval_addRow (r s : List α) (z : ℝ) :
    rowEval f (addRow r s) z = rowEval f r z + rowEval f s z := by
  induction r generalizing s with
  | nil => simp [addRow, rowEval]
  | cons a r ih =>
    cases s with
    | nil => simp [addRow, rowEval]
    | cons b s => simp only [addRow, rowEval, ih, map_add]; ring

theorem evalWith_add (T U : List (List α)) (x z : ℝ) :
    evalWith f (add T U) x z = evalWith f T x z + evalWith f U x z := by
  induction T generalizing U with
  | nil => simp [add, evalWith]
  | cons r T ih =>
    cases U with
    | nil => simp [add, evalWith]
    | cons s U => simp only [add, evalWith, ih, rowEval_addRow]; ring

theorem rowEval_map_mul (c : α) (r : List α) (z : ℝ) :
    rowEval f (r.map (c * ·)) z = f c * rowEval f r z := by
  induction r with
  | nil => simp [rowEval]
  | cons a r ih => simp only [List.map_cons, rowEval, ih, map_mul]; ring

theorem evalWith_smul (c : α) (T : List (List α)) (x z : ℝ) :
    evalWith f (smul c T) x z = f c * evalWith f T x z := by
  induction T with
  | nil => simp [smul, evalWith]
  | cons r T ih =>
    simp only [smul, List.map_cons, evalWith, rowEval_map_mul] at ih ⊢
    rw [ih]; ring

theorem evalWith_shiftX (T : List (List α)) (x z : ℝ) :
    evalWith f (shiftX T) x z = x * evalWith f T x z := by
  simp [shiftX, evalWith, rowEval]

theorem evalWith_shiftZ (T : List (List α)) (x z : ℝ) :
    evalWith f (shiftZ T) x z = z * evalWith f T x z := by
  induction T with
  | nil => simp [shiftZ, evalWith]
  | cons r T ih =>
    simp only [shiftZ, List.map_cons, evalWith, rowEval, map_zero] at ih ⊢
    rw [ih]; ring

theorem rowForm_addRow (n : ℕ) (r s : List α) (z y : ℝ) :
    rowForm f n (addRow r s) z y = rowForm f n r z y + rowForm f n s z y := by
  induction r generalizing s n with
  | nil => simp [addRow, rowForm]
  | cons a r ih =>
    cases s with
    | nil => simp [addRow, rowForm]
    | cons b s => simp only [addRow, rowForm, ih, map_add]; ring

theorem form_add (n : ℕ) (T U : List (List α)) (x z y : ℝ) :
    form f n (add T U) x z y = form f n T x z y + form f n U x z y := by
  induction T generalizing U n with
  | nil => simp [add, form]
  | cons r T ih =>
    cases U with
    | nil => simp [add, form]
    | cons s U => simp only [add, form, ih, rowForm_addRow]; ring

theorem rowForm_map_mul (n : ℕ) (c : α) (r : List α) (z y : ℝ) :
    rowForm f n (r.map (c * ·)) z y = f c * rowForm f n r z y := by
  induction r generalizing n with
  | nil => simp [rowForm]
  | cons a r ih => simp only [List.map_cons, rowForm, ih, map_mul]; ring

theorem form_smul (n : ℕ) (c : α) (T : List (List α)) (x z y : ℝ) :
    form f n (smul c T) x z y = f c * form f n T x z y := by
  induction T generalizing n with
  | nil => simp [smul, form]
  | cons r T ih =>
    have := ih (n - 1)
    simp only [smul, List.map_cons, form, rowForm_map_mul] at this ⊢
    rw [this]; ring

theorem form_shiftX (n : ℕ) (T : List (List α)) (x z y : ℝ) :
    form f n (shiftX T) x z y = x * form f (n - 1) T x z y := by
  simp [shiftX, form, rowForm]

theorem form_shiftZ (n : ℕ) (T : List (List α)) (x z y : ℝ) :
    form f n (shiftZ T) x z y = z * form f (n - 1) T x z y := by
  induction T generalizing n with
  | nil => simp [shiftZ, form]
  | cons r T ih =>
    have := ih (n - 1)
    simp only [shiftZ, List.map_cons, form, rowForm, map_zero] at this ⊢
    rw [this]; ring

end Algebra

/-! ## Entries -/

section Entries

variable [CommRing α]

@[simp] theorem rowAt_nil (j : ℕ) : rowAt ([] : List α) j = 0 := by cases j <;> rfl

theorem rowAt_addRow (r s : List α) (j : ℕ) :
    rowAt (addRow r s) j = rowAt r j + rowAt s j := by
  induction r generalizing s j with
  | nil => simp [addRow]
  | cons a r ih =>
    cases s with
    | nil => simp [addRow]
    | cons b s => cases j <;> simp [addRow, rowAt, ih]

theorem rowAt_map_mul (c : α) (r : List α) (j : ℕ) :
    rowAt (r.map (c * ·)) j = c * rowAt r j := by
  induction r generalizing j with
  | nil => simp
  | cons a r ih => cases j <;> simp [rowAt, ih]

@[simp] theorem entry_nil (i j : ℕ) : entry ([] : List (List α)) i j = 0 := by
  cases i <;> rfl

theorem entry_add (T U : List (List α)) (i j : ℕ) :
    entry (add T U) i j = entry T i j + entry U i j := by
  induction T generalizing U i with
  | nil => simp [add]
  | cons r T ih =>
    cases U with
    | nil => simp [add]
    | cons s U => cases i <;> simp [add, entry, ih, rowAt_addRow]

theorem entry_smul (c : α) (T : List (List α)) (i j : ℕ) :
    entry (smul c T) i j = c * entry T i j := by
  induction T generalizing i with
  | nil => simp [smul]
  | cons r T ih =>
    cases i with
    | zero => simp [smul, entry, rowAt_map_mul]
    | succ i => simpa [smul, entry] using ih i

@[simp] theorem entry_shiftX_zero (T : List (List α)) (j : ℕ) : entry (shiftX T) 0 j = 0 := by
  simp [shiftX, entry]

@[simp] theorem entry_shiftX_succ (T : List (List α)) (i j : ℕ) :
    entry (shiftX T) (i + 1) j = entry T i j := rfl

@[simp] theorem entry_shiftZ_zero (T : List (List α)) (i : ℕ) : entry (shiftZ T) i 0 = 0 := by
  induction T generalizing i with
  | nil => simp [shiftZ]
  | cons r T ih => cases i <;> simp_all [shiftZ, entry, rowAt]

@[simp] theorem entry_shiftZ_succ (T : List (List α)) (i j : ℕ) :
    entry (shiftZ T) i (j + 1) = entry T i j := by
  induction T generalizing i with
  | nil => simp [shiftZ]
  | cons r T ih => cases i <;> simp_all [shiftZ, entry, rowAt]

/-- All entries with `n < i + j` vanish. -/
def Vanishes (n : ℕ) (T : List (List α)) : Prop := ∀ i j, n < i + j → entry T i j = 0

theorem rowForm_eq_zero (f : α →+* ℝ) (n : ℕ) (r : List α) (z y : ℝ)
    (zero : ∀ j, rowAt r j = 0) : rowForm f n r z y = 0 := by
  induction r generalizing n with
  | nil => rfl
  | cons c r ih =>
    have hc : c = 0 := zero 0
    simp only [rowForm, hc, map_zero, zero_mul, zero_add, ih (n - 1) fun j => zero (j + 1),
      mul_zero]

theorem form_eq_zero (f : α →+* ℝ) (n : ℕ) (T : List (List α)) (x z y : ℝ)
    (zero : ∀ i j, entry T i j = 0) : form f n T x z y = 0 := by
  induction T generalizing n with
  | nil => rfl
  | cons r T ih =>
    simp only [form, rowForm_eq_zero f n r z y (zero 0), ih (n - 1) fun i j => zero (i + 1) j,
      mul_zero, add_zero]

theorem rowForm_succ (f : α →+* ℝ) (n : ℕ) (r : List α) (z y : ℝ)
    (vanish : ∀ j, n < j → rowAt r j = 0) :
    rowForm f (n + 1) r z y = y * rowForm f n r z y := by
  induction r generalizing n with
  | nil => simp [rowForm]
  | cons c r ih =>
    cases n with
    | zero =>
      have : rowForm f 0 r z y = 0 :=
        rowForm_eq_zero f 0 r z y fun j => vanish (j + 1) (Nat.succ_pos j)
      simp only [rowForm, Nat.sub_self, this]; ring
    | succ m =>
      have := ih m fun j hj => vanish (j + 1) (by omega)
      simp only [rowForm, Nat.add_sub_cancel, this]; ring

theorem form_succ (f : α →+* ℝ) (n : ℕ) (T : List (List α)) (x z y : ℝ)
    (vanish : Vanishes n T) : form f (n + 1) T x z y = y * form f n T x z y := by
  induction T generalizing n with
  | nil => simp [form]
  | cons r T ih =>
    have row := rowForm_succ f n r z y fun j hj => vanish 0 j (by omega)
    cases n with
    | zero =>
      have : form f 0 T x z y = 0 :=
        form_eq_zero f 0 T x z y fun i j => vanish (i + 1) j (by omega)
      simp only [form, Nat.sub_self, this, row]; ring
    | succ m =>
      have := ih m fun i j hij => vanish (i + 1) j (by omega)
      simp only [form, Nat.add_sub_cancel, this, row]; ring

theorem rowForm_nonneg (n : ℕ) (r : List ℤ) {z y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y)
    (nonneg : ∀ j, 0 ≤ rowAt r j) : 0 ≤ rowForm (Int.castRingHom ℝ) n r z y := by
  induction r generalizing n with
  | nil => simp [rowForm]
  | cons c r ih =>
    have hc : (0 : ℝ) ≤ c := by exact_mod_cast nonneg 0
    have := ih (n - 1) fun j => nonneg (j + 1)
    simp only [rowForm, eq_intCast]
    positivity

theorem form_nonneg (n : ℕ) (T : List (List ℤ)) {x z y : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hy : 0 ≤ y) (nonneg : ∀ i j, 0 ≤ entry T i j) :
    0 ≤ form (Int.castRingHom ℝ) n T x z y := by
  induction T generalizing n with
  | nil => simp [form]
  | cons r T ih =>
    have h1 := rowForm_nonneg n r hz hy fun j => nonneg 0 j
    have h2 := ih (n - 1) fun i j => nonneg (i + 1) j
    simp only [form]
    positivity

/-- With nonnegative entries and `0 ≤ x`, `0 ≤ z`, `0 ≤ y`, each term of `form` is at most
the whole. -/
theorem entry_mul_le_form (n : ℕ) (T : List (List ℤ)) (i j : ℕ) {x z y : ℝ} (hx : 0 ≤ x)
    (hz : 0 ≤ z) (hy : 0 ≤ y) (nonneg : ∀ i j, 0 ≤ entry T i j) :
    ((entry T i j : ℤ) : ℝ) * x ^ i * z ^ j * y ^ (n - i - j) ≤
      form (Int.castRingHom ℝ) n T x z y := by
  have row : ∀ (m j : ℕ) (r : List ℤ), (∀ j, 0 ≤ rowAt r j) →
      ((rowAt r j : ℤ) : ℝ) * z ^ j * y ^ (m - j) ≤
        rowForm (Int.castRingHom ℝ) m r z y := by
    intro m j r hr
    induction r generalizing m j with
    | nil => simp [rowForm]
    | cons c r ih =>
      have rest := rowForm_nonneg (m - 1) r hz hy fun j => hr (j + 1)
      have hc : (0 : ℝ) ≤ c := by exact_mod_cast hr 0
      cases j with
      | zero =>
        simp only [rowAt, pow_zero, mul_one, Nat.sub_zero, rowForm, eq_intCast]
        nlinarith [mul_nonneg hz rest]
      | succ j =>
        have := ih (m - 1) j fun j => hr (j + 1)
        simp only [rowAt, rowForm, eq_intCast, Nat.sub_sub, Nat.add_comm 1 j] at this ⊢
        have hyn : 0 ≤ (c : ℝ) * y ^ m := by positivity
        calc ((rowAt r j : ℤ) : ℝ) * z ^ (j + 1) * y ^ (m - (j + 1))
            = z * (((rowAt r j : ℤ) : ℝ) * z ^ j * y ^ (m - (1 + j))) := by
              rw [Nat.add_comm 1 j]; ring
          _ ≤ z * rowForm (Int.castRingHom ℝ) (m - 1) r z y := by
              apply mul_le_mul_of_nonneg_left _ hz
              simpa [Nat.add_comm 1 j] using this
          _ ≤ _ := by linarith
  induction T generalizing n i with
  | nil => simp [form]
  | cons r T ih =>
    have h1 := rowForm_nonneg n r hz hy fun j => nonneg 0 j
    have h2 := form_nonneg (n - 1) T hx hz hy fun i j => nonneg (i + 1) j
    cases i with
    | zero =>
      have := row n j r fun j => nonneg 0 j
      simp only [entry, pow_zero, mul_one, Nat.sub_zero, form] at this ⊢
      nlinarith [mul_nonneg hx h2]
    | succ i =>
      have := ih (n - 1) i fun i j => nonneg (i + 1) j
      simp only [entry, form] at this ⊢
      have e : n - (i + 1) - j = n - 1 - i - j := by omega
      rw [e]
      calc ((entry T i j : ℤ) : ℝ) * x ^ (i + 1) * z ^ j * y ^ (n - 1 - i - j)
          = x * (((entry T i j : ℤ) : ℝ) * x ^ i * z ^ j * y ^ (n - 1 - i - j)) := by ring
        _ ≤ x * form (Int.castRingHom ℝ) (n - 1) T x z y := mul_le_mul_of_nonneg_left this hx
        _ ≤ _ := by linarith

theorem rowForm_eq_sum (f : α →+* ℝ) (n : ℕ) (r : List α)
    (vanish : ∀ j, n < j → rowAt r j = 0) (z y : ℝ) :
    rowForm f n r z y = ∑ j ∈ Finset.range (n + 1), f (rowAt r j) * z ^ j * y ^ (n - j) := by
  induction r generalizing n with
  | nil => simp [rowForm]
  | cons c r ih =>
    rw [Finset.sum_range_succ']
    simp only [rowAt, pow_zero, mul_one, Nat.sub_zero]
    cases n with
    | zero =>
      have : rowForm f 0 r z y = 0 :=
        rowForm_eq_zero f 0 r z y fun j => vanish (j + 1) (by omega)
      simp [rowForm, this]
    | succ m =>
      rw [rowForm, Nat.add_sub_cancel, ih m (fun j hj => vanish (j + 1) (by omega)),
        Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show m + 1 - (j + 1) = m - j by omega]
      ring

/-- For a table vanishing past degree `n`, `form` is the finite sum of its terms. -/
theorem form_eq_sum (f : α →+* ℝ) (n : ℕ) (T : List (List α)) (vanish : Vanishes n T)
    (x z y : ℝ) :
    form f n T x z y = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
      f (entry T i j) * x ^ i * z ^ j * y ^ (n - i - j) := by
  induction T generalizing n with
  | nil => simp [form]
  | cons r T ih =>
    rw [Finset.sum_range_succ']
    simp only [entry, pow_zero, mul_one, Nat.sub_zero]
    rw [form, rowForm_eq_sum f n r (fun j hj => vanish 0 j (by omega))]
    cases n with
    | zero =>
      have : form f 0 T x z y = 0 :=
        form_eq_zero f 0 T x z y fun i j => vanish (i + 1) j (by omega)
      simp [this]
    | succ m =>
      rw [Nat.add_sub_cancel, ih m (fun i j hij => vanish (i + 1) j (by omega)), Finset.mul_sum,
        add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, show m + 1 + 1 - (i + 1) = m + 1 - i by omega]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show m + 1 - (i + 1) - j = m - i - j by omega]
      ring

end Entries

/-! ## The table of `(x + z + y)^n` -/

section Simplex

variable [CommRing α]

/-- Multiplication by `x + z + y`. -/
def elevate (T : List (List α)) : List (List α) := add (add (shiftX T) (shiftZ T)) T

/-- The table of `(x + z + y)^n`. -/
def simplexPow : ℕ → List (List α)
  | 0 => [[1]]
  | n + 1 => elevate (simplexPow n)

theorem entry_simplexPow (n i j : ℕ) :
    entry (simplexPow n : List (List α)) i j =
      ((n.choose (i + j) * (i + j).choose i : ℕ) : α) := by
  induction n generalizing i j with
  | zero =>
    cases i <;> cases j <;> simp [simplexPow, entry, rowAt, Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    simp only [simplexPow, elevate, entry_add]
    cases i with
    | zero =>
      cases j with
      | zero => simp [ih]
      | succ j =>
        simp only [entry_shiftX_zero, entry_shiftZ_succ, ih, zero_add, Nat.choose_zero_right,
          mul_one, Nat.choose_succ_succ', Nat.cast_add]
    | succ i =>
      cases j with
      | zero =>
        simp only [entry_shiftX_succ, entry_shiftZ_zero, ih, add_zero, Nat.choose_self,
          mul_one, Nat.choose_succ_succ', Nat.cast_add]
      | succ j =>
        simp only [entry_shiftX_succ, entry_shiftZ_succ, ih]
        have e1 : i + (j + 1) = i + j + 1 := by omega
        have e2 : i + 1 + j = i + j + 1 := by omega
        have e3 : i + 1 + (j + 1) = i + j + 1 + 1 := by omega
        rw [e1, e2, e3, Nat.choose_succ_succ' n (i + j + 1),
          Nat.choose_succ_succ' (i + j + 1) i]
        push_cast; ring

theorem simplexPow_vanishes (n : ℕ) : Vanishes n (simplexPow n : List (List α)) := by
  intro i j h
  rw [entry_simplexPow, Nat.choose_eq_zero_of_lt h]
  simp

theorem form_simplexPow (f : α →+* ℝ) (n : ℕ) (x z y : ℝ) :
    form f n (simplexPow n : List (List α)) x z y = (x + z + y) ^ n := by
  induction n with
  | zero => simp [simplexPow, form, rowForm]
  | succ n ih =>
    simp only [simplexPow, elevate, form_add, form_shiftX, form_shiftZ, Nat.add_sub_cancel,
      form_succ f n _ x z y (simplexPow_vanishes n), ih]
    ring

/-- The Bernstein basis functions `d!/(i! j! (d-i-j)!) x^i z^j y^(d-i-j)` of degree `d` sum to
`(x + z + y)^d`. -/
theorem sum_basis (d : ℕ) (x z y : ℝ) :
    ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1 - i),
      ((d.choose (i + j) * (i + j).choose i : ℕ) : ℝ) * x ^ i * z ^ j * y ^ (d - i - j) =
      (x + z + y) ^ d := by
  rw [← form_simplexPow (α := ℤ) (Int.castRingHom ℝ) d x z y,
    form_eq_sum _ d _ (simplexPow_vanishes d)]
  simp [entry_simplexPow]

end Simplex

/-! ## Homogenization -/

section Homogenize

variable [CommRing α]

/-- The tables of `(x+z+y)^n`, `(x+z+y)^(n-1)`, …, `(x+z+y)^0`, each built from the next by
`elevate` (`simplexPowers_succ`). -/
def simplexPowers : ℕ → List (List (List α))
  | 0 => [[[1]]]
  | n + 1 =>
    match simplexPowers n with
    | [] => []
    | T :: Ts => elevate T :: T :: Ts

/-- `∑ r b z^b` times the tables of the list `Ss` in order, `[[1]]` past its end. -/
def homogenizeRowWith : List (List (List α)) → List α → List (List α)
  | _, [] => []
  | Ss, c :: r => add (smul c (Ss.headD [[1]])) (shiftZ (homogenizeRowWith Ss.tail r))

/-- `homogenizeRowWith` along the rows of `P`, dropping one table of `Ss` per row. -/
def homogenizeWith : List (List (List α)) → List (List α) → List (List α)
  | _, [] => []
  | Ss, r :: P => add (homogenizeRowWith Ss r) (shiftX (homogenizeWith Ss.tail P))

/-- The table of `∑ r b z^b (x+z+y)^(n-b)`, with exponents truncated at zero, from one list of
power tables (`homogenizeRow_cons`); no exponent is truncated when `r` has at most `n + 1`
entries. -/
def homogenizeRow (n : ℕ) (r : List α) : List (List α) := homogenizeRowWith (simplexPowers n) r

/-- The table of `∑ P a b x^a z^b (x+z+y)^(n-a-b)`, with exponents truncated at zero, from one
list of power tables shared by all rows (`homogenize_cons`); no exponent is truncated under
`Fits n P`. -/
def homogenize (n : ℕ) (P : List (List α)) : List (List α) := homogenizeWith (simplexPowers n) P

theorem simplexPowers_succ (n : ℕ) :
    (simplexPowers (n + 1) : List (List (List α))) = simplexPow (n + 1) :: simplexPowers n := by
  have head : ∀ n, ∃ rest, (simplexPowers n : List (List (List α))) = simplexPow n :: rest := by
    intro n
    induction n with
    | zero => exact ⟨[], rfl⟩
    | succ n ih =>
      obtain ⟨rest, h⟩ := ih
      refine ⟨simplexPow n :: rest, ?_⟩
      simp only [simplexPowers, h, simplexPow]
  obtain ⟨rest, h⟩ := head n
  simp only [simplexPowers, h, simplexPow]

private theorem homogenizeRowWith_nil (r : List α) :
    homogenizeRowWith [] r = homogenizeRowWith [simplexPow 0] r := by
  cases r <;> rfl

private theorem homogenizeWith_nil (P : List (List α)) :
    homogenizeWith [] P = homogenizeWith [simplexPow 0] P := by
  cases P with
  | nil => rfl
  | cons r P =>
    simp only [homogenizeWith, List.tail_nil, List.tail_cons]
    rw [homogenizeRowWith_nil]

@[simp] theorem homogenizeRow_nil (n : ℕ) : homogenizeRow n ([] : List α) = [] := by
  simp [homogenizeRow, homogenizeRowWith]

theorem homogenizeRow_cons (n : ℕ) (c : α) (r : List α) :
    homogenizeRow n (c :: r) = add (smul c (simplexPow n)) (shiftZ (homogenizeRow (n - 1) r)) := by
  cases n with
  | zero =>
    simp only [homogenizeRow, homogenizeRowWith]
    rw [show (simplexPowers 0 : List (List (List α))) = [simplexPow 0] from rfl]
    simp only [List.headD_cons, List.tail_cons]
    rw [homogenizeRowWith_nil]
  | succ m =>
    simp only [homogenizeRow, homogenizeRowWith, simplexPowers_succ, List.headD_cons,
      List.tail_cons, Nat.add_sub_cancel]

@[simp] theorem homogenize_nil (n : ℕ) : homogenize n ([] : List (List α)) = [] := by
  simp [homogenize, homogenizeWith]

theorem homogenize_cons (n : ℕ) (r : List α) (P : List (List α)) :
    homogenize n (r :: P) = add (homogenizeRow n r) (shiftX (homogenize (n - 1) P)) := by
  cases n with
  | zero =>
    simp only [homogenize, homogenizeRow, homogenizeWith]
    rw [show (simplexPowers 0 : List (List (List α))) = [simplexPow 0] from rfl]
    simp only [List.tail_cons]
    rw [homogenizeWith_nil]
  | succ m =>
    simp only [homogenize, homogenizeRow, homogenizeWith, simplexPowers_succ, List.tail_cons,
      Nat.add_sub_cancel]

theorem form_homogenizeRow (f : α →+* ℝ) (n : ℕ) (r : List α) {x z y : ℝ}
    (sum : x + z + y = 1) : form f n (homogenizeRow n r) x z y = rowEval f r z := by
  induction r generalizing n with
  | nil => simp [form, rowEval]
  | cons c r ih =>
    simp only [homogenizeRow_cons, form_add, form_smul, form_simplexPow, sum, one_pow, mul_one,
      form_shiftZ, ih, rowEval]

/-- On `x + z + y = 1` the table of `homogenize n P` evaluates to `P`, for every `n`. -/
theorem form_homogenize (f : α →+* ℝ) (n : ℕ) (P : List (List α)) {x z y : ℝ}
    (sum : x + z + y = 1) : form f n (homogenize n P) x z y = evalWith f P x z := by
  induction P generalizing n with
  | nil => simp [form, evalWith]
  | cons r P ih =>
    simp only [homogenize_cons, form_add, form_homogenizeRow f n r sum, form_shiftX, ih, evalWith]

theorem vanishes_add {n : ℕ} {T U : List (List α)} (hT : Vanishes n T) (hU : Vanishes n U) :
    Vanishes n (add T U) := fun i j h => by rw [entry_add, hT i j h, hU i j h, add_zero]

theorem vanishes_smul {n : ℕ} (c : α) {T : List (List α)} (hT : Vanishes n T) :
    Vanishes n (smul c T) := fun i j h => by rw [entry_smul, hT i j h, mul_zero]

theorem vanishes_shiftX {n : ℕ} {T : List (List α)} (hT : Vanishes n T) :
    Vanishes (n + 1) (shiftX T) := fun i j h => by
  cases i with
  | zero => simp
  | succ i => simpa using hT i j (by omega)

theorem vanishes_shiftZ {n : ℕ} {T : List (List α)} (hT : Vanishes n T) :
    Vanishes (n + 1) (shiftZ T) := fun i j h => by
  cases j with
  | zero => simp
  | succ j => simpa using hT i j (by omega)

theorem vanishes_mono {k n : ℕ} {T : List (List α)} (hT : Vanishes k T) (le : k ≤ n) :
    Vanishes n T := fun i j h => hT i j (by omega)

theorem entry_homogenizeRow_zero (n : ℕ) (r : List α) (zero : ∀ j, rowAt r j = 0) (i j : ℕ) :
    entry (homogenizeRow n r) i j = 0 := by
  induction r generalizing n i j with
  | nil => simp
  | cons c r ih =>
    have hc : c = 0 := zero 0
    simp only [homogenizeRow_cons, entry_add, entry_smul, hc, zero_mul, zero_add]
    cases j with
    | zero => simp
    | succ j => simpa using ih (n - 1) (fun j => zero (j + 1)) i j

theorem entry_homogenize_zero (n : ℕ) (P : List (List α)) (zero : ∀ i j, entry P i j = 0)
    (i j : ℕ) : entry (homogenize n P) i j = 0 := by
  induction P generalizing n i with
  | nil => simp
  | cons r P ih =>
    simp only [homogenize_cons, entry_add, entry_homogenizeRow_zero n r (zero 0), zero_add]
    cases i with
    | zero => simp
    | succ i => simpa using ih (n - 1) (fun i j => zero (i + 1) j) i

theorem vanishes_homogenizeRow (n : ℕ) (r : List α) (vanish : ∀ j, n < j → rowAt r j = 0) :
    Vanishes n (homogenizeRow n r) := by
  induction r generalizing n with
  | nil => intro i j _; simp
  | cons c r ih =>
    rw [homogenizeRow_cons]
    refine vanishes_add (vanishes_smul c (simplexPow_vanishes n)) ?_
    cases n with
    | zero =>
      intro i j _
      cases j with
      | zero => simp
      | succ j =>
        simpa using entry_homogenizeRow_zero (0 - 1) r (fun j => vanish (j + 1) (by omega)) i j
    | succ m => exact vanishes_shiftZ (ih m fun j hj => vanish (j + 1) (by omega))

theorem vanishes_homogenize (n : ℕ) (P : List (List α)) (vanish : Vanishes n P) :
    Vanishes n (homogenize n P) := by
  induction P generalizing n with
  | nil => intro i j _; simp
  | cons r P ih =>
    rw [homogenize_cons]
    refine vanishes_add (vanishes_homogenizeRow n r fun j hj => vanish 0 j (by omega)) ?_
    cases n with
    | zero =>
      intro i j _
      cases i with
      | zero => simp
      | succ i =>
        simpa using entry_homogenize_zero (0 - 1) P (fun i j => vanish (i + 1) j (by omega)) i j
    | succ m => exact vanishes_shiftX (ih m fun i j hij => vanish (i + 1) j (by omega))

theorem rowAt_eq_zero {r : List α} {j : ℕ} (h : r.length ≤ j) : rowAt r j = 0 := by
  induction r generalizing j with
  | nil => simp
  | cons c r ih =>
    cases j with
    | zero => simp at h
    | succ j => exact ih (by simpa using h)

theorem vanishes_of_fits (n : ℕ) (T : List (List α)) (fits : Fits n T) : Vanishes n T := by
  induction T generalizing n with
  | nil => intro i j _; simp
  | cons r T ih =>
    obtain ⟨row, last, rest⟩ := fits
    intro i j h
    cases i with
    | zero => exact rowAt_eq_zero (by simp at h; omega)
    | succ i =>
      cases n with
      | zero => simp [entry, last rfl]
      | succ m => exact ih m rest i j (by omega)

omit [CommRing α] in
theorem fits_map {β : Type*} (g : α → β) (n : ℕ) (T : List (List α)) (fits : Fits n T) :
    Fits n (T.map (List.map g)) := by
  induction T generalizing n with
  | nil => trivial
  | cons r T ih =>
    obtain ⟨row, last, rest⟩ := fits
    exact ⟨by simpa using row, fun h => by simp [last h], ih (n - 1) rest⟩

end Homogenize

/-! ## Lower bounds from entries -/

/-- Entry `(i, j)` of `m.den F - m.num D S` is nonnegative for every `(i, j)`, where `S` is the
table of `(x + z + y)^d`. -/
def EntryBound (d : ℕ) (F : List (List ℤ)) (D : ℤ) (m : ℚ) : Prop :=
  ∀ i j, m.num * D * entry (simplexPow d : List (List ℤ)) i j ≤ m.den * entry F i j

theorem le_form_of_entryBound {d : ℕ} {F : List (List ℤ)} {D : ℤ} {m : ℚ}
    (bound : EntryBound d F D m) {x z y : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hy : 0 ≤ y)
    (sum : x + z + y = 1) : (m : ℝ) * D ≤ form (Int.castRingHom ℝ) d F x z y := by
  set T := add (smul (m.den : ℤ) F) (smul (-(m.num * D)) (simplexPow d))
  have nonneg := form_nonneg d T hx hz hy fun i j => by
    simp only [T, entry_add, entry_smul]
    linarith [bound i j]
  simp only [T, form_add, form_smul, form_simplexPow, sum, one_pow, mul_one, eq_intCast,
    Int.cast_neg, Int.cast_mul, Int.cast_natCast] at nonneg
  have den : (0 : ℝ) < m.den := by exact_mod_cast m.den_pos
  have cast : (m : ℝ) = m.num / m.den := Rat.cast_def m
  rw [cast, div_mul_eq_mul_div, div_le_iff₀ den]
  linarith

/-! ## Clearing denominators -/

/-- The least common multiple of all denominators, and `1` for empty data. -/
def denLcm (P : List (List ℚ)) : ℕ :=
  P.foldr (fun r acc => r.foldr (fun c a => Nat.lcm c.den a) acc) 1

/-- Integer numerators over the common denominator `D`. They represent `D` times `P` only when
every denominator of `P` divides `D`, as for `denLcm P` (`evalWith_clearWith`). -/
def clearWith (D : ℕ) (P : List (List ℚ)) : List (List ℤ) :=
  P.map (List.map fun c => c.num * ((D / c.den : ℕ) : ℤ))

theorem denLcm_pos (P : List (List ℚ)) : 0 < denLcm P := by
  have row : ∀ (r : List ℚ) (a : ℕ), 0 < a →
      0 < r.foldr (fun c a => Nat.lcm c.den a) a := by
    intro r a ha
    induction r with
    | nil => simpa using ha
    | cons c r ih => exact Nat.lcm_pos c.den_pos ih
  induction P with
  | nil => simp [denLcm]
  | cons r P ih => exact row r _ ih

theorem dvd_denLcm (P : List (List ℚ)) : ∀ r ∈ P, ∀ c ∈ r, c.den ∣ denLcm P := by
  have row : ∀ (r : List ℚ) (a : ℕ),
      a ∣ r.foldr (fun c a => Nat.lcm c.den a) a ∧
        ∀ c ∈ r, c.den ∣ r.foldr (fun c a => Nat.lcm c.den a) a := by
    intro r a
    induction r with
    | nil => simp
    | cons c r ih =>
      refine ⟨ih.1.trans (Nat.dvd_lcm_right _ _), ?_⟩
      intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact Nat.dvd_lcm_left _ _
      · exact (ih.2 c' hc').trans (Nat.dvd_lcm_right _ _)
  induction P with
  | nil => simp
  | cons r P ih =>
    intro r' hr' c hc
    simp only [denLcm, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact (row r' _).2 c hc
    · exact (ih r' hr' c hc).trans (row r _).1

theorem evalWith_clearWith (D : ℕ) (P : List (List ℚ))
    (dvd : ∀ r ∈ P, ∀ c ∈ r, c.den ∣ D) (x z : ℝ) :
    evalWith (Int.castRingHom ℝ) (clearWith D P) x z = D * eval P x z := by
  have entry : ∀ c : ℚ, c.den ∣ D →
      ((c.num * ((D / c.den : ℕ) : ℤ) : ℤ) : ℝ) = D * (c : ℝ) := by
    intro c hc
    obtain ⟨k, hk⟩ := hc
    have den : (c.den : ℝ) ≠ 0 := by exact_mod_cast c.den_nz
    rw [hk, Nat.mul_div_cancel_left _ c.den_pos, Rat.cast_def]
    push_cast
    field_simp
  have row : ∀ r : List ℚ, (∀ c ∈ r, c.den ∣ D) → ∀ z : ℝ,
      rowEval (Int.castRingHom ℝ) (r.map fun c => c.num * ((D / c.den : ℕ) : ℤ)) z =
        D * rowEval (Rat.castHom ℝ) r z := by
    intro r hr z
    induction r with
    | nil => simp [rowEval]
    | cons c r ih =>
      simp only [List.map_cons, rowEval, eq_intCast, Rat.coe_castHom]
      rw [entry c (hr c (by simp)), ih fun c' h => hr c' (by simp [h])]
      ring
  induction P with
  | nil => simp [clearWith, eval, evalWith]
  | cons r P ih =>
    simp only [clearWith, List.map_cons, eval, evalWith] at ih ⊢
    rw [row r (dvd r (by simp)) z, ih fun r' h => dvd r' (by simp [h])]
    ring

theorem fits_clearWith (D n : ℕ) (P : List (List ℚ)) (fits : Fits n P) :
    Fits n (clearWith D P) :=
  fits_map _ n P fits

/-! ## Checks on the standard triangle -/

/-- `true` when every entry is nonnegative. -/
def nonnegTable (T : List (List ℤ)) : Bool := T.all fun r => r.all fun c => decide (0 ≤ c)

/-- The integer check: every entry of `m.den F - m.num D S` is nonnegative, where `F` is the table
of `homogenize d N` and `S` that of `(x + z + y)^d`. -/
def certifyInt (d : ℕ) (N : List (List ℤ)) (D : ℤ) (m : ℚ) : Bool :=
  nonnegTable (add (smul (m.den : ℤ) (homogenize d N)) (smul (-(m.num * D)) (simplexPow d)))

/-- The check of `m` as a lower bound for rational data on the standard triangle. -/
def certify (d : ℕ) (P : List (List ℚ)) (m : ℚ) : Bool :=
  certifyInt d (clearWith (denLcm P) P) (denLcm P) m

theorem entry_nonneg_of_nonnegTable {T : List (List ℤ)} (h : nonnegTable T = true) (i j : ℕ) :
    0 ≤ entry T i j := by
  simp only [nonnegTable, List.all_eq_true, decide_eq_true_eq] at h
  induction T generalizing i with
  | nil => simp
  | cons r T ih =>
    cases i with
    | zero =>
      have hr := h r (by simp)
      simp only [entry]
      clear h ih
      induction r generalizing j with
      | nil => simp
      | cons c r ihr =>
        cases j with
        | zero => exact hr c (by simp)
        | succ j => exact ihr j fun c' h => hr c' (by simp [h])
    | succ i => exact ih i fun r' h' => h r' (by simp [h'])

theorem entryBound_of_certifyInt {d : ℕ} {N : List (List ℤ)} {D : ℤ} {m : ℚ}
    (h : certifyInt d N D m = true) : EntryBound d (homogenize d N) D m := fun i j => by
  have := entry_nonneg_of_nonnegTable h i j
  simp only [entry_add, entry_smul] at this
  linarith

theorem le_evalWith_of_certifyInt {d : ℕ} {N : List (List ℤ)} {D : ℤ} {m : ℚ}
    (h : certifyInt d N D m = true) {x z : ℝ} (tri : InTriangle x z) :
    (m : ℝ) * D ≤ evalWith (Int.castRingHom ℝ) N x z := by
  obtain ⟨hx, hz, hxz⟩ := tri
  have := le_form_of_entryBound (entryBound_of_certifyInt h) hx hz
    (by linarith : (0 : ℝ) ≤ 1 - x - z) (by ring)
  rwa [form_homogenize _ _ _ (by ring)] at this

/-- Soundness of `certify`: a lower bound on the closed standard triangle. -/
theorem le_eval_of_certify {d : ℕ} {P : List (List ℚ)} {m : ℚ} (h : certify d P m = true)
    {x z : ℝ} (tri : InTriangle x z) : (m : ℝ) ≤ eval P x z := by
  have bound := le_evalWith_of_certifyInt h tri
  rw [evalWith_clearWith _ P (dvd_denLcm P)] at bound
  have pos : (0 : ℝ) < denLcm P := by exact_mod_cast denLcm_pos P
  push_cast at bound
  nlinarith

theorem nonneg_eval_of_certify {d : ℕ} {P : List (List ℚ)} (h : certify d P 0 = true)
    {x z : ℝ} (tri : InTriangle x z) : 0 ≤ eval P x z := by
  simpa using le_eval_of_certify h tri

/-! ## Bernstein coefficients -/

/-- `F i j / (D * S i j)`, where `S` is the table of `(x + z + y)^d`. Unvalidated: it is a simplex
Bernstein coefficient only for `F` and `D` as in `bernsteinAt` under `Fits d P`. -/
def ratioAt (d : ℕ) (F : List (List ℤ)) (D : ℤ) (i j : ℕ) : ℚ :=
  ((entry F i j : ℤ) : ℚ) /
    ((D : ℚ) * ((entry (simplexPow d : List (List ℤ)) i j : ℤ) : ℚ))

/-- Entry `j` is `f j / (D * s j)`, along the row `s`, with `f j = 0` past the end of `f`. Raw
data, used by `bernsteinInt`. -/
def ratioRow (D : ℤ) : List ℤ → List ℤ → List ℚ
  | _, [] => []
  | [], c :: s => ((0 : ℤ) : ℚ) / ((D : ℚ) * ((c : ℤ) : ℚ)) :: ratioRow D [] s
  | f :: g, c :: s => ((f : ℤ) : ℚ) / ((D : ℚ) * ((c : ℤ) : ℚ)) :: ratioRow D g s

/-- `ratioRow` along the rows of `S`, reading the rows of `F` in step. Raw data, used by
`bernsteinInt`. -/
def ratioTable (D : ℤ) : List (List ℤ) → List (List ℤ) → List (List ℚ)
  | _, [] => []
  | [], r :: S => ratioRow D [] r :: ratioTable D [] S
  | f :: F, r :: S => ratioRow D f r :: ratioTable D F S

/-- Row `i` lists `ratioAt d F D i j` for `j = 0, …, d - i`, computed in one pass over `F` and
`simplexPow d`. Raw data: entries of `F` with `i + j > d` are not read, so a lower bound on
these entries bounds the polynomial only when `F` vanishes past degree `d`
(`entryBound_of_bernsteinInt`). -/
def bernsteinInt (d : ℕ) (F : List (List ℤ)) (D : ℤ) : List (List ℚ) :=
  ratioTable D F (simplexPow d)

theorem mem_ratioRow (D : ℤ) (f s : List ℤ) (j : ℕ) (h : rowAt s j ≠ 0) :
    ((rowAt f j : ℤ) : ℚ) / ((D : ℚ) * ((rowAt s j : ℤ) : ℚ)) ∈ ratioRow D f s := by
  induction s generalizing f j with
  | nil => simp at h
  | cons c s ih =>
    cases f with
    | nil =>
      cases j with
      | zero => simp [ratioRow, rowAt]
      | succ j =>
        have := ih [] j (by simpa [rowAt] using h)
        simp only [rowAt_nil] at this ⊢
        exact List.mem_cons_of_mem _ this
    | cons a f =>
      cases j with
      | zero => simp [ratioRow, rowAt]
      | succ j => exact List.mem_cons_of_mem _ (ih f j (by simpa [rowAt] using h))

theorem mem_ratioTable (D : ℤ) (F S : List (List ℤ)) (i j : ℕ) (h : entry S i j ≠ 0) :
    ∃ r ∈ ratioTable D F S, ((entry F i j : ℤ) : ℚ) / ((D : ℚ) * ((entry S i j : ℤ) : ℚ)) ∈ r := by
  induction S generalizing F i with
  | nil => simp at h
  | cons r S ih =>
    cases F with
    | nil =>
      cases i with
      | zero =>
        refine ⟨ratioRow D [] r, by simp [ratioTable], ?_⟩
        simpa [entry] using mem_ratioRow D [] r j (by simpa [entry] using h)
      | succ i =>
        obtain ⟨r', hr', hb⟩ := ih [] i (by simpa [entry] using h)
        exact ⟨r', List.mem_cons_of_mem _ hr', by simpa [entry] using hb⟩
    | cons f F =>
      cases i with
      | zero => exact ⟨ratioRow D f r, by simp [ratioTable],
          mem_ratioRow D f r j (by simpa [entry] using h)⟩
      | succ i =>
        obtain ⟨r', hr', hb⟩ := ih F i (by simpa [entry] using h)
        exact ⟨r', List.mem_cons_of_mem _ hr', hb⟩

/-- Entry `(i, j)` of `bernstein d P`. Under `Fits d P` it is the simplex Bernstein coefficient of
degree `d` at `(i, j)` (`eval_eq_bernstein`); it does not check `Fits d P`. -/
def bernsteinAt (d : ℕ) (P : List (List ℚ)) (i j : ℕ) : ℚ :=
  ratioAt d (homogenize d (clearWith (denLcm P) P)) (denLcm P) i j

/-- The table of `bernsteinAt d P i j` over `i + j ≤ d`; row `i` lists `j = 0, …, d - i`. These
are the simplex Bernstein coefficients of degree `d` only under `Fits d P`, which the table does
not check; `le_eval_of_bernstein` assumes it, and `certify` needs no degree hypothesis. -/
def bernstein (d : ℕ) (P : List (List ℚ)) : List (List ℚ) :=
  bernsteinInt d (homogenize d (clearWith (denLcm P) P)) (denLcm P)

/-- For `Fits d P` and `x + z + y = 1`, `P` is the sum of `bernsteinAt d P i j` times the
Bernstein basis function `d!/(i! j! (d-i-j)!) x^i z^j y^(d-i-j)`. -/
theorem eval_eq_bernstein {d : ℕ} {P : List (List ℚ)} (fits : Fits d P) {x z y : ℝ}
    (sum : x + z + y = 1) :
    eval P x z = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1 - i),
      (bernsteinAt d P i j : ℝ) * ((d.choose (i + j) * (i + j).choose i : ℕ) : ℝ) *
        x ^ i * z ^ j * y ^ (d - i - j) := by
  set F := homogenize d (clearWith (denLcm P) P)
  have vanish : Vanishes d F :=
    vanishes_homogenize d _ (vanishes_of_fits d _ (fits_clearWith (denLcm P) d P fits))
  have hD : (0 : ℝ) < denLcm P := by exact_mod_cast denLcm_pos P
  have key : (denLcm P : ℝ) * eval P x z = form (Int.castRingHom ℝ) d F x z y := by
    rw [form_homogenize _ _ _ sum, evalWith_clearWith _ P (dvd_denLcm P)]
  rw [form_eq_sum _ d F vanish] at key
  have term : ∀ i ∈ Finset.range (d + 1), ∀ j ∈ Finset.range (d + 1 - i),
      (bernsteinAt d P i j : ℝ) * ((d.choose (i + j) * (i + j).choose i : ℕ) : ℝ) *
        x ^ i * z ^ j * y ^ (d - i - j) =
      (Int.castRingHom ℝ) (entry F i j) * x ^ i * z ^ j * y ^ (d - i - j) / denLcm P := by
    intro i hi j hj
    simp only [Finset.mem_range] at hi hj
    have h1 : (d.choose (i + j) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h2 : ((i + j).choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    simp only [bernsteinAt, ratioAt, entry_simplexPow, eq_intCast, F]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (term i hi)]
  simp only [← Finset.sum_div]
  rw [← key]
  field_simp

theorem entryBound_of_bernsteinInt {d : ℕ} {F : List (List ℤ)} {D : ℤ} {m : ℚ}
    (vanish : Vanishes d F) (pos : 0 < D)
    (bound : ∀ r ∈ bernsteinInt d F D, ∀ b ∈ r, m ≤ b) :
    EntryBound d F D m := by
  intro i j
  by_cases h : i + j ≤ d
  · have spos : (0 : ℤ) < entry (simplexPow d : List (List ℤ)) i j := by
      rw [entry_simplexPow]
      exact_mod_cast Nat.mul_pos (Nat.choose_pos h) (Nat.choose_pos (by omega))
    obtain ⟨r, hr, hb⟩ := mem_ratioTable D F (simplexPow d) i j spos.ne'
    have mem := bound r hr _ hb
    have dpos : (0 : ℚ) < D * entry (simplexPow d : List (List ℤ)) i j := by
      exact_mod_cast Int.mul_pos pos spos
    rw [le_div_iff₀ dpos] at mem
    have den : (0 : ℚ) < m.den := by exact_mod_cast m.den_pos
    have key : (m.num : ℚ) * D * entry (simplexPow d : List (List ℤ)) i j ≤
        m.den * entry F i j := by
      have : (m.num : ℚ) = m * m.den := by rw [Rat.mul_den_eq_num]
      rw [this]
      nlinarith
    exact_mod_cast key
  · rw [vanish i j (by omega), simplexPow_vanishes d i j (by omega)]
    simp

/-- Soundness of the Bernstein table: under `Fits d P`, if every entry of `bernstein d P` is at
least `m`, then `m ≤ P` on the closed triangle. -/
theorem le_eval_of_bernstein {d : ℕ} {P : List (List ℚ)} {m : ℚ} (fits : Fits d P)
    (bound : ∀ r ∈ bernstein d P, ∀ b ∈ r, m ≤ b) {x z : ℝ} (tri : InTriangle x z) :
    (m : ℝ) ≤ eval P x z := by
  obtain ⟨hx, hz, hxz⟩ := tri
  have pos : (0 : ℤ) < denLcm P := by exact_mod_cast denLcm_pos P
  have vanish := vanishes_homogenize d _ (vanishes_of_fits d _ (fits_clearWith (denLcm P) d P fits))
  have := le_form_of_entryBound (entryBound_of_bernsteinInt vanish pos bound) hx hz
    (by linarith : (0 : ℝ) ≤ 1 - x - z) (by ring)
  rw [form_homogenize _ _ _ (by ring), evalWith_clearWith _ P (dvd_denLcm P)] at this
  have pos' : (0 : ℝ) < denLcm P := by exact_mod_cast denLcm_pos P
  push_cast at this
  nlinarith

theorem nonneg_eval_of_bernstein {d : ℕ} {P : List (List ℚ)} (fits : Fits d P)
    (bound : ∀ r ∈ bernstein d P, ∀ b ∈ r, 0 ≤ b) {x z : ℝ} (tri : InTriangle x z) :
    0 ≤ eval P x z := by
  simpa using le_eval_of_bernstein (m := 0) fits (by simpa using bound) tri

/-! ## Exact affine substitution -/

section Affine

variable [CommRing α] [DecidableEq α]

/-- `smul c T`, or the empty table when `c = 0`. -/
def scaled (c : α) (T : List (List α)) : List (List α) := if c = 0 then [] else smul c T

/-- Multiplication by `L.1 + L.2.1 x + L.2.2 z`. -/
def mulAffine (L : α × α × α) (T : List (List α)) : List (List α) :=
  add (scaled L.1 T) (add (scaled L.2.1 (shiftX T)) (scaled L.2.2 (shiftZ T)))

/-- The table of `∑ r b e^(n-b) L^b`, with truncated exponents. -/
def composeRow (L : α × α × α) (e : α) : ℕ → List α → List (List α)
  | _, [] => []
  | n, c :: r => add [[c * e ^ n]] (mulAffine L (composeRow L e (n - 1) r))

/-- The table of `∑ P a b e^(n-a-b) L1^a L2^b`, with truncated exponents. By `evalWith_compose` it
evaluates to `e^n P(L1/e, L2/e)` when `Fits n P` and `f e ≠ 0`. -/
def compose (L1 L2 : α × α × α) (e : α) : ℕ → List (List α) → List (List α)
  | _, [] => []
  | n, r :: P => add (composeRow L2 e n r) (mulAffine L1 (compose L1 L2 e (n - 1) P))

theorem evalWith_scaled (f : α →+* ℝ) (c : α) (T : List (List α)) (x z : ℝ) :
    evalWith f (scaled c T) x z = f c * evalWith f T x z := by
  unfold scaled
  split_ifs with h
  · simp [h, evalWith]
  · exact evalWith_smul f c T x z

theorem entry_scaled (c : α) (T : List (List α)) (i j : ℕ) :
    entry (scaled c T) i j = c * entry T i j := by
  unfold scaled
  split_ifs with h
  · simp [h]
  · exact entry_smul c T i j

theorem evalWith_mulAffine (f : α →+* ℝ) (L : α × α × α) (T : List (List α))
    (x z : ℝ) :
    evalWith f (mulAffine L T) x z =
      (f L.1 + f L.2.1 * x + f L.2.2 * z) * evalWith f T x z := by
  simp only [mulAffine, evalWith_add, evalWith_scaled, evalWith_shiftX, evalWith_shiftZ]
  ring

theorem entry_mulAffine_nil (L : α × α × α) (i j : ℕ) :
    entry (mulAffine L ([] : List (List α))) i j = 0 := by
  simp only [mulAffine, entry_add, entry_scaled, entry_nil, mul_zero, zero_add]
  cases i <;> simp [shiftZ]

theorem evalWith_composeRow (f : α →+* ℝ) (L : α × α × α) (e : α) (he : f e ≠ 0)
    (n : ℕ) (r : List α) (fits : r.length ≤ n + 1) (x z : ℝ) :
    evalWith f (composeRow L e n r) x z =
      f e ^ n * rowEval f r ((f L.1 + f L.2.1 * x + f L.2.2 * z) / f e) := by
  induction r generalizing n with
  | nil => simp [composeRow, evalWith, rowEval]
  | cons c r ih =>
    simp only [composeRow, evalWith_add, evalWith_mulAffine, evalWith, rowEval, map_mul,
      map_pow, mul_zero, add_zero]
    cases r with
    | nil => simp [composeRow, evalWith, rowEval]; ring
    | cons c' r =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at fits; omega⟩
      rw [Nat.add_sub_cancel, ih m (by simp at fits ⊢; omega)]
      field_simp
      ring

theorem evalWith_compose (f : α →+* ℝ) (L1 L2 : α × α × α) (e : α) (he : f e ≠ 0)
    (n : ℕ) (P : List (List α)) (fits : Fits n P) (x z : ℝ) :
    evalWith f (compose L1 L2 e n P) x z =
      f e ^ n * evalWith f P ((f L1.1 + f L1.2.1 * x + f L1.2.2 * z) / f e)
        ((f L2.1 + f L2.2.1 * x + f L2.2.2 * z) / f e) := by
  induction P generalizing n with
  | nil => simp [compose, evalWith]
  | cons r P ih =>
    obtain ⟨row, last, rest⟩ := fits
    simp only [compose, evalWith_add, evalWith_mulAffine, evalWith_composeRow f L2 e he n r row,
      evalWith]
    cases n with
    | zero => simp [last rfl, compose, evalWith]
    | succ m =>
      rw [Nat.add_sub_cancel, ih m rest]
      field_simp
      ring

theorem vanishes_mulAffine {k : ℕ} (L : α × α × α) {T : List (List α)} (hT : Vanishes k T) :
    Vanishes (k + 1) (mulAffine L T) := by
  have scale : ∀ (c : α) {n : ℕ} {U : List (List α)}, Vanishes n U →
      Vanishes n (scaled c U) :=
    fun c n U hU i j h => by rw [entry_scaled, hU i j h, mul_zero]
  exact vanishes_add (scale _ (vanishes_mono hT (Nat.le_succ k)))
    (vanishes_add (scale _ (vanishes_shiftX hT)) (scale _ (vanishes_shiftZ hT)))

theorem vanishes_composeRow (L : α × α × α) (e : α) (n : ℕ) (r : List α)
    (fits : r.length ≤ n + 1) : Vanishes n (composeRow L e n r) := by
  induction r generalizing n with
  | nil => intro i j _; simp [composeRow]
  | cons c r ih =>
    have single : Vanishes 0 ([[c * e ^ n]] : List (List α)) := fun i j h => by
      cases i with
      | zero => cases j with
        | zero => omega
        | succ j => simp [entry, rowAt]
      | succ i => simp [entry]
    refine vanishes_add (vanishes_mono single (Nat.zero_le n)) ?_
    cases r with
    | nil => intro i j _; exact entry_mulAffine_nil L i j
    | cons c' r =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at fits; omega⟩
      exact vanishes_mulAffine L (ih m (by simp at fits ⊢; omega))

theorem vanishes_compose (L1 L2 : α × α × α) (e : α) (n : ℕ) (P : List (List α))
    (fits : Fits n P) : Vanishes n (compose L1 L2 e n P) := by
  induction P generalizing n with
  | nil => intro i j _; simp [compose]
  | cons r P ih =>
    obtain ⟨row, last, rest⟩ := fits
    refine vanishes_add (vanishes_composeRow L2 e n r row) ?_
    cases n with
    | zero =>
      rw [last rfl]
      intro i j _
      exact entry_mulAffine_nil L1 i j
    | succ m => exact vanishes_mulAffine L1 (ih m rest)

end Affine

/-- `(L.1 + L.2.1 x + L.2.2 z) / e` for integer data. -/
noncomputable def affine (L : ℤ × ℤ × ℤ) (e : ℤ) (x z : ℝ) : ℝ :=
  (L.1 + L.2.1 * x + L.2.2 * z) / e

/-- The check of `m` as a lower bound for `P (affine L1 e x z) (affine L2 e x z)` on the standard
triangle. -/
def certifyAffine (d : ℕ) (e : ℤ) (L1 L2 : ℤ × ℤ × ℤ) (P : List (List ℚ)) (m : ℚ) :
    Bool :=
  decide (0 < e) && decide (Fits d P) &&
    certifyInt d (compose L1 L2 e d (clearWith (denLcm P) P)) (e ^ d * denLcm P) m

/-- The table `bernsteinInt` of `homogenize d` of the exact integer substitution of `L1`, `L2`
over `e` into the cleared data, over the denominator `e^d D`. It describes
`P (affine L1 e x z) (affine L2 e x z)` only for `0 < e` and `Fits d P`, which the table does not
check; `le_eval_affine_of_bernstein` assumes both, and `certifyAffine` checks both. -/
def bernsteinAffine (d : ℕ) (e : ℤ) (L1 L2 : ℤ × ℤ × ℤ) (P : List (List ℚ)) :
    List (List ℚ) :=
  bernsteinInt d (homogenize d (compose L1 L2 e d (clearWith (denLcm P) P))) (e ^ d * denLcm P)

theorem evalWith_compose_clear (d : ℕ) {e : ℤ} (he : 0 < e) (L1 L2 : ℤ × ℤ × ℤ)
    (P : List (List ℚ)) (fits : Fits d P) (x z : ℝ) :
    evalWith (Int.castRingHom ℝ) (compose L1 L2 e d (clearWith (denLcm P) P)) x z =
      ((e ^ d * denLcm P : ℤ) : ℝ) * eval P (affine L1 e x z) (affine L2 e x z) := by
  have he' : ((Int.castRingHom ℝ) e) ≠ 0 := by simp; omega
  rw [evalWith_compose _ L1 L2 e he' d _ (fits_clearWith _ d P fits),
    evalWith_clearWith _ P (dvd_denLcm P)]
  simp only [eq_intCast, affine]
  push_cast
  ring

/-- Soundness of `certifyAffine`. -/
theorem le_eval_affine_of_certify {d : ℕ} {e : ℤ} {L1 L2 : ℤ × ℤ × ℤ}
    {P : List (List ℚ)} {m : ℚ} (h : certifyAffine d e L1 L2 P m = true) {x z : ℝ}
    (tri : InTriangle x z) :
    (m : ℝ) ≤ eval P (affine L1 e x z) (affine L2 e x z) := by
  simp only [certifyAffine, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨he, fits⟩, check⟩ := h
  have bound := le_evalWith_of_certifyInt check tri
  rw [evalWith_compose_clear d he L1 L2 P fits] at bound
  have pos : (0 : ℝ) < ((e ^ d * denLcm P : ℤ) : ℝ) := by
    have := denLcm_pos P
    exact_mod_cast Int.mul_pos (pow_pos he d) (by exact_mod_cast this)
  nlinarith

/-- Soundness of `bernsteinAffine`, for `0 < e` and `Fits d P`. -/
theorem le_eval_affine_of_bernstein {d : ℕ} {e : ℤ} {L1 L2 : ℤ × ℤ × ℤ}
    {P : List (List ℚ)} {m : ℚ} (he : 0 < e) (fits : Fits d P)
    (bound : ∀ r ∈ bernsteinAffine d e L1 L2 P, ∀ b ∈ r, m ≤ b) {x z : ℝ}
    (tri : InTriangle x z) : (m : ℝ) ≤ eval P (affine L1 e x z) (affine L2 e x z) := by
  obtain ⟨hx, hz, hxz⟩ := tri
  have pos : (0 : ℤ) < e ^ d * denLcm P :=
    Int.mul_pos (pow_pos he d) (by exact_mod_cast denLcm_pos P)
  have vanish := vanishes_homogenize d _
    (vanishes_compose L1 L2 e d _ (fits_clearWith (denLcm P) d P fits))
  have := le_form_of_entryBound (entryBound_of_bernsteinInt vanish pos bound) hx hz
    (by linarith : (0 : ℝ) ≤ 1 - x - z) (by ring)
  rw [form_homogenize _ _ _ (by ring), evalWith_compose_clear d he L1 L2 P fits] at this
  have pos' : (0 : ℝ) < ((e ^ d * denLcm P : ℤ) : ℝ) := by exact_mod_cast pos
  nlinarith

/-- `le_eval_affine_of_certify` on the triangle `0 ≤ s ≤ t ≤ 1/4`, through `s = x/4`,
`t = (x + z)/4`. -/
theorem le_eval_param {d : ℕ} {P : List (List ℚ)} {m : ℚ}
    (h : certifyAffine d 4 (0, 1, 0) (0, 1, 1) P m = true) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ 1 / 4) : (m : ℝ) ≤ eval P s t := by
  have := le_eval_affine_of_certify h (x := 4 * s) (z := 4 * (t - s))
    ⟨by linarith, by linarith, by linarith⟩
  simp only [affine] at this
  push_cast at this
  convert this using 2 <;> ring

/-- `le_eval_affine_of_certify` on the triangle `-1/4 ≤ s ≤ t ≤ 1/4`, through
`s = -1/4 + x/2`, `t = -1/4 + (x + z)/2`. -/
theorem le_eval_signed {d : ℕ} {P : List (List ℚ)} {m : ℚ}
    (h : certifyAffine d 4 (-1, 2, 0) (-1, 2, 2) P m = true) {s t : ℝ} (hs : -1 / 4 ≤ s)
    (hst : s ≤ t) (ht : t ≤ 1 / 4) : (m : ℝ) ≤ eval P s t := by
  have := le_eval_affine_of_certify h (x := 2 * s + 1 / 2) (z := 2 * (t - s))
    ⟨by linarith, by linarith, by linarith⟩
  simp only [affine] at this
  push_cast at this
  convert this using 2 <;> ring

/-- `le_eval_param` for the table `bernsteinAffine`, under `Fits d P`. -/
theorem le_eval_param_of_bernstein {d : ℕ} {P : List (List ℚ)} {m : ℚ} (fits : Fits d P)
    (bound : ∀ r ∈ bernsteinAffine d 4 (0, 1, 0) (0, 1, 1) P, ∀ b ∈ r, m ≤ b) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4) : (m : ℝ) ≤ eval P s t := by
  have := le_eval_affine_of_bernstein (by norm_num) fits bound (x := 4 * s) (z := 4 * (t - s))
    ⟨by linarith, by linarith, by linarith⟩
  simp only [affine] at this
  push_cast at this
  convert this using 2 <;> ring

/-- `le_eval_signed` for the table `bernsteinAffine`, under `Fits d P`. -/
theorem le_eval_signed_of_bernstein {d : ℕ} {P : List (List ℚ)} {m : ℚ} (fits : Fits d P)
    (bound : ∀ r ∈ bernsteinAffine d 4 (-1, 2, 0) (-1, 2, 2) P, ∀ b ∈ r, m ≤ b) {s t : ℝ}
    (hs : -1 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4) : (m : ℝ) ≤ eval P s t := by
  have := le_eval_affine_of_bernstein (by norm_num) fits bound (x := 2 * s + 1 / 2)
    (z := 2 * (t - s)) ⟨by linarith, by linarith, by linarith⟩
  simp only [affine] at this
  push_cast at this
  convert this using 2 <;> ring

/-! ## Identities between data -/

/-- `true` when every entry vanishes. -/
def zeroTable [Zero α] [DecidableEq α] (T : List (List α)) : Bool :=
  T.all fun r => r.all (· = 0)

theorem evalWith_eq_zero_of_zeroTable [CommRing α] [DecidableEq α] (f : α →+* ℝ)
    (T : List (List α)) (h : zeroTable T = true) (x z : ℝ) : evalWith f T x z = 0 := by
  simp only [zeroTable, List.all_eq_true, decide_eq_true_eq] at h
  induction T with
  | nil => rfl
  | cons r T ih =>
    have row : rowEval f r z = 0 := by
      have hr := h r (by simp)
      clear h ih
      induction r with
      | nil => rfl
      | cons c r ihr =>
        simp only [rowEval, hr c (by simp), map_zero, zero_add,
          ihr fun c' h => hr c' (by simp [h]), mul_zero]
    simp only [evalWith, row, ih fun r' h' => h r' (by simp [h']), mul_zero, add_zero]

/-- Two rational polynomials agree when their difference has only zero entries. -/
theorem eval_eq_of_zeroTable {A B : List (List ℚ)} (h : zeroTable (add A (smul (-1) B)) = true)
    (x z : ℝ) : eval A x z = eval B x z := by
  have := evalWith_eq_zero_of_zeroTable (Rat.castHom ℝ) _ h x z
  rw [evalWith_add, evalWith_smul] at this
  simp only [map_neg, map_one, neg_mul, one_mul] at this
  simp only [eval]
  linarith

theorem eval_mulAffine (L : ℚ × ℚ × ℚ) (Q : List (List ℚ)) (s t : ℝ) :
    eval (mulAffine L Q) s t = (L.1 + L.2.1 * s + L.2.2 * t) * eval Q s t := by
  simp [eval, evalWith_mulAffine]

/-! ## Rational points -/

/-- `∑ r j z^j` over `ℚ`. -/
def rowEvalRat : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: r, z => c + z * rowEvalRat r z

/-- `∑ P a b x^a z^b` over `ℚ`. -/
def evalRat : List (List ℚ) → ℚ → ℚ → ℚ
  | [], _, _ => 0
  | r :: P, x, z => rowEvalRat r z + x * evalRat P x z

theorem eval_ratCast (P : List (List ℚ)) (x z : ℚ) : eval P x z = (evalRat P x z : ℝ) := by
  have row : ∀ r : List ℚ, rowEval (Rat.castHom ℝ) r z = (rowEvalRat r z : ℝ) := by
    intro r
    induction r with
    | nil => simp [rowEval, rowEvalRat]
    | cons c r ih => simp [rowEval, rowEvalRat, ih]
  induction P with
  | nil => simp [eval, evalWith, evalRat]
  | cons r P ih =>
    simp only [eval, evalWith, evalRat] at ih ⊢
    rw [row, ih]
    push_cast
    ring

/-! ## Polynomials of one variable -/

/-- The polynomial `∑ p a x^a` as bivariate data. -/
def ofUnivariate (p : List ℚ) : List (List ℚ) := p.map ([·])

theorem eval_ofUnivariate (p : List ℚ) (x z : ℝ) :
    eval (ofUnivariate p) x z = rowEval (Rat.castHom ℝ) p x := by
  induction p with
  | nil => simp [ofUnivariate, eval, evalWith, rowEval]
  | cons c p ih =>
    simp only [ofUnivariate, eval, List.map_cons, evalWith, rowEval] at ih ⊢
    rw [ih]; ring

/-- A lower bound on `[0, 1]` from the check on the standard triangle. -/
theorem le_rowEval_of_certify {d : ℕ} {p : List ℚ} {m : ℚ}
    (h : certify d (ofUnivariate p) m = true) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (m : ℝ) ≤ rowEval (Rat.castHom ℝ) p x := by
  rw [← eval_ofUnivariate p x 0]
  exact le_eval_of_certify h ⟨h0, le_rfl, by linarith⟩

end Max.SimplexBernstein

/-- info: 'Max.SimplexBernstein.sum_basis' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernstein.sum_basis

/-- info: 'Max.SimplexBernstein.eval_eq_bernstein' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernstein.eval_eq_bernstein

/-- info: 'Max.SimplexBernstein.le_eval_of_bernstein' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernstein.le_eval_of_bernstein

/-- info: 'Max.SimplexBernstein.le_eval_of_certify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernstein.le_eval_of_certify

/-- info: 'Max.SimplexBernstein.le_eval_affine_of_certify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernstein.le_eval_affine_of_certify

/-- info: 'Max.SimplexBernstein.le_eval_affine_of_bernstein' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernstein.le_eval_affine_of_bernstein

/-- info: 'Max.SimplexBernstein.le_eval_param' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernstein.le_eval_param

/-- info: 'Max.SimplexBernstein.le_eval_signed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernstein.le_eval_signed

/-- info: 'Max.SimplexBernstein.le_eval_param_of_bernstein' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernstein.le_eval_param_of_bernstein

/-- info: 'Max.SimplexBernstein.le_rowEval_of_certify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernstein.le_rowEval_of_certify
