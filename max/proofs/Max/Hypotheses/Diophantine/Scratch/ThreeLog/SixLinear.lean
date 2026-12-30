import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Short

/-! # Four short rows force a zero exponent vector

A certificate stores four modular multipliers. Centering their products
with the tested row gives integer coefficients. Separate bounds on the
positive and negative parts are sufficient because the exponents are
nonnegative. The exact signed determinant is evaluated by cofactor expansion.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixLinear

set_option autoImplicit false

abbrev Vec := Fin 4 → ℤ
abbrev Square := Matrix (Fin 4) (Fin 4) ℤ

def center (q : ℕ) (z : ℤ) : ℤ := (z + q / 2) % q - q / 2

def rows (q : ℕ) (x : Vec) (t : Fin 4 → ℕ) : Square :=
  Matrix.of fun i j => center q (t i * x j)

def form (x : Vec) (a b c d : ℕ) : ℤ := x 0 * a + x 1 * b - (x 2 * c + x 3 * d)

def fits (q H : ℕ) (x : Vec) : Prop :=
  (x 0).toNat * H + (x 1).toNat * H + (-x 2).toNat * H + (-x 3).toNat * H < q ∧
  (-x 0).toNat * H + (-x 1).toNat * H + (x 2).toNat * H + (x 3).toNat * H < q

instance fitsDecidable (q H : ℕ) (x : Vec) : Decidable (fits q H x) := by
  unfold fits
  infer_instance

def triple (A : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1
    - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0
    + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

def volume (A : Square) : ℤ :=
  let f (j : Fin 4) := (-1 : ℤ) ^ j.val * A 0 j * triple (A.submatrix Fin.succ j.succAbove)
  f 0 + f 1 + f 2 + f 3

theorem volume_eq (A : Square) : volume A = A.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  rfl

variable {q H a b c d : ℕ} {x : Vec} {t : Fin 4 → ℕ} {A : Square}

theorem congruent (q : ℕ) (z : ℤ) : center q z ≡ z [ZMOD q] := by
  simpa only [center, add_sub_cancel_right] using
    (Int.mod_modEq (z + (q : ℤ) / 2) q).sub_right ((q : ℤ) / 2)

theorem scaled (h : (q : ℤ) ∣ form x a b c d) (t : Fin 4 → ℕ) (i : Fin 4) :
    (q : ℤ) ∣ form (rows q x t i) a b c d := by
  have r (j : Fin 4) (k : ℕ) := (congruent q (t i * x j)).mul_right (k : ℤ)
  have e := ((r 0 a).add (r 1 b)).sub ((r 2 c).add (r 3 d))
  simp only [mul_assoc, ← mul_add, ← mul_sub] at e
  have u := dvd_mul_of_dvd_right h (t i : ℤ)
  exact (Int.modEq_zero_iff_dvd.mp (e.trans (Int.modEq_zero_iff_dvd.mpr u)))

theorem zero (h : fits q H x) (ha : a ≤ H) (hb : b ≤ H) (hc : c ≤ H) (hd : d ≤ H)
    (dvd : (q : ℤ) ∣ form x a b c d) : form x a b c d = 0 := by
  obtain ⟨pos, neg⟩ := h
  have p := Int.ofNat_lt.mpr pos
  have n := Int.ofNat_lt.mpr neg
  push_cast at p n
  have lo : -(q : ℤ) < form x a b c d := by
    unfold form
    linarith only [n, Short.upper (-x 0) ha, Short.upper (-x 1) hb,
      Short.upper (x 2) hc, Short.upper (x 3) hd]
  have hi : form x a b c d < q := by
    unfold form
    linarith only [p, Short.upper (x 0) ha, Short.upper (x 1) hb,
      Short.upper (-x 2) hc, Short.upper (-x 3) hd]
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega)

theorem independent (ne : volume A ≠ 0) (h : ∀ i, form (A i) a b c d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  let v : Vec := ![(a : ℤ), (b : ℤ), -(c : ℤ), -(d : ℤ)]
  have eq : A.mulVec v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    unfold form at h
    linear_combination h i
  have z : v = 0 := by
    by_contra bad
    exact ne ((volume_eq _).trans (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, bad, eq⟩))
  have f (i : Fin 4) : v i = 0 := congrFun z i
  simpa [v] using And.intro (f 0) (And.intro (f 1) (And.intro (f 2) (f 3)))

theorem vanish (size : ∀ i, fits q H (rows q x t i)) (det : volume (rows q x t) ≠ 0)
    (ha : a ≤ H) (hb : b ≤ H) (hc : c ≤ H) (hd : d ≤ H)
    (test : (q : ℤ) ∣ form x a b c d) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
  independent det fun i => zero (size i) ha hb hc hd (scaled test t i)

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixLinear
