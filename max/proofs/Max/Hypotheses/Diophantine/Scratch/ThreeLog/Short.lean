import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Binary

/-! # Three short linear forms on a nonnegative box

A row is a multiple, modulo q, of the tested congruence. Separate bounds
on the positive and negative coefficients make its value strictly smaller
than q in absolute value. It must therefore vanish as an integer. Three
independent rows force all three exponents to vanish.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Short

set_option autoImplicit false

structure Row where
  a : ℤ
  b : ℤ
  e : ℤ
  t : ℤ

/-- The third exponent always occurs with a minus sign. -/
def form (r : Row) (a b e : ℕ) : ℤ := r.a * a + r.b * b - r.e * e

def fits (q H : ℕ) (u v w : ℤ) (r : Row) : Prop :=
  (q : ℤ) ∣ r.a - r.t * u ∧ (q : ℤ) ∣ r.b - r.t * v ∧ (q : ℤ) ∣ r.e - r.t * w ∧
  (r.a.toNat + r.b.toNat + (-r.e).toNat) * H < q ∧
  ((-r.a).toNat + (-r.b).toNat + r.e.toNat) * H < q

instance fitsDecidable (q H : ℕ) (u v w : ℤ) (r : Row) : Decidable (fits q H u v w r) := by
  unfold fits
  infer_instance

def det (x y z : Row) : ℤ :=
  x.a * (y.b * z.e - y.e * z.b) + x.b * (y.e * z.a - y.a * z.e) + x.e * (y.a * z.b - y.b * z.a)

variable {q H a b e : ℕ} {u v w : ℤ} {x y z : Row}

theorem upper (m : ℤ) (h : a ≤ H) : m * a ≤ (m.toNat : ℤ) * H :=
  mul_le_mul (by omega) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem zero (h : fits q H u v w x) (ha : a ≤ H) (hb : b ≤ H) (he : e ≤ H)
    (test : (q : ℤ) ∣ u * a + v * b - w * e) : form x a b e = 0 := by
  obtain ⟨da, db, de, pos, neg⟩ := h
  have d : (q : ℤ) ∣ form x a b e := by
    have s := dvd_sub (dvd_add (dvd_mul_of_dvd_left da (a : ℤ))
      (dvd_mul_of_dvd_left db (b : ℤ))) (dvd_mul_of_dvd_left de (e : ℤ))
    convert! dvd_add s (dvd_mul_of_dvd_right test x.t) using 1
    unfold form
    ring
  have p : ((x.a.toNat : ℤ) + x.b.toNat + (-x.e).toNat) * H < q := by exact_mod_cast pos
  have n : (((-x.a).toNat : ℤ) + (-x.b).toNat + x.e.toNat) * H < q := by exact_mod_cast neg
  have lo : -(q : ℤ) < form x a b e := by
    unfold form
    linarith only [n, upper (-x.a) ha, upper (-x.b) hb, upper x.e he]
  have hi : form x a b e < q := by
    unfold form
    linarith only [p, upper x.a ha, upper x.b hb, upper (-x.e) he]
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)

theorem independent (ne : det x y z ≠ 0)
    (hx : form x a b e = 0) (hy : form y a b e = 0) (hz : form z a b e = 0) :
    a = 0 ∧ b = 0 ∧ e = 0 := by
  unfold form at hx hy hz
  have vanish (n : ℕ) (h : det x y z * n = 0) : n = 0 := by
    exact_mod_cast (mul_eq_zero.mp h).resolve_left ne
  refine ⟨vanish _ ?_, vanish _ ?_, vanish _ ?_⟩ <;> unfold det
  · linear_combination (y.b * z.e - y.e * z.b) * hx + (z.b * x.e - z.e * x.b) * hy +
      (x.b * y.e - x.e * y.b) * hz
  · linear_combination (y.e * z.a - y.a * z.e) * hx + (z.e * x.a - z.a * x.e) * hy +
      (x.e * y.a - x.a * y.e) * hz
  linear_combination (y.b * z.a - y.a * z.b) * hx + (z.b * x.a - z.a * x.b) * hy +
    (x.b * y.a - x.a * y.b) * hz

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Short
