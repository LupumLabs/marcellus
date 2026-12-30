import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Cube

/-! # Integral interpolation determinant

The two additive coordinates have one common pivot. Clearing it in each row
scales the determinant by the pivot raised to the library's exact polynomial
weight. Nonzero rational minors therefore give nonzero integer determinants.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Cleared

open Pullback Rows Cube
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

def rational (γ : Triple) : Bases := fun i => (γ i : ℚ)

def left (c : Triple) (i : Index) : ℤ := c 2 * i.1 - c 0 * i.2.2

def right (c : Triple) (i : Index) : ℤ := c 2 * i.2.1 - c 1 * i.2.2

def weight (γ : Triple) (i : Index) : ℤ := γ 0 ^ i.1 * γ 1 ^ i.2.1 * γ 2 ^ i.2.2

variable {K L q : ℕ} {c γ : Triple}

def integerEntry (c γ : Triple) (r : Row K L) (i : Index) : ℤ :=
  left c i ^ first r.2 * right c i ^ second r.2 * weight γ i ^ r.1.val

def matrix (c γ : Triple) (e : Row K L → Index) : Matrix (Row K L) (Row K L) ℤ :=
  Matrix.of fun r j => integerEntry c γ r (e j)

theorem good (h : ∀ i, 0 < γ i) (h₀ : 1 < γ 0) : Good (rational γ) := by
  unfold rational
  exact ⟨fun i => by exact_mod_cast h i, by exact_mod_cast h₀⟩

theorem left_cast (hc : c 2 ≠ 0) (i : Index) :
    (left c i : ℚ) = c 2 * (phiMap c i).1 := by
  have hp : (c 2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  simp only [left, phiMap]
  push_cast
  field_simp

theorem right_cast (hc : c 2 ≠ 0) (i : Index) :
    (right c i : ℚ) = c 2 * (phiMap c i).2 := by
  have hp : (c 2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  simp only [right, phiMap]
  push_cast
  field_simp

theorem entry_cast (hc : c 2 ≠ 0) (γ : Triple) (r : Row K L) (i : Index) :
    (integerEntry c γ r i : ℚ) = (c 2 : ℚ) ^ r.2.1.val * entry r (site c (rational γ) i) := by
  rw [integerEntry, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_pow,
    left_cast hc, right_cast hc, ← degree r.2, pow_add, mul_pow, mul_pow]
  simp only [weight, entry, site, rational]
  push_cast
  ring

private theorem triangular_weight (K : ℕ) :
    3 * (∑ i ∈ Finset.range K, (i + 1) * i) = K * (K + 1) * (K - 1) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases k with
    | zero => decide
    | succ m => simp only [Nat.succ_sub_one]; ring

theorem degree_sum (K L : ℕ) :
    ∑ r : Row K L, r.2.1.val = jetPolyDegreeSum K L := by
  rw [Fintype.sum_prod_type]
  simp only [Power, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (i + 1) * i)]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  rw [(jet_degree_spectrum_closed_forms K L).2.1, mul_left_comm, triangular_weight]
  ring

theorem multiplicative_sum (K L : ℕ) :
    2 * (∑ r : Row K L, r.1.val) = jetRowCount K L * (L - 1) := by
  rw [Fintype.sum_prod_type, ← count, Fintype.card_prod, Fintype.card_fin]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => i)]
  change 2 * (_ * ∑ i ∈ Finset.range L, i) = _
  rw [mul_comm L, mul_assoc (Fintype.card _), ← Finset.sum_range_id_mul_two L]
  ring

/-- All columns are arbitrary, so the scaling identity also covers singular minors. -/
theorem det_cast (hc : c 2 ≠ 0) (γ : Triple) (e : Row K L → Index) :
    ((matrix c γ e).det : ℚ) = (c 2 : ℚ) ^ jetPolyDegreeSum K L *
      (Matrix.of fun r j => entry r (site c (rational γ) (e j))).det := by
  let A := Matrix.of fun (r j : Row K L) => entry r (site c (rational γ) (e j))
  let v := fun r : Row K L => (c 2 : ℚ) ^ r.2.1.val
  have eq : (Int.castRingHom ℚ).mapMatrix (matrix c γ e) =
      Matrix.of (fun r j => v r * A r j) := by
    ext r j
    exact entry_cast hc γ r (e j)
  change (Int.castRingHom ℚ) (matrix c γ e).det = _
  rw [RingHom.map_det, eq, Matrix.det_mul_column]
  simp only [v, Finset.prod_pow_eq_pow_sum, degree_sum]
  rfl

/-- The projected-cube alternative with a genuinely integral interpolation minor. -/
theorem det_or_short (h : IsPrimitive3 c) (hc : c 2 ≠ 0) (hq : q ≤ vecInfNorm c)
    (hg : ∀ i, 0 < γ i) (h₀ : 1 < γ 0) (h₂ : L * (K - 1) < q * q)
    (h₃ : (L * (K - 1)) ^ 2 < q ^ 3) :
    (∃ e : Row K L ↪ ↥(grid L q), (matrix c γ (fun j => (e j).val)).det ≠ 0) ∨
      Short c q (L * (K - 1)) := by
  refine (determinant_or_short h hc hq (good hg h₀) h₂ h₃).imp_left ?_
  rintro ⟨_, e, he⟩
  refine ⟨e, fun hz => ?_⟩
  have hdet := det_cast hc γ (fun j => (e j).val)
  rw [hz, Int.cast_zero] at hdet
  exact mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr hc)) he hdet.symm

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Cleared
