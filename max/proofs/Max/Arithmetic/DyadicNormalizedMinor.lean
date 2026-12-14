import Max.Arithmetic.DyadicDepth
import Max.Arithmetic.DyadicEvaluation

/-!. Sharp dyadic determinant bounds from a normalized minor. -/

namespace Max.Arithmetic.DyadicEvaluation

set_option autoImplicit false

/-- One extra bit in each transformed row detects an odd residual determinant.
The row transformation itself need only have odd determinant. -/
theorem depth_of_normalized_minor {n : ℕ} (A H B : Matrix (Fin n) (Fin n) ℤ)
    (e : Fin n → ℕ) (hh : Odd H.det) (hb : Odd B.det)
    (he : ∀ i j, (H * A) i j ≡ 2 ^ (e i) * B i j [ZMOD 2 ^ (e i + 1)]) :
    DyadicExchange.depth A.det = ((∑ i, e i : ℕ) : ℕ∞) := by
  choose d hd using fun i j => Int.modEq_iff_dvd.mp (he i j)
  let C := Matrix.of fun i j => B i j - 2 * d i j
  have rows : H * A = Matrix.of (fun i j => (2 : ℤ) ^ e i * C i j) := by
    ext i j
    simp only [C, Matrix.of_apply]
    have h := hd i j
    rw [pow_succ] at h
    linear_combination -h
  have parity : C.det ≡ B.det [ZMOD 2] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
    let f := Int.castRingHom (ZMod 2)
    change f C.det = f B.det
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    change ((B i j - 2 * d i j : ℤ) : ZMod 2) = ↑(B i j)
    simp [show (2 : ZMod 2) = 0 by decide]
  have hc : Odd C.det := Int.odd_iff.mpr (Eq.trans parity (Int.odd_iff.mp hb))
  obtain ⟨a, ha⟩ := pow_dvd_det_of_rows A H e hh (fun i j => ⟨C i j, by rw [rows]; rfl⟩)
  have eq := Matrix.det_mul H A
  rw [rows, Matrix.det_mul_column, Finset.prod_pow_eq_pow_sum, ha, mul_left_comm H.det] at eq
  have residual := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (∑ i, e i) ≠ 0) eq
  rw [residual] at hc
  exact (DyadicExchange.depth_iff _ _).mpr ⟨a, (Int.odd_mul.mp hc).2, ha⟩

end Max.Arithmetic.DyadicEvaluation
