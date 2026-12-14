import Max.Arithmetic.DyadicNormalizedMinor
import Max.Arithmetic.DyadicRowRefinement

/-!. Sharpness on one fixed class from the captured Rust row checks. -/

namespace Max.Arithmetic.DyadicRowRefinement

open Aeneas Aeneas.Std Result MaxArithClosureSource CertVerdict
open DyadicEvaluation InterpolationJetRank

set_option autoImplicit false

variable {n K L : ℕ}

/-- All generators supply the lower bound. A single odd normalized minor
from the same table attains it. No bound on the sum of the depths is needed. -/
theorem sharp_of_parity (g U : ℤ) (rows : Fin n → Row K L)
    (H : Matrix (Fin n) (Fin n) ℤ) (e : Fin n → U32)
    (coefficients : Fin n → Slice U128)
    (column : Fin (K * L) → Fin K → Fin L → Slice U128)
    (bit : Fin n → Fin (K * L) → Fin K → Fin L → Bool)
    (hodd : Odd H.det)
    (hcoeff : ∀ i, Represents (coefficients i) (H i))
    (hcolumn : ∀ x y z, Represents (column x y z) (fun r => entry g U x y z (rows r)))
    (haccept : ∀ i x y z, dyadic.verify_dyadic_row_parity (coefficients i) (column x y z) (e i) =
      ok (Accept (bit i x y z)))
    (a : Fin n → Fin (K * L)) (b : Fin n → Fin K) (c : Fin n → Fin L)
    (hb : Odd (Matrix.of fun i j => if bit i (a j) (b j) (c j) then 1 else (0 : ℤ)).det) :
    (∀ x y z : Fin n → ℕ, (2 : ℤ) ^ (∑ i, (e i).val) ∣
      (Matrix.of fun i j => entry g U (x j) (y j) (z j) (rows i)).det) ∧
    DyadicExchange.depth (Matrix.of fun i j => entry g U (a j) (b j) (c j) (rows i)).det =
      ((∑ i, (e i).val : ℕ) : ℕ∞) := by
  have residue (i x y z) := parity_of_accept (hcoeff i) (hcolumn x y z) (haccept i x y z)
  constructor
  · apply pow_dvd_det_of_box g U rows H (fun i => (e i).val) hodd
    intro i x y z
    have h := (residue i x y z).of_dvd (pow_dvd_pow (2 : ℤ) (Nat.le_succ _))
    exact h.dvd_iff.mpr (dvd_mul_right _ _)
  · apply depth_of_normalized_minor _ H _ (fun i => (e i).val) hodd hb
    intro i j
    exact residue i (a j) (b j) (c j)

end Max.Arithmetic.DyadicRowRefinement
