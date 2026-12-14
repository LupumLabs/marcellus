import Max.Arithmetic.BinaryInverseRefinement
import Max.Arithmetic.DyadicParityRefinement
import Max.Arithmetic.DyadicRadiusSearch

/-! Transfer a packed inverse certificate to the whole polynomial disc. -/

namespace Max.Arithmetic.DyadicRowRefinement

open Aeneas Aeneas.Std Result MaxArithClosureSource CertVerdict
open DyadicEvaluation InterpolationJetRank Polynomial

set_option autoImplicit false

variable {n K L V b : ℕ} {U : ℤ}

/-- Both inverse tables refer to the same computation. The bound holds coefficientwise
on the disc and the selected minor attains it at the centre. -/
theorem sharp_on_disc (hv : 2 ≤ V) (hu : DyadicExchange.depth (U - 1) = V)
    (hl : L ≤ 2 ^ (b + 1)) (g : ℤ) (rows : Fin n → Row K L)
    (H : Matrix (Fin n) (Fin n) ℤ) (e : Fin n → U32)
    (coefficients : Fin n → Slice U128)
    (column : Fin (K * L) → Fin K → Fin L → Slice U128)
    (bit : Fin n → Fin (K * L) → Fin K → Fin L → Bool)
    (hH : BinaryDot.Accepted H)
    (hcoeff : ∀ i, Represents (coefficients i) (H i))
    (hcolumn : ∀ x y z, Represents (column x y z) (fun r => entry g U x y z (rows r)))
    (haccept : ∀ i x y z, dyadic.verify_dyadic_row_parity (coefficients i) (column x y z) (e i) =
      ok (Accept (bit i x y z)))
    (s : Fin n → Fin (K * L)) (t : Fin n → Fin K) (u : Fin n → Fin L)
    (hminor : BinaryDot.Accepted
      (Matrix.of fun i j => if bit i (s j) (t j) (u j) then 1 else (0 : ℤ))) :
    (∀ x y z : Fin n → ℕ, (2 : ℤ[X]) ^ (∑ i, (e i).val) ∣
      (Matrix.of fun i j =>
        C ((x j : ℤ) ^ (rows i).2.1.val * (y j : ℤ) ^ (rows i).1.val) *
          (C (g ^ x j) * (C U + 2 ^ (V + b) * X) ^ z j) ^ (rows i).2.2.val).det) ∧
    DyadicExchange.depth (Matrix.of fun i j => entry g U (s j) (t j) (u j) (rows i)).det =
      ((∑ i, (e i).val : ℕ) : ℕ∞) := by
  obtain ⟨lower, sharp⟩ := sharp_of_parity g U rows H e coefficients column bit hH.odd
    hcoeff hcolumn haccept s t u hminor.odd
  rw [← DyadicRadius.search_disc_iff hv hu g rows hl, DyadicExchange.Fast.searchBox_iff]
  exact ⟨lower, sharp⟩

#print axioms sharp_on_disc

end Max.Arithmetic.DyadicRowRefinement
