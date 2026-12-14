import Max.Arithmetic.DyadicRadius
import Max.Arithmetic.DyadicExchangeFast

/-! Decide coefficientwise divisibility by a scalar search in the finite evaluation box. -/

namespace Max.Arithmetic.DyadicRadius

open Polynomial Finset

set_option autoImplicit false

variable {U : ℤ} {V b : ℕ}

open InterpolationJetRank

/-- The scalar box search decides the common polynomial divisor at any precision.
The three coordinate tuples on the polynomial side are unrestricted. -/
theorem search_disc_iff {K L N : ℕ} (hv : 2 ≤ V) (hu : DyadicExchange.depth (U - 1) = V)
    (g : ℤ) (rows : Fin N → Row K L) (hl : L ≤ 2 ^ (b + 1)) (T : ℕ) :
    (2 : ℤ) ^ T ∣ (DyadicExchange.Fast.searchBox g U rows T).2 ↔
      ∀ x y z : Fin N → ℕ, (2 : ℤ[X]) ^ T ∣
        (Matrix.of fun i j =>
          C ((x j : ℤ) ^ (rows i).2.1.val * (y j : ℤ) ^ (rows i).1.val) *
            (C (g ^ x j) * (C U + 2 ^ (V + b) * X) ^ z j) ^ (rows i).2.2.val).det := by
  rw [DyadicExchange.Fast.searchBox_iff]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  have h := disc_iff (k := T) hv hu (fun i j : Fin N =>
    (x j : ℤ) ^ (rows i).2.1.val * (y j : ℤ) ^ (rows i).1.val *
      (g ^ x j) ^ (rows i).2.2.val) (fun i => (rows i).2.2.val)
    (fun i => (rows i).2.2.isLt.trans_le hl)
  simpa only [sample, DyadicEvaluation.entry, mul_pow, map_mul, map_pow, mul_assoc] using h

#print axioms search_disc_iff

end Max.Arithmetic.DyadicRadius
