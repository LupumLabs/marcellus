import Max.Arithmetic.DyadicJetWeighted
import Max.Arithmetic.DyadicJetVandermonde

/-!. Signed scalar coefficients and nested minors. -/

namespace Max.Arithmetic.DyadicJetCornerValuation

open Matrix Polynomial

set_option autoImplicit false

noncomputable section

def base (k m : ℕ) : ℚ :=
  9/80 * (64/9 : ℚ)⁻¹ ^ k * (-(64/9 : ℚ)⁻¹)^m *
    ((ascPochhammer ℚ m).eval ((k : ℚ) + 1/2) / m.factorial)

def leadingDet {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hr : r ≤ n) : ℚ :=
  (A.submatrix (Fin.castLE hr) (Fin.castLE hr)).det

/-- Keep the first i rows, then select row j. -/
def shiftedDet {n i : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (j : Fin n) (hij : i ≤ j.val) : ℚ :=
  (A.submatrix (Fin.lastCases j (Fin.castLE (show i ≤ n by omega)))
    (Fin.castLE (show i+1 ≤ n by omega))).det

end
end Max.Arithmetic.DyadicJetCornerValuation
