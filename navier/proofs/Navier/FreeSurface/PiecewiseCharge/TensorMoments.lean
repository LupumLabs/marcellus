import Navier.FreeSurface.PiecewisePolynomialIntegral

/-! Exact factorization of every signed tensor square moment. The integer
tables are the native monomial-to-Legendre graph, with no floating arithmetic.
-/

namespace Navier.FreeSurface.PiecewiseCharge.TensorMoments

open Finset

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def spatialTable : Fin 10 → Fin 10 → ℤ := ![
  ![6126120,3063060,2042040,1531530,1225224,1021020,875160,765765,680680,612612],
  ![0,3063060,3063060,2756754,2450448,2187900,1969110,1786785,1633632,1503684],
  ![0,0,1021020,1531530,1750320,1823250,1823250,1786785,1732640,1670760],
  ![0,0,0,306306,612612,850850,1021020,1137045,1212848,1259496],
  ![0,0,0,0,87516,218790,358020,487305,599760,694008],
  ![0,0,0,0,0,24310,72930,137445,209440,282744],
  ![0,0,0,0,0,0,6630,23205,49504,83538],
  ![0,0,0,0,0,0,0,1785,7140,17010],
  ![0,0,0,0,0,0,0,0,476,2142],
  ![0,0,0,0,0,0,0,0,0,126]]

def temporalTable : Fin 3 → Fin 3 → ℤ := ![![6,3,2],![0,3,3],![0,0,1]]
def spaceMap (k i : Fin 10) : ℚ := (spatialTable k i : ℚ)/6126120
def timeMap (k i : Fin 3) : ℚ := (temporalTable k i : ℚ)/6

theorem spatial_gram (i j : Fin 10) :
    (∑ k : Fin 10, spaceMap k i*spaceMap k j/(2*k.val+1 : ℚ)) =
      1/(i.val+j.val+1 : ℚ) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [spaceMap,spatialTable,Fin.sum_univ_succ]

theorem temporal_gram (i j : Fin 3) :
    (∑ k : Fin 3, timeMap k i*timeMap k j/(2*k.val+1 : ℚ)) =
      1/(i.val+j.val+1 : ℚ) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [timeMap,temporalTable,Fin.sum_univ_succ]

theorem gram_expansion {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : κ → ι → ℚ) (d : κ → ℚ) (a b : ι → ℚ) :
    (∑ k, (∑ i, T k i*a i)*(∑ j, T k j*b j)/d k) =
      ∑ i, ∑ j, a i*b j*(∑ k, T k i*T k j/d k) := by
  classical
  calc
    _ = ∑ k, ∑ i, ∑ j, a i*b j*(T k i*T k j/d k) := by
      apply sum_congr rfl
      intro k _
      simp only [sum_mul,mul_sum,sum_div]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, ∑ k, a i*b j*(T k i*T k j/d k) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by simp_rw [mul_sum]

abbrev Index := Fin 3 × Fin 10

def tensorMap (k i : Index) : ℚ := timeMap k.1 i.1*spaceMap k.2 i.2
def diagonalDenominator (k : Index) : ℚ := (2*k.1.val+1)*(2*k.2.val+1)
def crossDenominator (i j : Index) : ℚ :=
  (i.1.val+j.1.val+1)*(i.2.val+j.2.val+1)

theorem tensor_gram (i j : Index) :
    (∑ k, tensorMap k i*tensorMap k j/diagonalDenominator k) =
      1/crossDenominator i j := by
  rw [Fintype.sum_prod_type]
  calc
    _ = (∑ k : Fin 3, timeMap k i.1*timeMap k j.1/(2*k.val+1 : ℚ))*
        (∑ l : Fin 10, spaceMap l i.2*spaceMap l j.2/(2*l.val+1 : ℚ)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      simp only [tensorMap,diagonalDenominator]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ = _ := by
      rw [temporal_gram,spatial_gram]
      simp only [crossDenominator,one_div,mul_inv_rev]
      ring

def transformed (a : Index → ℚ) (k : Index) : ℚ := ∑ i, tensorMap k i*a i
def signedMoment (a b : Index → ℚ) : ℚ := ∑ i, ∑ j, a i*b j/crossDenominator i j
def diagonalSquare (a : Index → ℚ) : ℚ := ∑ k, transformed a k^2/diagonalDenominator k

/-- Every mixed spatial/temporal term is retained by the diagonal evaluation. -/
theorem diagonal_square_eq_signed (a : Index → ℚ) :
    diagonalSquare a = signedMoment a a := by
  unfold diagonalSquare transformed
  simp only [pow_two]
  rw [gram_expansion]
  simp_rw [tensor_gram]
  simp only [signedMoment,div_eq_mul_inv,one_mul]

theorem diagonal_square_nonneg (a : Index → ℚ) : 0 ≤ diagonalSquare a := by
  apply sum_nonneg
  intro k _
  apply div_nonneg (sq_nonneg _)
  unfold diagonalDenominator
  positivity

end Navier.FreeSurface.PiecewiseCharge.TensorMoments
