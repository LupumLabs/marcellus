import Navier.FreeSurface.PiecewiseCharge.Charges
import Navier.FreeSurface.PiecewiseCharge.Degrees

/-! Real integral meaning of the native finite tensor/diagonal moment graph.
Its inputs are exact low-to-high power coefficients, including every cross term.
-/

namespace Navier.FreeSurface.PiecewiseCharge.MomentBridge

open Finset Polynomial MeasureTheory
open TensorMoments PiecewisePolynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

theorem sum_rotate3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℚ) :
    (∑ a,∑ b,∑ c,f a b c) = ∑ c,∑ a,∑ b,f a b c := by
  classical
  calc
    _ = ∑ a,∑ c,∑ b,f a b c := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = _ := by rw [sum_comm]

def tensorPieces (a : Fin 9 → Index → ℚ) : Fin 3 → Pieces :=
  fun t e => dense (fun s => a e (t,s))

theorem signed_moment_eq (a b : Fin 9 → Index → ℚ) :
    timeProductMoment (tensorPieces a) (tensorPieces b) =
      ∑ e, width e*signedMoment (a e) (b e) := by
  simp only [timeProductMoment,productMoment,tensorPieces,dense_product_moment,
    signedMoment,Fintype.sum_prod_type,crossDenominator]
  simp_rw [mul_sum,sum_div]
  rw [sum_rotate3]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem diagonal_moment_eq (a : Fin 9 → Index → ℚ) :
    timeProductMoment (tensorPieces a) (tensorPieces a) =
      ∑ e, width e*diagonalSquare (a e) := by
  rw [signed_moment_eq]
  simp_rw [diagonal_square_eq_signed]

theorem diagonal_real_integral (a : Fin 9 → Index → ℚ) :
    (∫ theta in (0 : ℝ)..1, ‖fieldCurve (tensorPieces a) theta‖^2) =
      ((∑ e,width e*diagonalSquare (a e) : ℚ) : ℝ) := by
  rw [time_square_denotes,diagonal_moment_eq]

def coefficients (p : Fin 3 → Pieces) : Fin 9 → Index → ℚ :=
  fun e i => (p i.1 e).coeff i.2.val

theorem dense_coefficients (p : Polynomial ℚ) (hp : p.natDegree≤9) :
    dense (fun i : Fin 10 => p.coeff i.val)=p := by
  classical
  ext j
  simp only [dense,finsetSum_coeff,coeff_monomial]
  by_cases hj : j<10
  · have he (i : Fin 10) : (if i.val=j then p.coeff i.val else 0)=
        (if i=⟨j,hj⟩ then p.coeff j else 0) := by
      by_cases h : i.val=j
      · have hi : i=⟨j,hj⟩ := Fin.ext h
        simp [hi]
      · have hi : i≠⟨j,hj⟩ := by intro he; exact h (congrArg Fin.val he)
        simp [h,hi]
    simp only [he,sum_ite_eq',mem_univ,ite_true]
  · have hz : p.coeff j=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hne (i : Fin 10) : i.val≠j := by omega
    simp only [hne,ite_false,sum_const_zero,hz]

theorem tensorPieces_coefficients (p : Fin 3 → Pieces) (hp : ∀ i,HasDegree 9 (p i)) :
    tensorPieces (coefficients p)=p := by
  funext i e
  exact dense_coefficients (p i e) (hp i e)

theorem actual_diagonal_moment (p : Fin 3 → Pieces) (hp : ∀ i,HasDegree 9 (p i)) :
    timeProductMoment p p=∑ e,width e*diagonalSquare (coefficients p e) := by
  calc
    _=timeProductMoment (tensorPieces (coefficients p)) (tensorPieces (coefficients p)) := by
      rw [tensorPieces_coefficients p hp]
    _=_ := diagonal_moment_eq _

theorem alpha_diagonal_moment (b : BlockData) :
    timeProductMoment b.alpha b.alpha=∑ e,width e*diagonalSquare (coefficients b.alpha e) :=
  actual_diagonal_moment b.alpha b.alpha_degree

theorem beta_diagonal_moment (b : BlockData) :
    timeProductMoment b.beta b.beta=∑ e,width e*diagonalSquare (coefficients b.beta e) :=
  actual_diagonal_moment b.beta (fun i => (b.beta_degree i).mono (by decide))

theorem fluxA_diagonal_moment (b : BlockData) :
    timeProductMoment b.fluxA b.fluxA=∑ e,width e*diagonalSquare (coefficients b.fluxA e) :=
  actual_diagonal_moment b.fluxA (fun i => (b.fluxA_degree i).mono (by decide))

theorem fluxB_diagonal_moment (b : BlockData) :
    timeProductMoment b.fluxB b.fluxB=∑ e,width e*diagonalSquare (coefficients b.fluxB e) :=
  actual_diagonal_moment b.fluxB (fun i => (b.fluxB_degree i).mono (by decide))

end
end Navier.FreeSurface.PiecewiseCharge.MomentBridge
