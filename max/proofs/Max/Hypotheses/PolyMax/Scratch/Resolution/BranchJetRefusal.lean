import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetZonal
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetComplex
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPrice

/-! # A real lower bound of 12 does not buy a transverse certificate

On the equator of the physical four-site example, the two measured rows
are 12(x,y)(x²+y²). They do not approach zero on the real unit circle,
but the complex direction (i,1) kills both. That frame fails at every
price even though it has an orthonormal pair of transverse directions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRefusal

open Polynomial BranchJetZonal BranchJetFrame BranchJetPrimitive BranchFormSlice
open BranchFormPair BranchFormGradient BranchJetPrice BranchJetComplex

set_option autoImplicit false
noncomputable section

def frame (s : ℝ) (h : |s| ≤ 1) : Frame where
  a := 0
  b := ![1,s]
  small := by simp
  short := by intro i; fin_cases i <;> simp [h]
  clear := by norm_num

def sectionAt (F : Frame) := sectionPoly (form p q 0 1 3) F.a F.b

theorem evaluate (s : ℝ) (h : |s| ≤ 1) (t : ℝ) :
    (sectionAt (frame s h)).eval t =
      35*s^4 - 30*s^2*(t^2+1+s^2) + 3*(t^2+1+s^2)^2 := by
  let v : Space := WithLp.toLp 2 ![t,1,s]
  have a : Fin.cons t ((frame s h).b + t • (frame s h).a) = v.ofLp := by
    funext i
    fin_cases i <;> simp [frame,v]
  have b : ‖v‖^2 = t^2+1+s^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp [v,Real.norm_eq_abs,sq_abs]
  rw [sectionAt,eval_section,a,formula,show v 2 = s from rfl,show (4:ℕ) = 2*2 by decide,
    pow_mul ‖v‖,b]

def equator := frame 0 (by norm_num)

theorem section_eq : sectionAt equator = C 3 * (X^2+1)^2 := by
  refine Polynomial.funext fun t => ?_
  rw [equator,evaluate]
  simp

def P : Polynomial ℝ := C 12 * X^3 + C 12 * X
def Q : Polynomial ℝ := C 12 * X^2 + C 12

theorem rows : derivative (sectionAt equator) = P ∧ radial 3 (sectionAt equator) = Q := by
  rw [section_eq,radial]
  norm_num [P,Q,derivative_pow]
  constructor <;> apply Polynomial.funext <;> intro t <;> simp <;> ring

theorem real (x y : ℝ) :
    (binary 3 P x y)^2 + (binary 3 Q x y)^2 = 144*(x^2+y^2)^3 := by
  norm_num [binary,P,Q,Finset.sum_range_succ,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  ring

theorem imaginary : value Complex.I P = 0 ∧ value Complex.I Q = 0 := by
  have x : value Complex.I X = Complex.I := eval₂_X _ _
  have c (a : ℝ) : value Complex.I (C a) = (a:ℂ) := eval₂_C _ _
  simp only [P,Q,map_add,map_mul,map_pow,x,c,pow_succ _ 2,Complex.I_sq]
  constructor <;> ring

theorem refused (B : ℝ) : ¬Pair p q 0 1 3 equator B := by
  change ¬BranchJetResultant.Resolves 3 (derivative (sectionAt equator))
    (radial 3 (sectionAt equator)) B
  rw [rows.1,rows.2]
  exact common imaginary.1 imaginary.2

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRefusal
