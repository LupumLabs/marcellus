import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirMoments
import Max.Hypotheses.PolyMax.Conditioned.Approximation.Series

/-! # One scalar moment space recovers the vector field model

Write z for the displacement to the center divided by its squared
length, h for the new displacement from the center. After factoring
out q/r, every coordinate is the inverse-cube series at the same
quadratic argument, multiplied by z plus h times its squared norm.
A truncation through order N uses scalar moments through 2N+2.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirPoly

open Electrostatics Conditioned Resolution.HeightApolloniusJet
open RayPruneReservoirMoments MvPolynomial Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {x y a : Space}

def square : Poly := ∑ j : Fin 3, X j ^ 2

def argument (h : Space) : Poly :=
  (∑ j : Fin 3, C (-2*h j) * X j) - C (‖h‖^2) * square

def poly (h : Space) (j : Fin 3) (N : ℕ) : Poly :=
  (X j + C (h j) * square) *
    ∑ k ∈ range (N+1), C (InvCube.coeff k) * argument h ^ k

def defect (x y a : Space) := 1 - dist y a ^ 2 / dist x a ^ 2

theorem square_degree : square.totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  exact fun _ _ => (totalDegree_pow ..).trans (by simp)

theorem argument_degree (h : Space) : (argument h).totalDegree ≤ 2 := by
  apply (totalDegree_sub ..).trans
  refine max_le (totalDegree_finsetSum_le fun _ _ => (totalDegree_mul ..).trans ?_)
    ((totalDegree_mul ..).trans ?_)
  · rw [totalDegree_C,totalDegree_X]
    decide
  simpa only [totalDegree_C,zero_add] using square_degree

theorem degree (h : Space) (j : Fin 3) (N : ℕ) : (poly h j N).totalDegree ≤ 2*N+2 := by
  rw [add_comm,mul_comm 2 N]
  apply (totalDegree_mul ..).trans
  refine Nat.add_le_add ((totalDegree_add ..).trans ?_) ?_
  · apply max_le (by simp)
    apply (totalDegree_mul ..).trans
    simpa using square_degree
  apply totalDegree_finsetSum_le
  intro k hk
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  exact (totalDegree_pow ..).trans (Nat.mul_le_mul
    (Nat.le_of_lt_succ (mem_range.mp hk)) (argument_degree _))

theorem square_value (off : x ≠ a) : eval (loc x a) square = 1 / dist x a ^ 2 := by
  have live := dist_pos.mpr off
  have norm : ∑ j : Fin 3, (x-a) j ^ 2 = dist x a ^ 2 := by
    rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
  simp only [square,map_sum,map_pow,eval_X,loc,div_pow]
  rw [← Finset.sum_div,norm]
  field_simp

theorem argument_value (off : x ≠ a) (y : Space) :
    eval (loc x a) (argument (y-x)) = defect x y a := by
  have eq : dist y a ^ 2 = dist x a ^ 2 + 2 * ⟪x-a,y-x⟫ + ‖y-x‖^2 := by
    rw [dist_eq_norm,dist_eq_norm,show y-a = x-a+(y-x) by abel,norm_add_sq_real]
  have live := dist_pos.mpr off
  simp only [argument,map_sub,map_mul,map_sum,eval_X,eval_C,square_value off,loc]
  rw [defect,eq,real_inner_comm,PiLp.inner_apply]
  simp only [Real.inner_apply,← mul_div_assoc,mul_assoc,← Finset.mul_sum,← Finset.sum_div]
  field_simp
  ring

theorem physical (off : x ≠ a) (y : Space) (q : ℝ) (j : Fin 3) (N : ℕ) :
    q / dist x a * eval (loc x a) (poly (y-x) j N) =
      q / dist x a ^ 3 * InvCube.truncation (N+1) (defect x y a) * (y-a) j := by
  have live := dist_pos.mpr off
  simp only [poly,map_mul,map_add,map_sum,map_pow,eval_X,eval_C,square_value off,
    argument_value off,InvCube.truncation,loc]
  rw [show (y-a) j = (x-a) j + (y-x) j by simp]
  field_simp

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirPoly
