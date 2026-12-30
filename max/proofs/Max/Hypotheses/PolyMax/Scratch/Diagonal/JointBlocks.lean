import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomial

/-! # Power-sum data for the spatial critical determinant

Use three row selections of the sites. Each product of squared
distances has degree at most six, as does its signed numerator.
The positive real powers are evaluated only away from the poles.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBlocks

open Electrostatics Resolution Resolution.HeightApolloniusJet JointPolynomial
open Finset Matrix MvPolynomial

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Point}

abbrev Row (n : ℕ) := Fin 3 → Fin n

def delta (z : Space) (j : Fin 3) : Poly := X j - C (z j)

def square (z : Space) : Poly := ∑ j : Fin 3, delta z j ^ 2

def guard (p : Fin n → Space) : Poly := ∏ i, square (p i)

def base (p : Fin n → Space) (v : Row n) : Poly := ∏ i, square (p (v i))

def block (p : Fin n → Space) (q : Fin n → ℝ) (v : Row n) :
    Matrix (Fin 3) (Fin 3) Poly :=
  Matrix.of fun i j => C (q (v i)) * (square (p (v i)) * C (if i = j then 1 else 0) -
    C 3 * (delta (p (v i)) j * delta (p (v i)) i))

def top (p : Fin n → Space) (q : Fin n → ℝ) (v : Row n) := (block p q v).det

theorem delta_degree (z : Space) (j : Fin 3) : (delta z j).totalDegree ≤ 1 :=
  (totalDegree_sub_C_le ..).trans_eq (totalDegree_X _)

theorem square_degree (z : Space) : (square z).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun _ _ =>
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 (delta_degree ..))

theorem guard_degree (p : Fin n → Space) : (guard p).totalDegree ≤ 2*n := by
  apply (totalDegree_finsetProd ..).trans
  simpa [mul_comm] using sum_le_sum (s := univ) fun i _ => square_degree (p i)

theorem base_degree (p : Fin n → Space) (v : Row n) : (base p v).totalDegree ≤ 6 := by
  apply (totalDegree_finsetProd ..).trans
  simpa using sum_le_sum (s := univ) fun i _ => square_degree (p (v i))

theorem entry (p : Fin n → Space) (q : Fin n → ℝ) (v : Row n) (i j : Fin 3) :
    (block p q v i j).totalDegree ≤ 2 := by
  rw [block,Matrix.of_apply]
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_sub ..).trans
  refine max_le ((totalDegree_mul ..).trans ?_) ((totalDegree_mul ..).trans ?_)
  · rw [totalDegree_C,add_zero]
    exact square_degree _
  rw [totalDegree_C,zero_add]
  exact (totalDegree_mul ..).trans (Nat.add_le_add (delta_degree ..) (delta_degree ..))

theorem top_degree (p : Fin n → Space) (q : Fin n → ℝ) (v : Row n) :
    (top p q v).totalDegree ≤ 6 := by
  rw [top,det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul ..).trans
  rw [← map_intCast (C : ℝ →+* Poly),totalDegree_C,zero_add]
  apply (totalDegree_finsetProd ..).trans
  simpa using sum_le_sum (s := univ) fun i _ => entry p q v (σ i) i

theorem radius (x : Point) (z : Space) : eval x (square z) = dist (vec x) z ^ 2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
  simp only [square,map_sum,map_pow,delta,map_sub,eval_X,eval_C]
  rfl

theorem clear (x : Point) (p : Fin n → Space) :
    eval x (guard p) ≠ 0 ↔ ∀ i, vec x ≠ p i := by
  rw [guard,map_prod,Finset.prod_ne_zero_iff]
  simp [radius,dist_eq_zero]

theorem positive (off : ∀ i, vec x ≠ p i) (v : Row n) : 0 < eval x (base p v) := by
  rw [base,map_prod]
  exact prod_pos fun i _ => by rw [radius]; exact sq_pos_of_ne_zero (dist_ne_zero.mpr (off _))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBlocks
