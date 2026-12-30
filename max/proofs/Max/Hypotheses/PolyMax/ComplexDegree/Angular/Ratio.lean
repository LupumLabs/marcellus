import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Cells
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Direction

/-! # Quartic tests for distances normalized by positive square roots -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open MvPolynomial

variable {m : ℕ} {x : Fin m → Space} {f : Fin m → ℝ} {a b y : Space}

/-- Quadratic numerator with a strictly positive denominator whose square
is quartic. Positivity is required only on the finite sample. -/
def Ratio (x : Fin m → Space) (f : Fin m → ℝ) : Prop :=
  ∃ P Q : Poly, P.totalDegree ≤ 2 ∧ Q.totalDegree ≤ 4 ∧ ∀ i, ∃ r : ℝ, 0 < r ∧
    eval (fun j => x i j) P = r * f i ∧ eval (fun j => x i j) Q = r^2

theorem Ratio.sign (h : Ratio x f) : {i | 0 ≤ f i} ∈ quartics x := by
  obtain ⟨P,_,deg,_,val⟩ := h
  have same : {i | 0 ≤ f i} = {i | 0 ≤ eval (fun j => x i j) P} := by
    ext i
    obtain ⟨r,pos,hp,_⟩ := val i
    simp only [Set.mem_setOf_eq,hp,mul_nonneg_iff_of_pos_left pos]
  rw [same]
  exact nonnegative_cut x (deg.trans (by decide)) _ (fun _ => rfl)

theorem Ratio.squares (h : Ratio x f) (t : ℝ) :
    {i | t ≤ f i ^ 2} ∈ quartics x ∧ {i | f i ^ 2 ≤ t} ∈ quartics x := by
  obtain ⟨P,Q,dp,dq,val⟩ := h
  let R := P^2 - C t * Q
  have deg : R.totalDegree ≤ 4 :=
    (totalDegree_sub ..).trans (max_le ((totalDegree_pow ..).trans
      (Nat.mul_le_mul_left 2 dp)) (scale_degree t dq))
  have same (i) : (t ≤ f i ^ 2 ↔ 0 ≤ eval (fun j => x i j) R) ∧
      (f i ^ 2 ≤ t ↔ eval (fun j => x i j) R ≤ 0) := by
    obtain ⟨r,pos,hp,hq⟩ := val i
    simp only [R,map_sub,map_mul,map_pow,eval_C,hp,hq,mul_pow,sub_nonneg,sub_nonpos]
    rw [mul_comm t, mul_le_mul_iff_right₀ (pow_pos pos 2),mul_le_mul_iff_right₀ (pow_pos pos 2)]
    exact ⟨Iff.rfl,Iff.rfl⟩
  constructor
  · rw [Set.ext (fun i => (same i).1) (a := {i | t ≤ f i ^ 2})
      (b := {i | 0 ≤ eval (fun j => x i j) R})]
    exact nonnegative_cut x deg _ (fun _ => rfl)
  · rw [Set.ext (fun i => (same i).2) (a := {i | f i ^ 2 ≤ t})
      (b := {i | eval (fun j => x i j) R ≤ 0})]
    exact Cuts.sublevel x R deg 0

private theorem deg_product (a b : Space) : (sqDist a * sqDist b).totalDegree ≤ 4 :=
  (totalDegree_mul ..).trans (Nat.add_le_add (deg_sqDist _) (deg_sqDist _))

theorem direction_ratio (ab : a ≠ b) (xa : ∀ i, x i ≠ a) (xb : ∀ i, x i ≠ b) (k : Fin 3) :
    Ratio x (fun i => direction (x i) a b k) := by
  let P : Poly := C (dist a b ^ 2) * (X k - C (a k)) - C (b k - a k) * sqDist a
  refine ⟨P,C (dist a b ^ 2) * (sqDist a * sqDist b),?_,scale_degree _ (deg_product a b),?_⟩
  · refine (totalDegree_sub ..).trans (max_le (scale_degree _ ?_) (scale_degree _ (deg_sqDist a)))
    exact (totalDegree_sub ..).trans (by simp)
  intro i
  have pos := length_pos ab (xa i) (xb i)
  refine ⟨_,pos,?_,?_⟩
  · simp only [P,map_sub,map_mul,eval_C,eval_X,eval_sqDist,direction,PiLp.smul_apply,smul_eq_mul,
      ← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul,axis,PiLp.sub_apply]
    ring
  simp only [map_mul,eval_C,eval_sqDist,length]
  ring

theorem cosine_ratio (xa : ∀ i, x i ≠ a) (xb : ∀ i, x i ≠ b) (ya : y ≠ a) (yb : y ≠ b) :
    Ratio x (fun i => cosine (x i) y a b) := by
  let P := C (dist y b ^ 2) * sqDist a + C (dist y a ^ 2) * sqDist b -
    C (dist a b ^ 2) * sqDist y
  refine ⟨P,C ((2 * dist y a * dist y b)^2) * (sqDist a * sqDist b),
    ?_,scale_degree _ (deg_product a b),?_⟩
  · exact (totalDegree_sub ..).trans (max_le ((totalDegree_add ..).trans (max_le
      (scale_degree _ (deg_sqDist _)) (scale_degree _ (deg_sqDist _)))) (scale_degree _ (deg_sqDist _)))
  intro i
  have pos := mul_pos (mul_pos (two_pos : 0 < (2:ℝ)) (mul_pos (dist_pos.mpr (xa i))
    (dist_pos.mpr yb))) (mul_pos (dist_pos.mpr (xb i)) (dist_pos.mpr ya))
  refine ⟨_,pos,?_,?_⟩
  · dsimp only
    rw [cosine_eq,mul_div_cancel₀ _ pos.ne']
    simp only [P,map_add,map_sub,map_mul,eval_C,eval_sqDist]
    ring
  simp only [map_mul,eval_C,eval_sqDist]
  ring

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
