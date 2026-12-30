import Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcDerivative
import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventPhysical

/-! # Polynomial numerators on one rational chart

The dot product of two offsets has degree at most twice the chart degree.
Taking the projection perpendicular to the moving ray, without division,
costs one more copy of the degree. No denominator sign is chosen.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcCoordinates

open Curve Polynomial Finset

set_option autoImplicit false
noncomputable section


open scoped RealInnerProductSpace

variable {n d : ℕ} {a : Coordinates} {b : ℝ[X]} {t : ℝ}

def dot (a : Coordinates) (b : ℝ[X]) (p : Fin n → Space) (i j : Fin n) :=
  ∑ k, offset a b p i k * offset a b p j k

def plane (a : Coordinates) (b : ℝ[X]) (p : Fin n → Space) (i j : Fin n) : Coordinates :=
  fun k => square a b p i * offset a b p j k - dot a b p i j * offset a b p i k

theorem dot_degree (ha : ∀ k, (a k).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (p : Fin n → Space) (i j : Fin n) : (dot a b p i j).natDegree ≤ 2*d := by
  apply natDegree_sum_le_of_forall_le
  intro k _
  rw [two_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add
    (offset_degree ha hb p i k) (offset_degree ha hb p j k))

theorem plane_degree (ha : ∀ k, (a k).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (p : Fin n → Space) (i j : Fin n) (k : Fin 3) : (plane a b p i j k).natDegree ≤ 3*d := by
  rw [show 3*d = 2*d+d by omega]
  exact (natDegree_sub_le ..).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add (square_degree ha hb p i) (offset_degree ha hb p j k)))
    (natDegree_mul_le.trans (Nat.add_le_add (dot_degree ha hb p i j) (offset_degree ha hb p i k))))

theorem dot_eval (ht : b.eval t ≠ 0) (p : Fin n → Space) (i j : Fin n) :
    (dot a b p i j).eval t =
      b.eval t ^ 2 * ⟪rational a b t - p i,rational a b t - p j⟫ := by
  have h : (dot a b p i j).eval t =
      ⟪path (offset a b p i) t,path (offset a b p j) t⟫ := by
    simp [dot,eval_finsetSum,PiLp.inner_apply,mul_comm]
  rw [h,offset_eval ht,offset_eval ht,real_inner_smul_left,real_inner_smul_right]
  ring

theorem plane_eval (ht : b.eval t ≠ 0) (p : Fin n → Space) (i j : Fin n) (k : Fin 3) :
    let x := rational a b t
    (plane a b p i j k).eval t = b.eval t^3 *
      (dist x (p i)^2 * (x - p j) k - ⟪x - p i,x - p j⟫ * (x - p i) k) := by
  have coord (u : Fin n) : (offset a b p u k).eval t =
      b.eval t * (rational a b t - p u) k := by
    rw [← path_apply,offset_eval ht,PiLp.smul_apply,smul_eq_mul]
  simp only [plane,eval_sub,eval_mul,dot_eval ht,square_eval ht,coord,mul_pow,sq_abs]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcCoordinates
