import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPower
import Max.Hypotheses.PolyMax.Conditioned.Barrier

/-! # A relative field level on an actual physical ray

Fix one site label i. Test the first field component against t times
its distance to i times the sum of unsigned inverse-cube weights.
Every term uses the true positive distance, even when two distances
agree. A product of two squared distances and a fourth power in the
numerator put the comparison term on the same exponent as the field.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreshold

open Electrostatics Conditioned Resolution Resolution.HeightApolloniusJet JointPolynomial
open JointBlocks JointPower MvPolynomial Finset

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x : Space} {t : ℝ}

def test (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (i : Fin n) (x : Space) :=
  field p q x 0 - t * dist x (p i) * slope p q x

def a (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    Fin n ⊕ Fin n → Poly :=
  Sum.elim (fun j => C (q j) * delta (p j) 0)
    (fun j => C (-t * |q j|) * square (p i)^2)

def b (p : Fin n → Space) (i : Fin n) : Fin n ⊕ Fin n → Poly :=
  Sum.elim (fun j => square (p j)) (fun j => square (p i) * square (p j))

theorem lowA (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (i : Fin n) (l : Fin n ⊕ Fin n) :
    (a p q t i l).totalDegree ≤ 6 := by
  rcases l with j|j <;> simp only [a,Sum.elim_inl,Sum.elim_inr]
  · apply (totalDegree_mul ..).trans
    rw [totalDegree_C,zero_add]
    exact (delta_degree ..).trans (by decide)
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left 2 (square_degree _)).trans (by decide))

theorem lowB (p : Fin n → Space) (i : Fin n) (l : Fin n ⊕ Fin n) :
    (b p i l).totalDegree ≤ 6 := by
  rcases l with j|j <;> simp only [b,Sum.elim_inl,Sum.elim_inr]
  · exact (square_degree _).trans (by decide)
  exact (totalDegree_mul ..).trans
    ((Nat.add_le_add (square_degree _) (square_degree _)).trans (by decide))

theorem eq (q : Fin n → ℝ) (t : ℝ) (i : Fin n) (z : Point) (h : ∀ j, vec z ≠ p j) :
    test p q t i (vec z) =
      ∑ l, eval z (a p q t i l) * eval z (b p i l) ^ (-(3:ℝ)/2) := by
  have inv (r : ℝ) (hr : 0 ≤ r) := Curve.inverse_power (k := 3) (e := -(3:ℝ)/2) hr (by norm_num)
  rw [test,field,WithLp.ofLp_sum,Finset.sum_apply,Conditioned.slope,mul_sum,Fintype.sum_sum_type,
    ← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [a,b,Sum.elim_inl,Sum.elim_inr,map_mul,map_pow,eval_C,JointBlocks.radius,
    PiLp.smul_apply,
    PiLp.sub_apply,smul_eq_mul,weight,delta,map_sub,eval_X]
  rw [← mul_pow,inv _ dist_nonneg,inv _ (mul_nonneg dist_nonneg dist_nonneg)]
  have hi := dist_ne_zero.mpr (h i)
  have hj := dist_ne_zero.mpr (h j)
  change _ / _ * (z 0 - p j 0) - _ = _
  field_simp
  ring

def formula (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    Formula (Fin n ⊕ Fin n) p (test p q t i) where
  a := a p q t i
  b := b p i
  e := fun _ => -(3:ℝ)/2
  lowA := lowA p q t i
  lowB := lowB p i
  pos := by
    intro z h l
    have pos (j) := sq_pos_of_ne_zero (dist_ne_zero.mpr (h j))
    rcases l with j|j <;> simp only [b,Sum.elim_inl,Sum.elim_inr,map_mul,JointBlocks.radius]
    · exact pos j
    exact mul_pos (pos i) (pos j)
  eq := eq q t i

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreshold
