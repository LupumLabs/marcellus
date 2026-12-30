import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointConeFace
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesModel

/-! # Physical walls for rational inequalities of either sign

A ratio need only have a live denominator on its declared domain.
Multiplication by the square of that denominator preserves the sense
of the comparison. The same polynomial test is analytic on the entire
off-site set, even at zeros of the original denominator.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointReadWall

open Electrostatics JointWall JointProbe RayRationalBuild RayRationalFrame
open MvPolynomial Set

set_option autoImplicit false
noncomputable section

variable {n D : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {u : Space → ℝ} {U : Set Space}

def test (R : JointProbe.Quotient) (c : ℝ) : Wall :=
  (R.num * R.den,C (-c) * R.den^2)

theorem degree {R : JointProbe.Quotient} (lo : JointProbe.Low R D) (c : ℝ) :
    JointWall.Low (test R c) (D+D) := by
  constructor
  · exact (totalDegree_mul ..).trans (Nat.add_le_add lo.1 lo.2)
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  exact (totalDegree_pow ..).trans (by rw [two_mul]; exact Nat.add_le_add lo.2 lo.2)

theorem sense (p : Fin n → Space) (q : Fin n → ℝ)
    {R : JointProbe.Quotient} (nz : read R.den x ≠ 0) (c : ℝ) :
    value p q (test R c) x ≤ 0 ↔ ratio R x ≤ c * field p q x 0 := by
  have e : value p q (test R c) x =
      (ratio R x - c * field p q x 0) * read R.den x ^ 2 := by
    rw [value,test,ratio]
    simp only [JointProbe.read,map_mul,map_pow,eval_C]
    unfold JointProbe.read at nz
    field_simp
    ring
  rw [e,← sub_nonpos (a := ratio R x)]
  exact ⟨fun h => le_of_not_gt fun pos => (mul_pos pos (sq_pos_of_ne_zero nz)).not_ge h,
    fun h => mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)⟩

def compare (h : Build U u D) (c : ℝ) := test h.choose c

theorem low (h : Build U u D) (c : ℝ) :
    JointWall.Low (compare h c) (D+D) := degree h.choose_spec.1 c

theorem valid (h : Build U u D) (hx : x ∈ U) (c : ℝ) :
    value p q (compare h c) x ≤ 0 ↔ u x ≤ c * field p q x 0 := by
  rw [compare,sense p q (h.choose_spec.2 x hx).1,(h.choose_spec.2 x hx).2]

theorem both (z F : ℝ) : (∀ b, RayDial.sign b * z ≤ F) ↔ |z| ≤ F := by
  constructor
  · intro h
    rw [← RayDial.signed]
    exact h _
  exact fun h b => (JointConeFace.sign_le b z).trans h

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointReadWall
