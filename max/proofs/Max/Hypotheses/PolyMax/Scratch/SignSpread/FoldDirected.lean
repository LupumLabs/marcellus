import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldArrival
import Max.Hypotheses.PolyMax.Scratch.SignSpread.DeleteThree

/-! # An orientation test valid on every reached early column

The product of starting charge, radial response and determinant rate
is strictly positive. At early arrivals it remains positive after
replacing the starting charge by the demanded one. Both expressions
are unchanged when the kernel vector is negated. The derivative fixes
the event's physical strength, and the test does not use a weak axis
from an unrelated derivative estimate.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldDirected

open Electrostatics Challenge Folds FoldSpectral FoldOrdinary FoldHeight

set_option autoImplicit false
noncomputable section

open Prepared FoldDetRate EndMap Transport DeleteWitness
open scoped RealInnerProductSpace

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x v z : Space} {t : unitInterval}

theorem exact_rate (off : ∀ j, z ≠ p j) (one : ‖v‖^2 = 1)
    (bad : ¬Function.Bijective (fderiv ℝ (field p q) z))
    (rank : Axis p q z v) :
    0 < ‖fderiv ℝ (field p q) z‖ ∧
    fderiv ℝ (FoldDemand.det p q) z v =
      -(‖fderiv ℝ (field p q) z‖^2) * cubic p q z v := by
  obtain ⟨E,frame⟩ := FoldSpectral.frame (symmetric_fderiv_field off q)
    (trace_fderiv_field off q) bad
  obtain ⟨a,ea⟩ := rank (E 1) (by rw [← fderiv_field off]; exact frame.mid)
  have eq : 1 = a^2 := by
    have h := congrArg (fun u : Space => ‖u‖^2) ea
    simpa only [E.norm_eq_one,one_pow,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,one,mul_one]
      using h
  constructor
  · refine (norm_nonneg _).lt_of_ne (fun h => ?_)
    have ker : jacobian p q z (E 0) = 0 := by
      rw [← fderiv_field off,frame.top,← h,zero_smul]
    obtain ⟨b,eb⟩ := rank _ ker
    have card : ⟪E 1,E 0⟫ = 0 := by rw [E.inner_eq_ite,if_neg (by decide)]
    rw [ea,eb,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
      one,mul_one] at card
    have hb : b ≠ 0 := fun e => E.orthonormal.ne_zero 0 (by rw [eb,e,zero_smul])
    exact one_ne_zero (eq.trans (by rw [(mul_eq_zero.mp card).resolve_right hb,zero_pow
      (by decide : 2 ≠ 0)]))
  have h := axial off frame
  have signs : a = 1 ∨ a = -1 := by
    have val : (a-1)*(a+1) = 0 := by nlinarith
    exact (mul_eq_zero.mp val).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  rcases signs with rfl | rfl
  · simpa only [ea,one_smul] using h
  simpa [ea,cubic] using congrArg Neg.neg h

def rate (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (t : unitInterval)
    (z v : Space) := fderiv ℝ (FoldDemand.det p (move q i t)) z v

theorem sign (live : q i ≠ 0) (a : Ends p q i x t z)
    (crit : Critical (line p q i (Prepared.time q i t)) z v)
    (fold : Fold (line p q i) (Prepared.time q i t) z v) :
    0 < q i * radial p i z v * rate p q i t z v := by
  have h := FoldArrival.sign live a crit fold
  have rank := FoldOrdinary.axis crit fold
  rw [Prepared.path] at rank
  have bad : ¬Function.Bijective (fderiv ℝ (field p (move q i t)) z) :=
    fun e => a.1.2 ⟨a.1.1,e⟩
  obtain ⟨pos,eq⟩ := exact_rate a.1.1.1 crit.unit bad rank
  rw [rate,eq]
  exact (mul_pos_of_neg_of_neg h (neg_neg_of_pos (pow_pos pos 2))).trans_eq (by ring)

theorem on_table [NeZero n] {A : Table n} {d : ℕ} (h : Hard A d)
    (hx : x ∈ A.T) (hi : i ∈ A.L)
    (crit : Critical (FoldSection.height A.p A.q i (A.f x i)) (A.f x i) v) :
    let r := radial A.p i (A.f x i) v
    let b := rate A.p A.q i (A.g x i) (A.f x i) v
    0 < A.q i * r * b ∧ 0 < EventPhysical.adjusted A.p A.q i (A.f x i) i * r * b := by
  have a := h.2.2.2.2.2.1.ends x hx i hi
  rw [FoldSection.height,(EventZeros.event.mp a.1).2] at crit
  have main := sign (h.1.active i) a crit ((h.1.simple i _).fold _ _ crit)
  refine ⟨main,?_⟩
  apply pos_of_mul_pos_left _ (sq_nonneg (A.q i))
  exact (mul_pos (preserves h x hx i hi) main).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldDirected
