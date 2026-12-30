import Max.Hypotheses.PolyMax.Challenge.Record.Pair
import Max.Hypotheses.PolyMax.Conditioned.Barrier

/-! # The other two cone classes and the conditioning test

A mixed-sign narrow witness need not preclude a transverse witness
at another maximum. For a dominant pair, every maximum works.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {i j : Fin n} {δ : ℝ} {x : Space}
open Conditioned

/-- The geometric test in R2.H2.R3.H2, including ties. -/
def Transverse (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Prop :=
  ∃ a, (∀ k, mass p q x k ≤ mass p q x a) ∧
    ∃ k, ((1/1024 : ℝ)/n)*mass p q x a ≤ mass p q x k ∧
      |⟪axis p x a,x-p k⟫| < (15/16 : ℝ)*‖x-p k‖

/-- Even with an arbitrary reference site, two significant charges
of opposite sign rule out the sign condition in R2.H2.R3.H1. -/
theorem Narrow.mixed (h : Narrow p q x) (b : Fin n) {sg : ℝ} (sign : |sg| = 1) :
    ∃ k, ((1/1024 : ℝ)/n)*mass p q x b ≤ mass p q x k ∧ sg*q k < 0 := by
  obtain ⟨a,big,_,k,hk,opp⟩ := h
  have le := mul_le_mul_of_nonneg_left (big b) (show 0 ≤ ((1/1024 : ℝ)/n) by positivity)
  by_cases neg : sg*q k < 0
  · exact ⟨k,le.trans hk,neg⟩
  refine ⟨a,le.trans (hk.trans (big k)),?_⟩
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp sign with rfl|rfl
  · rw [one_mul] at neg ⊢
    exact lt_of_not_ge fun ha => opp.not_ge (mul_nonneg ha (le_of_not_gt neg))
  · rw [neg_one_mul] at neg ⊢
    exact neg_lt_zero.mpr (lt_of_not_ge fun ha =>
      opp.not_ge (mul_nonneg_of_nonpos_of_nonpos ha (by linarith)))

theorem Pair.every_max (h : Pair δ p q x i j) (off : ∀ a, x ≠ p a)
    (tiny : δ ≤ 1/1024) {a : Fin n} (big : ∀ k, mass p q x k ≤ mass p q x a) :
    NarrowAt p q x a := by
  rcases eq_or_ne a i with rfl|hi
  · exact h.left.narrow_at off tiny h.opposite (big _)
  rcases eq_or_ne a j with rfl|hj
  · exact h.right.narrow_at off tiny (by rw [mul_comm]; exact h.opposite) (big _)
  have mono : (1 : ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have nn (k) : 0 ≤ mass p q x k := by unfold mass; positivity
  exact ((h.left.small a hi hj).not_ge
    ((mul_le_of_le_one_left (nn i) (by linarith : δ ≤ 1)).trans
      ((big i).trans (le_mul_of_one_le_left (nn a) mono)))).elim

theorem Pair.not_transverse (h : Pair δ p q x i j) (off : ∀ a, x ≠ p a)
    (tiny : δ ≤ 1/1024) : ¬ Transverse p q x := by
  rintro ⟨_,big,k,hk,lt⟩
  exact lt.not_ge ((h.every_max off tiny big).2.1 k hk)

/-- Even the largest gain is too small relative to total weight. -/
theorem Pair.unresolved (h : Pair δ p q x i j) (small : (2:ℝ)^L * δ ≤ 1) :
    ¬ SlopeResolved p q L x := by
  intro test
  let e : Space := EuclideanSpace.single 0 (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have gain := test.gain e
  rw [he,mul_one,fderiv_field test.root.1] at gain
  have le : mass p q x i ≤ slope p q x := by
    simp only [slope,dist_eq_norm,mass]
    exact Finset.single_le_sum (f := fun j => |q j| / ‖x-p j‖^3)
      (fun j _ => by positivity) (Finset.mem_univ i)
  have bound := (jacobian p q x).le_opNorm e
  rw [he,mul_one] at bound
  have bad := (le.trans gain).trans_lt (mul_lt_mul_of_pos_left
    (bound.trans_lt h.left.weak) (by positivity : 0 < (2:ℝ)^L))
  rw [← mul_assoc] at bad
  exact bad.not_ge (mul_le_of_le_one_left (by unfold mass; positivity) small)

end
end Max.Hypotheses.PolyMax.Challenge.Record
