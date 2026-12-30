import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchRadial
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchFine

/-! # Two omitted transverse forces on a visible row

The residual is the actual signed vector sum, not a comparison
of the lengths alone. Each omitted vector is large at the same
scale that rules out a single omission.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchOpposed

open Electrostatics Conditioned Resolution.SplitScale SignSpread.EventModel
open JointBatchAxis JointBatchRadial JointMixedLinear JointMixedStar JointBatchMerge JointBatchScale
open JointOrderScale JointMixedRegularTest JointDosePower Finset
open JointWeakDeleteMerge (merge)
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {i j u : Fin n} {k : Axis} {x e : Space} {V : Finset ↥(senders j)} {a b : ↥(senders j)}

def others (a b : ↥(senders j)) := ({a,b} : Finset ↥(senders j))ᶜ

theorem cancel {α : Type*} [Fintype α] [DecidableEq α] (f : α → Space)
    (zero : ∑ l, f l = 0) {i u : α} (ne : i ≠ u) :
    ‖f i + f u‖ ≤ ∑ l ∈ ({i,u} : Finset α)ᶜ, ‖f l‖ ∧
    (∑ l, ‖f l‖) ≤ 2 * ((∑ l ∈ ({i,u} : Finset α)ᶜ, ‖f l‖) + min ‖f i‖ ‖f u‖) := by
  have cut := sum_add_sum_compl ({i,u} : Finset α) f
  rw [sum_pair ne,zero,add_eq_zero_iff_eq_neg] at cut
  have lo : ‖f i + f u‖ ≤ ∑ l ∈ ({i,u} : Finset α)ᶜ, ‖f l‖ := by
    rw [cut,norm_neg]
    exact norm_sum_le ..
  refine ⟨lo,?_⟩
  rw [← sum_add_sum_compl ({i,u} : Finset α) (fun l => ‖f l‖),sum_pair ne]
  have x := norm_sub_le (f i+f u) (f i)
  have y := norm_sub_le (f i+f u) (f u)
  rw [add_sub_cancel_left] at x
  rw [add_sub_cancel_right] at y
  rcases le_total ‖f i‖ ‖f u‖ with h|h
  · rw [min_eq_left h]
    linarith only [x,lo]
  rw [min_eq_right h]
  linarith only [y,lo]

variable [NeZero n]

theorem pair (root : Equilibrium p q x) (sp : 0 < slope p q x)
    (quiet : |(J p q x).det| ≤ tol (3*m+40)*slope p q x^3)
    (bright : Visible p q (merge q i j) k m x)
    (he : ‖e‖ = 1) (zero : transverse e (x-p j) = 0) (ne : a ≠ b) :
    let u := side p q x e a.val
    let v := side p q x e b.val
    let M := JointBatchScale.mass p q j x (others a b)
    ‖u+v‖ ≤ 2*M ∧ tol (3*m+40)*(gap p x*slope p q x) < 2*(2*M+min ‖u‖ ‖v‖) := by
  obtain ⟨nil,sum⟩ := JointBatchRadial.total p q zero root.2
  have hi := JointBatchBeam.spread root.1 sp quiet bright he
  rw [← sum] at hi
  obtain ⟨low,up⟩ := cancel _ nil ne
  have bound : ∑ l ∈ others a b, ‖side p q x e l.val‖ ≤
      2*JointBatchScale.mass p q j x (others a b) := by
    rw [JointBatchScale.mass,mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [← norm_neg,← JointBatchRadial.direction q l zero]
    exact (projection he _).trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))
  exact ⟨low.trans bound,hi.trans_le (up.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left bound _) (by norm_num)))⟩

omit [NeZero n] in
theorem close {u v : Space} {M d : ℝ} {s : ℕ} (sum : ‖u+v‖ ≤ 2*M)
    (wide : d < 2*(2*M+min ‖u‖ ‖v‖)) (tiny : 16*M < tol s*d) :
    d/4 < min ‖u‖ ‖v‖ ∧ ‖u+v‖ < tol s * min ‖u‖ ‖v‖ := by
  have hp := pos s
  have one : tol s ≤ 1 := by simpa [tol] using JointOrderPivot.mono (Nat.zero_le s)
  have nn := (norm_nonneg _).trans sum
  have dp := pos_of_mul_pos_right (lt_of_le_of_lt (by linarith : 0 ≤ 16*M) tiny) hp.le
  have low : d/4 < min ‖u‖ ‖v‖ := by
    linarith only [wide,tiny,dp,mul_le_mul_of_nonneg_right one dp.le]
  exact ⟨low,by linarith only [sum,tiny,mul_lt_mul_of_pos_left low hp,nn]⟩

theorem opposition {s : ℕ} (root : Equilibrium p q x) (sp : 0 < slope p q x)
    (quiet : |(J p q x).det| ≤ tol (3*m+40)*slope p q x^3)
    (bright : Visible p q (merge q i j) k m x)
    (he : ‖e‖ = 1) (zero : transverse e (x-p j) = 0) (ne : a ≠ b)
    (low : JointBatchScale.mass p q j x (others a b) <
      tol (3*m+40+s+4)*(gap p x*slope p q x)) :
    let u := side p q x e a.val
    let v := side p q x e b.val
    tol (3*m+42)*(gap p x*slope p q x) < min ‖u‖ ‖v‖ ∧
      ‖u+v‖ < tol s * min ‖u‖ ‖v‖ := by
  obtain ⟨h₁,h₂⟩ := pair root sp quiet bright he zero ne
  rw [show tol (3*m+40+s+4) = tol s*tol (3*m+40)/16 by
    rw [tol,tol,tol,pow_add,pow_add _ (3*m+40),mul_inv,mul_inv]
    norm_num
    ring] at low
  have h := close (s := s) h₁ h₂ (by linarith only [low])
  dsimp only
  rwa [show tol (3*m+42) = tol (3*m+40)/4 by
    rw [JointOrderPivot.half,JointOrderPivot.half]; ring,div_mul_eq_mul_div]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchOpposed
