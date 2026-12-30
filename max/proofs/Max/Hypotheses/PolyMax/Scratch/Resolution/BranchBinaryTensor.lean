import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBinaryRank
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatDualAtom

/-! # A nearly binary harmonic tensor

The coefficients A = T₁₁₁ and B = T₁₁₂ specify the binary part.
In rows 1 and 2 its action on (y²−z², 2yz) is the matrix with rows
(A,B) and (B,−A). The rest is a controlled perturbation if the slice
with one index equal to zero is small. All estimates concern operators
on moments, so there is no loss depending on sample separation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBinaryTensor

open BranchFlatCost BranchBinaryRank BranchFlatDualMatrix BranchFlatDualAtom

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {T : Tensor} {Q : Space → Space} {ε : ℝ}

def weak (T : Tensor) (ε : ℝ) := ∀ a j, |T a 0 j| ≤ ε

def size (T : Tensor) := |T 1 1 1| + |T 1 1 2|

private theorem traces (h : Harmonic T) :
    T 1 2 2 = -T 1 0 0-T 1 1 1 ∧ T 2 2 2 = -T 2 0 0-T 1 1 2 := by
  have f := h.trace 1
  have g := h.trace 2
  rw [Fin.sum_univ_three] at f g
  rw [h.left 2 1 1,h.right 1 2 1] at g
  constructor <;> linarith

theorem bound (h : Harmonic T) (small : weak T ε) (a k l : Axis) :
    |T a k l| ≤ size T + ε := by
  have nn : 0 ≤ size T := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have base (i j) := (small i j).trans (le_add_of_nonneg_left nn)
  by_cases z : k = 0
  · subst k; exact base _ _
  by_cases w : l = 0
  · subst l; rw [h.right]; exact base _ _
  by_cases t : a = 0
  · subst a; rw [h.left]; exact base _ _
  have ep := (abs_nonneg _).trans (small 0 0)
  have left : |T 1 1 1| ≤ size T := le_add_of_nonneg_right (abs_nonneg _)
  have right : |T 1 1 2| ≤ size T := le_add_of_nonneg_left (abs_nonneg _)
  have x : |T 1 2 2| ≤ size T + ε := by
    rw [(traces h).1,sub_eq_add_neg,← neg_add,abs_neg]
    exact (abs_add_le _ _).trans ((add_le_add (small 1 0) left).trans_eq (add_comm ..))
  have y : |T 2 2 2| ≤ size T + ε := by
    rw [(traces h).2,sub_eq_add_neg,← neg_add,abs_neg]
    exact (abs_add_le _ _).trans ((add_le_add (small 2 0) right).trans_eq (add_comm ..))
  have cases : ∀ i : Axis, i ≠ 0 → i = 1 ∨ i = 2 := by decide
  rcases cases a t with rfl|rfl <;> rcases cases k z with rfl|rfl <;>
    rcases cases l w with rfl|rfl
  · exact left.trans (le_add_of_nonneg_right ep)
  · exact right.trans (le_add_of_nonneg_right ep)
  · rw [h.right]; exact right.trans (le_add_of_nonneg_right ep)
  · exact x
  · rw [h.left,h.right]; exact right.trans (le_add_of_nonneg_right ep)
  · rw [h.left]; exact x
  · rw [h.right,h.left]; exact x
  exact y

def remainder (T : Tensor) (a : Axis) (w : Space) :=
  T a 0 0 * (w 0 ^ 2 - w 2 ^ 2) + 2 * T a 0 1 * (w 0 * w 1) + 2 * T a 0 2 * (w 0 * w 2)

theorem identity (h : Harmonic T) (rep : Represents Q T) (w : Space) :
    Q w 1 - remainder T 1 w =
      T 1 1 1 * (w 1 ^ 2 - w 2 ^ 2) + T 1 1 2 * (2 * w 1 * w 2) ∧
    Q w 2 - remainder T 2 w + 2 * T 1 0 0 * (w 1 * w 2) =
      T 1 1 2 * (w 1 ^ 2 - w 2 ^ 2) - T 1 1 1 * (2 * w 1 * w 2) := by
  rw [rep w 1,rep w 2]
  simp only [Fin.sum_univ_three,remainder]
  rw [h.right 1 1 0,h.right 1 2 0,h.right 1 2 1,h.right 2 1 0,h.right 2 2 0,
    h.right 2 2 1,h.left 2 1 2,h.left 2 1 1,h.right 1 2 1,(traces h).1,(traces h).2]
  constructor <;> ring

theorem cost (v : ι → Space) (small : weak T ε) (a : Axis) :
    Cost v (fun i => remainder T a (v i)) (6*ε) := by
  have two (i j) := ((coord v i).mul (coord v j)).scale
  have f := ((power v 0 2).sub (power v 2 2)).scale (T a 0 0)
  have g := two 0 1 (2*T a 0 1)
  have k := two 0 2 (2*T a 0 2)
  apply ((f.add g).add k).mono
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [small a 0,small a 1,small a 2]

private theorem extract {a b : ℝ} {f g h : ι → ℝ}
    (cf : Cost v f (9*ε)) (cg : Cost v g (9*ε))
    (ep : 0 < ε) (large : 128*ε ≤ |a|+|b|)
    (eq : ∀ i, a*f i + b*g i = (a^2+b^2)*h i) :
    Cost v h (1/4) := by
  have low : (|a|+|b|)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_abs a,sq_abs b,sq_nonneg (|a|-|b|)]
  have sp : 0 < |a|+|b| := by linarith
  have pos : 0 < a^2+b^2 := by linarith [sq_pos_of_pos sp]
  refine ((((cf.scale a).add (cg.scale b)).scale (a^2+b^2)⁻¹).mono ?_).congr ?_
  · rw [abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos]
    linarith only [low,mul_le_mul_of_nonneg_right large sp.le,mul_pos ep sp]
  intro i
  rw [eq,inv_mul_cancel_left₀ pos.ne']

theorem fit (h : Harmonic T) (rep : Represents Q T)
    (small : weak T ε) (ep : 0 < ε) (large : 128*ε ≤ size T)
    (zeros : ∀ a, Cost v (fun i => Q (v i) a) ε) : Fit v := by
  have f := ((zeros 1).sub (cost v small 1)).mono (by linarith : ε+6*ε ≤ 9*ε)
  have t := ((coord v 1).mul (coord v 2)).scale (2*T 1 0 0)
  have g := (((zeros 2).sub (cost v small 2)).add t).mono (show
      ε+6*ε+|2*T 1 0 0| *(1*1) ≤ 9*ε by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [small 1 0])
  unfold size at large
  have second : Cost v (fun i => 2 * v i 1 * v i 2) (1/4) := by
    refine extract f g.neg ep (a := T 1 1 2) (b := T 1 1 1)
      (by rw [add_comm]; exact large) ?_
    intro i
    rw [(identity h rep (v i)).1,(identity h rep (v i)).2]
    ring
  constructor
  · refine ((second.scale (1/2)).mono (by norm_num : |(1/2:ℝ)| *(1/4) ≤ 1/4)).congr ?_
    intro i
    ring
  refine extract f g ep large ?_
  intro i
  rw [(identity h rep (v i)).1,(identity h rep (v i)).2]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBinaryTensor
