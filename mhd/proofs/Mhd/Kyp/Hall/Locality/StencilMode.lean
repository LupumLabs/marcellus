import Mhd.Kyp.Hall.Locality.ModalDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A modal test for finite polynomial stencils

Use one approximate inverse of the squared frequency for all four entries.
If the resulting gain stays in the interior of the interval from 1/2 to 7/10,
the common rate only pays for the inverse gap and the gain margin.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Stencil
noncomputable section

open Matrix

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def block (s p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![6/5, p*s/2, p, 0;
     p*s/2, 6/5, 0, p*(1-s^2/2);
     p, 0, 6/5, -p*s/2;
     0, p*(1-s^2/2), -p*s/2, 6/5]

private theorem cross {a : ℝ} (h : |a| ≤ 1/4) (x y : ℝ) :
    |2*a*x*y| ≤ (x^2+y^2)/4 := by
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ := mul_le_mul_of_nonneg_right h (mul_nonneg (abs_nonneg x) (abs_nonneg y))
  have h₂ := sq_nonneg (|x| - |y|)
  rw [sub_sq,sq_abs,sq_abs] at h₂
  linarith only [h₁,h₂]

private theorem window {s p : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (hp : |p| ≤ 1/4)
    (x : Fin 4 → ℝ) :
    |x ⬝ᵥ (block s p *ᵥ x) - 6/5*(x ⬝ᵥ x)| ≤ (x ⬝ᵥ x)/2 := by
  have h₁ : |p*s/2| ≤ 1/4 := by
    rw [abs_div,abs_mul,abs_of_nonneg hs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul hp hu hs (by norm_num : (0:ℝ) ≤ 1/4)]
  have h₂ : |p*(1-s^2/2)| ≤ 1/4 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 1-s^2/2 by nlinarith)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by nlinarith)).trans hp
  have e : x ⬝ᵥ (block s p *ᵥ x) - 6/5*(x ⬝ᵥ x) =
      (2*(p*s/2)*x 0*x 1 + 2*p*x 0*x 2) +
      (2*(p*(1-s^2/2))*x 1*x 3 + 2*(-(p*s/2))*x 2*x 3) := by
    simp [block,mulVec,dotProduct,Fin.sum_univ_four]
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add (cross h₁ _ _) (cross hp _ _)))
    ((abs_add_le _ _).trans (add_le_add (cross h₂ _ _)
      (cross (show |-(p*s/2)| ≤ 1/4 by rwa [abs_neg]) _ _)))).trans ?_
  rw [dotProduct,Fin.sum_univ_four]
  exact le_of_eq (by ring)

private theorem row {a b : ℝ} (ha : a^2 ≤ 1) (hb : b^2 ≤ 1/4) (x y : ℝ) :
    (a*x+b*y)^2 ≤ 5/4*(x^2+y^2) := by
  linarith only [sq_nonneg (b*x-a*y),
    mul_le_mul_of_nonneg_right (add_le_add ha hb) (add_nonneg (sq_nonneg x) (sq_nonneg y))]

private def charge (s : ℝ) (x : Fin 4 → ℝ) :=
  (x 0 - s/2*x 3)^2 + ((1-s^2/2)*x 1 - s/2*x 2)^2

private theorem charge_le {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (x : Fin 4 → ℝ) :
    charge s x ≤ 5/4*(x ⬝ᵥ x) := by
  have hb : (-(s/2))^2 ≤ 1/4 := by nlinarith
  have ha : (1-s^2/2)^2 ≤ 1 := by
    exact (pow_le_pow_left₀ (by nlinarith) (by nlinarith : 1-s^2/2 ≤ 1) 2).trans (by norm_num)
  rw [charge,dotProduct,Fin.sum_univ_four]
  linarith only [row (by norm_num : (1:ℝ)^2 ≤ 1) hb (x 0) (x 3),row ha hb (x 1) (x 2)]

private theorem residual (s l p : ℝ) (x : Fin 4 → ℝ) :
    modePerformance s l (block s p) x =
      (2*(l*s^2)*p-1)*((x 0)^2+(x 1)^2) +
      (7/5-2*(l*s^2)*p)*((x 2)^2+(x 3)^2) - 15/4*p^2*charge s x := by
  simp [modePerformance,modeG,block,mulVec,dotProduct,Fin.sum_univ_four,charge]
  ring

theorem trial {s l z δ : ℝ} (hs : 0 < s) (hu : s ≤ 1) (hl : 0 < l)
    (hd : 0 < δ) (hlo : 1+δ ≤ 2*s^2*z) (hhi : 2*s^2*z ≤ 7/5-δ)
    (ht : 5/2 ≤ δ*(l*s^2)^2) :
    ModeTrial s l (block s (z/l)) := by
  let p := z/l
  have e : l*s^2*p = s^2*z := by unfold p; field_simp
  have hp : 5*p^2 < δ := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (l*s^2)^2 by positivity)
    have hq : (l*s^2*p)^2 < 1/2 := by
      rw [e]
      have a : 0 ≤ s^2*z := by linarith
      have b : s^2*z ≤ 7/10 := by linarith
      linarith only [pow_le_pow_left₀ a b 2]
    linarith only [ht,hq]
  have hb : |p| ≤ 1/4 := by
    exact le_of_sq_le_sq (by rw [sq_abs]; linarith) (by norm_num)
  have pos (x : Fin 4 → ℝ) (hn : x ≠ 0) : 0 < x ⬝ᵥ x := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
      ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩
  refine ⟨?_,?_,?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hn
    obtain ⟨lo,hi⟩ := abs_le.mp (window hs.le hu hb x)
    change 1/2*(x ⬝ᵥ x) < x ⬝ᵥ (block s p *ᵥ x) ∧ x ⬝ᵥ (block s p *ᵥ x) < 2*(x ⬝ᵥ x)
    constructor <;> linarith only [lo,hi,pos x hn]
  intro x hn
  change 0 < modePerformance s l (block s p) x
  rw [residual]
  have costs := mul_le_mul_of_nonneg_left (charge_le hs.le hu x) (sq_nonneg p)
  have budget := mul_lt_mul_of_pos_right (show 75/16*p^2 < δ by linarith [sq_nonneg p]) (pos x hn)
  have a := mul_le_mul_of_nonneg_right (show δ ≤ 2*(l*s^2)*p-1 by linarith)
    (show 0 ≤ (x 0)^2+(x 1)^2 by positivity)
  have b := mul_le_mul_of_nonneg_right (show δ ≤ 7/5-2*(l*s^2)*p by linarith)
    (show 0 ≤ (x 2)^2+(x 3)^2 by positivity)
  rw [dotProduct,Fin.sum_univ_four] at costs budget
  linarith only [costs,budget,a,b]

end
end Mhd.Kyp.Hall.Model.Cycle.Stencil
