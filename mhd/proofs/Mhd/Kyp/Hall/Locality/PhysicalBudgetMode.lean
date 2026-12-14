import Mhd.Certificates.RankOneBudget
import Mhd.Kyp.Hall.Locality.PhysicalAffineStencil

/-!
# Two rank-one charges at a prescribed rate

Use the rate-scaled polynomial entries. Rescaling the second coordinate
of each pair by the live frequency removes every square root. The two
resulting budgets have affine lifts in the entries and the squared rate.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
noncomputable section

open Matrix Mhd.Certificates
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

variable {R : ℕ} {s l : ℝ}

def budget (l : ℝ) := 4/15*l^2

theorem budget_pos (hl : 0 < l) : 0 < budget l := by unfold budget; positivity

namespace Design

variable (D : Design R)

def first (y : ℝ) : RankOneBudget :=
  let p := D.p.eval y
  let v := D.v.eval y
  ⟨4*y*(p-D.u.eval y)-1,2*y*(p-D.w.eval y+y*v),y*(7/5+4*y*v),p,y*v⟩

def second (y : ℝ) : RankOneBudget :=
  let p := D.p.eval y
  let u := D.u.eval y
  let w := D.w.eval y
  let v := D.v.eval y
  ⟨4*y*u-1,2*y*(p-w-y*u),y*(7/5-4*y*(p+v)),w,y*v⟩

def Covers (t y : ℝ) : Prop := (D.first y).Covered t ∧ (D.second y).Covered t

def Beats (t y : ℝ) : Prop := (D.first y).Interior t ∧ (D.second y).Interior t

private theorem split (hl : 0 < l) (s x y z w : ℝ) :
    budget l * modePerformance s l (D.block l⁻¹ s) ![x,y,s*w,s*z] =
      (D.first (s^2)).residual (budget l) x z + (D.second (s^2)).residual (budget l) y w := by
  simp [modePerformance,block,Recovery.block,modeG,mulVec,dotProduct,Fin.sum_univ_four,
    budget,first,second,RankOneBudget.residual]
  field_simp
  ring

private theorem restore (hs : s ≠ 0) (x : Fin 4 → ℝ) :
    ![x 0,x 1,s*(x 2/s),s*(x 3/s)] = x := by
  funext i
  fin_cases i <;> simp [mul_div_cancel₀ _ hs]

theorem covers_iff (hl : 0 < l) (hs : s ≠ 0) :
    D.Covers (budget l) (s^2) ↔ ∀ x, 0 ≤ modePerformance s l (D.block l⁻¹ s) x := by
  have ht := budget_pos hl
  rw [Covers,RankOneBudget.covered_iff _ ht,RankOneBudget.covered_iff _ ht]
  constructor
  · rintro ⟨ha,hb⟩ x
    apply nonneg_of_mul_nonneg_right _ ht
    rw [← restore hs x,D.split hl]
    exact add_nonneg (ha _ _) (hb _ _)
  intro h
  have f (x y z w : ℝ) := (mul_nonneg ht.le (h _)).trans_eq (D.split hl s x y z w)
  constructor
  · intro x z
    simpa [RankOneBudget.residual] using f x 0 z 0
  intro y w
  simpa [RankOneBudget.residual] using f 0 y 0 w

theorem beats_iff (hl : 0 < l) (hs : s ≠ 0) :
    D.Beats (budget l) (s^2) ↔ ∀ x, x ≠ 0 → 0 < modePerformance s l (D.block l⁻¹ s) x := by
  have ht := budget_pos hl
  rw [Beats,RankOneBudget.interior_iff _ ht,RankOneBudget.interior_iff _ ht]
  constructor
  · rintro ⟨ha,hb⟩ x hx
    apply pos_of_mul_pos_right _ ht.le
    rw [← restore hs x,D.split hl]
    have h (A : RankOneBudget)
        (hp : ∀ a b, a ≠ 0 ∨ b ≠ 0 → 0 < A.residual (budget l) a b) (a b : ℝ) :
        (a = 0 ∧ b = 0 ∧ A.residual (budget l) a b = 0) ∨ 0 < A.residual (budget l) a b := by
      by_cases hn : a ≠ 0 ∨ b ≠ 0
      · exact Or.inr (hp a b hn)
      push Not at hn
      exact Or.inl ⟨hn.1,hn.2,by simp [RankOneBudget.residual,hn.1,hn.2]⟩
    rcases h _ ha (x 0) (x 3/s) with ⟨a,b,c⟩|c <;>
      rcases h _ hb (x 1) (x 2/s) with ⟨d,e,f⟩|f
    · exact (hx (by rw [← restore hs x,a,b,d,e]; funext i; fin_cases i <;> simp)).elim
    all_goals linarith only [c,f]
  intro h
  have f (x y z w : ℝ) (hn : ![x,y,s*w,s*z] ≠ 0) :=
    (mul_pos ht (h _ hn)).trans_eq (D.split hl s x y z w)
  constructor
  · intro x z hn
    have ne : ![x,0,s*0,s*z] ≠ 0 := by
      intro he
      rcases hn with hx|hz
      · exact hx (congrFun he 0)
      exact mul_ne_zero hs hz (congrFun he 3)
    simpa [RankOneBudget.residual] using f x 0 z 0 ne
  intro y w hn
  have ne : ![0,y,s*w,s*0] ≠ 0 := by
    intro he
    rcases hn with hy|hw
    · exact hy (congrFun he 1)
    exact mul_ne_zero hs hw (congrFun he 2)
  simpa [RankOneBudget.residual] using f 0 y 0 w ne

end Design
end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
