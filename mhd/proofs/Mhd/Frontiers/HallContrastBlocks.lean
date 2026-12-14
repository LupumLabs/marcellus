import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Two Hall polarizations in coordinates with the second axis scaled by 1/√3.
The rate parameter ε is the inverse square of the common rate scale. -/

namespace Mhd.HallContrast

noncomputable section

structure Design where
  X : ℝ
  Y : ℝ
  Z : ℝ
  L : ℝ

/-- Symmetric matrix with diagonal a,b and off-diagonal d. -/
structure Block where
  a : ℝ
  b : ℝ
  d : ℝ

def Block.eval (B : Block) (u v : ℝ) := B.a*u^2 + 2*B.d*u*v + B.b*v^2

def Block.Weak (B : Block) : Prop := ∀ u v, 0 ≤ B.eval u v

def Block.Strict (B : Block) : Prop := 0 < B.a ∧ 0 < B.a*B.b - B.d^2

def Block.penalize (B : Block) (ε x y : ℝ) : Block :=
  ⟨B.a - 15/4*ε*x^2, B.b - 15/4*ε*y^2, B.d - 15/4*ε*x*y⟩

def ratio (c : ℝ) := 1 + 2*c/3

def left (p : Design) (r ε : ℝ) : Block :=
  Block.penalize ⟨4*(r*p.Z-p.X)-1, (7/5+4*p.Y)/3, p.L+r*p.Y⟩ ε (4*p.Z/3) (2*p.Y/3)

def right (p : Design) (r ε : ℝ) : Block :=
  Block.penalize ⟨4*p.X-1, (7/5-4*(r*p.Z+p.Y))/3, p.L-r*p.X⟩ ε (4*p.Z/3-p.L) (2*p.Y/3)

def Weak (p : Design) (c ε : ℝ) : Prop :=
  (left p 1 ε).Weak ∧ (right p 1 ε).Weak ∧
    (left p (ratio c) ε).Weak ∧ (right p (ratio c) ε).Weak

def Strict (p : Design) (c ε : ℝ) : Prop :=
  (left p 1 ε).Strict ∧ (right p 1 ε).Strict ∧
    (left p (ratio c) ε).Strict ∧ (right p (ratio c) ε).Strict

def normSq (p : Design) (ε : ℝ) :=
  2*ε*(4/3*(p.X^2+p.Y^2) + (4*p.Z/3)^2 + (4*p.Z/3-p.L)^2)

variable {B : Block} {p : Design} {c ε t : ℝ}

theorem Block.Strict.positive (h : B.Strict) (u v : ℝ) (hne : u ≠ 0 ∨ v ≠ 0) :
    0 < B.eval u v := by
  unfold eval
  by_cases hv : v = 0
  · simpa [hv] using mul_pos h.1 (sq_pos_of_ne_zero (hne.resolve_right (not_not.mpr hv)))
  apply pos_of_mul_pos_right _ h.1.le
  nlinarith only [sq_nonneg (B.a*u+B.d*v), mul_pos h.2 (sq_pos_of_ne_zero hv)]

theorem Block.Strict.weak (h : B.Strict) : B.Weak := by
  intro u v
  by_cases hz : u = 0 ∧ v = 0
  · simp [eval, hz.1, hz.2]
  · exact (h.positive u v (not_and_or.mp hz)).le

theorem Strict.weak (h : Strict p c ε) : Weak p c ε :=
  ⟨h.1.weak, h.2.1.weak, h.2.2.1.weak, h.2.2.2.weak⟩

theorem Block.eval_penalize (B : Block) (ε x y u v : ℝ) :
    (B.penalize ε x y).eval u v = B.eval u v - 15/4*ε*(x*u+y*v)^2 := by
  unfold penalize eval
  ring

theorem Block.Weak.relax {x y : ℝ} (h : (B.penalize ε x y).Weak) (he : 0 ≤ ε) :
    (B.penalize 0 x y).Weak := by
  intro u v
  have hh := h u v
  rw [eval_penalize] at hh ⊢
  linarith only [hh, mul_nonneg he (sq_nonneg (x*u+y*v))]

theorem Weak.relax (h : Weak p c ε) (he : 0 ≤ ε) : Weak p c 0 :=
  ⟨Block.Weak.relax h.1 he, Block.Weak.relax h.2.1 he,
    Block.Weak.relax h.2.2.1 he, Block.Weak.relax h.2.2.2 he⟩

theorem Weak.interpolate (h : Weak p c ε) (ht : 0 ≤ t) (htc : t ≤ c) : Weak p t ε := by
  rcases ht.eq_or_lt with he|hp
  · rw [← he]
    exact ⟨h.1,h.2.1,by simpa [ratio] using h.1,by simpa [ratio] using h.2.1⟩
  have hc := hp.trans_le htc
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro u v
    apply nonneg_of_mul_nonneg_right _ hc
    have hx := mul_nonneg (sub_nonneg.mpr htc) (h.1 u v)
    have hy := mul_nonneg ht (h.2.2.1 u v)
    simp only [left, Block.penalize, Block.eval, ratio] at hx hy ⊢
    linarith only [hx,hy]
  · intro u v
    apply nonneg_of_mul_nonneg_right _ hc
    have hx := mul_nonneg (sub_nonneg.mpr htc) (h.2.1 u v)
    have hy := mul_nonneg ht (h.2.2.2 u v)
    simp only [right, Block.penalize, Block.eval, ratio] at hx hy ⊢
    linarith only [hx,hy]

theorem Block.Weak.diagonal (h : B.Weak) : 0 ≤ B.a ∧ 0 ≤ B.b :=
  ⟨by simpa [eval] using h 1 0, by simpa [eval] using h 0 1⟩

theorem Weak.bounds (h : Weak p c 0) :
    1/4 ≤ p.X ∧ p.X ≤ 9/20 ∧ -(7/20) ≤ p.Y ∧ p.Y ≤ -(3/20) ∧
    1/2 ≤ p.Z ∧ p.Z ≤ 7/10 ∧ 0 ≤ p.L ∧ p.L ≤ 7/10 := by
  obtain ⟨ha,hb⟩ := h.1.diagonal
  obtain ⟨hc,hd⟩ := h.2.1.diagonal
  have hf := h.2.1 1 (3/2)
  have hg := h.2.1 1 (-2)
  norm_num [left,right,Block.eval,Block.penalize] at ha hb hc hd hf hg
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [ha,hb,hc,hd,hf,hg]

/-- The left leading diagonal controls the additional X term via
u = X/Z. On [0,1], the cubic u²(9/20 - 7u/10) peaks at u = 3/7. -/
private theorem extra_term {ε : ℝ} (hp : Weak p c ε) (he : 0 ≤ ε) :
    4/3*ε*p.X^2 ≤ 23/1000 := by
  obtain ⟨hx,hX,_,_,hz,hZ,_⟩ := (hp.relax he).bounds
  have hz₀ : 0 < p.Z := by linarith only [hz]
  let u := p.X/p.Z
  have hu : 0 ≤ u := div_nonneg (by linarith only [hx]) hz₀.le
  have hu' : u ≤ 1 := (div_le_one hz₀).mpr (by linarith only [hX,hz])
  have ha := hp.1.diagonal.1
  norm_num [left,Block.penalize] at ha
  rw [← show u*p.Z = p.X from div_mul_cancel₀ _ hz₀.ne'] at ha ⊢
  have hb := mul_le_mul_of_nonneg_right hZ (sub_nonneg.mpr hu')
  have hd : 0 ≤ 7/10*u+3/20 := by linarith only [hu]
  linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg u),
    mul_le_mul_of_nonneg_right hb (sq_nonneg u), mul_nonneg hd (sq_nonneg (u-3/7))]

/-- The weighted trace of the slow blocks controls all the other
entries of the reconstructed storage, uniformly in the rate. -/
theorem Weak.uniform_small {ε : ℝ} (hp : Weak p c ε) (he : 0 ≤ ε) :
    normSq p ε < (7/10:ℝ)^2 := by
  obtain ⟨a,b⟩ := hp.1.diagonal
  obtain ⟨d,e⟩ := hp.2.1.diagonal
  norm_num [left,right,Block.penalize] at a b d e
  unfold normSq
  linarith only [a,b,d,e,extra_term hp he,mul_nonneg he (sq_nonneg p.Y)]

end
end Mhd.HallContrast
