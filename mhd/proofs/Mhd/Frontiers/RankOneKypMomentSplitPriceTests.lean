import Mhd.Frontiers.RankOneKypMomentSplitAnchor

/-! Bounds on the lower endpoint when only the pivot changes. -/

namespace Mhd.RankOneKypMomentRigidity.Split.Price

open Matrix Survivors
open scoped RealInnerProductSpace MatrixOrder

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Moments E} {β γ t : ℝ}

def mass (L : Pencil E) : ℝ := ⟪L 0 2,L 0 2⟫ + ⟪L 1 2,L 1 2⟫

structure Cap (s : Moments E) (L : Pencil E) : Prop where
  top : s.mean (L 0 0) ≤ 1
  bot : s.mean (L 1 1) ≤ 1
  first : ⟪L 0 2,L 0 2⟫ ≤ 1
  second : ⟪L 1 2,L 1 2⟫ ≤ 1

private theorem diag {a u : E} (hb : 0 < β) (h : ⟪u,u⟫ ≤ ⟪a, β • s.one⟫) :
    0 ≤ s.mean a ∧ ⟪u,u⟫ ≤ β * s.mean a := by
  rw [real_inner_smul_right] at h
  exact ⟨nonneg_of_mul_nonneg_right (real_inner_self_nonneg.trans h) hb, h⟩

theorem caps (h : s.Tests β 1 t) (hb : 0 < β) (hu : β ≤ 1) :
    Cap s (s.L14 β 1) ∧ Cap s (s.L23 β 1 t) ∧ mass (s.L14 β 1) + mass (s.L23 β 1 t) ≤ 4/5 * β ∧
    |s.mean s.Y| ≤ 1 := by
  let L := s.L14 β 1
  let R := s.L23 β 1 t
  have hd (N : Pencil E) (hp : N 2 2 = β • s.one) (hm : Minors N 0) :
      (0 ≤ s.mean (N 0 0) ∧ ⟪N 0 2,N 0 2⟫ ≤ β * s.mean (N 0 0)) ∧
      (0 ≤ s.mean (N 1 1) ∧ ⟪N 1 2,N 1 2⟫ ≤ β * s.mean (N 1 1)) :=
    ⟨diag hb (hp ▸ hm.top), diag hb (hp ▸ hm.bot)⟩
  obtain ⟨⟨ha, ha'⟩, ⟨hb₁, hb'⟩⟩ := hd L rfl (minors_of_psd h.left 0)
  obtain ⟨⟨hc, hc'⟩, ⟨hd₁, hd'⟩⟩ := hd R rfl (minors_of_psd h.right 0)
  have he : s.mean (L 0 0) + s.mean (L 1 1) + s.mean (R 0 0) + s.mean (R 1 1) = 4/5 := by
    simp only [L, R, Moments.mean, Moments.L14, Moments.L23, block, of_apply, cons_val_zero,
      cons_val_one, inner_sub_left, real_inner_smul_left, s.unit]
    ring
  have hm : mass L + mass R ≤ 4/5 * β := by
    unfold mass
    linarith only [ha', hb', hc', hd', congrArg (fun a => a * β) he]
  have he' := hm.trans (show 4/5 * β ≤ 1 by linarith only [hu])
  unfold mass at he'
  have h₁ := real_inner_self_nonneg (x := L 0 2)
  have h₂ := real_inner_self_nonneg (x := L 1 2)
  have h₃ := real_inner_self_nonneg (x := R 0 2)
  have h₄ := real_inner_self_nonneg (x := R 1 2)
  have hy : ⟪L 1 2,L 1 2⟫ ≤ 1 := by linarith only [he',h₁,h₃,h₄]
  change Cap s L ∧ Cap s R ∧ _
  refine ⟨⟨?_,?_,?_,hy⟩,⟨?_,?_,?_,?_⟩,hm,?_⟩
  · linarith only [he,hb₁,hc,hd₁]
  · linarith only [he,ha,hc,hd₁]
  · linarith only [he',h₂,h₃,h₄]
  · linarith only [he,ha,hb₁,hd₁]
  · linarith only [he,ha,hb₁,hc]
  · linarith only [he',h₁,h₂,h₄]
  · linarith only [he',h₁,h₂,h₃]
  · change ⟪-s.Y,-s.Y⟫ ≤ 1 at hy
    have hs := real_inner_self_nonneg (x := s.Y - s.one)
    have ha := real_inner_self_nonneg (x := s.Y + s.one)
    simp only [inner_neg_left, inner_neg_right, inner_sub_left, inner_sub_right, inner_add_left,
      inner_add_right, s.unit, real_inner_comm s.Y s.one] at hy hs ha
    unfold Moments.mean
    exact abs_le.mpr ⟨by linarith only [ha,hy], by linarith only [hs,hy]⟩

private def gram2 (u v : E) : Sym := ⟨⟪u,u⟫, ⟪u,v⟫, ⟪v,v⟫⟩

private theorem gram_psd (u v : E) : (gram2 u v).PSD := by
  apply Sym.PSD.of_tilt real_inner_self_nonneg
  intro c
  have h := real_inner_self_nonneg (x := u + c • v)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u v] at h
  simp only [gram2]
  linarith only [h]

def upper (w : Sym) : Sym := ⟨3-w.top, -w.off, 3-w.bot⟩

theorem schur_move (s : Moments E) (a e b u v : E) (w : Sym) (hw : (upper w).PSD)
    (hg : 0 < γ) (h : γ ≤ β) :
    let L := fun r : ℝ => block a e b u v (r • s.one)
    w.pair (schur (L β) β) - w.pair (schur (L γ) γ) ≤
      (β-γ)/(γ*β) * (3 * mass (L β)) := by
  have hb := hg.trans_le h
  intro L
  have he : w.pair (schur (L β) β) - w.pair (schur (L γ) γ) =
      (β-γ)/(γ*β) * w.pair (gram2 u v) := by
    simp only [L, Sym.pair, schur, gram2, block, of_apply, cons_val_zero, cons_val_one,
      cons_val_two, head_cons, tail_cons, real_inner_smul_right]
    field_simp
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sub_nonneg.mpr h) (by positivity))
  change w.pair (gram2 u v) ≤ 3 * (⟪u,u⟫ + ⟪v,v⟫)
  have h₀ := hw.pair_nonneg (gram_psd u v)
  simp only [upper, Sym.pair, gram2] at h₀ ⊢
  linarith only [h₀]

theorem y_move (s : Moments E) (a e b u v : E) {x y z : ℝ} (hz : -1 ≤ z ∧ z ≤ 0)
    (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) (hm : |s.mean s.Y| ≤ 1) (h : γ ≤ β) :
    let L := fun r : ℝ => block a e b u v (r • s.one)
    let w : Sym := ⟨5,z,3⟩
    w.pair (compressedY s (L β) x y) - w.pair (compressedY s (L γ) x y) ≤ 10*(β-γ) := by
  intro L w
  have he : w.pair (compressedY s (L β) x y) - w.pair (compressedY s (L γ) x y) =
      (β-γ) * ((5*x^2 + 2*z*x*y + 3*y^2) * s.mean s.Y) := by
    simp only [w, L, Sym.pair, compressedY, compress, block, of_apply, cons_val_zero, cons_val_one,
      cons_val_two, head_cons, tail_cons, inner_add_right, inner_sub_right, real_inner_smul_right,
      Moments.mean]
    ring
  have h₁ := mul_nonneg (neg_nonneg.mpr hz.2) (sq_nonneg (x-y))
  have h₂ := mul_nonneg (neg_nonneg.mpr hz.2) (sq_nonneg (x+y))
  have h₃ := mul_nonneg (show 0 ≤ 1+z by linarith only [hz.1]) (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have ha : |5*x^2 + 2*z*x*y + 3*y^2| ≤ 10 := by
    rw [abs_le]
    constructor <;> linarith only [hx,hy,h₁,h₂,h₃,sq_nonneg x,sq_nonneg y]
  rw [he, mul_comm 10]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul ha hm (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)

def edge (s : Moments E) (a u : E) (x r : ℝ) := a - x • (u + u) + (x^2) • r • s.one

private theorem edge_cap {a u : E} {x : ℝ} (ha : s.mean a ≤ 1) (hu : ⟪u,u⟫ ≤ 1)
    (hx : x^2 ≤ 1) (hb : β ≤ 1) : s.mean (edge s a u x β) ≤ 4 := by
  have hs := real_inner_self_nonneg (x := u + x • s.one)
  simp only [edge, Moments.mean, inner_add_left, inner_add_right, inner_sub_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm u s.one, s.unit] at hs ha ⊢
  linarith only [ha,hu,hs,hx,mul_le_mul_of_nonneg_left hb (sq_nonneg x)]

theorem mixed_move {a b u v : E} {x y : ℝ}
    (ha : s.mean a ≤ 1) (hb : s.mean b ≤ 1) (hu : ⟪u,u⟫ ≤ 1) (hv : ⟪v,v⟫ ≤ 1)
    (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) (h : γ ≤ β) (hβ : β ≤ 1) :
    ⟪edge s a u x β,edge s b v y β⟫ - ⟪edge s a u x γ,edge s b v y γ⟫ ≤ 8*(β-γ) := by
  have he (a u : E) (x : ℝ) :
      edge s a u x γ = edge s a u x β - ((β-γ)*x^2) • s.one := by unfold edge; module
  have h₁ := edge_cap ha hu hx hβ
  have h₂ := edge_cap hb hv hy (h.trans hβ)
  have hm : ⟪edge s a u x β,edge s b v y β⟫ - ⟪edge s a u x γ,edge s b v y γ⟫ =
      (β-γ)*(y^2*s.mean (edge s a u x β) + x^2*s.mean (edge s b v y γ)) := by
    rw [he a u x, he b v y]
    simp only [Moments.mean, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (edge s b v y β) s.one]
    ring
  rw [hm, mul_comm 8]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
  linarith only [hx, hy, mul_le_mul_of_nonneg_left h₁ (sq_nonneg y),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg x)]

end
end Mhd.RankOneKypMomentRigidity.Split.Price
