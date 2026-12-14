import Mhd.Frontiers.RankOneKypMomentSplit
import Mathlib.Algebra.QuadraticDiscriminant

/-! Two by two contractions of the tensor and Y tests. -/

namespace Mhd.RankOneKypMomentRigidity.Split

open Matrix
open scoped RealInnerProductSpace MatrixOrder

noncomputable section

/-- Three entries of a symmetric matrix. The off-diagonal is stored once. -/
structure Sym where
  top : ℝ
  off : ℝ
  bot : ℝ

namespace Sym

variable (w f : Sym)

def pair : ℝ := w.top * f.top + 2 * w.off * f.off + w.bot * f.bot

def tr : ℝ := w.top + w.bot

def reserve (ε : ℝ) : Sym := ⟨w.top - ε, w.off, w.bot - ε⟩

/-- Principal minor criterion, including singular weights. -/
structure PSD : Prop where
  top : 0 ≤ w.top
  bot : 0 ≤ w.bot
  det : w.off ^ 2 ≤ w.top * w.bot

variable {w f}

theorem PSD.of_tilt (hb : 0 ≤ w.bot)
    (h : ∀ c : ℝ, 0 ≤ w.top + 2 * c * w.off + c ^ 2 * w.bot) : w.PSD := by
  have hd := discrim_le_zero (a := w.bot) (b := 2 * w.off) (c := w.top)
    (fun c => by linarith only [h c])
  unfold discrim at hd
  exact ⟨by simpa using h 0, hb, by linarith only [hd]⟩

theorem PSD.pair_nonneg (hw : w.PSD) (hf : f.PSD) : 0 ≤ w.pair f := by
  have hd := mul_le_mul hw.det hf.det (sq_nonneg _) (mul_nonneg hw.top hw.bot)
  have hsq : (-2 * w.off * f.off) ^ 2 ≤ (w.top * f.top + w.bot * f.bot) ^ 2 := by
    linarith only [hd, sq_nonneg (w.top * f.top - w.bot * f.bot)]
  have h := le_of_sq_le_sq hsq
    (add_nonneg (mul_nonneg hw.top hf.top) (mul_nonneg hw.bot hf.bot))
  unfold pair
  linarith only [h]

theorem PSD.pay {ε : ℝ} (hw : (w.reserve ε).PSD) (hf : f.PSD) :
    ε * f.tr ≤ w.pair f := by
  have h := hw.pair_nonneg hf
  simp only [pair, reserve, tr] at h ⊢
  linarith only [h]

end Sym

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a e b u v w : E} {s : Moments E} {β : ℝ}

/-- Expected Schur complement when the last entry is the constant β. -/
def schur (L : Pencil E) (β : ℝ) : Sym :=
  ⟨(⟪L 0 0, L 2 2⟫ - ⟪L 0 2, L 0 2⟫) / β,
   (⟪L 0 1, L 2 2⟫ - ⟪L 0 2, L 1 2⟫) / β,
   (⟪L 1 1, L 2 2⟫ - ⟪L 1 2, L 1 2⟫) / β⟩

def plane (L : Pencil E) : ℝ := ⟪L 0 0, L 1 1⟫ - ⟪L 0 1, L 0 1⟫

theorem schur_psd (h : (tensor (block a e b u v w) (block a e b u v w)).PosSemidef)
    (hb : 0 < β) : (schur (block a e b u v w) β).PSD := by
  apply Sym.PSD.of_tilt (div_nonneg (sub_nonneg.mpr (minors_of_psd h 0).bot) hb.le)
  intro c
  have ht := (minors_of_psd h c).tilted
  change ⟪u + c • v, u + c • v⟫ ≤ ⟪a + (2 * c) • e + (c ^ 2) • b, w⟫ at ht
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u v] at ht
  change 0 ≤ (⟪a,w⟫ - ⟪u,u⟫) / β + 2 * c * ((⟪e,w⟫ - ⟪u,v⟫) / β) +
    c ^ 2 * ((⟪b,w⟫ - ⟪v,v⟫) / β)
  field_simp
  linarith only [ht]

theorem plane_nonneg (h : (tensor (block a e b u v w) (block a e b u v w)).PosSemidef) :
    0 ≤ plane (block a e b u v w) :=
  sub_nonneg.mpr (minors_of_psd h 0).plane

theorem trace_sum (s : Moments E) (hb : 0 < β) (r t : ℝ) :
    (schur (s.L14 β r) β).tr + (schur (s.L23 β r t) β).tr = s.tau β t := by
  simp only [schur, Sym.tr, Moments.L14, Moments.L23, block, of_apply, cons_val_zero, cons_val_one,
    cons_val_two, head_cons, tail_cons, inner_sub_left, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right, s.unit, Moments.tau]
  field_simp
  ring

/-- Columns e₁ − x e₃ and e₂ − y e₃ stay fixed as the parameters move. -/
def compressedY (s : Moments E) (L : Pencil E) (x y : ℝ) : Sym :=
  ⟨⟪s.Y, compress L 0 1 x⟫,
   ⟪s.Y, L 0 1 - y • L 0 2 - x • L 2 1 + (x * y) • L 2 2⟫,
   ⟪s.Y, compress L 1 1 y⟫⟩

theorem compressedY_psd (h : (withY s (block a e b u v w)).PosSemidef) (x y : ℝ) :
    (compressedY s (block a e b u v w) x y).PSD := by
  have ht (c : ℝ) := h.dotProduct_mulVec_nonneg ![1, c, -x - c*y]
  have hb := h.dotProduct_mulVec_nonneg ![0, 1, -y]
  simp only [dotProduct, mulVec, Fin.sum_univ_three, withY, block, of_apply, cons_val_zero,
    cons_val_one, cons_val_two, head_cons, tail_cons, Pi.star_apply, star_trivial] at hb ht
  apply Sym.PSD.of_tilt
  · change 0 ≤ ⟪s.Y, ((1 : ℝ) ^ 2) • b - (1 * y) • (v + v) + (y ^ 2) • w⟫
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
    linarith only [hb]
  · intro c
    simp only [compressedY, compress, block, of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons,
      tail_cons, inner_add_right, inner_sub_right, real_inner_smul_right]
    linarith only [ht c]

end
end Mhd.RankOneKypMomentRigidity.Split
