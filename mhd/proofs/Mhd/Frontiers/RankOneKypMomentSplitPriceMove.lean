import Mhd.Frontiers.RankOneKypMomentSplitPriceTests

/-! Pivot transport for the frozen lower-endpoint certificate. -/

namespace Mhd.RankOneKypMomentRigidity.Split.Price

open Matrix Survivors
open scoped RealInnerProductSpace MatrixOrder

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Moments E} {β γ t : ℝ} {w : SplitSeed}

private def W₁ (d : Dual) : Sym := ⟨d.a,-d.e/2,d.b⟩
private def W₂ (d : Dual) : Sym := ⟨d.f,-d.g/2,d.j⟩

private theorem guard (w : Sym) (ha : 1 ≤ w.top) (hb : 1/25 ≤ w.bot)
    (he : -0.2 ≤ w.off ∧ w.off ≤ 0.2) : w.PSD := by
  have ht : 0 ≤ w.top := by linarith only [ha]
  refine ⟨ht, by linarith only [hb], ?_⟩
  linarith only [mul_le_mul ha hb (by norm_num) ht,
    mul_nonneg (sub_nonneg.mpr he.1) (sub_nonneg.mpr he.2)]

private theorem guards {d : Dual} (h : d.Enclosed) :
    ((W₁ d).reserve (1/5)).PSD ∧ ((W₂ d).reserve (1/5)).PSD ∧
    (upper (W₁ d)).PSD ∧ (upper (W₂ d)).PSD := by
  refine ⟨?_,?_,?_,?_⟩
  · apply guard <;> simp only [Sym.reserve,W₁]
    · linarith only [h.a]
    · linarith only [h.b]
    · constructor <;> linarith only [h.e.1,h.e.2]
  · apply guard <;> simp only [Sym.reserve,W₂]
    · linarith only [h.f]
    · linarith only [h.j]
    · constructor <;> linarith only [h.g.1,h.g.2]
  · refine ⟨?_,?_,?_⟩ <;> simp only [upper,W₁]
    · linarith only [h.a_hi]
    · linarith only [h.b_hi]
    · have ha : 0.8 ≤ 3-d.a := by linarith only [h.a_hi]
      have hb : 1 ≤ 3-d.b := by linarith only [h.b_hi]
      linarith only [mul_le_mul ha hb (by norm_num) (by linarith only [ha]),
        mul_self_le_mul_self (by linarith only [h.e.1]) h.e.2]
  · apply guard <;> simp only [upper,W₂]
    · linarith only [h.f_hi]
    · linarith only [h.j_hi]
    · constructor <;> linarith only [h.g.1,h.g.2]

private theorem schur_eq (s : Moments E) (w : SplitSeed) (β : ℝ) :
    s.splitSchur w β 1 w.t₀ = (W₁ w.d).pair (schur (s.L14 β 1) β) +
      (W₂ w.d).pair (schur (s.L23 β 1 w.t₀) β) := by
  simp only [Moments.splitSchur, SplitSeed.lower14, SplitSeed.lower23, W₁, W₂, Sym.pair]
  ring

theorem schur_pay (h : s.Tests β 1 w.t₀) (hb : 0 < β) (hd : w.d.Enclosed) :
    s.tau β w.t₀ / 5 ≤ s.splitSchur w β 1 w.t₀ := by
  obtain ⟨h₁,h₂,_⟩ := guards hd
  rw [schur_eq, ← trace_sum s hb 1 w.t₀, div_eq_mul_one_div, mul_comm, mul_add]
  exact add_le_add (h₁.pay (schur_psd h.left hb)) (h₂.pay (schur_psd h.right hb))

theorem schur_change (hd : w.d.Enclosed) (h : γ ≤ β) (hg : 3/5 ≤ γ)
    (hm : mass (s.L14 β 1) + mass (s.L23 β 1 w.t₀) ≤ 4/5 * β) :
    s.splitSchur w β 1 w.t₀ - s.splitSchur w γ 1 w.t₀ ≤ 4*(β-γ) := by
  obtain ⟨_,_,h₁,h₂⟩ := guards hd
  have hg' : 0 < γ := by linarith only [hg]
  have hb := hg'.trans_le h
  rw [schur_eq, schur_eq, add_sub_add_comm]
  refine (add_le_add (schur_move s _ _ _ _ _ _ h₁ hg' h)
    (schur_move s _ _ _ _ _ _ h₂ hg' h)).trans ?_
  rw [← mul_add, ← mul_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  change (β-γ) * (3 * (mass (s.L14 β 1) + mass (s.L23 β 1 w.t₀))) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_left hg (mul_nonneg (sub_nonneg.mpr h) hb.le)]

private theorem y_eq (s : Moments E) (w : SplitSeed) (β : ℝ) :
    s.splitY w β 1 w.t₀ =
      (Sym.mk 5 (-1) 3).pair (compressedY s (s.L14 β 1) w.x₁ w.y) +
      (Sym.mk 5 0 3).pair (compressedY s (s.L23 β 1 w.t₀) w.x₂ w.y) := by
  simp only [Moments.splitY, Sym.pair, Q₁l, Q₂l]
  ring

theorem y_change (h : γ ≤ β) (hm : |s.mean s.Y| ≤ 1)
    (hx : w.x₁^2 ≤ 1) (hz : w.x₂^2 ≤ 1) (hy : w.y^2 ≤ 1) :
    s.splitY w β 1 w.t₀ - s.splitY w γ 1 w.t₀ ≤ 20*(β-γ) := by
  rw [y_eq, y_eq, add_sub_add_comm, show (20 : ℝ) = 10 + 10 by norm_num, add_mul]
  exact add_le_add (y_move s _ _ _ _ _ (z := -1) (by norm_num) hx hy hm h)
    (y_move s _ _ _ _ _ (z := 0) (by norm_num) hz hy hm h)

theorem mixed_change (h : γ ≤ β) (hb : β ≤ 1)
    (hl : Cap s (s.L14 β 1)) (hr : Cap s (s.L23 β 1 w.t₀))
    (hx : w.x₁^2 ≤ 1) (hz : w.x₂^2 ≤ 1) (hy : w.y^2 ≤ 1) :
    s.splitMixed w β w.t₀ - s.splitMixed w γ w.t₀ ≤ 26*(β-γ) := by
  have h₁ := mixed_move hl.top hr.top hl.first hr.first hx hz h hb
  have h₂ := mixed_move hl.bot hr.bot hl.second hr.second hy hy h hb
  simp only [Moments.splitMixed, Moments.L14, Moments.L23, block, of_apply, cons_val_zero,
    cons_val_one, cons_val_two, head_cons, tail_cons, edge, compress, one_mul, one_pow,
    one_smul] at h₁ h₂ ⊢
  rw [add_sub_add_comm, ← mul_sub, ← sub_div]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 3))
    (div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 4))).trans_eq ?_
  ring

theorem psi_change (ht : s.Tests β 1 w.t₀) (hd : w.d.Enclosed)
    (h : γ ≤ β) (hg : 3/5 ≤ γ) (hb : β ≤ 1)
    (hx : w.x₁^2 ≤ 1) (hz : w.x₂^2 ≤ 1) (hy : w.y^2 ≤ 1) :
    s.psi w β 1 w.t₀ - s.psi w γ 1 w.t₀ ≤ 50*(β-γ) := by
  obtain ⟨hl,hr,hm,hY⟩ := caps ht (by linarith only [hg,h]) hb
  have h₁ : plane (s.L14 γ 1) = plane (s.L14 β 1) := by
    simp only [plane, Moments.L14, block, of_apply, cons_val_zero, cons_val_one]
  have h₂ : plane (s.L23 γ 1 w.t₀) = plane (s.L23 β 1 w.t₀) := by
    simp only [plane, Moments.L23, block, of_apply, cons_val_zero, cons_val_one]
  unfold Moments.psi
  rw [h₁,h₂,add_sub_add_comm,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,
    add_sub_add_comm]
  refine (add_le_add (add_le_add (schur_change hd h hg hm) (y_change h hY hx hz hy))
    (mixed_change h hb hl hr hx hz hy)).trans_eq ?_
  ring

end
end Mhd.RankOneKypMomentRigidity.Split.Price
