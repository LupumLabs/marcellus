import Mhd.Kyp.Hall.Locality.PhysicalMarginImage

/-!
# Changing the dual constant without changing the columns

Add the same multiple of diag(1,1/y) to both displayed blocks.
Any positive increase makes all positive semidefinite blocks definite.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin
noncomputable section

open Sampled Finset

variable {m R : ℕ} {Z : Fin (m/2) → Multiplier} {t : ℝ}

private def liftBlock (y r : ℝ) (P : Block) : Block := ⟨P.a+r,P.b,P.c+r/y⟩

private def amount (m : ℕ) (t : ℝ) := 5*t/(4*↑(m/2:ℕ))

def offset (m : ℕ) (Z : Fin (m/2) → Multiplier) (t : ℝ) (i : Fin (m/2)) : Multiplier :=
  let f := liftBlock (gap (m := m) i) (amount m t)
  ⟨f (Z i).U,f (Z i).V⟩

theorem offset_columns : columns m (offset m Z t) = columns m Z := by
  funext i
  have hy := gap_pos (m := m) i
  simp only [columns,offset,Multiplier.adjoint,liftBlock,Columns.mk.injEq]
  refine ⟨by ring,?_,trivial,by ring⟩
  rw [mul_add,mul_div_cancel₀ _ hy.ne']
  ring

theorem offset_constant (hm : 2 ≤ m) :
    constant m (offset m Z t) = constant m Z + t := by
  have he (i : Fin (m/2)) :
      (offset m Z t i).constant (gap (m := m) i) =
        (Z i).constant (gap (m := m) i) + 4/5*amount m t := by
    have hy := gap_pos (m := m) i
    simp only [offset,Multiplier.constant,liftBlock]
    field_simp
    ring
  simp only [constant,he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : 0 < (↑(m/2:ℕ):ℝ) := by exact_mod_cast (show 0 < m/2 by omega)
  unfold amount
  field_simp

private theorem lift_pd {P : Block} {y r : ℝ} (hp : P.PSD) (hy : 0 < y) (hr : 0 < r) :
    (liftBlock y r P).PD := by
  refine ⟨add_pos_of_nonneg_of_pos hp.1 hr,?_⟩
  dsimp only [liftBlock]
  linarith only [hp.2.2,mul_nonneg hp.1 (div_pos hr hy).le,mul_nonneg hr.le hp.2.1,
    mul_pos hr (div_pos hr hy)]

theorem offset_pd (hz : ∀ i, (Z i).PSD) (ht : 0 < t) (i : Fin (m/2)) :
    (offset m Z t i).U.PD ∧ (offset m Z t i).V.PD := by
  have hn : 0 < m/2 := Nat.zero_lt_of_lt i.isLt
  have hr : 0 < amount m t := by unfold amount; positivity
  exact ⟨lift_pd (hz i).1 (gap_pos i) hr,lift_pd (hz i).2 (gap_pos i) hr⟩

/-- Subtracting the common upper bound reduces to the zero-bound alternative.
The auxiliary translated tuple need not be positive. -/
theorem moments_of_bound (h : ∀ D : Design R, paired m Z D ≤ t) :
    Moments m R (columns m Z) := by
  by_cases hm : 2 ≤ m
  · have he (D : Design R) (W : Fin (m/2) → Multiplier) :
        paired m W D = constant m W + ∑ i, applyAt D (gap (m := m) i) (columns m W i) := by
      simp only [paired,Multiplier.expansion,sum_add_distrib]
      rfl
    have hn (D : Design R) : paired m (offset m Z (-t)) D ≤ 0 := by
      have hd := h D
      rw [he] at hd
      rw [he,offset_constant hm,offset_columns]
      linarith only [hd]
    simpa only [offset_columns] using (paired_nonpos_iff.mp hn).1
  haveI : IsEmpty (Fin (m/2)) := ⟨fun i => by have := i.isLt; omega⟩
  constructor <;> intro f hf <;> exact Fintype.sum_empty _

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin
