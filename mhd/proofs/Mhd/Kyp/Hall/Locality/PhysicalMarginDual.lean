import Mhd.Kyp.Hall.Locality.PhysicalMarginImage

/-!
# Normalization and the shifted trace pairing

The diagonal shift pairs against the normalized trace. Rescale a
separator by this positive number before testing the design columns.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin
noncomputable section

open Sampled Separation Finset

variable {m R : ℕ} {Z : Fin (m/2) → Multiplier} {t : ℝ}

def Dual (m R : ℕ) (Z : Fin (m/2) → Multiplier) : Prop :=
  (∀ i, (Z i).PSD) ∧ Moments m R (columns m Z) ∧ normalizedTrace m Z = 1

private def term (m : ℕ) (D : Design R) (t : ℝ) (Z : Fin (m/2) → Multiplier)
    (i : Fin (m/2)) :=
  (block (sample m D t (i,true))).pair (Z i).U + (block (sample m D t (i,false))).pair (Z i).V

private theorem identity (D : Design R) :
    ∑ i, term m D t Z i = paired m Z D - t*normalizedTrace m Z := by
  rw [paired,normalizedTrace,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [term,sample,shift,block,Multiplier.pair,Block.pair,Multiplier.normalizedTrace]
  ring

theorem weak_duality (h : Admits m R t) (hz : Dual m R Z) : t ≤ constant m Z := by
  obtain ⟨D,hd⟩ := h
  have hp : 0 ≤ ∑ i, term m D t Z i := sum_nonneg fun i _ => add_nonneg
    ((hd (i,true)).pair_nonneg (hz.1 i).1) ((hd (i,false)).pair_nonneg (hz.1 i).2)
  rwa [identity,paired_eq D hz.2.1,hz.2.2,mul_one,sub_nonneg] at hp

private theorem trace_positive (hz : ∀ i, (Z i).PSD) (ht : 0 < totalTrace m Z) :
    0 < normalizedTrace m Z := by
  have hl (i) : gap (m := m) i*(Z i).trace ≤ (Z i).normalizedTrace (gap (m := m) i) := by
    unfold Multiplier.trace Block.trace Multiplier.normalizedTrace
    linarith only [mul_nonneg (sub_nonneg.mpr (gap_le_one i)) (add_nonneg (hz i).1.1 (hz i).2.1)]
  obtain ⟨i,hi⟩ : ∃ i, 0 < (Z i).trace := by
    by_contra! hn
    exact ht.not_ge (sum_nonpos fun j _ => hn j)
  exact sum_pos' (fun j _ => (mul_nonneg (gap_pos j).le
    (add_nonneg (hz j).1.trace_nonneg (hz j).2.trace_nonneg)).trans (hl j))
    ⟨i,mem_univ _,(mul_pos (gap_pos i) hi).trans_le (hl i)⟩

private def scale (r : ℝ) (P : Block) : Block := ⟨r*P.a,r*P.b,r*P.c⟩

private theorem scale_psd {r : ℝ} (hr : 0 ≤ r) {P : Block} (hp : P.PSD) : (scale r P).PSD := by
  refine ⟨mul_nonneg hr hp.1,mul_nonneg hr hp.2.1,?_⟩
  dsimp only [scale]
  linarith only [mul_le_mul_of_nonneg_left hp.2.2 (sq_nonneg r)]

private theorem normalize (hz : ∀ i, (Z i).PSD) (ht : 0 < totalTrace m Z)
    (hp : ∀ D : Design R, paired m Z D ≤ t*normalizedTrace m Z) :
    ∃ W : Fin (m/2) → Multiplier, (∀ i, (W i).PSD) ∧ normalizedTrace m W = 1 ∧
      ∀ D : Design R, paired m W D ≤ t := by
  let r := (normalizedTrace m Z)⁻¹
  let W : Fin (m/2) → Multiplier := fun i => ⟨scale r (Z i).U,scale r (Z i).V⟩
  have hu := trace_positive hz ht
  have hr : 0 < r := inv_pos.mpr hu
  have he : r * normalizedTrace m Z = 1 := inv_mul_cancel₀ hu.ne'
  refine ⟨W,fun i => ⟨scale_psd hr.le (hz i).1,scale_psd hr.le (hz i).2⟩,?_,fun D => ?_⟩
  · rw [← he,normalizedTrace,normalizedTrace,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [W,scale,Multiplier.normalizedTrace]
    ring
  have hd : paired m W D = r * paired m Z D := by
    rw [paired,paired,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [W,scale,Multiplier.pair,Block.pair]
    ring
  rw [hd]
  apply (mul_le_mul_of_nonneg_left (hp D) hr.le).trans
  rw [mul_left_comm,he,mul_one]

theorem support (h : IsGreatest {r | Admits m R r} t) :
    ∃ Z : Fin (m/2) → Multiplier, (∀ i, (Z i).PSD) ∧ normalizedTrace m Z = 1 ∧
      ∀ D : Design R, paired m Z D ≤ t := by
  have mem (D : Design R) : (t,sample m D t) ∈ graph m R := ⟨D,rfl⟩
  obtain ⟨Y,hp,ht,hy⟩ := separate (convex_slice m R t) ⟨_,mem (origin R)⟩ (no_strict_at_max h)
  let Z : Fin (m/2) → Multiplier := fun i => ⟨Y (i,true),Y (i,false)⟩
  apply normalize (Z := Z) (fun i => ⟨hp _,hp _⟩)
  · simp only [Fintype.sum_prod_type,Fintype.sum_bool] at ht
    exact ht
  intro D
  rw [← sub_nonpos,← identity]
  have hd := hy _ (mem D)
  simp only [Fintype.sum_prod_type,Fintype.sum_bool] at hd
  exact hd

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint.Margin
