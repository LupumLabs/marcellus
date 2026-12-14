import Mhd.Kyp.Hall.Locality.CosineExchange
import Mhd.Kyp.Hall.Locality.StencilStorage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Identifying the live grid from real waves

For each eigenfield, the sum of opposite shifts at distance 2j is twice
the j-th Chebyshev multiplier. Periodicity at j = m recovers the sampled
cosine grid, including the unpaired last mode for even m.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Sampled
noncomputable section

open Mhd.HallCycle Matrix Real Mhd.Kyp.Hall.Locality.CosineExchange

variable {m : ℕ} [NeZero (2*m)]

theorem shift_eq (f : Field m) (i : Fin (2*m)) :
    f (i + 2) + f (i - 2) = 4*C (C f) i + 2*f i := by
  have two : (1 : Fin (2*m)) + 1 = 2 := by
    apply Fin.ext
    rw [Fin.val_add,show (1:Fin (2*m)).val = 1 from Nat.mod_eq_of_lt (show 1 < 2*m by
      have : 2*m ≠ 0 := NeZero.ne _
      omega)]
    rfl
  simp [C,add_assoc,sub_eq_add_neg,two,← neg_add]
  ring

open scoped Fin.CommRing

private theorem repeat_shift {f : Field m} {a : ℝ}
    (he : ∀ i, f (i + 2) + f (i - 2) = 2*cos a*f i)
    (i : Fin (2*m)) (j : ℕ) :
    f (i + ↑(2*j)) + f (i - ↑(2*j)) = 2*cos (j*a)*f i := by
  induction j using Nat.twoStepInduction with
  | zero => simp; ring
  | one => simpa using he i
  | more j h k =>
    have hp := he (i + ↑(2*(j+1)))
    have hn := he (i - ↑(2*(j+1)))
    have hc := cos_add_cos ((j:ℝ)*a+2*a) (j*a)
    rw [show ((j:ℝ)*a+2*a+j*a)/2 = (j+1)*a by ring,
      show ((j:ℝ)*a+2*a-j*a)/2 = a by ring] at hc
    rw [show (j:ℝ)*a+2*a = (j+2)*a by ring] at hc
    push_cast at hp hn h k ⊢
    rw [show i + 2*((j:Fin (2*m))+1)+2 = i+2*(j+2) by ring,
      show i + 2*((j:Fin (2*m))+1)-2 = i+2*j by ring] at hp
    rw [show i - 2*((j:Fin (2*m))+1)+2 = i-2*j by ring,
      show i - 2*((j:Fin (2*m))+1)-2 = i-2*(j+2) by ring] at hn
    linear_combination hp + hn - h + 2*cos a*k - 2*f i*hc

/-- No assumption about the choice of eigenbasis is needed. -/
theorem grid (w : Waves m) (hm : 3 ≤ m) (i) (hi : w.s i ≠ 0) :
    ∃ j, 1-2*(w.s i)^2 = node m j := by
  let a := arccos (1-2*(w.s i)^2)
  have ha : cos a = 1-2*(w.s i)^2 := by
    apply cos_arccos _ (by nlinarith)
    nlinarith [(w.range hm i hi).2,w.nonneg i]
  have hpos : 0 < a := by
    by_contra! h
    rw [show a = 0 from le_antisymm h (arccos_nonneg _),cos_zero] at ha
    linarith only [ha,sq_pos_of_ne_zero hi]
  have step (t) : w.f i (t+2) + w.f i (t-2) = 2*cos a*w.f i t := by
    rw [shift_eq,w.eigen,Pi.smul_apply,smul_eq_mul,ha]
    ring
  obtain ⟨t,ht⟩ : ∃ t, w.f i t ≠ 0 := by
    by_contra! h
    have q := w.magnetic i i
    simp [dotProduct,h] at q
  have hz : (↑(2*m) : Fin (2*m)) = 0 := by
    apply Fin.ext
    simp
  have h := repeat_shift step t m
  rw [hz,add_zero,sub_zero] at h
  have ha' : cos (m*a) = 1 := by
    apply mul_right_cancel₀ ht
    linarith only [h]
  obtain ⟨n,hn⟩ := (cos_eq_one_iff _).mp ha'
  have hm' : (0:ℝ) < m := by positivity
  have np : 0 < n := by
    have h : (0:ℝ) < n := pos_of_mul_pos_left (hn.symm ▸ mul_pos hm' hpos) (by positivity)
    exact_mod_cast h
  have nb : 2*n ≤ (m:ℤ) := by
    have h : 2*(n:ℝ) ≤ m := by
      apply le_of_mul_le_mul_right _ pi_pos
      linarith only [hn,mul_le_mul_of_nonneg_left (show a ≤ π from arccos_le_pi _) hm'.le]
    exact_mod_cast h
  refine ⟨⟨n.toNat-1,by omega⟩,?_⟩
  have ne : (((n.toNat-1:ℕ):ℝ)+1) = n := by exact_mod_cast (show ((n.toNat-1:ℕ):ℤ)+1 = n by omega)
  rw [← ha,node,angle]
  congr 1
  rw [eq_div_iff hm'.ne',ne]
  linarith only [hn]

end
end Mhd.Kyp.Hall.Model.Cycle.Sampled
