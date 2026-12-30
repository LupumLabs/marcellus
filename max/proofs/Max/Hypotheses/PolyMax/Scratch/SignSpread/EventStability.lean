import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventDet
import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventSize
import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventZeros

/-! # Preserve a true zero and exclude a true barrier

Relative input accuracy η with 2²¹ η ≤ δ guarantees two implications.
All exact zeros have positive trial score. All points with positive
trial score have physical componentwise defect at most 16δ. Neither
implication divides by the determinant.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventStability

open EventModel EventZeros EventSize EventTrial

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x : Space}
  {w : Fin n → ℝ} {δ η : ℝ}

structure Budget (η δ : ℝ) : Prop where
  pos : 0 < δ
  nn : 0 ≤ η
  small : η ≤ 1/2
  paid : 2097152 * η ≤ δ

theorem compare (live : q i ≠ 0) (off : ∀ j, x ≠ p j)
    (near : Near p x w η) (small : η ≤ 1/2) :
    0 < mass p q i x w ∧ mass p q i x w ≤ 2 * mass p q i x (exactInput p x) ∧
    mass p q i x (exactInput p x) ≤ 2 * mass p q i x w := by
  have m := positive p q i x off live
  have h := abs_le.mp ((EventError.scale q i off near).trans
    (mul_le_mul_of_nonneg_right small m.le))
  refine ⟨?_,?_,?_⟩ <;> linarith

private theorem center {A B C : ℝ} (b : Budget η δ) (h : |A| ≤ 36864 * η * B)
    (nn : 0 ≤ B) (le : B ≤ 8*C) : |A| ≤ δ/4*C := by
  have e : 36864*η ≤ δ/32 := by linarith [b.paid,b.nn]
  exact h.trans ((mul_le_mul_of_nonneg_right e nn).trans
    ((mul_le_mul_of_nonneg_left le (div_nonneg b.pos.le (by norm_num))).trans_eq (by ring)))

private theorem outside {a A B C : ℝ} (b : Budget η δ)
    (h : |a - A| ≤ 36864 * η * B) (nn : 0 ≤ B) (le : C ≤ 8*B)
    (ha : |a| ≤ δ*C) : |A| ≤ 16*δ*B := by
  have e : 36864*η ≤ δ := by linarith [b.paid,b.nn]
  have sub := (abs_sub_abs_le_abs_sub A a).trans ((abs_sub_comm A a).le.trans h)
  linarith only [sub,ha,mul_le_mul_of_nonneg_right e nn,mul_le_mul_of_nonneg_left le b.pos.le,
    mul_nonneg b.pos.le nn]

private theorem linked {d m M : ℝ} (hd : 0 ≤ d) (hm : 0 ≤ m) (le : m ≤ 2*M) :
    d*m ≤ 8*(d*M) ∧ d^6*m^3 ≤ 8*(d^6*M^3) := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left le hd,mul_nonneg hd hm]
  · have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm le 3) (pow_nonneg hd 6)
    linarith only [t]

private theorem force (b : Budget η δ) (live : q i ≠ 0) (off : ∀ j, x ≠ p j)
    (near : Near p x w η) (a : Axis) :
    |residual p q i x w a - residual p q i x (exactInput p x) a| ≤
      36864 * η * (dist x (p i) * mass p q i x (exactInput p x)) := by
  refine (EventError.force q i off near a).trans ?_
  linarith only [mul_nonneg b.nn (mul_nonneg (dist_nonneg (x := x) (y := p i))
    (positive p q i x off live).le)]

theorem hit (b : Budget η δ) (live : q i ≠ 0) (z : Vanishing p q i x)
    (near : Near p x w η) : 0 < score p q i x w δ := by
  have m := positive p q i x z.1 live
  obtain ⟨pos,_,le⟩ := compare live z.1 near b.small
  have h := linked (dist_nonneg (x := x) (y := p i)) m.le le
  refine lower b.pos (z.1 i) pos ⟨fun a => ?_,?_⟩
  · have e := force b live z.1 near a
    rw [z.2.1 a,sub_zero] at e
    exact center b e (by positivity) h.1
  · have e := EventDet.physical q i z.1 live near (b.small.trans (by norm_num))
    rw [z.2.2,sub_zero] at e
    exact center b e (by positivity) h.2

theorem contain (b : Budget η δ) (live : q i ≠ 0) (off : ∀ j, x ≠ p j)
    (near : Near p x w η) (pass : 0 < score p q i x w δ) :
    Small p q i x (exactInput p x) (16*δ) := by
  have m := positive p q i x off live
  obtain ⟨pos,le,_⟩ := compare live off near b.small
  have h := linked (dist_nonneg (x := x) (y := p i)) pos.le le
  have a := upper b.pos (off i) pos pass
  refine ⟨fun u => outside b (force b live off near u) (by positivity) h.1 (a.1 u),?_⟩
  exact outside b (EventDet.physical q i off live near (b.small.trans (by norm_num)))
    (by positivity) h.2 a.2

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventStability
