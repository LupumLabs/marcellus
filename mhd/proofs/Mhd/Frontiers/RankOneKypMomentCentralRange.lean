import Mhd.Frontiers.RankOneKypMomentContinuation

/-! A direct enclosure for the augmented quadratic. Intervals have
integer endpoints in units of 10⁻⁸. Only closed integer inequalities are
evaluated by the kernel. -/

namespace Mhd.RankOneKypMomentRigidity.Continuation.Central

open RankOneKypCollisionBase RankOneKypCostSaturation Survivors Matrix
open scoped RealInnerProductSpace

noncomputable section

def Box (x : ℝ) (l u : ℤ) : Prop :=
  (l : ℝ) ≤ 100000000*x ∧ 100000000*x ≤ (u : ℝ)

namespace Box
variable {x y : ℝ} {l u a b : ℤ}

theorem val (n : ℤ) : Box ((n : ℝ)/100000000) n n := by
  unfold Box
  constructor <;> linarith

theorem add (h : Box x l u) (k : Box y a b) : Box (x+y) (l+a) (u+b) := by
  unfold Box
  rw [Int.cast_add, Int.cast_add, mul_add]
  exact ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

theorem neg (h : Box x l u) : Box (-x) (-u) (-l) := by
  unfold Box
  rw [Int.cast_neg, Int.cast_neg, mul_neg]
  exact ⟨neg_le_neg h.2, neg_le_neg h.1⟩

private theorem lower {x y l u a b m : ℝ} (h : l ≤ x ∧ x ≤ u) (k : a ≤ y ∧ y ≤ b)
    (p : m ≤ l*a) (q : m ≤ l*b) (r : m ≤ u*a) (s : m ≤ u*b) : m ≤ x*y := by
  rcases le_total 0 y with hy|hy
  · apply le_trans _ (mul_le_mul_of_nonneg_right h.1 hy)
    rcases le_total 0 l with hl|hl
    · exact p.trans (mul_le_mul_of_nonneg_left k.1 hl)
    · exact q.trans (mul_le_mul_of_nonpos_left k.2 hl)
  · apply le_trans _ (mul_le_mul_of_nonpos_right h.2 hy)
    rcases le_total 0 u with hu|hu
    · exact r.trans (mul_le_mul_of_nonneg_left k.1 hu)
    · exact s.trans (mul_le_mul_of_nonpos_left k.2 hu)

def low (l u a b : ℤ) : ℤ := min (min (l*a) (l*b)) (min (u*a) (u*b)) / 100000000

private theorem left (h : Box x l u) (k : Box y a b) :
    (low l u a b : ℝ) ≤ 100000000*(x*y) := by
  have hh : low l u a b * 100000000 ≤ min (min (l*a) (l*b)) (min (u*a) (u*b)) :=
    Int.ediv_mul_le _ (by norm_num)
  have hd : (low l u a b : ℝ) * 100000000 ≤ (100000000*x)*(100000000*y) := by
    apply lower h k
    all_goals exact_mod_cast hh.trans (by simp)
  linarith only [hd]

theorem mul (h : Box x l u) (k : Box y a b) :
    Box (x*y) (low l u a b) (-low (-u) (-l) a b) := by
  refine ⟨left h k, ?_⟩
  rw [Int.cast_neg]
  linarith only [left h.neg k]

theorem weaken (h : Box x l u) (ha : a ≤ l) (hb : u ≤ b) : Box x a b :=
  ⟨(Int.cast_le.mpr ha).trans h.1, h.2.trans (Int.cast_le.mpr hb)⟩

theorem diag (h : Box x l u) (z : ℝ) : ((l : ℝ)/100000000)*z^2 ≤ x*z^2 :=
  mul_le_mul_of_nonneg_right (by linarith only [h.1]) (sq_nonneg _)

theorem cross (h : Box x l u) (z w α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ((l : ℝ)+u)/200000000*z*w - ((u : ℝ)-l)/400000000*((β/α)*z^2+(α/β)*w^2) ≤ x*z*w := by
  have hp : 0 ≤ (β/α)*z^2+(α/β)*w^2 - 2*z*w := by
    field_simp
    nlinarith only [sq_nonneg (β*z-α*w)]
  have hm : 0 ≤ (β/α)*z^2+(α/β)*w^2 + 2*z*w := by
    field_simp
    nlinarith only [sq_nonneg (β*z+α*w)]
  linarith only [mul_nonneg hp (sub_nonneg.mpr h.2), mul_nonneg hm (sub_nonneg.mpr h.1)]

end Box

end
end Mhd.RankOneKypMomentRigidity.Continuation.Central
