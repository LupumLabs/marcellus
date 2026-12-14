import Mhd.Frontiers.HallContrastThreshold
import Mhd.Frontiers.HallContrastBracket

/-!
# The unique weak contact at the common Hall threshold

Four rational designs witness strict feasibility after deletion of any one
block. Thus every block has to be singular at the greatest contrast, since
a strict block there would permit a small step toward the corresponding
witness. The two left blocks alone now force uniqueness by their kernels.
-/

namespace Mhd.HallContrast
noncomputable section

variable {p q : Design} {B C : Block}

theorem critical_bracket : lo < critical ∧ critical < hi := by
  exact ⟨(strict_iff_lt_critical (by norm_num [lo])).mp lower_witness,
    lt_of_not_ge (fun h => upper_exclusion
      ((weak_iff_le_critical (by norm_num [hi])).mpr h))⟩

private theorem rate_window :
    1350/1000 ≤ ratio critical ∧ ratio critical ≤ 1351/1000 := by
  obtain ⟨a,b⟩ := critical_bracket
  unfold lo at a
  unfold hi at b
  unfold ratio
  constructor <;> linarith only [a,b]

private theorem window_bounds {r : ℝ} (h : 1350/1000 ≤ r ∧ r ≤ 1351/1000) :
    r^2 ≤ (1350/1000+1351/1000)*r - (1350/1000)*(1351/1000) := by
  linarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]

theorem omit_first_left :
    ∃ q, (right q 1 0).Strict ∧ (left q (ratio critical) 0).Strict ∧
      (right q (ratio critical) 0).Strict := by
  refine ⟨⟨31/100,-30/100,45/100,41/100⟩,?_,?_,?_⟩
  all_goals
    norm_num [left, right, Block.penalize, Block.Strict]
    all_goals
      try constructor
      all_goals linarith only [rate_window.1,rate_window.2,window_bounds rate_window]

theorem omit_first_right :
    ∃ q, (left q 1 0).Strict ∧ (left q (ratio critical) 0).Strict ∧
      (right q (ratio critical) 0).Strict := by
  refine ⟨⟨252/1000,-335/1000,505/1000,341/1000⟩,?_,?_,?_⟩
  all_goals
    norm_num [left, right, Block.penalize, Block.Strict]
    all_goals
      try constructor
      all_goals linarith only [rate_window.1,rate_window.2,window_bounds rate_window]

theorem omit_last_left :
    ∃ q, (left q 1 0).Strict ∧ (right q 1 0).Strict ∧
      (right q (ratio critical) 0).Strict := by
  refine ⟨⟨261/1000,-347/1000,514/1000,347/1000⟩,?_,?_,?_⟩
  all_goals
    norm_num [left, right, Block.penalize, Block.Strict]
    all_goals linarith only [rate_window.1,rate_window.2,window_bounds rate_window]

theorem omit_last_right :
    ∃ q, (left q 1 0).Strict ∧ (right q 1 0).Strict ∧
      (left q (ratio critical) 0).Strict := by
  refine ⟨⟨30/100,-29/100,60/100,30/100⟩,?_,?_,?_⟩
  all_goals
    norm_num [left, right, Block.penalize, Block.Strict]
    all_goals
      try constructor
      all_goals linarith only [rate_window.1,rate_window.2,window_bounds rate_window]

private theorem no_strict_contact : ¬ ∃ p, Strict p critical 0 :=
  fun h => (lt_irrefl critical) ((strict_iff_lt_critical critical_nonneg).mp h)

private theorem vanishes (h : B.Weak) (hn : ¬ B.Strict) : B.det = 0 :=
  le_antisymm (le_of_not_gt (fun hp => hn (h.strict_of_det_pos hp))) h.det_nonneg

theorem critical_determinants (h : Weak p critical 0) :
    (left p 1 0).det = 0 ∧ (right p 1 0).det = 0 ∧
    (left p (ratio critical) 0).det = 0 ∧ (right p (ratio critical) 0).det = 0 := by
  refine ⟨vanishes h.1 ?_,vanishes h.2.1 ?_,vanishes h.2.2.1 ?_,vanishes h.2.2.2 ?_⟩
  · obtain ⟨q,b,d,e⟩ := omit_first_left
    exact fun a => no_strict_contact (h.improve q (.inl a) (.inr b) (.inr d) (.inr e))
  · obtain ⟨q,a,d,e⟩ := omit_first_right
    exact fun b => no_strict_contact (h.improve q (.inr a) (.inl b) (.inr d) (.inr e))
  · obtain ⟨q,a,b,e⟩ := omit_last_left
    exact fun d => no_strict_contact (h.improve q (.inr a) (.inr b) (.inl d) (.inr e))
  · obtain ⟨q,a,b,d⟩ := omit_last_right
    exact fun e => no_strict_contact (h.improve q (.inr a) (.inr b) (.inr d) (.inl e))

private theorem distinct_rates : ratio critical ≠ 1 := by linarith only [rate_window.1]

private theorem left_b_pos (h : Weak p critical 0) : 0 < (left p 1 0).b := by
  refine h.1.diagonal.2.lt_of_ne ?_
  intro hz
  have hd := h.1.det_nonneg
  have he := h.2.2.1.det_nonneg
  have hz' : 0 = (left p (ratio critical) 0).b := hz
  unfold Block.det at hd he
  rw [← hz, mul_zero, zero_sub, neg_nonneg] at hd
  rw [← hz', mul_zero, zero_sub, neg_nonneg] at he
  have heq := sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _))
  have heq' := sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))
  norm_num [left, Block.penalize] at heq heq'
  have hy : p.Y ≠ 0 := by linarith only [h.bounds.2.2.2.1]
  exact mul_ne_zero (sub_ne_zero.mpr distinct_rates) hy (by linarith only [heq,heq'])

private theorem right_a_pos (h : Weak p critical 0) : 0 < (right p 1 0).a := by
  refine h.2.1.diagonal.1.lt_of_ne ?_
  intro hz
  have hd := h.2.1.det_nonneg
  have he := h.2.2.2.det_nonneg
  have hz' : 0 = (right p (ratio critical) 0).a := hz
  unfold Block.det at hd he
  rw [← hz, zero_mul, zero_sub, neg_nonneg] at hd
  rw [← hz', zero_mul, zero_sub, neg_nonneg] at he
  have heq := sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _))
  have heq' := sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))
  norm_num [right, Block.penalize] at heq heq'
  have hx : p.X ≠ 0 := by linarith only [h.bounds.1]
  exact mul_ne_zero (sub_ne_zero.mpr distinct_rates) hx (by linarith only [heq,heq'])

/-- The principal-minor characterization of positive semidefinite rank one
for a symmetric two-by-two block. -/
def Block.RankOne (B : Block) : Prop := B.Weak ∧ B.det = 0 ∧ (0 < B.a ∨ 0 < B.b)

theorem critical_rank_one (h : Weak p critical 0) :
    (left p 1 0).RankOne ∧ (right p 1 0).RankOne ∧
    (left p (ratio critical) 0).RankOne ∧ (right p (ratio critical) 0).RankOne := by
  obtain ⟨a,b,d,e⟩ := critical_determinants h
  exact ⟨⟨h.1,a,.inr (left_b_pos h)⟩,⟨h.2.1,b,.inl (right_a_pos h)⟩,
    ⟨h.2.2.1,d,.inr (left_b_pos h)⟩,⟨h.2.2.2,e,.inl (right_a_pos h)⟩⟩

private theorem midpoint_weak (h : B.Weak) (k : C.Weak) :
    (B.blend C (1/2)).Weak := by
  intro u v
  rw [Block.eval_blend]
  linarith only [h u v,k u v]

private theorem midpoint_design (h : Weak p critical 0) (k : Weak q critical 0) :
    Weak (blend p q (1/2)) critical 0 := by
  simp only [Weak, left_blend, right_blend]
  exact ⟨midpoint_weak h.1 k.1,midpoint_weak h.2.1 k.2.1,
    midpoint_weak h.2.2.1 k.2.2.1,midpoint_weak h.2.2.2 k.2.2.2⟩

/-- The squared cross product of the second rows vanishes if the two
determinants and their midpoint determinant vanish. -/
private theorem common_kernel (h : B.det = 0) (k : C.det = 0)
    (m : (B.blend C (1/2)).det = 0) : B.d*C.b = C.d*B.b := by
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  calc
    _ = B.b*C.b*(4*(B.blend C (1/2)).det-B.det-C.det) -
        C.b^2*B.det - B.b^2*C.det := by unfold Block.det Block.blend; ring
    _ = 0 := by rw [h,k,m]; ring

private theorem same_a (h : B.det = 0) (k : C.det = 0)
    (hb : 0 < B.b) (hb' : B.b = C.b) (hd : B.d = C.d) : B.a = C.a := by
  unfold Block.det at h k
  rw [← hb', ← hd] at k
  exact mul_right_cancel₀ hb.ne' (by linarith only [h,k])

theorem critical_eq (h : Weak p critical 0) (k : Weak q critical 0) : p = q := by
  obtain ⟨h₁,_,h₂,_⟩ := critical_determinants h
  obtain ⟨k₁,_,k₂,_⟩ := critical_determinants k
  obtain ⟨m₁,_,m₂,_⟩ := critical_determinants (midpoint_design h k)
  rw [left_blend] at m₁ m₂
  have s₁ := common_kernel h₁ k₁ m₁
  have s₂ := common_kernel h₂ k₂ m₂
  have hy : p.Y = q.Y := by
    norm_num [left, Block.penalize] at s₁ s₂
    apply mul_left_cancel₀ (sub_ne_zero.mpr distinct_rates)
    linarith only [s₁,s₂]
  have hb : (left p 1 0).b = (left q 1 0).b := by simp [left,Block.penalize,hy]
  rw [← hb] at s₁
  have hd := mul_right_cancel₀ (left_b_pos h).ne' s₁
  have hl : p.L = q.L := by simpa [left,Block.penalize,hy] using hd
  have a₁ := same_a h₁ k₁ (left_b_pos h) hb hd
  have a₂ := same_a h₂ k₂ (left_b_pos h) hb (by simp [left,Block.penalize,hy,hl])
  norm_num [left,Block.penalize] at a₁ a₂
  have hz : p.Z = q.Z := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr distinct_rates)
    linarith only [a₁,a₂]
  have hx : p.X = q.X := by linarith only [a₁,hz]
  cases p
  cases q
  congr

/-- Exactly one normalized weak affine design attains the threshold. -/
theorem critical_unique : ∃! p, Weak p critical 0 := by
  obtain ⟨p,hp⟩ := critical_weak
  exact ⟨p,hp,fun _ hq => critical_eq hq hp⟩

end
end Mhd.HallContrast
