import Mhd.Frontiers.RankOneKypReplayBounds
import Mhd.Frontiers.RankOneKypCapped

/-! Each accepted packed subtree excludes the same real candidate on both closed children. -/

namespace Mhd.RankOneKypReplay

open RankOneKypSparseLift RankOneKypCostSaturation RankOneKypThreshold
open RankOneKypLowerCertificates RankOneKypTailBounds

open RankOneKypCapped (gamma factor factor_pos weight weight_eq Bounded topSum bottomSum both)

structure Candidate (cap : Nat) (s : ScaledStorage) (a b ρ : ℝ) : Prop where
  bounds : CapBox s a b ρ
  math : RankOneKypCapped.Candidate cap s a b ρ

structure Inside (c : Box) (s : ScaledStorage) (a b ρ : ℝ) : Prop where
  left : c.a.Holds (10000 * a)
  right : c.b.Holds (10000 * b)
  ratio : c.r.Holds (10000 * ρ)
  x : c.x.Holds (10000 * s.X)
  z : c.z.Holds (10000 * s.Z)
  v : c.v.Holds (5000 + 10000 * s.V)
  t : c.t.Holds (5000 + 10000 * s.T)

variable {cap : Nat} {s : ScaledStorage} {a b ρ : ℝ} {c : Box}

open RankOneKypFiniteSearch in
theorem Candidate.inside (hp : Candidate cap s a b ρ) : Inside root s a b ρ := by
  obtain ⟨ha, hb, hr, hx, hz, hv, ht⟩ := hp.bounds
  have hu : ρ ≤ 7 / 5 := hr.2.trans (by norm_num [ratioCap, frequencyCap])
  constructor <;> norm_num [root, Span.Holds] <;> constructor
  all_goals linarith only [ha.1, ha.2, hb.1, hb.2, hr.1, hu, hx.1, hx.2,
    hz.1, hz.2, hv.1, hv.2, ht.1, ht.2]

private theorem Inside.w (hi : Inside c s a b ρ) : c.w.Holds (10000 * s.V) := by
  unfold Box.w
  convert difference hi.v (point 5000) using 1
  norm_num

private theorem Inside.y (hi : Inside c s a b ρ) (hp : Candidate cap s a b ρ) :
    c.y.Holds (-(10000 * s.T)) := by
  unfold Box.y
  convert (point 5000).sub hi.t using 1
  norm_num
  linarith only [hp.bounds.t.2]

open RankOneKypFiniteSearch in
private theorem Inside.g (hi : Inside c s a b ρ) (hp : Candidate cap s a b ρ) :
    c.g.Holds (weight cap ρ) := by
  have hu : ρ ≤ 7 / 5 := hp.bounds.ratio.2.trans (by norm_num [ratioCap, frequencyCap])
  rw [weight_eq hp.math.pos]
  unfold Box.g
  convert (hi.ratio.mul ((point 70000).sub (hi.ratio.scale 5))).scale 3 using 1
  norm_num
  rw [max_eq_left (by linarith only [hu])]
  ring

variable {r : ℝ} {i : Span}

private theorem coupled_false (hi : Inside c s a b ρ) (hp : Candidate cap s a b ρ)
    (hr : i.Holds (10000 * r)) {m : Block} (hm : Bounded m s r (gamma cap ρ))
    {x y z : Signed}
    (hx : x.Holds (factor cap * (m.d₁ - gamma cap ρ * m.u ^ 2)))
    (hy : y.Holds (factor cap * (m.d₂ - gamma cap ρ * m.v ^ 2)))
    (hz : z.Holds (factor cap * (m.off - gamma cap ρ * m.u * m.v))) :
    coupled cap c i x y z = false := by
  have rz := (hr.mul hi.z).scale (10000000 * cap)
  have hf := (factor_pos hp.math.pos).le
  unfold coupled
  refine minor_false hx hy hz ?_ ?_ (hm.scaled hp.math.pos)
    (mul_le_mul_of_nonneg_left hm.top hf) (mul_le_mul_of_nonneg_left hm.bottom hf)
  · convert difference rz ((point (500000000000000 * cap)).add
      ((hi.g hp).mul (hi.z.sq.add hi.w.sq))) using 1
    norm_num [topSum, factor, weight]
    ring
  · convert difference (point (700000000000000 * cap))
      (rz.add (((hi.g hp).mul (hi.y hp).sq).scale 2)) using 1
    norm_num [bottomSum, factor, weight]
    ring

private theorem false14 (hi : Inside c s a b ρ) (hp : Candidate cap s a b ρ)
    (hr : i.Holds (10000 * r)) (ht : s.tests a b r (gamma cap ρ)) : check14 cap c i = false := by
  have g := hi.g hp
  have y := hi.y hp
  have d := (difference (hi.z.scale 10000) (hi.left.mul hi.x)).mul (hr.scale (1000 * cap))
  have e := (difference (hi.right.mul hi.z) (y.scale 10000)).sub (hi.w.mul hi.left)
  unfold check14
  refine coupled_false hi hp hr (both ht).1 ?_ ?_ ?_
  · convert d.sub (((point (250000000000000 * cap)).add (g.mul hi.z.sq)).lift) using 1
    norm_num [factor, weight, ScaledStorage.block14]
    ring
  · convert difference (point (350000000000000 * cap))
      ((((hi.right.mul y).mul hr).scale (1000 * cap)).add (g.mul y.sq)) using 1
    norm_num [factor, weight, ScaledStorage.block14]
    ring
  · convert (e.mul (hr.scale (500 * cap))).add (g.mul (hi.z.mul y)).lift using 1
    norm_num [factor, weight, ScaledStorage.block14]
    ring

private theorem false23 (hi : Inside c s a b ρ) (hp : Candidate cap s a b ρ)
    (hr : i.Holds (10000 * r)) (ht : s.tests a b r (gamma cap ρ)) : check23 cap c i = false := by
  have g := hi.g hp
  have y := hi.y hp
  have d := (difference (hi.z.scale 10000) (hi.right.mul y)).mul (hr.scale (1000 * cap))
  have e := (difference (hi.left.mul hi.z) (hi.x.scale 10000)).sub (hi.w.mul hi.right)
  unfold check23
  refine coupled_false hi hp hr (both ht).2 ?_ ?_ ?_
  · convert difference (((hi.left.mul hi.x).mul hr).scale (1000 * cap))
      ((point (250000000000000 * cap)).add (g.mul hi.w.sq)) using 1
    norm_num [factor, weight, ScaledStorage.block23]
    ring
  · convert (difference (point (350000000000000 * cap)) (g.mul y.sq)).sub d using 1
    norm_num [factor, weight, ScaledStorage.block23]
    ring
  · convert (e.mul (hr.scale (500 * cap))).add (hi.w.mul (g.mul y)) using 1
    norm_num [factor, weight, ScaledStorage.block23]
    ring

private theorem budget_false (hi : Inside c s a b ρ) (hp : Candidate cap s a b ρ) :
    budget cap c = false := by
  have yz := hi.ratio.mul (hi.z.sq.add hi.w.sq)
  have h := ((hi.ratio.mul (yz.add ((hi.y hp).sq.scale 20000))).scale 3).1
  norm_num at h
  unfold budget
  apply decide_eq_false
  apply not_lt.mpr
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [h, hp.math.cost]

private theorem leaf_false (hi : Inside c s a b ρ) (hp : Candidate cap s a b ρ) (d : Nat) :
    leaf cap c d = false := by
  have h : (pt 10000).Holds (10000 * (1 : ℝ)) := by norm_num [pt, Span.Holds]
  unfold leaf
  split
  · exact false14 hi hp h hp.math.tests.1
  · exact false23 hi hp h hp.math.tests.1
  · exact false14 hi hp hi.ratio hp.math.tests.2
  · exact false23 hi hp hi.ratio hp.math.tests.2
  · exact budget_false hi hp
  · rfl

private theorem halves {x : ℝ} (hx : i.Holds x) :
    (i.half false).Holds x ∨ (i.half true).Holds x := by
  rcases le_total x (((i.lo + i.hi) / 2 : Nat) : ℝ) with hl | hh
  · exact .inl ⟨hx.1, hl⟩
  · exact .inr ⟨hh, hx.2⟩

private theorem children (hi : Inside c s a b ρ) (d : Nat) :
    Inside (child c d false) s a b ρ ∨ Inside (child c d true) s a b ρ := by
  unfold child
  split
  · exact (halves hi.left).imp (fun h => {hi with left := h}) (fun h => {hi with left := h})
  · exact (halves hi.right).imp (fun h => {hi with right := h}) (fun h => {hi with right := h})
  · exact (halves hi.ratio).imp (fun h => {hi with ratio := h}) (fun h => {hi with ratio := h})
  · exact (halves hi.x).imp (fun h => {hi with x := h}) (fun h => {hi with x := h})
  · exact (halves hi.z).imp (fun h => {hi with z := h}) (fun h => {hi with z := h})
  · exact (halves hi.v).imp (fun h => {hi with v := h}) (fun h => {hi with v := h})
  · exact (halves hi.t).imp (fun h => {hi with t := h}) (fun h => {hi with t := h})

private theorem replay_zero (hp : Candidate cap s a b ρ) (hi : Inside c s a b ρ)
    (fuel n : Nat) : replay cap fuel c n = 0 := by
  induction fuel generalizing c n with
  | zero => rfl
  | succ fuel ih =>
    rw [replay]
    dsimp only
    split
    · rcases children hi (n % 16) with hl | hh
      · rw [ih hl, if_pos rfl]
      · split
        · rfl
        · exact ih hh _
    · simp only [leaf_false hi hp, Bool.false_eq_true, if_false]

theorem Covered.excludes (h : Covered cap c) (hi : Inside c s a b ρ) : ¬ Candidate cap s a b ρ := by
  intro hp
  induction h with
  | chunk word checked =>
    rw [replay_zero hp hi] at checked
    contradiction
  | split axis _ _ low high => exact (children hi axis).elim low high

end Mhd.RankOneKypReplay
