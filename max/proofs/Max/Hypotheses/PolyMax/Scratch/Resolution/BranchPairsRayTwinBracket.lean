import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinLimit

/-! # Two disjoint pairs of radial brackets

For h positive and small, each of the windows centred at h and
at 1 contains two distinct hits. Both windows lie strictly below
the negative-eigenvalue pole, whose cube is 2+2h³.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinBracket

open BranchPairsRayTwinCurve Set Filter Topology

set_option autoImplicit false
noncomputable section


variable {h r : ℝ}

def window (h : ℝ) (i : Bool) := if i then h else 1

theorem pos (hp : 0 < h) (i : Bool) : 0 < window h i := by
  cases i <;> simp [window,hp]

theorem scale (hp : 0 < h) (r : ℝ) : bump h (h*r) = bump 1 r := by
  unfold bump
  rw [mul_pow,show 2*h^3+h^3*r^3 = h^3*(2*1^3+r^3) by ring,
    show h^2*(h*r) = h^3*(1^2*r) by ring,mul_div_mul_left _ _ (by positivity : h^3 ≠ 0)]

theorem limit (rp : 0 < r) (i : Bool) :
    Tendsto (fun h => score h (window h i*r)) (𝓝[>] 0) (𝓝 (9*bump 1 r)) := by
  cases i
  · have ct : ContinuousAt (fun h => score h r) 0 := by
      unfold score bump
      fun_prop (disch := norm_num; positivity)
    have eq : score 0 r = 9*bump 1 r := by norm_num [score,bump]
    simpa [window,← eq] using (ct.continuousWithinAt (s := Ioi 0)).tendsto
  have ct : ContinuousAt (fun h => (3+h)^2*(bump 1 r + bump 1 (h*r))) 0 := by
    unfold bump
    fun_prop (disch := norm_num)
  have lim : Tendsto (fun h => (3+h)^2*(bump 1 r + bump 1 (h*r))) (𝓝[>] 0)
      (𝓝 (9*bump 1 r)) := by
    simpa [bump,show (3:ℝ)^2 = 9 by norm_num] using (ct.continuousWithinAt (s := Ioi 0)).tendsto
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hp
  simp [score,window,scale (show 0 < h from hp)]

theorem above (hp : 0 < h) (i : Bool) : 1 < score h (window h i) := by
  have s : (9:ℝ) < (3+h)^2 := by nlinarith
  have lo : 1/9 ≤ bump h (window h i) + bump 1 (window h i) := by
    have nn (y r) : 0 ≤ bump y r := sq_nonneg _
    have e : bump 1 1 = 1/9 := by norm_num [bump]
    cases i
    · simpa [window,e] using (le_add_of_nonneg_left (nn h 1) : bump 1 1 ≤ _ + bump 1 1)
    have eq := scale hp 1
    rw [mul_one] at eq
    simpa [window,eq,e] using (le_add_of_nonneg_right (nn 1 h) : bump h h ≤ _ + _)
  unfold score
  nlinarith only [s,lo,mul_le_mul_of_nonneg_left lo (sq_nonneg (3+h))]

structure Pass (h : ℝ) : Prop where
  hp : 0 < h
  hs : h < 1/2
  low : ∀ i, score h (window h i*(3/4)) < 1
  high : ∀ i, score h (window h i*(5/4)) < 1

theorem passes : ∀ᶠ h : ℝ in 𝓝[>] 0, Pass h := by
  have a (r) (rp : 0 < r) (small : 9*bump 1 r < 1) :
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, score h (window h i*r) < 1 :=
    eventually_all.mpr fun i => (limit rp i).eventually (gt_mem_nhds small)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    a (3/4) (by norm_num) (by norm_num [bump]),
    a (5/4) (by norm_num) (by norm_num [bump])] with h hp hs lo hi
  exact ⟨hp,hs,lo,hi⟩

theorem find (ok : Pass h) (i : Bool) :
    ∃ x y : ℝ, window h i*(3/4) < x ∧ x < window h i ∧
      window h i < y ∧ y < window h i*(5/4) ∧ level h x ∧ level h y := by
  let w := window h i
  have wp := pos ok.hp i
  have ct : ContinuousOn (score h) (Ioi 0) := fun _ ht =>
    (slope ok.hp ht).continuousAt.continuousWithinAt
  have hi := above ok.hp i
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc (show w*(3/4) ≤ w by unfold w; linarith)
    (ct.mono (fun _ hz => (show 0 < w * (3/4) by unfold w; positivity).trans_le hz.1))
    (show (1:ℝ) ∈ Icc _ _ from ⟨(ok.low i).le,hi.le⟩)
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc' (show w ≤ w*(5/4) by unfold w; linarith)
    (ct.mono (fun _ hz => wp.trans_le hz.1))
    (show (1:ℝ) ∈ Icc _ _ from ⟨(ok.high i).le,hi.le⟩)
  change 0 < w at wp
  refine ⟨x,y,lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_,lt_of_le_of_ne hy.1 ?_,
    lt_of_le_of_ne hy.2 ?_,⟨(by linarith [hx.1]),eq⟩,⟨wp.trans_le hy.1,ey⟩⟩
  · intro e
    rw [← e] at eq
    exact (ok.low i).ne eq
  · intro e
    rw [e] at eq
    exact hi.ne' eq
  · intro e
    rw [← e] at ey
    exact hi.ne' ey
  intro e
  rw [e] at ey
  exact (ok.high i).ne ey

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayTwinBracket
