import Navier.StoppedTransport.Model

/-! A recovery policy using only the withdrawal interval and the two successful readings. -/

namespace Navier.StoppedTransport

set_option autoImplicit false
noncomputable section

/-- Midpoint of the highest center for `u` and the lowest center for `v`, both at D. -/
def strategy.cut (l h d : ℝ) (u v : Site) : ℝ :=
  (d * level l u 3 + d * level h v 3) / 2

/-- A second draw at D with effective dose `n` measures the three lower openings. -/
def strategy.repeatD (l h n : ℝ) : Last :=
  ⟨3, n, fun z =>
    if z ≤ strategy.cut l h n 0 1 then 0
    else if z ≤ strategy.cut l h n 1 2 then 1 else 2⟩

def strategy.testC : Last :=
  ⟨2, 45/1000, fun z => if z ≤ 120/1000 then 3 else 2⟩

/-- The first D cut separates A and B from D. Either branch handles C. -/
def strategy (l h q n : ℝ) : Plan :=
  ⟨3, q, fun y =>
    if y ≤ strategy.cut l h q 1 3 then strategy.repeatD l h n else strategy.testC⟩

variable {l h q n s y : ℝ} {w : Site}

private theorem below_cut {d : ℝ} {u v : Site} (hd : 0 ≤ d)
    (gap : 2 * err < d * (level h v 3 - level l u 3))
    (hy : fits s w 3 d y) (bound : level s w 3 ≤ level l u 3) :
    y ≤ strategy.cut l h d u v := by
  unfold strategy.cut
  linarith only [gap, hy.2, mul_le_mul_of_nonneg_left bound hd]

private theorem above_cut {d : ℝ} {u v : Site} (hd : 0 ≤ d)
    (gap : 2 * err < d * (level h v 3 - level l u 3))
    (hy : fits s w 3 d y) (bound : level h v 3 ≤ level s w 3) :
    strategy.cut l h d u v < y := by
  unfold strategy.cut
  linarith only [gap, hy.1, mul_le_mul_of_nonneg_left bound hd]

private theorem repeatD_correct (ls : l ≤ s) (sh : s ≤ h) (hi : h ≤ request)
    (hn : 0 ≤ n) (ab : 2 * err < n * (level h 1 3 - level l 0 3))
    (bc : 2 * err < n * (level h 2 3 - level l 1 3))
    (hw : w = 0 ∨ w = 1 ∨ w = 2) (hy : fits s w 3 n y) :
    (strategy.repeatD l h n).choose y = w := by
  unfold request at hi
  dsimp only [strategy.repeatD]
  rcases hw with rfl | rfl | rfl
  · rw [if_pos (below_cut hn ab hy (by simp +decide [level]; linarith))]
  · rw [if_neg (above_cut hn ab hy (by simp +decide [level]; linarith)).not_ge,
      if_pos (below_cut hn bc hy (by simp +decide [level]; linarith))]
  · rw [if_neg (above_cut hn ab hy (by simp +decide [level]; linarith)).not_ge,
      if_neg (above_cut hn bc hy (by simp +decide [level]; linarith)).not_ge]

/-- For A the strict budget margin is smallest at the largest permitted withdrawal. -/
private theorem repeatD_affordable (hs : 0 ≤ s) (sh : s ≤ h) (hi : h ≤ request)
    (hd : 0 ≤ q+n) (cap : q+n ≤ 36/100) (tot : q+n < totalMax h)
    (hw : w = 0 ∨ w = 1 ∨ w = 2) :
    cost s w 3 q + cost s w 3 n < budget s w := by
  unfold request at hi
  rcases hw with rfl | rfl | rfl <;> simp +decide [cost, level, budget]
  · unfold totalMax at tot
    have worst := (lt_div_iff₀ (by linarith : 0 < 3/2 - 2*h/3)).mp tot
    linarith only [worst, sh, mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr sh)]
  · linarith only [cap, hs, sh, hi, mul_nonneg hd hs]
  · linarith only [cap, hs, sh, hi, mul_nonneg hd hs]

theorem testC_wins (hs : 0 ≤ s) (si : s ≤ request) (hq : 0 ≤ q)
    (qhi : q ≤ 1/20) (hw : w = 2 ∨ w = 3) :
    strategy.testC.Wins s w 3 q := by
  unfold request at si
  refine ⟨by norm_num [strategy.testC], by simp +decide [strategy.testC]; norm_num, ?_, ?_⟩
  · rcases hw with rfl | rfl <;> simp +decide [strategy.testC, cost, level, budget] <;>
      linarith only [qhi, si, mul_nonneg hq hs]
  · intro z hz
    rcases hw with rfl | rfl <;> simp +decide [strategy.testC, fits, level, err] at hz ⊢ <;>
      linarith

private theorem first_denom_pos (hl : 0 ≤ l) (hi : h ≤ request) : 0 < 2-h/2+l/6 := by
  unfold request at hi
  linarith

private theorem repeat_denom_pos (hl : 0 ≤ l) (hi : h ≤ request) :
    0 < 1/3+2*l/3-h/6 := by
  unfold request at hi
  linarith

/-- The two lower margins enforce the midpoint separations. The upper bounds ensure
both continuations are affordable, including the strict A budget at `h`. -/
theorem strategy_works (hl : 0 ≤ l) (lh : l ≤ h) (hi : h ≤ request)
    (qlo : firstMin l h < q) (qhi : q ≤ 1/20)
    (nlo : repeatMin l h < n) (nhi : n ≤ 31/100) (tot : q+n < totalMax h) :
    Works (strategy l h q n) l h := by
  have first := first_denom_pos hl hi
  have second := repeat_denom_pos hl hi
  have hq : 0 ≤ q := (div_nonneg (by norm_num [err] : 0 ≤ 2*err) first.le).trans qlo.le
  have hn : 0 ≤ n := (div_nonneg (by norm_num [err] : 0 ≤ 2*err) second.le).trans nlo.le
  have bd : 2 * err < q * (level h 3 3 - level l 1 3) := by
    simp +decide [level]
    linarith only [(div_lt_iff₀ first).mp qlo]
  have ab : 2 * err < n * (level h 1 3 - level l 0 3) := by
    simp +decide [level]
    linarith only [(div_lt_iff₀ second).mp nlo]
  have bc : 2 * err < n * (level h 2 3 - level l 1 3) := by
    refine ab.trans_le (mul_le_mul_of_nonneg_left ?_ hn)
    simp +decide [level]
    unfold request at hi
    linarith only [lh, hi]
  refine ⟨hq, show q ≤ 1 by linarith only [qhi], ?_⟩
  intro s ls sh w y hy
  change fits s w 3 q y at hy
  dsimp only [strategy]
  split
  next low =>
    have hw : w = 0 ∨ w = 1 ∨ w = 2 := by
      fin_cases w <;> simp +decide
      exact (above_cut hq bd hy (by simp +decide [level]; linarith)).not_ge low
    have cap : q+n ≤ 36/100 := by linarith only [qhi, nhi]
    refine ⟨hn, ?_, repeatD_affordable (hl.trans ls) sh hi (add_nonneg hq hn) cap tot hw,
      fun _ hz => repeatD_correct ls sh hi hn ab bc hw hz⟩
    simp [strategy.repeatD]
    linarith only [cap]
  next high =>
    apply testC_wins (hl.trans ls) (sh.trans hi) hq qhi
    fin_cases w <;> simp +decide
    · exact high (below_cut hq bd hy (by simp +decide [level]; linarith))
    · exact high (below_cut hq bd hy (by simp +decide [level]; linarith))

/-- Strict feasibility leaves room to choose each dose above its separation
threshold and below its cap, with room left in the combined budget. -/
theorem sufficient (hl : 0 ≤ l) (lh : l ≤ h) (hi : h ≤ request) (ok : Feasible l h) :
    ∃ p, Works p l h := by
  have first : firstMin l h < 1/20 := by
    apply (div_lt_iff₀ (first_denom_pos hl hi)).mpr
    unfold err
    unfold request at hi
    linarith
  have second : repeatMin l h < 31/100 := by
    apply (div_lt_iff₀ (repeat_denom_pos hl hi)).mpr
    unfold err
    unfold request at hi
    linarith
  unfold Feasible at ok
  obtain ⟨q, qlo, qhi⟩ := exists_between (lt_min first (lt_sub_iff_add_lt.mpr ok))
  obtain ⟨qcap, room⟩ := lt_min_iff.mp qhi
  obtain ⟨n, nlo, nhi⟩ := exists_between
    (lt_min second (show repeatMin l h < totalMax h - q by linarith only [room]))
  obtain ⟨ncap, tot⟩ := lt_min_iff.mp nhi
  exact ⟨strategy l h q n, strategy_works hl lh hi qlo qcap.le nlo ncap.le
    (by linarith only [tot])⟩

end
end Navier.StoppedTransport

/-- info: 'Navier.StoppedTransport.strategy_works' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.StoppedTransport.strategy_works

/-- info: 'Navier.StoppedTransport.sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.StoppedTransport.sufficient
