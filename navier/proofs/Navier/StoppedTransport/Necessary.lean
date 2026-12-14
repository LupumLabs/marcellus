import Navier.StoppedTransport.Model

/-! Necessity of the two dose bounds for arbitrary adaptive recovery plans.
The adversary chooses a first report shared by several openings. This fixes
one final test, even when the plan can use the full real-valued report. -/

namespace Navier.StoppedTransport

set_option autoImplicit false
noncomputable section

variable {s t l h m : ℝ} {w v i : Site} {a : Last} {p : Plan}

private theorem sites (i : Site) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private theorem nonnegCost (us : s ≤ request) (hm : 0 ≤ m) :
    0 ≤ cost s w i m := by
  have pos : 0 ≤ level s w i := by
    unfold request at us
    unfold level
    split_ifs <;> linarith
  unfold cost
  exact mul_nonneg (by split <;> norm_num) (mul_nonneg hm pos)

/-- A probe of any still possible hot site spends five times the removed amount. -/
private theorem hotCap (hs : 0 ≤ s) (um : m ≤ 1)
    (pay : cost s w w m < budget s w) : m < 7/100 := by
  have prod := mul_le_mul_of_nonneg_right um hs
  fin_cases w <;>
    simp (config := {decide := true}) [cost, level, budget] at pay <;> linarith

private theorem firstBill (lh : l ≤ h) (hi : h ≤ request) (win : Works p l h)
    (w : Site) : cost h w p.i p.m < budget h w := by
  have ok := win.2.2 h lh le_rfl w (p.m * level h w p.i)
    (by unfold fits err; constructor <;> linarith)
  exact lt_of_le_of_lt (le_add_of_nonneg_right (nonnegCost hi ok.1)) ok.2.2.1

private theorem lastBill (us : s ≤ request) (hm : 0 ≤ m) (ok : a.Wins s w i m) :
    cost s w a.j a.n < budget s w :=
  lt_of_le_of_lt (le_add_of_nonneg_left (nonnegCost us hm)) ok.2.2.1

private theorem lastCap (hs : 0 ≤ s) (us : s ≤ request) (hm : 0 ≤ m)
    (ok : a.Wins s w i m) (hw : a.j = w) : a.n < 7/100 := by
  have pay := lastBill us hm ok
  rw [hw] at pay
  have cap := ok.2.1
  exact hotCap hs (by split at cap <;> linarith) pay

/-- A common final reading would force the same decision for both openings. -/
private theorem gap (aw : a.Wins s w i m) (av : a.Wins t v i m) (ne : w ≠ v)
    (ord : level t v a.j ≤ level s w a.j) :
    2 * err < a.n * (level s w a.j - level t v a.j) := by
  by_contra! small
  have dist := mul_le_mul_of_nonneg_left ord aw.1
  let z := a.n * level s w a.j - err
  have fw : fits s w a.j a.n z := by
    unfold fits z err
    constructor <;> linarith
  have fv : fits t v a.j a.n z := by
    unfold fits z
    constructor <;> linarith
  exact ne ((aw.2.2.2 z fw).symm.trans (av.2.2.2 z fv))

private theorem closePair (aw : a.Wins s w i m) (av : a.Wins t v i m) (ne : w ≠ v)
    (cap : a.n < 7/100) (ord : level t v a.j ≤ level s w a.j)
    (small : level s w a.j - level t v a.j ≤ 1) : False := by
  have sep := gap aw av ne ord
  unfold err at sep
  linarith only [sep, cap, mul_le_mul_of_nonneg_left small aw.1]

/-- At the high withdrawal, no last test can resolve A, C and D.
Testing B is too expensive for A. The other sites leave a close pair. -/
private theorem noACD (lo : 47/1000 ≤ h) (hi : h ≤ request) (hm : 0 ≤ m)
    (aa : a.Wins h 0 i m) (ac : a.Wins h 2 i m) (ad : a.Wins h 3 i m) : False := by
  have hh : 0 ≤ h := by linarith
  have uh : h ≤ 5/102 := hi
  rcases sites a.j with j0 | j1 | j2 | j3
  · apply closePair aa ad (by decide) (lastCap hh hi hm aa j0)
    all_goals simp (config := {decide := true}) [j0, level]
    all_goals linarith
  · have sep := gap ad ac (by decide)
      (by simp (config := {decide := true}) [j1, level]; linarith)
    have pay := lastBill hi hm aa
    simp (config := {decide := true}) [j1, level, budget, cost, err] at sep pay
    linarith
  · apply closePair aa ad (by decide) (lastCap hh hi hm ac j2)
    all_goals simp (config := {decide := true}) [j2, level]
    all_goals linarith
  · apply closePair ad ac (by decide) (lastCap hh hi hm ad j3)
    all_goals simp (config := {decide := true}) [j3, level]
    all_goals linarith

/-- The alternative final test C costs A more than its remaining budget. -/
private theorem noABD (lo : 47/1000 ≤ h) (hi : h ≤ request) (hm : 0 ≤ m)
    (aa : a.Wins h 0 i m) (ab : a.Wins h 1 i m) (ad : a.Wins h 3 i m) : False := by
  have hh : 0 ≤ h := by linarith
  have uh : h ≤ 5/102 := hi
  rcases sites a.j with j0 | j1 | j2 | j3
  · apply closePair aa ad (by decide) (lastCap hh hi hm aa j0)
    all_goals simp (config := {decide := true}) [j0, level]
    all_goals linarith
  · apply closePair ab aa (by decide) (lastCap hh hi hm ab j1)
    all_goals simp (config := {decide := true}) [j1, level]
    all_goals linarith
  · have sep := gap aa ad (by decide)
      (by simp (config := {decide := true}) [j2, level]; linarith)
    have pay := lastBill hi hm aa
    simp (config := {decide := true}) [j2, level, budget, cost, err] at sep pay
    linarith
  · apply closePair ab aa (by decide) (lastCap hh hi hm ad j3)
    all_goals simp (config := {decide := true}) [j3, level]
    all_goals linarith

private theorem onlyD (lo : 47/1000 ≤ h) (hi : h ≤ request) (hm : 0 ≤ m)
    (aa : a.Wins h 0 i m) (ab : a.Wins h 1 i m) (ac : a.Wins h 2 i m) : a.j = 3 := by
  have hh : 0 ≤ h := by linarith
  have uh : h ≤ 5/102 := hi
  rcases sites a.j with j0 | j1 | j2 | j3
  · exfalso
    apply closePair ac ab (by decide) (lastCap hh hi hm aa j0)
    all_goals simp (config := {decide := true}) [j0, level]
    all_goals linarith
  · exfalso
    apply closePair ab aa (by decide) (lastCap hh hi hm ab j1)
    all_goals simp (config := {decide := true}) [j1, level]
    all_goals linarith
  · exfalso
    apply closePair ac ab (by decide) (lastCap hh hi hm ac j2)
    all_goals simp (config := {decide := true}) [j2, level]
    all_goals linarith
  · exact j3

/-- Once D has already been probed, B at the low endpoint can no longer
share a report with C and D at the high endpoint. Probing A to distinguish
B from C would cost D too much, even before the physical dose cap. -/
private theorem noBCD (hl : 0 ≤ l) (lh : l ≤ h) (hi : h ≤ request)
    (low : 4/100 < m) (ab : a.Wins l 1 3 m) (ac : a.Wins h 2 3 m)
    (ad : a.Wins h 3 3 m) : False := by
  have hh := hl.trans lh
  have uh : h ≤ 5/102 := hi
  have hm : 0 ≤ m := by linarith
  rcases sites a.j with j0 | j1 | j2 | j3
  · have sep := gap ac ab (by decide)
      (by simp (config := {decide := true}) [j0, level]; linarith)
    have pay := ad.2.2.1
    simp (config := {decide := true}) [j0, level, budget, cost, err] at sep pay
    have nn := ab.1
    have hn := mul_nonneg hh nn
    have ln := mul_le_mul_of_nonneg_right lh nn
    have un := mul_le_mul_of_nonneg_right uh nn
    have um := mul_le_mul_of_nonneg_right uh hm
    linarith
  · apply closePair ad ac (by decide) (lastCap hl (lh.trans hi) hm ab j1)
    all_goals simp (config := {decide := true}) [j1, level]
    all_goals linarith
  · apply closePair ac ab (by decide) (lastCap hh hi hm ac j2)
    all_goals simp (config := {decide := true}) [j2, level]
    all_goals linarith
  · apply closePair ad ac (by decide) (lastCap hh hi hm ad j3)
    all_goals simp (config := {decide := true}) [j3, level]
    all_goals linarith

/-- Eliminate the other three first sites by giving the plan a single
report that fits one of the two impossible triples. -/
private theorem firstD (hl : 0 ≤ l) (lh : l ≤ h) (lo : 47/1000 ≤ h)
    (hi : h ≤ request) (win : Works p l h) : p.i = 3 ∧ 4/100 < p.m := by
  have hm := win.1
  have hh := hl.trans lh
  have cap := hotCap hh win.2.1 (firstBill lh hi win p.i)
  have up : h ≤ 5/102 := hi
  have prod := mul_le_mul_of_nonneg_right up hm
  have hp := mul_nonneg hh hm
  have atH := win.2.2 h lh le_rfl
  rcases sites p.i with i0 | i1 | i2 | i3
  · have pay := firstBill lh hi win 0
    simp (config := {decide := true}) [i0, level, budget, cost] at pay
    have small : p.m < 3/100 := by linarith
    exfalso
    let y := p.m * level h 0 0 - err
    apply noACD lo hi hm (atH 0 y ?_) (atH 2 y ?_) (atH 3 y ?_)
    all_goals simp (config := {decide := true}) [fits, y, i0, level, err]
    all_goals try constructor
    all_goals linarith
  · exfalso
    let y := p.m * level h 0 1 - err
    apply noACD lo hi hm (atH 0 y ?_) (atH 2 y ?_) (atH 3 y ?_)
    all_goals simp (config := {decide := true}) [fits, y, i1, level, err]
    all_goals try constructor
    all_goals linarith
  · exfalso
    let y := p.m * level h 1 2 - err
    apply noABD lo hi hm (atH 0 y ?_) (atH 1 y ?_) (atH 3 y ?_)
    all_goals simp (config := {decide := true}) [fits, y, i2, level, err]
    all_goals try constructor
    all_goals linarith
  · refine ⟨i3, ?_⟩
    by_contra! small
    let y := p.m * level h 3 3 - err
    apply noACD lo hi hm (atH 0 y ?_) (atH 2 y ?_) (atH 3 y ?_)
    all_goals simp (config := {decide := true}) [fits, y, i3, level, err]
    all_goals try constructor
    all_goals linarith

private theorem firstBound (hl : 0 ≤ l) (lh : l ≤ h) (hi : h ≤ request)
    (win : Works p l h) (i3 : p.i = 3) (low : 4/100 < p.m) :
    firstMin l h < p.m := by
  have hm := win.1
  have up : h ≤ 5/102 := hi
  have prod := mul_le_mul_of_nonneg_right up hm
  have lp := mul_nonneg hl hm
  have hp := mul_le_mul_of_nonneg_right lh hm
  have atS := win.2.2
  rw [i3] at atS
  rw [firstMin, div_lt_iff₀ (by linarith)]
  by_contra! small
  unfold err at small
  let y := p.m * level h 3 3 - err
  apply noBCD hl lh hi low (atS l le_rfl lh 1 y ?_)
    (atS h lh le_rfl 2 y ?_) (atS h lh le_rfl 3 y ?_)
  all_goals simp (config := {decide := true}) [fits, y, level, err]
  all_goals try constructor
  all_goals linarith

/-- For one common first report, A at the low endpoint and B at the
high endpoint impose the separation bound. A at the high endpoint
imposes the budget bound on the very same effective repeat. -/
private theorem repeatBound (hl : 0 ≤ l) (lo : 47/1000 ≤ h)
    (hi : h ≤ request) (hm : 0 ≤ m) (aa : a.Wins h 0 3 m) (ab : a.Wins h 1 3 m)
    (ac : a.Wins h 2 3 m) (al : a.Wins l 0 3 m) :
    repeatMin l h < a.n ∧ m + a.n < totalMax h := by
  have up : h ≤ 5/102 := hi
  have j3 := onlyD lo hi hm aa ab ac
  have sep := gap ab al (by decide)
    (by simp (config := {decide := true}) [j3, level]; linarith)
  have pay := aa.2.2.1
  simp (config := {decide := true}) [j3, level, cost, budget] at sep pay
  rw [repeatMin, totalMax, div_lt_iff₀ (by linarith), lt_div_iff₀ (by linarith)]
  constructor <;> linarith

/-- Every adaptive two-draw recovery plan must afford both strict separation
bounds. The first dose must probe D, and in one shared continuation the
second probe must return to D. No regularity of either decision rule is used. -/
theorem necessary {l h : ℝ} {p : Plan} (hl : 0 ≤ l) (lh : l ≤ h)
    (lo : 47/1000 ≤ h) (hi : h ≤ request) (win : Works p l h) : Feasible l h := by
  obtain ⟨i3, low⟩ := firstD hl lh lo hi win
  have first := firstBound hl lh hi win i3 low
  have hm := win.1
  have up : h ≤ 5/102 := hi
  have cap := hotCap (hl.trans lh) win.2.1 (firstBill lh hi win p.i)
  have prod := mul_le_mul_of_nonneg_right up hm
  have lp := mul_nonneg hl hm
  have hp := mul_le_mul_of_nonneg_right lh hm
  have atS := win.2.2
  rw [i3] at atS
  let y := p.m * level h 2 3 - err
  have both : repeatMin l h < (p.next y).n ∧ p.m + (p.next y).n < totalMax h := by
    apply repeatBound hl lo hi hm (atS h lh le_rfl 0 y ?_)
      (atS h lh le_rfl 1 y ?_) (atS h lh le_rfl 2 y ?_) (atS l le_rfl lh 0 y ?_)
    all_goals simp (config := {decide := true}) [fits, y, level, err]
    all_goals try constructor
    all_goals linarith
  exact (add_lt_add first both.1).trans both.2

end
end Navier.StoppedTransport

/-- info: 'Navier.StoppedTransport.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.StoppedTransport.necessary
