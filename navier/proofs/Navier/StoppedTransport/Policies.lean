import Navier.StoppedTransport.Overlap

/-! Exact limits for the original cuts, and a wider rational witness. -/

namespace Navier.StoppedTransport

set_option autoImplicit false
noncomputable section

private def lastD (n x y : ℝ) : Last :=
  ⟨3, n, fun z => if z ≤ x then 0 else if z ≤ y then 1 else 2⟩

/-- Atlantic's stopped first-draw policy. False denotes the upper bound on removal. -/
def original (high : Bool) : Plan :=
  ⟨3, 1/20, fun y => if y ≤ 141/1000 then
    if high then lastD (277/1000) (4564/10000) (65/100)
    else lastD (302/1000) (5022/10000) (7/10)
    else strategy.testC⟩

variable {l h s : ℝ}

set_option maxHeartbeats 1000000 in
private theorem fixed_repeat (high : Bool) (hs : 0 ≤ s) (hi : s ≤ request)
    (low : high = false → s < 151/3206) (up : high = true → 243/5540 ≤ s)
    {w : Site} (hw : w = 0 ∨ w = 1 ∨ w = 2) :
    (if high then lastD (277/1000) (4564/10000) (65/100)
     else lastD (302/1000) (5022/10000) (7/10)).Wins s w 3 (1/20) := by
  unfold request at hi
  cases high <;> simp at low up <;> rcases hw with rfl | rfl | rfl
  all_goals
    refine ⟨by norm_num [lastD], by norm_num [lastD], ?_, ?_⟩
    · simp +decide [cost, lastD, level, budget]; linarith
    · intro z hz
      simp +decide [lastD, fits, level, err] at hz
      simp only [lastD, Bool.false_eq_true, if_false, if_true]
      split_ifs <;> first | rfl | linarith

private theorem fixed_works (high : Bool) (hl : 0 ≤ l) (hi : h ≤ request)
    (low : high = false → h < 151/3206) (up : high = true → 243/5540 ≤ l) :
    Works (original high) l h := by
  refine ⟨by norm_num [original], by norm_num [original], ?_⟩
  intro s ls sh w y hy
  have hs := hl.trans ls
  have bound : s ≤ 5/102 := sh.trans hi
  dsimp only [original] at hy ⊢
  split
  · apply fixed_repeat high hs bound (fun e => sh.trans_lt (low e)) (fun e => (up e).trans ls)
    fin_cases w <;> simp +decide
    simp +decide [fits, level, err] at hy
    linarith
  · apply testC_wins hs bound (by norm_num) le_rfl
    fin_cases w <;> simp +decide
    all_goals simp +decide [fits, level, err] at hy
    all_goals linarith

/-- On the low flag the terminal budget is strict. On the high flag a report
exactly on the A/B cut is still classified as A. -/
theorem original_iff (hl : 0 ≤ l) (lh : l ≤ h) (hi : h ≤ request) :
    Works (original false) 0 h ∧ Works (original true) l request ↔
      243/5540 ≤ l ∧ h < 151/3206 := by
  constructor
  · rintro ⟨low, high⟩
    have atA (s : ℝ) (hs : 0 ≤ s) (us : s ≤ request) :
        fits s 0 3 (1/20) (7/100) := by
      unfold request at us
      simp +decide [fits, level, err]
      constructor <;> linarith
    have terminal := (low.2.2 h (hl.trans lh) le_rfl 0 _ (atA h (hl.trans lh) hi)).2.2.1
    have classify := (high.2.2 l le_rfl (lh.trans hi) 0 _ (atA l hl (lh.trans hi))).2.2.2
    norm_num [original, lastD] at terminal classify
    simp +decide [cost, budget, level, fits, err] at terminal classify
    constructor
    · specialize classify ((277/1000) * ((9-4*l)/6) + 49/1000)
      by_contra! bad
      have bound := classify (by linarith) le_rfl (by linarith)
      split_ifs at bound <;> simp +decide at bound
    · linarith
  · rintro ⟨up, low⟩
    exact ⟨fixed_works false le_rfl hi (fun _ => low) (by simp),
      fixed_works true hl le_rfl (by simp) (fun _ => up)⟩

/-- An overlap of 0.0102 of the original volume, with two attempts after the stop. -/
def wideLow : Plan := strategy 0 (59/1250) (31/625) (6023/20000)
def wideHigh : Plan := strategy (37/1000) request (2473/50000) (5603/20000)

theorem wide_works :
    Works wideLow 0 (59/1250) ∧ Works wideHigh (37/1000) request := by
  constructor <;> apply strategy_works <;>
    norm_num [request, firstMin, repeatMin, totalMax, err]

theorem wide_physical : Qualified (37/1000) (59/1250) := by
  refine ⟨by norm_num, by norm_num, by norm_num [request], ?_, ?_⟩
  · exact ⟨Physics.decode wideLow, Physics.decode_safe le_rfl (by norm_num [request]) wide_works.1⟩
  · exact ⟨Physics.decode wideHigh, Physics.decode_safe (by norm_num) le_rfl wide_works.2⟩

/-- A comparator on an estimate of the original volume fraction supplies the bit. -/
theorem estimate_safe (hs : 0 ≤ s) (hi : s ≤ request) (w : Site)
    {estimate : ℝ} (he : |estimate - s| ≤ 51/10000) :
    Physics.safe (Physics.decode (if estimate ≤ 421/10000 then wideLow else wideHigh))
      (Physics.start s w) := by
  obtain ⟨le, ge⟩ := abs_le.mp he
  split
  · exact Physics.decode_safe le_rfl (by norm_num [request]) wide_works.1 s hs (by linarith) w
  · exact Physics.decode_safe (by norm_num) le_rfl wide_works.2 s (by linarith) hi w

/-- Excess at the opening's hot site after mixing, by `Physics.scaled_final`. -/
def Plan.margin (p : Plan) (s : ℝ) (w : Site) (y : ℝ) : ℝ :=
  (budget s w - cost s w p.i p.m - cost s w (p.next y).j (p.next y).n) / 8

def MarginFloor (p : Plan) (l h floor : ℝ) : Prop :=
  ∀ s, l ≤ s → s ≤ h → ∀ w y, fits s w p.i p.m y → floor ≤ p.margin s w y

set_option maxHeartbeats 1500000 in
/-- Both floors are attained at full removal, high flag, A hot and zero probe error. -/
theorem terminal_margins :
    MarginFloor (original false) 0 (46/1000) (1177/2448000) ∧
    MarginFloor (original true) (44/1000) request (1177/2448000) ∧
    MarginFloor wideLow 0 (59/1250) (511/244800000) ∧
    MarginFloor wideHigh (37/1000) request (511/244800000) ∧
    (original true).margin request 0 ((original true).m * level request 0 3) = 1177/2448000 ∧
    wideHigh.margin request 0 (wideHigh.m * level request 0 3) = 511/244800000 := by
  refine ⟨?_, ?_, ?_, ?_, ?attainOriginal, ?attainWide⟩
  case attainOriginal | attainWide =>
    simp +decide [Plan.margin, original, lastD, wideHigh, strategy, strategy.cut, strategy.repeatD,
      cost, budget, request, level]
    norm_num [show (3 : Site) ≠ 0 by decide, show (3 : Site) ≠ 1 by decide,
      show (3 : Site) ≠ 2 by decide]
  all_goals
    intro s ls sh w y hy
    simp only [Plan.margin, original, wideLow, wideHigh, strategy, request,
      Bool.false_eq_true, if_false, if_true] at *
    fin_cases w <;> split <;>
      simp +decide [lastD, strategy.cut, strategy.repeatD, strategy.testC,
        cost, budget, fits, err, level] at * <;> linarith

end
end Navier.StoppedTransport

/-- info: 'Navier.StoppedTransport.original_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.StoppedTransport.original_iff

/-- info: 'Navier.StoppedTransport.wide_physical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.StoppedTransport.wide_physical

/-- info: 'Navier.StoppedTransport.estimate_safe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.StoppedTransport.estimate_safe

/-- info: 'Navier.StoppedTransport.terminal_margins' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.StoppedTransport.terminal_margins
