import Max.BackwardEuler.OneModeEnvelopeData
import Max.Remeshing.RemeshingQuadraticEnvelopeGeneratorSynthesis

/-! # Descent of the complete five-piece envelope for its one generator

Each active piece, including each member of a tie, has nonpositive exact
flow derivative. For the two indefinite companion rows a bad derivative
combined with their mutual comparison forces strict dominance by the anchor.
-/

namespace Max.OneModeEnvelope

set_option autoImplicit false

open Matrix RemeshingQuadraticEnvelope
open scoped Matrix NNReal

/-- Rational weighted-square cap certificates, obtained by exact elimination
and independently replayed against the five original matrices. -/
def capFactor (i : Piece) : PsdFactor Aug :=
  (synthesizePsdOn [.inl 0, .inl 1, .inl 2, .inr ()] []
    (payoffForm gram load budget - pieces i)).getD ⟨0, 0⟩

theorem cap_checked (i : Piece) :
    checkPsd (payoffForm gram load budget - pieces i) (capFactor i) = true := by
  fin_cases i <;> decide +kernel

def terminal : Mixture Piece Aug := ⟨![0, 0, 0, 0, 1], ⟨0, 0⟩⟩

theorem terminal_checked : checkMixture pieces (payoffForm gram load 0) terminal = true := by
  decide +kernel

/-- All five payoffs obey the same `Q + 10 M b²` cap. -/
theorem piece_cap (i : Piece) (x : Coord → ℝ) (b : ℝ) :
    eval (pieces i) (augment x b) ≤ eval (pieces 4) (augment x b) + (10*16384)*b^2 := by
  have h := eval_le_of_checkPsd (cap_checked i) (augment x b)
  simpa only [anchor_eq, eval_payoffForm, budget, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_zero,
    zero_mul, add_zero] using h

/-- The `J` or `K` loss is strictly negative while that piece is at least
as large as its companion. -/
private def BadCompanion (a b u w : ℝ) : Prop :=
  (pieceValue 3 a b u w ≤ pieceValue 1 a b u w ∧ negativeDerivativeValue 1 a b u w < 0) ∨
  (pieceValue 1 a b u w ≤ pieceValue 3 a b u w ∧ negativeDerivativeValue 3 a b u w < 0)

private theorem normalized_guards (a b t : ℝ) (bad : BadCompanion a b (-t) 1) :
    0 < t ∧ -2*t ≤ b-a*t ∧ b-a*t ≤ 2*t ∧ t^2+1 ≤ 16*t := by
  rcases bad with ⟨comp, neg⟩ | ⟨comp, neg⟩
  all_goals
    norm_num [pieceValue, negativeDerivativeValue] at comp neg
    have ht : 0 < t := by nlinarith only [comp, neg, sq_nonneg t]
    refine ⟨ht, ?_, ?_, ?_⟩ <;>
      nlinarith only [comp, neg, ht, sq_nonneg t, sq_nonneg (t-1)]

/-- Write `u=-t`, `w=1`. Completing the stationary square in the anchor
bounds both stationary coordinates in terms of its normalized payoff. -/
private theorem normalized_anchor (a b t : ℝ) (bad : BadCompanion a b (-t) 1) :
    pieceValue 1 a b (-t) 1 < pieceValue 4 a b (-t) 1 ∧
    pieceValue 3 a b (-t) 1 < pieceValue 4 a b (-t) 1 := by
  obtain ⟨ht, hcLo, hcHi, hratio⟩ := normalized_guards a b t bad
  let c := b-a*t
  let s := t^2+1
  let d := 1/4+2*t
  let q := a^2/4+2*a*b+s
  let r := c/d
  change -2*t ≤ c at hcLo
  change c ≤ 2*t at hcHi
  change s ≤ 16*t at hratio
  have hd : 0 < d := by dsimp [d]; linarith only [ht]
  have hdr : d*r = c := by dsimp [r]; field_simp
  have hrLo : -1 ≤ r := by
    apply (le_div_iff₀ hd).2
    dsimp [d]
    linarith only [hcLo]
  have hrHi : r ≤ 1 := by
    apply (div_le_iff₀ hd).2
    dsimp [d]
    linarith only [hcHi]
  have hr2 : r^2 ≤ 1 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1+r by linarith only [hrLo])
      (show 0 ≤ 1-r by linarith only [hrHi])]
  have hc2 : c^2 ≤ 4*t^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 2*t+c by linarith only [hcLo])
      (show 0 ≤ 2*t-c by linarith only [hcHi])]
  have hnum : 4*t^2 ≤ (19/20)*s*d := by
    dsimp [s, d]
    nlinarith only [mul_nonneg ht.le (sq_nonneg (t-1)), sq_nonneg t]
  have hrem : d*r^2 ≤ (19/20)*s := by
    apply (mul_le_mul_iff_right₀ hd).mp
    calc
      d*(d*r^2) = c^2 := by rw [← hdr]; ring
      _ ≤ 4*t^2 := hc2
      _ ≤ (19/20)*s*d := hnum
      _ = _ := by ring
  have hcomplete : q = d*(a+r)^2+s-d*r^2 := by
    have hcross : 2*a*(d*r) = 2*a*c := by rw [hdr]
    dsimp [c, d] at hcross
    dsimp [q, d]
    nlinarith only [hcross]
  have hfloor : d*(a+r)^2+s/20 ≤ q := by linarith only [hcomplete, hrem]
  have hs : s/20 ≤ q := by
    linarith only [hfloor, mul_nonneg hd.le (sq_nonneg (a+r))]
  have hsone : 1 ≤ s := by dsimp [s]; linarith only [sq_nonneg t]
  have hqpos : 0 < q := by linarith only [hs, hsone]
  have hshift : (a+r)^2 ≤ 4*q := by
    dsimp [d] at hfloor
    nlinarith only [hfloor, mul_nonneg ht.le (sq_nonneg (a+r)), hsone]
  have ha : a^2 ≤ 48*q := by
    nlinarith only [sq_nonneg (a+2*r), hshift, hr2, hs, hsone]
  have ht2 : t^2 ≤ 256 := by
    dsimp [s] at hratio
    nlinarith only [hratio, sq_nonneg (t-16)]
  have hbpre : b^2 ≤ 2*t^2*a^2+2*c^2 := by
    dsimp [c]
    nlinarith only [sq_nonneg (2*t*a-b)]
  have hb : b^2 ≤ 24736*q := by
    have hta := mul_le_mul_of_nonneg_right ht2 (sq_nonneg a)
    dsimp [s] at hs
    nlinarith only [hbpre, hta, ha, hc2, hs]
  have hupper : a^2+b^2/2+8*s < 16384*q := by
    linarith only [ha, hb, hs, hqpos]
  have hsprod : 2*t ≤ s := by dsimp [s]; nlinarith only [sq_nonneg (t-1)]
  dsimp [c] at hcLo hcHi
  dsimp [q, s] at hupper
  dsimp [s] at hsprod
  constructor <;> norm_num [pieceValue] <;>
    nlinarith only [hupper, hcLo, hcHi, hsprod, ht, sq_nonneg t]

private theorem pieceValue_scale (i : Piece) (a b u w k : ℝ) :
    pieceValue i (k*a) (k*b) (k*u) (k*w) = k^2*pieceValue i a b u w := by
  fin_cases i <;> norm_num [pieceValue] <;> ring

private theorem negativeDerivativeValue_scale (i : Piece) (a b u w k : ℝ) :
    negativeDerivativeValue i (k*a) (k*b) (k*u) (k*w) = k^2*negativeDerivativeValue i a b u w := by
  fin_cases i <;> norm_num [negativeDerivativeValue] <;> ring

private theorem companion_below_anchor (a b u w : ℝ) (bad : BadCompanion a b u w) :
    pieceValue 1 a b u w < pieceValue 4 a b u w ∧
    pieceValue 3 a b u w < pieceValue 4 a b u w := by
  have hw : w ≠ 0 := by
    rintro rfl
    rcases bad with ⟨comp, neg⟩ | ⟨comp, neg⟩ <;>
      norm_num [pieceValue, negativeDerivativeValue] at comp neg <;>
      nlinarith only [comp, neg, sq_nonneg u]
  let k := w⁻¹
  have kw : k*w = 1 := inv_mul_cancel₀ hw
  have hk : 0 < k^2 := sq_pos_of_ne_zero (inv_ne_zero hw)
  have pv (i : Piece) : pieceValue i (k*a) (k*b) (k*u) 1 = k^2*pieceValue i a b u w := by
    simpa only [kw] using pieceValue_scale i a b u w k
  have dv (i : Piece) :
      negativeDerivativeValue i (k*a) (k*b) (k*u) 1 = k^2*negativeDerivativeValue i a b u w := by
    simpa only [kw] using negativeDerivativeValue_scale i a b u w k
  have hneg (z : ℝ) : k^2*z < 0 ↔ z < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (b := z) (c := 0) hk)
  have normBad : BadCompanion (k*a) (k*b) (k*u) 1 := by
    simpa only [BadCompanion, pv, dv, mul_le_mul_iff_right₀ hk, hneg] using bad
  have result := normalized_anchor (k*a) (k*b) (-(k*u)) (by simpa only [neg_neg] using normBad)
  simpa only [neg_neg, pv, mul_lt_mul_iff_right₀ hk] using result

/-- The original comparisons with `J,P` already certify the selected row,
via the two-square identity at rates `(√2,1)`. -/
theorem selected_derivative_nonpos_of_two_guards (x : Coord → ℝ) (b : ℝ)
    (hJ : eval (pieces 1) (augment x b) ≤ eval (pieces 0) (augment x b))
    (hP : eval (pieces 2) (augment x b) ≤ eval (pieces 0) (augment x b)) :
    eval (generatorDerivative generator (pieces 0)) (augment x b) ≤ 0 := by
  apply neg_nonneg.mp
  rw [negative_derivative_eval]
  simp only [piece_eval] at hJ hP
  have guardJ := mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr hJ)
  linarith only [selected_residual (x 0) b (x 1) (x 2), guardJ, sub_nonneg.mpr hP,
    sq_nonneg (x 1+Real.sqrt 2*x 2), mul_nonneg (Real.sqrt_nonneg 2) (sq_nonneg (x 0+Real.sqrt 2*b/2))]

/-- All five closed active rows hold, including both rows when `J` and `K` tie. -/
theorem active_derivative_nonpos (i : Piece) (y : Aug → ℝ)
    (hi : ∀ j, eval (pieces j) y ≤ eval (pieces i) y) :
    eval (generatorDerivative generator (pieces i)) y ≤ 0 := by
  let x := fun j => y (.inl j)
  let b := y (.inr ())
  have hy : augment x b = y := by
    funext j
    cases j with
    | inl _ => rfl
    | inr j => cases j; rfl
  rw [← hy] at hi ⊢
  fin_cases i
  · exact selected_derivative_nonpos_of_two_guards x b (hi 1) (hi 2)
  all_goals
    apply neg_nonneg.mp
    rw [negative_derivative_eval]
    simp only [piece_eval] at hi
  · by_contra! neg
    exact (hi 4).not_gt (companion_below_anchor _ _ _ _ (Or.inl ⟨hi 3, neg⟩)).1
  · change 0 ≤ 2*x 1^2+4*x 2^2
    positivity
  · by_contra! neg
    exact (hi 4).not_gt (companion_below_anchor _ _ _ _ (Or.inr ⟨hi 1, neg⟩)).2
  · change 0 ≤ 32768*(x 1^2+x 2^2)
    positivity

noncomputable def envelope (x : Coord → ℝ) (b : ℝ) : ℝ :=
  maxValue (fun i z => eval (pieces i) (augment z b)) x

theorem envelope_cap (x : Coord → ℝ) (b : ℝ) :
    envelope x b ≤ eval (pieces 4) (augment x b) + (10*16384)*b^2 :=
  (maxValue_le_iff _ _ _).2 fun i => piece_cap i x b

/-- Every exact trajectory segment of nonnegative duration decreases the envelope. -/
theorem exact_descent (x : Coord → ℝ) (b t : ℝ) (ht : 0 ≤ t) :
    envelope (Flow.transition (generator.map (Rat.castHom ℝ)) t x) b ≤ envelope x b :=
  maxValue_le_of_activeGeneratorDerivatives active_derivative_nonpos x b t ht

/-- The same cap and anchor certify the read bound along every finite sequence
of nonnegative durations of the single mode. -/
theorem read_sq_le (word : List (Unit × ℝ≥0)) (x : Coord → ℝ) :
    (model.read (run model.apply word x) - model.read x)^2 ≤
      (10*16384 : ℝ) * (eval gram x - eval gram (run model.apply word x)) := by
  simpa only [model, budget, Rat.cast_mul, Rat.cast_ofNat] using
    read_sq_le_of_activeGeneratorDerivatives (m := model) (fun _ => active_derivative_nonpos)
      cap_checked terminal_checked word x

end Max.OneModeEnvelope

/-- info: 'Max.OneModeEnvelope.envelope_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.OneModeEnvelope.envelope_cap

/-- info: 'Max.OneModeEnvelope.active_derivative_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.OneModeEnvelope.active_derivative_nonpos

/-- info: 'Max.OneModeEnvelope.exact_descent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.OneModeEnvelope.exact_descent

/-- info: 'Max.OneModeEnvelope.read_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.OneModeEnvelope.read_sq_le
