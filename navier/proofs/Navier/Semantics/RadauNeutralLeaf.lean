import Navier.Semantics.RadauTank
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.LinearCombination

/-! Exact conserved wave histories for a neutral passive pair. -/

namespace Navier.Semantics.RadauNeutralLeaf

set_option autoImplicit false

open RadauTank

structure State where
  coarse : History
  fine : History

private def denominator (s : ℚ) : ℚ := s ^ 2 + 4 * s + 6

private def halfDenominator (h : ℚ) : ℚ := h ^ 2 + 8 * h + 24

private theorem denominator_pos {s : ℚ} (hs : 0 ≤ s) : 0 < denominator s := by
  unfold denominator
  positivity

private theorem halfDenominator_pos {h : ℚ} (hh : 0 ≤ h) : 0 < halfDenominator h := by
  unfold halfDenominator
  positivity

/-- Each subsystem stores its squared state and dissipates its squared wave mismatch. -/
theorem local_passive (z v : ℚ) :
    2 * z * (-z + v) + z ^ 2 - v ^ 2 = -(z - v) ^ 2 := by
  ring

theorem field_preserves_sum (coarse fine : ℚ) :
    (-coarse + fine) + (-fine + coarse) = 0 := by
  ring

private def decay (s : ℚ) : ℚ := (6 - 2 * s) / denominator s
private def firstWeight (s : ℚ) : ℚ := 9 * s / (2 * denominator s)
private def finalWeight (s : ℚ) : ℚ := s * (2 * s + 3) / (2 * denominator s)

def localEndpoint (s y u v : ℚ) : ℚ :=
  decay s * y + firstWeight s * u + finalWeight s * v

/-- Eliminate the first stage of the two-stage implicit Radau IIA equations. -/
theorem localEndpoint_of_stages {s y u v a b : ℚ} (hs : 0 ≤ s)
    (ha : a = y + s * (5 / 12 * (-a + u) - 1 / 12 * (-b + v)))
    (hb : b = y + s * (3 / 4 * (-a + u) + 1 / 4 * (-b + v))) :
    b = localEndpoint s y u v := by
  unfold localEndpoint decay firstWeight finalWeight
  field_simp [(denominator_pos hs).ne']
  unfold denominator
  linear_combination (12 + 5 * s) * hb - 9 * s * ha

structure Row where
  current : ℚ
  previous : ℚ
  oldest : ℚ

def Row.total (r : Row) : ℚ := r.current + r.previous + r.oldest

def Row.eval (r : Row) (u : History) : ℚ :=
  r.current * u.current + r.previous * u.previous + r.oldest * u.oldest

private def coarseRow (h : ℚ) : Row :=
  ⟨h * (6 * h + 23) / (2 * denominator h),
    -h * (3 * h + 8) / denominator h,
    h * (2 * h + 5) / (2 * denominator h)⟩

private def fineRow (h : ℚ) : Row :=
  ⟨h * (6 * h ^ 3 + 91 * h ^ 2 + 562 * h + 2208) / (2 * halfDenominator h ^ 2),
    -h * (3 * h ^ 3 + 44 * h ^ 2 + 274 * h + 768) / halfDenominator h ^ 2,
    h * (2 * h ^ 3 + 29 * h ^ 2 + 178 * h + 480) / (2 * halfDenominator h ^ 2)⟩

private theorem coarse_total {h : ℚ} (hh : 0 ≤ h) :
    (coarseRow h).total = h * (h + 6) / denominator h := by
  unfold coarseRow Row.total
  field_simp [(denominator_pos hh).ne']
  ring

private theorem fine_total {h : ℚ} (hh : 0 ≤ h) :
    (fineRow h).total = h * (h + 12) * (h ^ 2 + 4 * h + 48) / halfDenominator h ^ 2 := by
  unfold fineRow Row.total
  field_simp [(halfDenominator_pos hh).ne']
  ring

private def shift (u : History) (next : ℚ) : History := ⟨next, u.current, u.previous⟩

def advance (h : ℚ) (x : State) : State :=
  let c := coarseRow h
  let f := fineRow h
  ⟨shift x.coarse ((1 - c.total) * x.coarse.current + c.eval x.fine),
    shift x.fine ((1 - f.total) * x.fine.current + f.eval x.coarse)⟩

theorem advance_from_frozen_plan (h : ℚ) (hh : 0 < h) (x : State) :
    let p := Plan.predict h hh x.coarse x.fine
    let midpoint := localEndpoint (h / 2) x.fine.current (p.midpoint 0) (p.midpoint 1)
    (advance h x).coarse.current =
      localEndpoint h x.coarse.current (p.endpoint.coarse 0) (p.endpoint.coarse 1) ∧
    (advance h x).fine.current =
      localEndpoint (h / 2) midpoint (p.endpoint.fine 0) (p.endpoint.fine 1) := by
  have hd := (denominator_pos hh.le).ne'
  have hf := (halfDenominator_pos hh.le).ne'
  have he := (denominator_pos (show 0 ≤ h / 2 by positivity)).ne'
  constructor
  · simp [advance, shift, coarseRow, Row.total, Row.eval, Plan.predict, History.predict,
      MultirateWork.radauFullAtNodes, localEndpoint, decay, firstWeight, finalWeight]
    field_simp [hd]
    unfold denominator
    ring
  · simp [advance, shift, fineRow, Row.total, Row.eval, Plan.predict, History.predict,
      MultirateWork.radauHalvesAtNodes, localEndpoint, decay, firstWeight, finalWeight]
    field_simp [hf, he]
    unfold denominator halfDenominator
    ring

private def weightedHistory (c f : Row) (x : State) : ℚ :=
  f.total * (x.coarse.current + (c.previous + c.oldest) * x.fine.previous +
    c.oldest * x.fine.oldest) +
  c.total * (x.fine.current + (f.previous + f.oldest) * x.coarse.previous +
    f.oldest * x.coarse.oldest)

def invariant (h : ℚ) (x : State) : ℚ := weightedHistory (coarseRow h) (fineRow h) x

theorem invariant_advance (h : ℚ) (x : State) :
    invariant h (advance h x) = invariant h x := by
  unfold invariant
  generalize hc : coarseRow h = c
  generalize hf : fineRow h = f
  simp [advance, hc, hf, weightedHistory, Row.total, Row.eval, shift]
  ring

def orbit (h : ℚ) : ℕ → State → State
  | 0, x => x
  | n + 1, x => advance h (orbit h n x)

theorem invariant_orbit (h : ℚ) (x : State) (n : ℕ) :
    invariant h (orbit h n x) = invariant h x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit, invariant_advance, ih]

/-- Taylor startup at (1, 0). The exact cross-coupled solution has mean 1/2. -/
def startup (h : ℚ) : State :=
  ⟨⟨1, 1 + h + h ^ 2, 1 + 2 * h + 4 * h ^ 2⟩,
    ⟨0, -h - h ^ 2, -2 * h - 4 * h ^ 2⟩⟩

def consensus (value : ℚ) : State :=
  ⟨⟨value, value, value⟩, ⟨value, value, value⟩⟩

theorem consensus_fixed (h value : ℚ) : advance h (consensus value) = consensus value := by
  unfold advance
  simp [consensus, shift]
  constructor <;> simp [Row.total, Row.eval] <;> ring

theorem initial_sum_drift (h : ℚ) (hh : 0 < h) :
    let x := advance h (startup h)
    x.coarse.current + x.fine.current - 1 =
      -8 * h ^ 4 * (h + 21) / (denominator h * halfDenominator h ^ 2) := by
  simp [advance, shift, startup, Row.total, Row.eval, coarseRow, fineRow]
  field_simp [(denominator_pos hh.le).ne', (halfDenominator_pos hh.le).ne']
  simp only [denominator, halfDenominator]
  ring

private theorem consensus_weight (h u : ℚ) (hh : 0 ≤ h) :
    invariant h (consensus u) =
      u * (2 * h * (h + 6) * (h + 12) * (h ^ 2 + 4 * h + 48) /
        (denominator h * halfDenominator h ^ 2)) := by
  unfold invariant weightedHistory consensus
  dsimp only
  rw [coarse_total hh, fine_total hh]
  simp [coarseRow, fineRow]
  field_simp [(denominator_pos hh).ne', (halfDenominator_pos hh).ne']
  simp only [denominator, halfDenominator]
  ring

private theorem invariant_shift (h : ℚ) (hh : 0 ≤ h) :
    invariant h (startup h) - invariant h (consensus (1 / 2)) =
      2 * h ^ 4 * (h - 2) * (h + 21) * (2 * h + 1) /
        (denominator h * halfDenominator h ^ 2) := by
  rw [consensus_weight h _ hh]
  unfold invariant weightedHistory startup
  dsimp only
  rw [coarse_total hh, fine_total hh]
  simp [coarseRow, fineRow]
  field_simp [(denominator_pos hh).ne', (halfDenominator_pos hh).ne']
  simp only [denominator]
  ring

theorem consensus_bias (h value : ℚ) (hh : 0 < h)
    (same : invariant h (consensus value) = invariant h (startup h)) :
    value - 1 / 2 =
      h ^ 3 * (h - 2) * (h + 21) * (2 * h + 1) /
        ((h + 6) * (h + 12) * (h ^ 2 + 4 * h + 48)) := by
  have hd := (denominator_pos hh.le).ne'
  have hf := (halfDenominator_pos hh.le).ne'
  have hp : 0 < (h + 6) * (h + 12) * (h ^ 2 + 4 * h + 48) := by positivity
  have hs := invariant_shift h hh.le
  rw [← same, consensus_weight h value hh.le, consensus_weight h (1 / 2) hh.le] at hs
  field_simp [hd, hf] at hs
  field_simp [hp.ne']
  linear_combination hs

open Filter Topology

/-- Convergence of the current states to a common value forces the same limit for the history. -/
theorem consensus_on_invariant (h value : ℚ) (x : State)
    (hc : Tendsto (fun n => (orbit h n x).coarse.current) atTop (𝓝 value))
    (hf : Tendsto (fun n => (orbit h n x).fine.current) atTop (𝓝 value)) :
    invariant h (consensus value) = invariant h x := by
  have hc₁ : Tendsto (fun n => (orbit h n x).coarse.previous) atTop (𝓝 value) :=
    (tendsto_add_atTop_iff_nat 1).mp hc
  have hc₂ : Tendsto (fun n => (orbit h n x).coarse.oldest) atTop (𝓝 value) :=
    (tendsto_add_atTop_iff_nat 2).mp hc
  have hf₁ : Tendsto (fun n => (orbit h n x).fine.previous) atTop (𝓝 value) :=
    (tendsto_add_atTop_iff_nat 1).mp hf
  have hf₂ : Tendsto (fun n => (orbit h n x).fine.oldest) atTop (𝓝 value) :=
    (tendsto_add_atTop_iff_nat 2).mp hf
  have limit : Tendsto (fun n => invariant h (orbit h n x)) atTop
      (𝓝 (invariant h (consensus value))) := by
    dsimp [invariant, weightedHistory, consensus]
    exact (((hc.add (hf₁.const_mul _)).add (hf₂.const_mul _)).const_mul _).add
      (((hf.add (hc₁.const_mul _)).add (hc₂.const_mul _)).const_mul _)
  have constant : Tendsto (fun n => invariant h (orbit h n x)) atTop (𝓝 (invariant h x)) := by
    simpa only [invariant_orbit] using tendsto_const_nhds
  exact tendsto_nhds_unique limit constant

/-- Even a funded orbit cannot converge in both states to the exact mean. -/
theorem no_exact_mean_limit (h : ℚ) (hh : 0 < h) (hsmall : h < 2) :
    ¬ (Tendsto (fun n => (orbit h n (startup h)).coarse.current) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n => (orbit h n (startup h)).fine.current) atTop (𝓝 (1 / 2))) := by
  rintro ⟨hc, hf⟩
  have same := consensus_on_invariant h (1 / 2) (startup h) hc hf
  have bias := consensus_bias h (1 / 2) hh same
  rw [sub_self] at bias
  have num : h ^ 3 * (h - 2) * (h + 21) * (2 * h + 1) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hsmall)) (by positivity)) (by positivity)
  exact (div_neg_of_neg_of_pos num (by positivity)).ne bias.symm

theorem no_exact_mean_limit_real (h : ℚ) (hh : 0 < h) (hsmall : h < 2) :
    ¬ (Tendsto (fun n => ((orbit h n (startup h)).coarse.current : ℝ)) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n => ((orbit h n (startup h)).fine.current : ℝ)) atTop (𝓝 (1 / 2))) := by
  rintro ⟨hc, hf⟩
  apply no_exact_mean_limit h hh hsmall
  constructor <;> apply Rat.isEmbedding_coe_real.tendsto_nhds_iff.mpr
  · simpa [Function.comp_def] using hc
  · simpa [Function.comp_def] using hf

/-- The stationary bias remains third order if the two states converge. -/
theorem consensus_bias_bound (h value : ℚ) (hh : 0 < h) (hsmall : h ≤ 1 / 8)
    (same : invariant h (consensus value) = invariant h (startup h)) :
    |value - 1 / 2| ≤ h ^ 3 / 64 := by
  have hd : 0 < (h + 6) * (h + 12) * (h ^ 2 + 4 * h + 48) := by positivity
  have hlead : 0 ≤ 2 - h := by linarith
  have hproduct : 0 ≤ (2 - h) * (h + 21) := mul_nonneg hlead (by positivity)
  have hn : 0 ≤ (2 - h) * (h + 21) * (2 * h + 1) := mul_nonneg hproduct (by positivity)
  have hnum : (2 - h) * (h + 21) * (2 * h + 1) ≤ 845 / 16 := by
    have ha : 2 - h ≤ 2 := by linarith
    have hb : h + 21 ≤ 169 / 8 := by linarith
    have hc : 2 * h + 1 ≤ 5 / 4 := by linarith
    calc
      _ ≤ (2 * (169 / 8)) * (5 / 4) :=
        mul_le_mul (mul_le_mul ha hb (by positivity) (by norm_num))
          hc (by positivity) (by norm_num)
      _ = _ := by norm_num
  have hden : 3456 ≤ (h + 6) * (h + 12) * (h ^ 2 + 4 * h + 48) := by
    have ha : 6 ≤ h + 6 := by linarith
    have hb : 12 ≤ h + 12 := by linarith
    have hc : 48 ≤ h ^ 2 + 4 * h + 48 := by nlinarith [sq_nonneg h]
    calc
      _ = (6 * 12) * 48 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul ha hb (by norm_num) (by positivity))
        hc (by norm_num) (by positivity)
  have hr : (2 - h) * (h + 21) * (2 * h + 1) /
      ((h + 6) * (h + 12) * (h ^ 2 + 4 * h + 48)) ≤ 1 / 64 :=
    (div_le_iff₀ hd).mpr (by linarith)
  calc
    |value - 1 / 2| =
        h ^ 3 * ((2 - h) * (h + 21) * (2 * h + 1) /
          ((h + 6) * (h + 12) * (h ^ 2 + 4 * h + 48))) := by
      rw [consensus_bias h value hh same, ← abs_neg]
      have he : -(h ^ 3 * (h - 2) * (h + 21) * (2 * h + 1) /
          ((h + 6) * (h + 12) * (h ^ 2 + 4 * h + 48))) =
          h ^ 3 * ((2 - h) * (h + 21) * (2 * h + 1) /
            ((h + 6) * (h + 12) * (h ^ 2 + 4 * h + 48))) := by ring
      rw [he, abs_of_nonneg (mul_nonneg (by positivity) (div_nonneg hn hd.le))]
    _ ≤ h ^ 3 * (1 / 64) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

theorem first_step_at_eighth :
    let x := advance (1 / 8) (startup (1 / 8))
    x.coarse.current = 23735 / 26688 ∧ x.fine.current = 18149737 / 164044864 ∧
      x.coarse.current + x.fine.current - 1 = -10816 / 1068854817 := by
  decide +kernel

theorem biased_consensus_at_eighth (value : ℚ)
    (same : invariant (1 / 8) (consensus value) = invariant (1 / 8) (startup (1 / 8))) :
    value - 1 / 2 = -845 / 31483872 := by
  calc
    _ = _ := consensus_bias _ _ (by decide +kernel) same
    _ = _ := by decide +kernel

/-- info: 'Navier.Semantics.RadauNeutralLeaf.advance_from_frozen_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms advance_from_frozen_plan

/-- info: 'Navier.Semantics.RadauNeutralLeaf.no_exact_mean_limit_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_exact_mean_limit_real

end Navier.Semantics.RadauNeutralLeaf
