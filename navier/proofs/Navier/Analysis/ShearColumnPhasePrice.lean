import Navier.Analysis.ShearColumnPhaseCell
import Navier.Analysis.ShearColumnPhaseRanges

/-!
# The time grid produces a single price polynomial

On a fixed flow, take the upper endpoint for nonnegative monomials
and the lower endpoint for negative ones. Every selected coefficient
stays in its cell interval, including when the monomial vanishes.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

open Replay Replay.Ball

set_option autoImplicit false
noncomputable section

open Set Real

variable {T t : ℝ} {i : ℕ} (trial : Trial)

private def extreme (x : Ball) (w : ℝ) :=
  if 0 ≤ w then x.upper else ((x.pos:ℝ) - x.neg - x.rad)/scale

private theorem extreme_ok (x : Ball) (w : ℝ) : x.Holds (extreme x w) := by
  unfold extreme
  split
  · exact holds_upper x
  rw [Holds, mul_div_cancel₀ _ (by norm_num [scale]), sub_right_comm, sub_self, zero_sub,
    abs_neg, Nat.abs_cast]

private theorem extreme_bound {x : Ball} {v : ℝ} (h : x.Holds v) (w : ℝ) :
    v*w ≤ extreme x w*w := by
  unfold extreme
  split
  · exact mul_le_mul_of_nonneg_right h.le ‹_›
  apply mul_le_mul_of_nonpos_right _ (not_le.mp ‹_›).le
  rw [div_le_iff₀ (by norm_num [scale] : (0:ℝ) < scale)]
  linarith only [(abs_le.mp h).1]

def prices (a b c d : ℝ) (i : ℕ) (k : Term) :=
  extreme (cellCoeff i (packed trial i) (packed trial (i+1)) k) (weight (a-1.72) (b+0.53) c d k)

def cap (a b c d : ℝ) (i : ℕ) :=
  eval (prices trial a b c d i) (a-1.72) (b+0.53) c d

theorem check_cell (peak : LinearPeak T) (a b c d : ℝ) (hi : i < count)
    (ht : t ∈ Ioo (knotAt T count i) (knotAt T count (i+1))) :
    DifferentiableAt ℝ (primal trial T d) t ∧ DifferentiableAt ℝ (dual trial T) t ∧
    Phased.density (Phased.velocity a b c d) T (primal trial T d) (dual trial T) t ≤ cap trial a b c d i := by
  obtain ⟨dx,dp,s,hs,e⟩ := check trial peak a b c d hi ht
  refine ⟨dx,dp,e.trans_le ?_⟩
  let v (j : ℕ) := expand 2 (state T t (packed trial i) (packed trial (i+1)) s ((j:ℤ)-8))
  refine le_trans (b := eval (fun k => ∑ j ∈ Finset.range 17, v j k) (a-1.72) (b+0.53) c d) ?_ ?_
  · rw [eval_sum]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => row_eq _ _ _ _ _ _ _ _ _ _ _ _ _)
  apply eval_mono
  intro k
  exact extreme_bound (holds_total _ _ _ fun j =>
    (tracks peak hi ht _ _ hs ((j:ℤ)-8)).expand_ok k) _

private def extra (T : ℝ) (w : ℕ) :=
  let m := massPrice 0.192 T
  ∑ i ∈ Finset.range 17, (2*m + 4*T*(2*m)^2) *
    (values (correction w) false ((i:ℤ)-8))^2

private def final (T : ℝ) (w : ℕ) : Term → ℝ
  | .unit => ∑ i ∈ Finset.range 17,
      endpointRow T (values w false) (values w true) ((i:ℤ)-8)
  | .dd => extra T w
  | _ => 0

private theorem final_ok (peak : LinearPeak T) (w : ℕ) (k : Term) :
    (endCoeff w k).Holds (final T w k) := by
  cases k <;> try exact terminal_ok peak w
  all_goals try exact (show (point 0).Holds 0 by simp [Holds,point])
  have mass : (Ball.mk 178035629937 0 3).Holds (massPrice 0.192 T) := by
    simpa only [Holds,Nat.cast_zero,Nat.cast_ofNat,sub_zero] using mass_ticks peak
  have h : horizon.Holds T := by
    norm_num [horizon,Holds,abs_le,scale]
    constructor <;> linarith only [peak.time.1, peak.time.2]
  have two : (whole 2).Holds 2 := by simpa using holds_whole 2
  have four : (whole 4).Holds 4 := by simpa using holds_whole 4
  have m := two.mul mass
  have z := m.add ((four.mul h).mul (m.mul m))
  simp only [endCoeff, final, extra, sq]
  exact holds_total _ _ _ fun i => z.mul ((holds_center _).mul (holds_center _))

private theorem eval_final (peak : LinearPeak T) (a b c d : ℝ) :
    eval (final T (packed trial count)) a b c d = endpoint T (primal trial T d) (dual trial T) := by
  rw [endpoint_trial trial peak d, Finset.sum_add_distrib, ← Finset.sum_mul]
  simp [eval_eq,final,extra]

private theorem eval_penalty (a b c d : ℝ) :
    eval (fun k => (penalty k).center) (a-1.72) (b+0.53) c d =
      0.192 * (a^2 + b^2 + c^2 + d^2/2) := by
  norm_num [eval_eq,penalty,point,Ball.center,scale]
  ring

private theorem sum_blocks (g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range 16, g (16*k+i)) =
      ∑ i ∈ Finset.range (16*n), g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]

def coefficients (T a b c d : ℝ) (k : Term) :=
  final T (packed trial count) k + (∑ i ∈ Finset.range count, (T/count)*prices trial a b c d i k) -
    (penalty k).center

theorem ranges (peak : LinearPeak T) (a b c d : ℝ) (k : Term) :
    coefficients trial T a b c d k ∈ Icc (trial.lower k) (trial.upper k) := by
  let f := fun i => (T/count)*prices trial a b c d i k
  have cell (i : ℕ) : (contribution trial i k).Holds (f i) :=
    (width_ok peak).mul (extreme_ok _ _)
  have s := holds_total (fun n => block trial n k)
    (fun n => ∑ i ∈ Finset.range 16, f (16*n+i)) 16
    (fun n => holds_total _ _ 16 (fun i => cell (16*n+i)))
  rw [sum_blocks] at s
  exact within trial (((final_ok peak (packed trial count) k).add s).sub (holds_center _))

theorem price_eq (peak : LinearPeak T) (a b c d : ℝ) :
    eval (coefficients trial T a b c d) (a-1.72) (b+0.53) c d =
      endpoint T (primal trial T d) (dual trial T) +
        (∑ i ∈ Finset.range count, (knotAt T count (i+1) - knotAt T count i) * cap trial a b c d i) -
        0.192 * (a^2 + b^2 + c^2 + d^2/2) := by
  unfold coefficients
  rw [eval_price (final T (packed trial count))
        (fun k => ∑ i ∈ Finset.range count, (T/count)*prices trial a b c d i k)
        (fun k => (penalty k).center), eval_penalty, eval_final trial peak,
    eval_sum (fun i k => (T/count) * prices trial a b c d i k)]
  simp_rw [eval_scale, step_length, cap]

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate
