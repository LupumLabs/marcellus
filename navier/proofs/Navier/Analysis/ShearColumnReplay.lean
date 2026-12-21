import Navier.Analysis.ShearColumnReplayLattice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Replay of a full nonvertical velocity cell

The input is the adversarial launch in
`shear_tangent/branch/residual.rs::cell_defect_pays_for_both_exterior_pairs`.
The two degree-seven rows below are proposals. All residuals use these
exact polynomials, including their rounding errors. The ordered curl
product reaches degree fourteen on both exterior pairs. No trajectory
endpoint comparison or PDE test is assumed.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair

open Set Pair Real

set_option autoImplicit false

def horizontal : Row :=
  [1000000000000, -913015420174, 416798578738, -126847843164, 28953509206,
    -5287000074, 804518765, -104934005]

def vertical : Row :=
  [1000000000000, -777953967486, 302606187763, -78471228118, 15261750812,
    -2374587919, 307886682, -34217380]

/-- Both quadratic outputs lie outside the trial. Thus the proposed
coefficients on the two input pairs use only heat. The two divisions
toward zero are the signed midpoint and the integration step. -/
def proposal (m d : ℤ) : Row → Bool
  | [] | [_] => true
  | x :: y :: rest =>
    let n := -(m*m*scale) * x
    (y == ((lower m n + upper m n).tdiv 2).tdiv d) && proposal m (d+1) (y :: rest)

theorem proposed :
    horizontal.length = 8 ∧ vertical.length = 8 ∧
    proposal 169 1 horizontal = true ∧ proposal 144 1 vertical = true := by
  decide +kernel

def diffusion (m : ℤ) := times (-(m*m*scale))
def transfer := times 3900 (conv horizontal vertical)

/-- Two heat rows and the unsigned cost of either of the opposite
exterior forcings. The last two charges agree before taking the norm. -/
theorem charges :
    cost 169 (slope horizontal) (diffusion 169 horizontal) = 95806401 ∧
    cost 144 (slope vertical) (diffusion 144 vertical) = 26619572 ∧
    cost 313 [] transfer = 3651634541 ∧
    cost 313 [] (times (-1) transfer) = 3651634541 ∧ transfer.length = 15 := by
  decide +kernel

/-- The least whole tick covering the half-average squared sum. -/
theorem root :
    let e : ℤ := 169*95806401^2 + 144*26619572^2 + 2*313*3651634541^2
    91372914285^2 < e ∧ e ≤ 91372914286^2 := by decide +kernel

noncomputable section

def amplitude (p : Row) (h t : ℝ) := eval (t/h) p / scale

def trial (h t : ℝ) := input (amplitude horizontal h t) (amplitude vertical h t)

theorem launch (h : ℝ) : trial h 0 = input (1/100) (1/100) := by
  norm_num [trial, amplitude, horizontal, vertical, eval, scale]

theorem trial_support (h t : ℝ) (k : Index) (nz : trial h t k ≠ 0) :
    0 < mass k ∧ mass k ≤ 16^2 ∧ k.2 % 2 = 0 := by
  by_cases mem : k ∈ ({A, -A, B, -B} : Finset Index)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> norm_num [mass, A, B]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at mem
  simp [trial, input, pair, delta, mem.1, mem.2.1, mem.2.2.1, mem.2.2.2] at nz

def defect (m : ℤ) (p q : Row) (h t : ℝ) :=
  (eval (t/h) (slope p) - h * (eval (t/h) q / ((scale:ℝ)*m))) / scale

def a := defect 169 horizontal (diffusion 169 horizontal)
def b := defect 144 vertical (diffusion 144 vertical)
def c := defect 313 [] transfer

variable {h t : ℝ}

private theorem amplitude_deriv (p : Row) (h t : ℝ) :
    HasDerivAt (amplitude p h) (eval (t/h) (slope p) * (1/h) / scale) t :=
  ((derivative (t/h) p).comp t ((hasDerivAt_id' t).div_const h)).div_const _

private theorem heat_defect (p : Row) {m : ℤ} (hm : 0 < m) (hh : Clock h) (t : ℝ) :
    defect m p (diffusion m p) h t =
      h * (eval (t/h) (slope p) * (1/h) / scale + m * amplitude p h t) := by
  have hp := hh.pos
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have hs : (0:ℝ) < scale := by norm_num [scale]
  rw [defect, diffusion, eval_times, amplitude]
  push_cast
  field_simp
  ring

theorem exterior (h t : ℝ) :
    c h t = -h * (3900 * amplitude horizontal h t * amplitude vertical h t / 313) := by
  rw [c, defect, transfer, eval_times, eval_conv]
  norm_num [eval, slope, diff, amplitude, scale]
  ring

/-- Identity on the entire signed lattice for the physical time derivative,
heat and projected vorticity product. The fourth pair has amplitude −c. -/
theorem expansion (hh : Clock h) (t : ℝ) (k : Index) :
    residual (trial h) h t k = input (a h t) (b h t) k + outer (c h t) k := by
  have der := ((amplitude_deriv horizontal h t).mul_const (pair A k)).add
    ((amplitude_deriv vertical h t).mul_const (pair B k))
  rw [residual, show deriv (fun s => trial h s k) t = _ from der.deriv,
    a, b, heat_defect horizontal (by decide) hh, heat_defect vertical (by decide) hh,
    exterior, trial, heat, product, projection]
  unfold input outer
  ring

/-- Both exterior pairs have nonzero residual already at the left endpoint.
They lie strictly outside radius 16, inside the doubled disk. -/
theorem exterior_launch (hh : Clock h) :
    16^2 < mass C ∧ mass C = mass D ∧ mass D ≤ 32^2 ∧
    residual (trial h) h 0 C = -h * (3900 / (10000*313)) ∧
    residual (trial h) h 0 D = h * (3900 / (10000*313)) := by
  rw [expansion hh, expansion hh, exterior]
  norm_num [input, outer, pair, delta, A, B, C, D, Prod.neg_mk, mass, amplitude, eval,
    horizontal, vertical, scale]

/-- Every nonzero output belongs to the doubled disk with even second
coordinate. The input pairs have squared lengths 169 and 144. -/
theorem output_support (hh : Clock h) (k : Index)
    (nz : residual (trial h) h t k ≠ 0) :
    k ∈ waves ∧ 0 < mass k ∧ mass k ≤ 32^2 ∧ k.2 % 2 = 0 := by
  have mem : k ∈ waves := by
    by_contra off
    rw [expansion hh, support _ _ _ k off] at nz
    exact nz rfl
  refine ⟨mem, ?_⟩
  simp only [waves, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [mass, A, B, C, D]

theorem even (hh : Clock h) (t : ℝ) (k : Index) :
    residual (trial h) h t (-k) = residual (trial h) h t k := by
  simp [expansion hh, input_even, outer, pair_even]

def power (h t : ℝ) := 169*(a h t)^2 + 144*(b h t)^2 + 2*313*(c h t)^2

/-- Replaying only the two interior rows gives 1285794333 ticks.
Even at launch this is too small to cover the actual field. -/
theorem clipped_fails (hh : Clock h) :
    let clipped : ℤ := 169*95806401^2 + 144*26619572^2
    1285794332^2 < clipped ∧ clipped ≤ 1285794333^2 ∧
      (1285794333 / (scale:ℝ))^2 < power h 0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have lo := hh.1
  have side : c h 0 = -h * (3900 / (10000*313)) := by
    rw [exterior]
    norm_num [amplitude, eval, horizontal, vertical, scale]
  rw [power, side]
  norm_num [first, scale] at lo ⊢
  have square := pow_le_pow_left₀ (by norm_num) lo 2
  linarith only [square, sq_nonneg (a h 0), sq_nonneg (b h 0)]

theorem velocity_sum (hh : Clock h) (t : ℝ) :
    let v := velocity (residual (trial h) h t) (even hh t)
    HasSum (fun k => (‖v.y k‖^2 + ‖v.z k‖^2) / 2) (power h t) := by
  simp only [velocity_mass, expansion hh]
  exact energy _ _ _

private theorem defect_bound {m n : ℤ} {p q : Row} (hh : Clock h) (ht : t ∈ Icc 0 h)
    (hm : 0 < m) (len : (slope p).length ≤ q.length) (bound : cost m (slope p) q = n) :
    |defect m p q h t| ≤ (n:ℝ) / scale := by
  have hx : t/h ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.1 hh.pos.le, (div_le_one hh.pos).mpr ht.2⟩
  have hs : (0:ℝ) < scale := by norm_num [scale]
  rw [defect, abs_div, abs_of_pos hs, ← bound]
  exact div_le_div_of_nonneg_right (eval_cost _ hh hm hx _ _ len) hs.le

/-- Uniform bound in physical time throughout the cell. -/
theorem power_bound (hh : Clock h) (ht : t ∈ Icc 0 h) :
    power h t ≤ (91372914286 / (scale:ℝ))^2 := by
  obtain ⟨ha,hb,hc,_⟩ := charges
  have xa := sq_le_sq.mpr ((defect_bound hh ht (by decide) (by decide) ha).trans
    (le_abs_self _))
  have xb := sq_le_sq.mpr ((defect_bound hh ht (by decide) (by decide) hb).trans
    (le_abs_self _))
  have xc := sq_le_sq.mpr ((defect_bound (p := []) hh ht (by decide) (by decide) hc).trans
    (le_abs_self _))
  unfold power a b c
  norm_num [scale] at xa xb xc ⊢
  linarith only [xa, xb, xc]

/-- The physical velocity norm removes the cell length once. -/
def spatial (hh : Clock h) (t : ℝ) : ℝ :=
  let v := velocity (residual (trial h) h t) (even hh t)
  √(∑' k, (‖v.y k‖^2 + ‖v.z k‖^2) / 2) / h

private theorem spatial_eq (hh : Clock h) (t : ℝ) :
    spatial hh t = √(power h t) / h := by
  dsimp only [spatial]
  rw [(velocity_sum hh t).tsum_eq]

theorem spatial_bound (hh : Clock h) (ht : t ∈ Icc 0 h) :
    spatial hh t ≤ 91372914286 / (scale:ℝ) / h := by
  rw [spatial_eq]
  exact div_le_div_of_nonneg_right
    (sqrt_le_iff.mpr ⟨by norm_num [scale], power_bound hh ht⟩) hh.pos.le

private theorem cont (hh : Clock h) : Continuous (spatial hh) := by
  have term (p : Row) : Continuous (fun t => eval (t/h) p) := by
    have eval_cont : Continuous (fun t => eval t p) :=
      continuous_iff_continuousAt.mpr fun t => (derivative t p).continuousAt
    exact eval_cont.comp (continuous_id.div_const _)
  have row (m : ℤ) (p q : Row) : Continuous (defect m p q h) :=
    ((term (slope p)).sub (((term q).div_const _).const_mul h)).div_const _
  simp_rw [funext (spatial_eq hh), power, a, b, c]
  fun_prop

/-- The two entries to accumulate across cells. The lower endpoint
of the peak bracket is used for the squared space-time cost. -/
theorem integrated (hh : Clock h) :
    (∫ t in (0:ℝ)..h, spatial hh t) ≤ 91372914286 / (scale:ℝ) ∧
    (∫ t in (0:ℝ)..h, (spatial hh t)^2) ≤
      (91372914286 / (scale:ℝ))^2 / ((first:ℝ) / (120 * scale)) := by
  have hp := hh.pos
  have cap (t : ℝ) (ht : t ∈ Icc 0 h) := spatial_bound hh ht
  constructor
  · refine (intervalIntegral.integral_mono_on hp.le ((cont hh).intervalIntegrable _ _)
      intervalIntegrable_const cap).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_div_cancel₀ _ hp.ne']
  have sq (t : ℝ) (ht : t ∈ Icc 0 h) :
      (spatial hh t)^2 ≤ (91372914286 / (scale:ℝ) / h)^2 :=
    pow_le_pow_left₀ (by rw [spatial_eq]; positivity) (cap t ht) _
  refine (intervalIntegral.integral_mono_on hp.le (((cont hh).pow 2).intervalIntegrable _ _)
    intervalIntegrable_const sq).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  refine le_trans (b := (91372914286 / (scale:ℝ))^2 / h) ?_
    (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num [first, scale]) hh.1)
  exact le_of_eq (by field_simp)

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.proposed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.proposed

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.charges' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.charges

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.root' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.root

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.launch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.launch

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.expansion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.expansion

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.exterior_launch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.exterior_launch

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.velocity_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.velocity_sum

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.power_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.power_bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.spatial_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.spatial_bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.integrated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.integrated

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.output_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.output_support

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.clipped_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.clipped_fails

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.trial_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.trial_support
