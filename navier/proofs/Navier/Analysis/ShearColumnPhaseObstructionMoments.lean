import Navier.Analysis.ShearColumnPhaseObstructionFlow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The two complex moments that determine the drift variation

Write the weighted observation as an endpoint plus an integral.
Two approximate primitives of the form exp(-t) P(x(t)) give the
constant and (T-t)-weighted integrals. The endpoint drops out of
the latter. All errors are uniform over the entire slab.
-/

namespace Navier.Shear.Nonlinear.Column.PhaseObstruction

open Real Set MeasureTheory Poly Galerkin.Band.TwoRoll.Replay

set_option autoImplicit false
noncomputable section

variable {T t : ℝ} {p : Path T}

def source (p : Path T) (d : Bool) (t : ℝ) := 6 * exp (-t) * p.q 0 d t
def full (p : Path T) (d : Bool) := source p d T + ∫ s in (0:ℝ)..T, source p d s
def moment (p : Path T) (d : Bool) := ∫ s in (0:ℝ)..T, (T-s) * source p d s

private def prim : Bool → Bool → P
  | false, false =>
    [0, 98917787910, 40067280502, -15012625741, 2546823430, -474382068, 103498482, -23705556, 5640384,
      -978998, 96671, 31134, -29775, 15477, -6784, 2723, -1035, 378, -112]
  | false, true =>
    [0, 0, 16486297985, 2620109169, -1687737007, 507335630, -139095810, 38046549, -10499369, 2930962,
      -814223, 224990, -61632, 16620, -4380, 1115, -268, 59, -10]
  | true, false =>
    [0, 2459130350, 2705123155, 593081671, -278674611, -47426445, -3927158, 1827676, 31053, 34108,
      11389, -5345, 3345, -1763, 802, -358, 154, -64, 19]
  | true, true =>
    [0, 0, 409855058, 255029789, 6918508, -19962009, 1801199, -615865, 230119, -58510, 16740, -4220,
      1024, -203, 16, 13, -11, 6, -3]

private def rate (r : P) := sub (shift (diff r)) r

private theorem checks (d : Bool) (n : Bool) :
    size (sub (rate (prim d n)) (if n then prim d false else data 0 d)) ≤ 10000 := by
  cases d <;> cases n <;> decide +kernel

private def eval (T : ℝ) (r : P) (s : ℝ) := val r (Poly.clock T s) / 10^12
private def aux (T : ℝ) (r : P) (s : ℝ) := 6 * exp (-s) * eval T r s

private theorem aux_d (T : ℝ) (r : P) (s : ℝ) :
    HasDerivAt (aux T r) (aux T (rate r) s) s := by
  have dc : HasDerivAt (Poly.clock T) (Poly.clock T s + 3) s := by
    refine ((((hasDerivAt_id' s).sub_const T).exp.const_mul 4).sub_const 3).congr_deriv ?_
    simp [Poly.clock]
  refine (((LadderPath.decay s).const_mul 6).mul
    (((val_d r _).comp s dc).div_const (10^12))).congr_deriv ?_
  rw [Function.comp_apply, aux, eval, rate, val_sub, val_shift]
  ring

private theorem aux_c (T : ℝ) (r : P) : Continuous (aux T r) :=
  continuous_iff_continuousAt.mpr fun t => (aux_d T r t).continuousAt

theorem source_c (p : Path T) (d : Bool) : ContinuousOn (source p d) (Icc 0 T) := by
  have c : ContinuousOn (p.q 0 d) (Icc 0 T) :=
    fun t ht => (p.row 0 d t ht).continuousAt.continuousWithinAt
  unfold source
  fun_prop

theorem error (peak : LinearPeak T) (hp : Close p) (h : t ∈ Icc 0 T) (j : ℤ) (d : Bool) :
    |p.q j d t - trial T j d t| ≤ 0.0011 := by
  have e : exp (6*t) ≤ exp 1 ^ 4 := by
    rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    norm_num
    linarith only [h.2, peak.time.2]
  linarith only [hp j d t h, e, pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 4]

private theorem weight (h : t ∈ Icc 0 T) {x : ℝ} (u : ℝ) (hu : |x| ≤ u) :
    |6 * exp (-t) * x| ≤ 6 * u := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < 6 * exp (-t))]
  exact mul_le_mul (mul_le_of_le_one_right (by norm_num)
    (exp_le_one_iff.mpr (neg_nonpos.mpr h.1))) hu (abs_nonneg _) (by norm_num)

private theorem prim_error (peak : LinearPeak T) (h : t ∈ Icc 0 T) (d n : Bool) :
    |aux T (rate (prim d n)) t - aux T (if n then prim d false else data 0 d) t| ≤
      0.00000006 := by
  rw [aux, aux, ← mul_sub, eval, eval, ← sub_div, ← val_sub]
  have c := cap _ (clock_cap peak h) |>.trans (Nat.cast_le (α := ℝ) |>.mpr (checks d n))
  refine (weight h 0.00000001 ?_).trans_eq (by norm_num)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 10^12)]
  push_cast at c
  linarith only [c]

private theorem point (peak : LinearPeak T) (hp : Close p) (h : t ∈ Icc 0 T) (d : Bool) :
    |source p d t - aux T (data 0 d) t| ≤ 0.0066 := by
  rw [source, aux, ← mul_sub]
  exact (weight h _ (error peak hp h 0 d)).trans_eq (by norm_num)

private theorem first (peak : LinearPeak T) (hp : Close p) (h : t ∈ Icc 0 T) (d : Bool) :
    |source p d t - aux T (rate (prim d false)) t| ≤ 0.00661 := by
  rw [abs_sub_comm]
  have u : |aux T (rate (prim d false)) t - aux T (data 0 d) t| ≤ 0.00000006 :=
    prim_error peak h d false
  refine (abs_sub_le _ (aux T (data 0 d) t) _).trans ?_
  rw [abs_sub_comm _ (source p d t)]
  linarith only [u, point peak hp h d]

private theorem integrate {f g G : ℝ → ℝ} {K : ℝ} (ht : 0 ≤ T)
    (cf : ContinuousOn f (Icc 0 T)) (cg : ContinuousOn g (Icc 0 T))
    (dg : ∀ t, HasDerivAt G (g t) t)
    (bound : ∀ t ∈ Icc 0 T, |f t - g t| ≤ K) :
    |(∫ s in (0:ℝ)..T, f s) - (G T - G 0)| ≤ K*T := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dg x)
    (cg.intervalIntegrable_of_Icc ht), ← intervalIntegral.integral_sub
    (cf.intervalIntegrable_of_Icc ht) (cg.intervalIntegrable_of_Icc ht)]
  have n := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := T)
    (f := fun t => f t - g t) (C := K) (by
      intro t h
      rw [uIoc_of_le ht] at h
      exact bound t (Ioc_subset_Icc_self h))
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] using n

private theorem full_cap (peak : LinearPeak T) (hp : Close p) (d : Bool) :
    |full p d - (aux T (add (data 0 d) (prim d false)) T - aux T (prim d false) 0)| ≤ 0.011 := by
  have i := integrate peak.mem.1 (source_c p d) (aux_c T (rate (prim d false))).continuousOn
    (aux_d T (prim d false)) (fun t h => first peak hp h d)
  have eq : aux T (add (data 0 d) (prim d false)) T =
      aux T (data 0 d) T + aux T (prim d false) T := by
    simp only [aux, eval, val_add]
    ring
  rw [eq, full, abs_le]
  constructor <;> linarith only [abs_le.mp i, peak.time.2,
    abs_le.mp (point peak hp (right_mem_Icc.mpr peak.mem.1) d)]

private theorem moment_cap (peak : LinearPeak T) (hp : Close p) (d : Bool) :
    |moment p d - (aux T (prim d true) T - T * aux T (prim d false) 0 -
      aux T (prim d true) 0)| ≤ 0.0028 := by
  let a := prim d false
  let b := prim d true
  let G := fun s => (T-s)*aux T a s + aux T b s
  let g := fun s => (T-s)*aux T (rate a) s + (aux T (rate b) s - aux T a s)
  have dg (s : ℝ) : HasDerivAt G (g s) s := by
    refine ((((hasDerivAt_id' s).const_sub T).mul (aux_d T a s)).add
      (aux_d T b s)).congr_deriv ?_
    unfold g
    ring
  have cg : Continuous g := by unfold g; have := aux_c; fun_prop
  have cf : ContinuousOn (fun s => (T-s)*source p d s) (Icc 0 T) :=
    (continuousOn_const.sub (continuousOn_id' _)).mul (source_c p d)
  have i := integrate peak.mem.1 cf cg.continuousOn dg (K := 0.00429) (by
    intro s hs
    have hi : |aux T (rate b) s - aux T a s| ≤ 0.00000006 := prim_error peak hs d true
    have lo : |T-s| ≤ 0.649 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
      linarith only [peak.time.2,hs.1]
    rw [show (T-s)*source p d s - g s = (T-s)*(source p d s - aux T (rate a) s) -
      (aux T (rate b) s - aux T a s) by unfold g; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have u := mul_le_mul lo (first peak hp hs d) (abs_nonneg _) (by norm_num)
    unfold a b at *
    linarith only [hi,u])
  simp only [G, a, b, sub_self, zero_mul, zero_add, sub_zero] at i
  rw [moment, abs_le]
  constructor <;> linarith only [abs_le.mp i, peak.time.2]

open Ball

private def lastHeat : Ball := ⟨522936638210,0,1⟩

private def approx (d n : Bool) :=
  let span := enclose start (prim d false)
  if n then
    whole 6 * (lastHeat * enclose (whole 1) (prim d true) - horizon * span -
      enclose start (prim d true))
  else
    whole 6 * (lastHeat * enclose (whole 1) (add (data 0 d) (prim d false)) - span)

private theorem approx_holds (peak : LinearPeak T) (d n : Bool) :
    (approx d n).Holds (if n then aux T (prim d true) T - T * aux T (prim d false) 0 -
      aux T (prim d true) 0 else aux T (add (data 0 d) (prim d false)) T - aux T (prim d false) 0) := by
  have hh : lastHeat.Holds (exp (-T)) := by
    norm_num [lastHeat, Holds, scale, abs_le]
    constructor <;> linarith only [peak.coordinate.1, peak.coordinate.2]
  have tt : horizon.Holds T := by
    norm_num [horizon, Holds, scale, abs_le]
    constructor <;> linarith only [peak.time.1, peak.time.2]
  have a (r : P) : (enclose start r).Holds (eval T r 0) := holds r (clock_start peak)
  have b (r : P) : (enclose (whole 1) r).Holds (eval T r T) := by
    apply holds
    simpa [show Poly.clock T T = 1 by norm_num [Poly.clock]] using holds_whole 1
  cases n
  · have h := (holds_whole 6).mul
      ((hh.mul (b (add (data 0 d) (prim d false)))).sub (a (prim d false)))
    simpa only [approx, aux, neg_zero, exp_zero, mul_one, Bool.false_eq_true,
      if_false, Nat.cast_ofNat, mul_sub, mul_assoc] using h
  have h := (holds_whole 6).mul (((hh.mul (b (prim d true))).sub (tt.mul (a (prim d false)))).sub
    (a (prim d true)))
  simp only [approx, aux, neg_zero, exp_zero, mul_one, if_true]
  convert h using 1
  push_cast
  ring

private def good (b : Ball) (lo hi : ℕ) :=
  lo + b.neg + b.rad ≤ b.pos ∧ b.pos + b.rad ≤ hi + b.neg

private instance (b : Ball) (lo hi : ℕ) : Decidable (good b lo hi) := by unfold good; infer_instance

private theorem bounds {x : ℝ} {b : Ball} (h : b.Holds x) (lo hi : ℕ) (c : good b lo hi) :
    (lo : ℝ) / 10^12 ≤ x ∧ x ≤ (hi : ℝ) / 10^12 := by
  have l := (Nat.cast_le (α := ℝ)).mpr c.1
  have u := (Nat.cast_le (α := ℝ)).mpr c.2
  rw [Holds, scale, abs_le] at h
  push_cast at l u h
  constructor <;> linarith only [l,u,h]

/-- The two complex observations are not collinear, even after inclusion
of the endpoint mass in the unweighted observation. -/
theorem moments (peak : LinearPeak T) (hp : Close p) :
    full p false ∈ Icc 2.035 2.058 ∧ full p true ∈ Icc 0.096 0.119 ∧
    moment p false ∈ Icc 0.161 0.168 ∧ moment p true ∈ Icc 0.0006 0.0063 := by
  have f := bounds (approx_holds peak false false) 2046800000000 2046900000000 (by decide +kernel)
  have g := bounds (approx_holds peak true false) 107600000000 107700000000 (by decide +kernel)
  have a := bounds (approx_holds peak false true) 164400000000 164500000000 (by decide +kernel)
  have b := bounds (approx_holds peak true true) 3420000000 3430000000 (by decide +kernel)
  simp only [Bool.false_eq_true, if_false, if_true, Nat.cast_ofNat] at f g a b
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [f, abs_le.mp (full_cap peak hp false)]
  · linarith only [f, abs_le.mp (full_cap peak hp false)]
  · linarith only [g, abs_le.mp (full_cap peak hp true)]
  · linarith only [g, abs_le.mp (full_cap peak hp true)]
  · linarith only [a, abs_le.mp (moment_cap peak hp false)]
  · linarith only [a, abs_le.mp (moment_cap peak hp false)]
  · linarith only [b, abs_le.mp (moment_cap peak hp true)]
  · linarith only [b, abs_le.mp (moment_cap peak hp true)]

end
end Navier.Shear.Nonlinear.Column.PhaseObstruction

/-- info: 'Navier.Shear.Nonlinear.Column.PhaseObstruction.moments' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PhaseObstruction.moments
