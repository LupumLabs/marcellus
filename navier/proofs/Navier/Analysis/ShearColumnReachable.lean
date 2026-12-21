import Navier.Analysis.ShearColumnGalerkin
import Navier.Analysis.ShearTime
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Positive-time sections of the unforced velocity

Two balances determine the drift of every time-dependent affine function
of squared frequency. Tangent lines to the backwards heat multiplier
give the joint energy and enstrophy estimate. Chords across consecutive
integers improve this on the lattice. The first chord controls all energy
outside disk 18 even on the full launch ball.

Only the velocity energy needs a trace at launch. The multiplier starts
at a positive time and its starting time tends to zero.
-/

namespace Navier.Shear.Nonlinear.Column.Reachable

open Pair Galerkin Real Set Filter
open scoped Topology

set_option autoImplicit false
noncomputable section

def freq (j : Index) : ℝ := (j.1 : ℝ)^2 + (j.2 : ℝ)^2

theorem freq_nonneg (j : Index) : 0 ≤ freq j := by unfold freq; positivity

def mass (v : Velocity) (j : Index) : ℝ :=
  if j = 0 then 0 else (‖v.y j‖^2 + ‖v.z j‖^2) / 2

theorem mass_nonneg (v : Velocity) (j : Index) : 0 ≤ mass v j := by
  unfold mass
  split <;> positivity

/-- Signed lattice, with half weight and the conserved mean removed. -/
structure Moments (v : Velocity) (E W Z : ℝ) : Prop where
  energy : HasSum (mass v) E
  gradient : HasSum (fun j => freq j * mass v j) W
  laplacian : HasSum (fun j => freq j ^ 2 * mass v j) Z

variable {v : Velocity} {E W Z T : ℝ}

private theorem positive_mode {j : Index} (hj : j ≠ 0) : 1 ≤ freq j := by
  have hz : j.1 ≠ 0 ∨ j.2 ≠ 0 := by
    by_contra! h
    exact hj (Prod.ext h.1 h.2)
  unfold freq
  suffices 1 ≤ j.1^2 + j.2^2 by exact_mod_cast this
  rcases hz with h | h
  · have := sq_pos_of_ne_zero h
    have := sq_nonneg j.2
    omega
  have := sq_pos_of_ne_zero h
  have := sq_nonneg j.1
  omega

theorem Moments.gap (h : Moments v E W Z) : E ≤ W := by
  refine hasSum_le (fun j => ?_) h.energy h.gradient
  by_cases hj : j = 0
  · simp [hj, mass]
  exact le_mul_of_one_le_left (mass_nonneg v j) (positive_mode hj)

private theorem Moments.drift (h : Moments v E W Z) {a b c d : ℝ}
    (row : ∀ j, c + d * freq j ≤ 2 * freq j * (a + b * freq j)) :
    c * E + a * (-2 * W) + (d * W + b * (-2 * Z)) ≤ 0 := by
  have hs := ((h.energy.mul_left c).add ((h.gradient.mul_left (-2)).mul_left a)).add
    ((h.gradient.mul_left d).add ((h.laplacian.mul_left (-2)).mul_left b))
  refine hasSum_le (fun j => ?_) hs hasSum_zero
  linarith only [mul_le_mul_of_nonneg_right (row j) (mass_nonneg v j)]

/-- Energy and enstrophy balances are hypotheses on positive times.
The value assigned to enstrophy at zero never enters the estimates. -/
structure Path (v : ℝ → Velocity) (e w z : ℝ → ℝ) (T : ℝ) : Prop where
  energy : ContinuousOn e (Icc 0 T)
  gradient : ContinuousOn w (Ioc 0 T)
  modes : ∀ t ∈ Ioc 0 T, Moments (v t) (e t) (w t) (z t)
  balance : ∀ t ∈ Ioo 0 T, HasDerivAt e (-2 * w t) t ∧ HasDerivAt w (-2 * z t) t

namespace Path

variable {V : ℝ → Velocity} {e w z : ℝ → ℝ} (h : Path V e w z T)
include h

/-- A spectral inequality at each wave suffices for the full comparison.
No series of time derivatives is taken. -/
theorem test (time : 0 < T) (a b c d : ℝ → ℝ) (ha : a 0 = 1) (hb : b 0 = 0)
    (da : ∀ s, HasDerivAt a (c s) s) (db : ∀ s, HasDerivAt b (d s) s)
    (row : ∀ s, 0 < s → ∀ j, c s + d s * freq j ≤ 2 * freq j * (a s + b s * freq j)) :
    a T * e T + b T * w T ≤ e 0 := by
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun s => (da s).continuousAt
  have cb : Continuous b := continuous_iff_continuousAt.mpr fun s => (db s).continuousAt
  have right : Tendsto e (𝓝[>] 0) (𝓝 (e 0)) := by
    exact (h.energy 0 (left_mem_Icc.mpr time.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT time))
  have left : Tendsto (fun u => a (T-u) * e T + b (T-u) * w T) (𝓝[>] 0)
      (𝓝 (a T * e T + b T * w T)) := by
    simpa using (show Continuous (fun u => a (T-u) * e T + b (T-u) * w T) by
      fun_prop).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  refine le_of_tendsto_of_tendsto left right ?_
  filter_upwards [Ioo_mem_nhdsGT time] with u hu
  let f := fun t => a (t-u) * e t + b (t-u) * w t
  have step (t : ℝ) (ht : t ∈ Ioo u T) : ∃ r, HasDerivAt f r t ∧ r ≤ 0 := by
    have ht' : t ∈ Ioo 0 T := ⟨hu.1.trans ht.1, ht.2⟩
    obtain ⟨he,hw⟩ := h.balance t ht'
    have dx := (hasDerivAt_id' t).sub_const u
    have ha' : HasDerivAt (fun x => a (x-u)) (c (t-u)) t := by
      simpa [Function.comp_def] using (da (t-u)).comp t dx
    have hb' : HasDerivAt (fun x => b (x-u)) (d (t-u)) t := by
      simpa [Function.comp_def] using (db (t-u)).comp t dx
    exact ⟨_, (ha'.mul he).add (hb'.mul hw),
      (h.modes t ⟨ht'.1,ht'.2.le⟩).drift (row (t-u) (sub_pos.mpr ht.1))⟩
  have cont : ContinuousOn f (Icc u T) := by
    have he := h.energy.mono (Icc_subset_Icc_left hu.1.le)
    have hw := h.gradient.mono (show Icc u T ⊆ Ioc 0 T from
      fun _ hx => ⟨hu.1.trans_le hx.1,hx.2⟩)
    have aa : ContinuousOn (fun t => a (t-u)) (Icc u T) := by fun_prop
    have bb : ContinuousOn (fun t => b (t-u)) (Icc u T) := by fun_prop
    exact (aa.mul he).add (bb.mul hw)
  have mono : AntitoneOn f (Icc u T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) cont
    · rw [interior_Icc]
      exact fun t ht => (step t ht).choose_spec.1.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(step t ht).choose_spec.1.deriv]
    exact (step t ht).choose_spec.2
  simpa [f,ha,hb] using mono (left_mem_Icc.mpr hu.2.le) (right_mem_Icc.mpr hu.2.le) hu.2.le

/-- Supporting lines to the exponential give joint bounds, including
when the energy vanishes. -/
theorem tangent (time : 0 < T) (r : ℝ) :
    exp (2*r*T) * (e T + 2*T*(w T - r*e T)) ≤ e 0 := by
  have g := h.test time
    (fun s => exp (2*r*s) * (1 - 2*r*s)) (fun s => exp (2*r*s) * (2*s))
    (fun s => exp (2*r*s) * (2*r) * (1 - 2*r*s) + exp (2*r*s) * (-(2*r)))
    (fun s => exp (2*r*s) * (2*r) * (2*s) + exp (2*r*s) * 2)
    (by simp) (by simp) (by
      intro s
      have u := (hasDerivAt_id' s).const_mul (2*r)
      simpa using! u.exp.mul (u.const_sub 1)) (by
      intro s
      have u := (hasDerivAt_id' s).const_mul (2*r)
      simpa using! u.exp.mul ((hasDerivAt_id' s).const_mul 2)) (by
      intro s hs j
      linarith only [show 0 ≤ s * exp (2*r*s) * (freq j-r)^2 by positivity])
  linarith only [g]

theorem joint (time : 0 < T) (pos : 0 < e T) :
    2*T*w T ≤ e T * log (e 0 / e T) := by
  have g := h.tangent time (w T / e T)
  rw [div_mul_cancel₀ _ pos.ne', sub_self, mul_zero, add_zero] at g
  have cap := (le_div_iff₀ pos).mpr g
  have eq := Real.log_le_log (exp_pos _) cap
  rw [log_exp] at eq
  rw [mul_comm (e T), ← div_le_iff₀ pos]
  rw [mul_div_assoc, mul_assoc 2 T]
  linarith only [eq]

theorem early (time : 0 < T) : w T ≤ e 0 / (2 * exp 1 * T) := by
  have hT : 2 * T ≠ 0 := by positivity
  have g := h.tangent time (1/(2*T))
  rw [show 2 * (1/(2*T)) * T = 1 by field_simp,
    show e T + 2*T*(w T-1/(2*T)*e T) = 2*T*w T by field_simp; ring] at g
  rw [le_div_iff₀ (by positivity)]
  linarith only [g]

theorem late (time : 1 / 2 ≤ T) : w T ≤ e 0 * exp (-2*T) := by
  have ht : 0 < T := by linarith only [time]
  have g := h.tangent ht 1
  rw [mul_one,one_mul] at g
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  have gap := (h.modes T ⟨ht,le_rfl⟩).gap
  linarith only [g, mul_nonneg (exp_pos (2*T)).le
    (mul_nonneg (show 0 ≤ 2*T-1 by linarith only [time]) (sub_nonneg.mpr gap))]

omit h in
private theorem lattice (n : ℤ) (j : Index) :
    0 ≤ (freq j - n) * (freq j - (n+1)) := by
  have h : j.1^2 + j.2^2 ≤ n ∨ n+1 ≤ j.1^2 + j.2^2 := by omega
  unfold freq
  rcases h with h | h
  · have g : (j.1:ℝ)^2 + (j.2:ℝ)^2 ≤ n := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr g) (by linarith only [g])
  have g : (n:ℝ)+1 ≤ (j.1:ℝ)^2 + (j.2:ℝ)^2 := by exact_mod_cast h
  exact mul_nonneg (by linarith only [g]) (sub_nonneg.mpr g)

/-- The chord through consecutive squared frequencies. Its heat drift
vanishes on the two endpoint shells and is nonpositive on every other
lattice wave. -/
theorem chord (time : 0 < T) (n : ℤ) :
    exp (2*n*T) * e T + (exp (2*(n+1)*T) - exp (2*n*T)) * (w T - n*e T) ≤ e 0 := by
  let r : ℝ := n
  let p := fun s => exp (2*r*s)
  let q := fun s => exp (2*(r+1)*s)
  let dp := fun s => p s * (2*r)
  let dq := fun s => q s * (2*(r+1))
  have hp (s) : HasDerivAt p (dp s) s := by
    simpa [p, dp] using ((hasDerivAt_id' s).const_mul (2*r)).exp
  have hq (s) : HasDerivAt q (dq s) s := by
    simpa [q, dq] using ((hasDerivAt_id' s).const_mul (2*(r+1))).exp
  have g := h.test time
    (fun s => p s - r * (q s - p s)) (fun s => q s - p s)
    (fun s => dp s - r * (dq s - dp s)) (fun s => dq s - dp s)
    (by simp [p,q]) (by simp [p,q]) (fun s => (hp s).sub (((hq s).sub (hp s)).const_mul r))
    (fun s => (hq s).sub (hp s)) (by
      intro s hs j
      have m : 0 ≤ q s - p s := sub_nonneg.mpr (exp_le_exp.mpr (by linarith only [hs]))
      have l : 0 ≤ (freq j - r) * (freq j - (r+1)) := lattice n j
      dsimp only [dp,dq]
      linarith only [mul_nonneg m l])
  dsimp only [p,q,r] at g
  linarith only [g]

end Path
/-- Closed disk cutoff, so the omitted squared frequencies start at
least one integer above the squared radius. -/
def outside (v : Velocity) (N : ℕ) :=
  ∑' j, if (N:ℝ)^2 < freq j then mass v j else 0

theorem Moments.cut (h : Moments v E W Z) (N : ℕ) :
    0 ≤ outside v N ∧ outside v N ≤ E ∧ (N:ℝ)^2 * outside v N ≤ W - E := by
  let f := fun j => if (N:ℝ)^2 < freq j then mass v j else 0
  have pos (j) : 0 ≤ f j := by unfold f; split <;> simp [mass_nonneg]
  have cap (j) : f j ≤ mass v j := by unfold f; split <;> simp [mass_nonneg]
  have hf := h.energy.summable.of_nonneg_of_le pos cap
  refine ⟨tsum_nonneg pos, hasSum_le cap hf.hasSum h.energy, ?_⟩
  refine hasSum_le (fun j => ?_) (hf.hasSum.mul_left _) (h.gradient.sub h.energy)
  dsimp only [f]
  split
  · rename_i hj
    have a : (N:ℤ)^2 < j.1^2 + j.2^2 := by unfold freq at hj; exact_mod_cast hj
    have b : (N:ℝ)^2 + 1 ≤ freq j := by
      unfold freq
      exact_mod_cast (show (N:ℤ)^2 + 1 ≤ j.1^2 + j.2^2 by omega)
    linarith only [mul_le_mul_of_nonneg_right b (mass_nonneg v j)]
  by_cases hj : j = 0
  · simp [hj,mass]
  rw [mul_zero]
  exact sub_nonneg.mpr (le_mul_of_one_le_left (mass_nonneg v j) (positive_mode hj))

namespace Path

variable {V : ℝ → Velocity} {e w z : ℝ → ℝ} (h : Path V e w z T)
include h

/-- The first two shells pay for the entire unresolved disk, even if
the launch energy was concentrated arbitrarily far outside it. -/
theorem disk (time : 0 < T) (N : ℕ) {q : ℝ} (lo : 1 ≤ q) (hi : q ≤ exp (2*T)) :
    (q + (N:ℝ)^2 * (q^2-q)) * outside (V T) N ≤ e 0 := by
  have bound := h.chord time 1
  norm_num only [Int.cast_one,one_mul,mul_one,show (1:ℝ)+1 = 2 by norm_num] at bound
  rw [show 4*T = 2*T+2*T by ring,exp_add] at bound
  have cut := (h.modes T ⟨time,le_rfl⟩).cut N
  have a : 0 ≤ q^2-q := by nlinarith only [lo]
  have b : q^2-q ≤ exp (2*T)*exp (2*T)-exp (2*T) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ exp (2*T)+q-1 by
      linarith only [lo,exp_pos (2*T)])]
  have c := mul_le_mul hi cut.2.1 cut.1 (exp_pos _).le
  have d := mul_le_mul b cut.2.2 (mul_nonneg (sq_nonneg _) cut.1) (a.trans b)
  linarith only [bound,c,d]

theorem disk18 (time : 0.64829 ≤ T) (energy : e 0 ≤ 25) :
    √(outside (V T) 18) < 0.0891 := by
  have hi : 3.6567 ≤ exp (2*T) := by
    have ht := (abs_le.mp (exp_bound (x := 0.64829) (n := 9)
      (by norm_num) (by decide))).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at ht
    have a : 1.91225 ≤ exp T :=
      le_trans (by linarith only [ht]) (exp_le_exp.mpr time)
    rw [two_mul,exp_add]
    linarith only [mul_self_le_mul_self (by norm_num) a]
  have g := (h.disk (by linarith only [time]) 18 (by norm_num) hi).trans energy
  rw [sqrt_lt' (by norm_num)]
  norm_num at g
  linarith only [g]

end Path
end
end Navier.Shear.Nonlinear.Column.Reachable

/-- info: 'Navier.Shear.Nonlinear.Column.Reachable.Path.joint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reachable.Path.joint

/-- info: 'Navier.Shear.Nonlinear.Column.Reachable.Path.early' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reachable.Path.early

/-- info: 'Navier.Shear.Nonlinear.Column.Reachable.Path.late' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reachable.Path.late

/-- info: 'Navier.Shear.Nonlinear.Column.Reachable.Path.chord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reachable.Path.chord

/-- info: 'Navier.Shear.Nonlinear.Column.Reachable.Path.disk18' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reachable.Path.disk18
