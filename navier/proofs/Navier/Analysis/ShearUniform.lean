import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Uniform Taylor estimates for the normalized shear value

The time variable comes first. On a compact subrectangle, a common fourth
amplitude derivative bound controls the value, slope and curvature. Symmetry
of mixed partials identifies all three coefficients from the value alone.
-/

namespace Navier.Shear.Nonlinear

open Set Filter
open scoped ContDiff Topology

set_option autoImplicit false
noncomputable section

/-- The quadratic coefficient in signed amplitude. -/
def shearCoeff (F : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 2 (fun e => F (t, e)) 0 / 2

private def timeD (i : ℕ) (F : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :=
  iteratedDeriv i (fun s => F (s, x.2)) x.1

private def ampD (j : ℕ) (F : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :=
  iteratedDeriv j (fun e => F (x.1, e)) x.2

private def dir (v : ℝ × ℝ) (F : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :=
  fderiv ℝ F x v

section Mixed

variable {F H : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {x : ℝ × ℝ}

private theorem timeD_succ (i : ℕ) : timeD (i + 1) F = timeD 1 (timeD i F) := by
  funext x
  simp only [timeD, iteratedDeriv_succ, iteratedDeriv_zero]

private theorem ampD_succ (j : ℕ) : ampD (j + 1) F = ampD 1 (ampD j F) := by
  funext x
  simp only [ampD, iteratedDeriv_succ, iteratedDeriv_zero]

private theorem timeD_dir (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ F U) :
    EqOn (timeD 1 F) (dir (1, 0) F) U := by
  rintro ⟨t, e⟩ hx
  have hd := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  simp only [timeD, iteratedDeriv_one]
  exact (hd.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t e))).deriv

private theorem ampD_dir (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ F U) :
    EqOn (ampD 1 F) (dir (0, 1) F) U := by
  rintro ⟨t, e⟩ hx
  have hd := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  simp only [ampD, iteratedDeriv_one]
  exact (hd.hasFDerivAt.comp_hasDerivAt e
    ((hasDerivAt_const e t).prodMk (hasDerivAt_id' e))).deriv

private theorem dir_smooth (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ F U) (v : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (dir v F) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem timeD_smooth (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ F U) (i : ℕ) :
    ContDiffOn ℝ ∞ (timeD i F) U := by
  induction i with
  | zero => exact hf.congr (fun x _ => by simp [timeD])
  | succ i ih =>
    rw [timeD_succ]
    exact (dir_smooth hU ih (1, 0)).congr (fun _ hx => timeD_dir hU ih hx)

private theorem ampD_smooth (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ F U) (j : ℕ) :
    ContDiffOn ℝ ∞ (ampD j F) U := by
  induction j with
  | zero => exact hf.congr (fun x _ => by simp [ampD])
  | succ j ih =>
    rw [ampD_succ]
    exact (dir_smooth hU ih (0, 1)).congr (fun _ hx => ampD_dir hU ih hx)

private theorem dir_congr (hU : IsOpen U) (h : EqOn F H U) (v : ℝ × ℝ) :
    EqOn (dir v F) (dir v H) U := by
  intro x hx
  unfold dir
  rw [(h.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]

private theorem dir_dir (hf : ContDiffAt ℝ ∞ F x) (v w : ℝ × ℝ) :
    dir v (dir w F) x = fderiv ℝ (fderiv ℝ F) x v w := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold dir
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

private theorem commute (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ F U) :
    EqOn (ampD 1 (timeD 1 F)) (timeD 1 (ampD 1 F)) U := by
  intro x hx
  have h := hf.contDiffAt (hU.mem_nhds hx)
  rw [ampD_dir hU (timeD_smooth hU hf 1) hx, timeD_dir hU (ampD_smooth hU hf 1) hx,
    dir_congr hU (timeD_dir hU hf) _ hx, dir_congr hU (ampD_dir hU hf) _ hx,
    dir_dir h, dir_dir h]
  exact h.isSymmSndFDerivAt (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) _ _

private theorem timeD_congr (hU : IsOpen U) (h : EqOn F H U) (i : ℕ) :
    EqOn (timeD i F) (timeD i H) U := by
  rintro ⟨t, e⟩ hx
  apply EventuallyEq.iteratedDeriv_eq
  have hc : ContinuousAt (fun s : ℝ => (s, e)) t := by fun_prop
  exact (h.eventuallyEq_of_mem (hU.mem_nhds hx)).comp_tendsto hc

private theorem ampD_congr (hU : IsOpen U) (h : EqOn F H U) (j : ℕ) :
    EqOn (ampD j F) (ampD j H) U := by
  rintro ⟨t, e⟩ hx
  apply EventuallyEq.iteratedDeriv_eq
  have hc : ContinuousAt (fun y : ℝ => (t, y)) e := by fun_prop
  exact (h.eventuallyEq_of_mem (hU.mem_nhds hx)).comp_tendsto hc

private theorem commute_time (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ F U) (i : ℕ) :
    EqOn (ampD 1 (timeD i F)) (timeD i (ampD 1 F)) U := by
  induction i with
  | zero => intro x _; simp [ampD, timeD]
  | succ i ih =>
    rw [timeD_succ i, timeD_succ i]
    exact (commute hU (timeD_smooth hU hf i)).trans (timeD_congr hU ih 1)

private theorem commute_all (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ F U) (i j : ℕ) :
    EqOn (ampD j (timeD i F)) (timeD i (ampD j F)) U := by
  induction j with
  | zero => intro x _; simp [ampD, timeD]
  | succ j ih =>
    rw [ampD_succ j, ampD_succ j]
    exact (ampD_congr hU ih 1).trans (commute_time hU (ampD_smooth hU hf j) i)

end Mixed

section Taylor

variable {f : ℝ → ℝ} {ε r M : ℝ}

private theorem even_taylor (hf : ∀ y ∈ Icc (-r) r, ContDiffAt ℝ ∞ f y)
    (heven : (fun y => f (-y)) =ᶠ[𝓝 0] f)
    (hbound : ∀ y ∈ Icc (-r) r, |iteratedDeriv 4 f y| ≤ M)
    (hε : |ε| ≤ r) :
    |f ε - f 0 - ε^2 * (iteratedDeriv 2 f 0 / 2)| ≤ M / 24 * ε^4 := by
  by_cases hz : 0 = ε
  · subst ε
    simp
  have h0 : (0 : ℝ) ∈ Icc (-r) r := abs_le.mp (by simpa using (abs_nonneg ε).trans hε)
  have hseg := uIcc_subset_Icc h0 (show ε ∈ Icc (-r) r from abs_le.mp hε)
  have hdiff : ContDiffOn ℝ ((3 : ℕ∞ω) + 1) f (uIcc 0 ε) := by
    intro y hy
    exact ((hf y (hseg hy)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 4)).contDiffWithinAt
  obtain ⟨y, hy, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hz hdiff
  have hu : UniqueDiffOn ℝ (uIcc 0 ε) := uniqueDiffOn_Icc (by grind)
  have hd (j : ℕ) : iteratedDerivWithin j f (uIcc 0 ε) 0 = iteratedDeriv j f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hu ((hf 0 h0).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)) left_mem_uIcc
  have odd₁ := heven.iteratedDeriv_eq 1
  have odd₃ := heven.iteratedDeriv_eq 3
  rw [iteratedDeriv_comp_neg] at odd₁ odd₃
  norm_num [smul_eq_mul] at odd₁ odd₃
  have h₁ : iteratedDeriv 1 f 0 = 0 := by rw [iteratedDeriv_one]; linarith only [odd₁]
  have h₃ : iteratedDeriv 3 f 0 = 0 := by linarith only [odd₃]
  have poly : taylorWithinEval f 3 (uIcc 0 ε) 0 ε =
      f 0 + ε^2 * (iteratedDeriv 2 f 0 / 2) := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval, hd, hd, hd, h₁, h₃]
    norm_num [smul_eq_mul, Nat.factorial]
    ring
  rw [poly, sub_zero] at h
  rw [sub_sub, h]
  norm_num [abs_div, abs_mul, abs_pow, Nat.factorial, Even.pow_abs (by decide : Even 4)]
  have bound := hbound y (hseg (uIoo_subset_uIcc_self hy))
  linarith only [mul_le_mul_of_nonneg_right bound (show 0 ≤ ε^4 by positivity)]

end Taylor

variable {F : ℝ × ℝ → ℝ} {a b r M : ℝ}

local notation "T" => Ioo (0.598 : ℝ) 0.7
local notation "E" => Ioo (-0.00000129 : ℝ) 0.00000129

private theorem zero_mem_amp : (0 : ℝ) ∈ E := by norm_num

private theorem amp_subset (hr : r < 0.00000129) : Icc (-r) r ⊆ E :=
  fun _ hy => ⟨(neg_lt_neg hr).trans_le hy.1, hy.2.trans_lt hr⟩

theorem shearCoeff_smooth (hf : ContDiffOn ℝ ∞ F (T ×ˢ E)) :
    ContDiffOn ℝ ∞ (shearCoeff F) T := by
  intro t ht
  have hd := ampD_smooth (isOpen_Ioo.prod isOpen_Ioo) hf 2
  have h : ContDiffAt ℝ ∞ (ampD 2 F) (t, 0) :=
    hd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨ht, zero_mem_amp⟩)
  exact ((h.comp t (contDiffAt_id.prodMk contDiffAt_const)).div_const 2).contDiffWithinAt

/-- The time derivatives of the coefficient are the quadratic coefficients
of the corresponding time derivatives. -/
theorem iteratedDeriv_shearCoeff (hf : ContDiffOn ℝ ∞ F (T ×ˢ E)) (i : ℕ)
    {t : ℝ} (ht : t ∈ T) :
    iteratedDeriv i (shearCoeff F) t =
      iteratedDeriv 2 (fun e => iteratedDeriv i (fun s => F (s, e)) t) 0 / 2 := by
  have hU : IsOpen (T ×ˢ E) := isOpen_Ioo.prod isOpen_Ioo
  change _ = ampD 2 (timeD i F) (t, 0) / 2
  rw [commute_all hU hf i 2 (show (t, (0 : ℝ)) ∈ T ×ˢ E from ⟨ht, zero_mem_amp⟩)]
  exact iteratedDeriv_div_const (fun s => ampD 2 F (s, 0)) 2

/-- A bound for the fourth amplitude derivative after any number of time
derivatives gives a Taylor bound with the exact factorial denominator. -/
theorem uniform_taylor_of_bound (hf : ContDiffOn ℝ ∞ F (T ×ˢ E))
    (heven : ∀ t ∈ T, ∀ e ∈ E, F (t, -e) = F (t, e))
    (hr : r < 0.00000129) (i : ℕ) {t ε : ℝ} (ht : t ∈ T) (hε : |ε| ≤ r)
    (hbound : ∀ e ∈ Icc (-r) r,
      |iteratedDeriv 4 (fun y => iteratedDeriv i (fun s => F (s, y)) t) e| ≤ M) :
    |iteratedDeriv i (fun s => F (s, ε)) t - iteratedDeriv i (fun s => F (s, 0)) t -
      ε^2 * iteratedDeriv i (shearCoeff F) t| ≤ M / 24 * ε^4 := by
  have hU : IsOpen (T ×ˢ E) := isOpen_Ioo.prod isOpen_Ioo
  have hd := timeD_smooth hU hf i
  rw [iteratedDeriv_shearCoeff hf i ht]
  refine even_taylor (f := fun e => timeD i F (t, e)) ?_ ?_ hbound hε
  · intro y hy
    have h : ContDiffAt ℝ ∞ (timeD i F) (t, y) :=
      hd.contDiffAt (hU.mem_nhds ⟨ht, amp_subset hr hy⟩)
    exact h.comp y (contDiffAt_const.prodMk contDiffAt_id)
  · filter_upwards [isOpen_Ioo.eventually_mem zero_mem_amp] with y hy
    apply EventuallyEq.iteratedDeriv_eq
    filter_upwards [isOpen_Ioo.eventually_mem ht] with s hs
    exact heven s hs y hy

/-- One constant on the closed rectangle for the value and its first two
time derivatives, including the zero amplitude and both signs. -/
theorem uniform_taylor (hf : ContDiffOn ℝ ∞ F (T ×ˢ E))
    (heven : ∀ t ∈ T, ∀ e ∈ E, F (t, -e) = F (t, e))
    (hab : Icc a b ⊆ T) (hr : r < 0.00000129) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, i ≤ 2 → ∀ t ∈ Icc a b, ∀ ε : ℝ, |ε| ≤ r →
      |iteratedDeriv i (fun s => F (s, ε)) t - iteratedDeriv i (fun s => F (s, 0)) t -
        ε^2 * iteratedDeriv i (shearCoeff F) t| ≤ C * ε^4 := by
  have hU : IsOpen (T ×ˢ E) := isOpen_Ioo.prod isOpen_Ioo
  have bounds (i : ℕ) : ∃ M : ℝ, ∀ x ∈ Icc a b ×ˢ Icc (-r) r,
      |ampD 4 (timeD i F) x| ≤ M := by
    have hd := ampD_smooth hU (timeD_smooth hU hf i) 4
    have hc := hd.continuousOn.mono (prod_mono hab (amp_subset hr))
    simpa only [Real.norm_eq_abs] using
      (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  choose M hM using bounds
  let C := max 0 (max (M 0) (max (M 1) (M 2)))
  refine ⟨C / 24, div_nonneg (le_max_left _ _) (by norm_num), ?_⟩
  intro i hi t ht ε hε
  refine uniform_taylor_of_bound hf heven hr i (hab ht) hε ?_
  intro e he
  refine (hM i (t, e) ⟨ht, he⟩).trans ?_
  unfold C
  interval_cases i <;> simp

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.shearCoeff_smooth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.shearCoeff_smooth

/-- info: 'Navier.Shear.Nonlinear.iteratedDeriv_shearCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.iteratedDeriv_shearCoeff

/-- info: 'Navier.Shear.Nonlinear.uniform_taylor_of_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.uniform_taylor_of_bound

/-- info: 'Navier.Shear.Nonlinear.uniform_taylor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.uniform_taylor
