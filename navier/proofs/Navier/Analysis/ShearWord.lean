import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Mixed derivative estimates for the stationary shear equations

A word lists the outermost derivative first. False differentiates in time,
true in signed amplitude. The weight accounts for the two different scales.
-/

namespace Navier.Shear.Nonlinear.Jet

open Filter
open scoped ContDiff Topology

set_option autoImplicit false
noncomputable section

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def D : List Bool → (ℝ × ℝ → X) → ℝ × ℝ → X
  | [], f => f
  | b :: w, f => fun p => fderiv ℝ (D w f) p (if b then (0, 1) else (1, 0))

def W : List Bool → ℝ
  | [] => 1
  | b :: w => (if b then 10^10 else 10^6) * W w

theorem W_pos (w : List Bool) : 0 < W w := by
  induction w with
  | nil => simp [W]
  | cons b w ih => cases b <;> simp only [W, Bool.false_eq_true, ↓reduceIte] <;> positivity

theorem W_append (u v : List Bool) : W (u ++ v) = W u * W v := by
  induction u with
  | nil => simp [W]
  | cons b w ih => simp only [List.cons_append, W, ih, mul_assoc]

variable {f h : ℝ × ℝ → X} {g : ℝ × ℝ → Y} {p : ℝ × ℝ}

theorem D_append (u v : List Bool) (f : ℝ × ℝ → X) : D (u ++ v) f = D u (D v f) := by
  induction u with
  | nil => rfl
  | cons b w ih => simp only [List.cons_append, D, ih]

theorem D_smooth (w : List Bool) (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (D w f) p := by
  induction w with
  | nil => exact hf
  | cons b w ih => exact (ih.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem near_diff (hf : ContDiffAt ℝ ∞ f p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q := by
  have h : ContDiffAt ℝ 1 f p := hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)
  filter_upwards [h.eventually (by simp)] with q hq
  exact hq.differentiableAt_one

theorem D_congr (w : List Bool) (heq : f =ᶠ[𝓝 p] h) : D w f p = D w h p := by
  suffices D w f =ᶠ[𝓝 p] D w h from this.eq_of_nhds
  induction w with
  | nil => exact heq
  | cons b w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with q hq
    simp only [D, hq]

theorem D_add (w : List Bool) (hf : ContDiffAt ℝ ∞ f p) (hh : ContDiffAt ℝ ∞ h p) :
    D w (fun q => f q + h q) p = D w f p + D w h p := by
  induction w using List.reverseRecOn generalizing f h with
  | nil => rfl
  | append_singleton w b ih =>
    rw [D_append, D_append w [b] f, D_append w [b] h, ← ih (D_smooth _ hf) (D_smooth _ hh)]
    apply D_congr
    filter_upwards [near_diff hf, near_diff hh] with q hq hr
    simp only [D, fderiv_fun_add hq hr, add_apply]

theorem D_sub (w : List Bool) (hf : ContDiffAt ℝ ∞ f p) (hh : ContDiffAt ℝ ∞ h p) :
    D w (fun q => f q - h q) p = D w f p - D w h p := by
  induction w using List.reverseRecOn generalizing f h with
  | nil => rfl
  | append_singleton w b ih =>
    rw [D_append, D_append w [b] f, D_append w [b] h, ← ih (D_smooth _ hf) (D_smooth _ hh)]
    apply D_congr
    filter_upwards [near_diff hf, near_diff hh] with q hq hr
    simp only [D, fderiv_fun_sub hq hr, sub_apply]

theorem D_clm (w : List Bool) (L : X →L[ℝ] Y) (hf : ContDiffAt ℝ ∞ f p) :
    D w (fun q => L (f q)) p = L (D w f p) := by
  induction w using List.reverseRecOn generalizing f with
  | nil => rfl
  | append_singleton w b ih =>
    rw [D_append, D_append w [b] f, ← ih (D_smooth _ hf)]
    apply D_congr
    filter_upwards [near_diff hf] with q hq
    have he : fderiv ℝ (fun y => L (f y)) q = L ∘L fderiv ℝ f q :=
      (L.hasFDerivAt.comp q hq.hasFDerivAt).fderiv
    simp only [D, he, ContinuousLinearMap.comp_apply]

theorem D_const {w : List Bool} (hw : w ≠ []) (x : X) (p : ℝ × ℝ) :
    D w (fun _ => x) p = 0 := by
  induction w generalizing p with
  | nil => contradiction
  | cons b w ih =>
    rw [D]
    by_cases he : w = []
    · simp [he, D]
    · rw [show D w (fun _ => x) = (fun _ => 0) from funext (ih he)]
      simp

section Product

variable (B : X →L[ℝ] Y →L[ℝ] Z) {a b c : ℝ}

private theorem split_word (w : List Bool) (k : Bool)
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) :
    D (w ++ [k]) (fun q => B (f q) (g q)) p =
      D w (fun q => B (D [k] f q) (g q)) p + D w (fun q => B (f q) (D [k] g q)) p := by
  have h₁ : ContDiffAt ℝ ∞ (fun q => B (D [k] f q) (g q)) p :=
    (B.contDiff.contDiffAt.comp p (D_smooth _ hf)).clm_apply hg
  have h₂ : ContDiffAt ℝ ∞ (fun q => B (f q) (D [k] g q)) p :=
    (B.contDiff.contDiffAt.comp p hf).clm_apply (D_smooth _ hg)
  rw [D_append, ← D_add w h₁ h₂]
  apply D_congr
  filter_upwards [near_diff hf, near_diff hg] with q hq hr
  have hB : HasFDerivAt (fun y => B (f y)) (B ∘L fderiv ℝ f q) q :=
    B.hasFDerivAt.comp q hq.hasFDerivAt
  simp only [D, fderiv_clm_apply hB.differentiableAt hr, hB.fderiv,
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_comm]

private theorem shift_bound {w : List Bool} {k : Bool}
    (h : ∀ u : List Bool, 0 < u.length → u.length ≤ (w ++ [k]).length →
      ‖D u f p‖ ≤ a * W u) :
    ∀ u : List Bool, u.length ≤ w.length → ‖D u (D [k] f) p‖ ≤ a * W [k] * W u := by
  intro u hu
  rw [← D_append, mul_right_comm, mul_assoc, ← W_append]
  apply h
  · simp
  · simpa

variable (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
  (hB : ∀ x y, ‖B x y‖ ≤ c * ‖x‖ * ‖y‖)
  (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p)

include ha hb hc hB hf hg

private theorem full_bound (w : List Bool)
    (hf' : ∀ u : List Bool, u.length ≤ w.length → ‖D u f p‖ ≤ a * W u)
    (hg' : ∀ u : List Bool, u.length ≤ w.length → ‖D u g p‖ ≤ b * W u) :
    ‖D w (fun q => B (f q) (g q)) p‖ ≤ 2^w.length * c * a * b * W w := by
  induction w using List.reverseRecOn generalizing a b f g with
  | nil =>
    have h₁ : ‖f p‖ ≤ a := by simpa [D, W] using hf' [] le_rfl
    have h₂ : ‖g p‖ ≤ b := by simpa [D, W] using hg' [] le_rfl
    simpa [D, W] using (hB (f p) (g p)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hc) h₂ (norm_nonneg _) (mul_nonneg hc ha))
  | append_singleton w k ih =>
    rw [split_word B w k hf hg]
    have h₁ := ih (mul_nonneg ha (W_pos [k]).le) hb (D_smooth [k] hf) hg
      (shift_bound (fun u _ hu => hf' u hu)) (fun u hu => hg' u (by simp; omega))
    have h₂ := ih ha (mul_nonneg hb (W_pos [k]).le) hf (D_smooth [k] hg)
      (fun u hu => hf' u (by simp; omega)) (shift_bound (fun u _ hu => hg' u hu))
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [W_append, List.length_append, List.length_singleton, pow_succ]
    exact le_of_eq (by ring)

private theorem left_bound (w : List Bool)
    (hf' : ∀ u : List Bool, u.length < w.length → ‖D u f p‖ ≤ a * W u)
    (hg' : ∀ u : List Bool, 0 < u.length → u.length ≤ w.length → ‖D u g p‖ ≤ b * W u) :
    ‖D w (fun q => B (f q) (g q)) p - B (D w f p) (g p)‖ ≤ 2^w.length * c * a * b * W w := by
  induction w using List.reverseRecOn generalizing a f with
  | nil =>
    simp only [D, sub_self, norm_zero, W]
    positivity
  | append_singleton w k ih =>
    rw [split_word B w k hf hg, D_append, add_sub_right_comm]
    have h₁ := ih (mul_nonneg ha (W_pos [k]).le) (D_smooth [k] hf)
      (fun u hu => by
        rw [← D_append, mul_right_comm, mul_assoc, ← W_append]
        apply hf'
        simpa)
      (fun u hu hv => hg' u hu (by simp; omega))
    have h₂ := full_bound B ha (mul_nonneg hb (W_pos [k]).le) hc hB hf (D_smooth [k] hg) w
      (fun u hu => hf' u (by simp; omega)) (shift_bound hg')
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [W_append, List.length_append, List.length_singleton, pow_succ]
    exact le_of_eq (by ring)

/-- After removing the two highest derivatives there are at most 64 terms.
Only nonempty words strictly shorter than the original enter the bound. -/
theorem D_bilinear {w : List Bool} (hw : 0 < w.length) (hw6 : w.length ≤ 6)
    (hf' : ∀ u : List Bool, 0 < u.length → u.length < w.length → ‖D u f p‖ ≤ a * W u)
    (hg' : ∀ u : List Bool, 0 < u.length → u.length < w.length → ‖D u g p‖ ≤ b * W u) :
    ‖D w (fun q => B (f q) (g q)) p - (B (D w f p) (g p) + B (f p) (D w g p))‖ ≤
      64 * c * a * b * W w := by
  cases w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton w k =>
    have h₁ := left_bound B (mul_nonneg ha (W_pos [k]).le) hb hc hB (D_smooth [k] hf) hg w
      (fun u hu => by
        rw [← D_append, mul_right_comm, mul_assoc, ← W_append]
        exact hf' _ (by simp) (by simpa))
      (fun u hu hv => hg' u hu (by simp; omega))
    have h₂ := left_bound B.flip (mul_nonneg hb (W_pos [k]).le) ha hc
      (fun y x => by rw [mul_right_comm]; exact hB x y) (D_smooth [k] hg) hf w
      (fun u hu => by
        rw [← D_append, mul_right_comm, mul_assoc, ← W_append]
        exact hg' _ (by simp) (by simpa))
      (fun u hu hv => hf' u hu (by simp; omega))
    simp only [ContinuousLinearMap.flip_apply] at h₂
    rw [split_word B w k hf hg, D_append w [k] f, D_append w [k] g, add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    have hs : (2 : ℝ)^(w ++ [k]).length ≤ 64 := by
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw6).trans (by norm_num)
    refine le_trans (b := 2^(w ++ [k]).length * c * a * b * W (w ++ [k])) ?_ ?_
    · rw [W_append, List.length_append, List.length_singleton, pow_succ]
      exact le_of_eq (by ring)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hc) ha) hb) (W_pos _).le

end Product


private theorem D_time (i : ℕ) (hf : ContDiffAt ℝ ∞ f p) :
    D (List.replicate i false) f =ᶠ[𝓝 p]
      fun q => iteratedDeriv i (fun t => f (t, q.2)) q.1 := by
  induction i with
  | zero => simp [D]
  | succ i ih =>
    filter_upwards [near_diff (D_smooth (List.replicate i false) hf),
      eventually_eventually_nhds.mpr ih] with q hd hq
    rw [List.replicate_succ, D, iteratedDeriv_succ]
    have hc : ContinuousAt (fun t : ℝ => (t, q.2)) q.1 := by fun_prop
    have heq : (fun t => D (List.replicate i false) f (t, q.2)) =ᶠ[𝓝 q.1]
        iteratedDeriv i (fun t => f (t, q.2)) := hc.eventually hq
    rw [← heq.deriv_eq]
    exact (hd.hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv.symm

private theorem D_amp (j : ℕ) (hf : ContDiffAt ℝ ∞ f p) :
    D (List.replicate j true) f =ᶠ[𝓝 p]
      fun q => iteratedDeriv j (fun e => f (q.1, e)) q.2 := by
  induction j with
  | zero => simp [D]
  | succ j ih =>
    filter_upwards [near_diff (D_smooth (List.replicate j true) hf),
      eventually_eventually_nhds.mpr ih] with q hd hq
    rw [List.replicate_succ, D, iteratedDeriv_succ]
    have hc : ContinuousAt (fun e : ℝ => (q.1, e)) q.2 := by fun_prop
    have heq : (fun e => D (List.replicate j true) f (q.1, e)) =ᶠ[𝓝 q.2]
        iteratedDeriv j (fun e => f (q.1, e)) := hc.eventually hq
    rw [← heq.deriv_eq]
    exact (hd.hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))).deriv.symm

/-- Differentiate in time first, then in signed amplitude. -/
theorem D_time_amp (i j : ℕ) (hf : ContDiffAt ℝ ∞ f p) :
    D (List.replicate j true ++ List.replicate i false) f p =
      iteratedDeriv j (fun e => iteratedDeriv i (fun t => f (t, e)) p.1) p.2 := by
  rw [D_append, (D_amp j (D_smooth _ hf)).eq_of_nhds]
  apply EventuallyEq.iteratedDeriv_eq
  have hc : ContinuousAt (fun e : ℝ => (p.1, e)) p.2 := by fun_prop
  exact hc.eventually (D_time i hf)

end
end Navier.Shear.Nonlinear.Jet

/-- info: 'Navier.Shear.Nonlinear.Jet.W_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Jet.W_pos

/-- info: 'Navier.Shear.Nonlinear.Jet.W_append' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Jet.W_append

/-- info: 'Navier.Shear.Nonlinear.Jet.D_append' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Jet.D_append

/-- info: 'Navier.Shear.Nonlinear.Jet.D_smooth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Jet.D_smooth

/-- info: 'Navier.Shear.Nonlinear.Jet.D_congr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Jet.D_congr

/-- info: 'Navier.Shear.Nonlinear.Jet.D_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Jet.D_add

/-- info: 'Navier.Shear.Nonlinear.Jet.D_sub' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Jet.D_sub

/-- info: 'Navier.Shear.Nonlinear.Jet.D_clm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Jet.D_clm

/-- info: 'Navier.Shear.Nonlinear.Jet.D_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Jet.D_const

/-- info: 'Navier.Shear.Nonlinear.Jet.D_bilinear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Jet.D_bilinear

/-- info: 'Navier.Shear.Nonlinear.Jet.D_time_amp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Jet.D_time_amp
