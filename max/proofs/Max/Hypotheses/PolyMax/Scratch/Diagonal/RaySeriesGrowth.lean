import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesPower

/-! # A uniform differentiated recurrence for signed mixtures

Only the initial contracted moments, the bases and their directional
rates enter the bound. Coefficients may vary with position and can be
arbitrarily large. The normalized derivative budget may vanish.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesGrowth

open RaySeriesPower RayRationalJet Finset
set_option autoImplicit false
noncomputable section

variable {ι : Type} [DecidableEq ι] {s : Finset ι} {u c : ι → Space → ℝ}
  {x v : Space} {R a b : ℝ} {f g : Space → ℝ}

def Node (x v : Space) (R : ℝ) (g : Space → ℝ) :=
  Bound x v R g 1 ∧ |g x| ≤ 24/25

theorem relax (hr : 0 ≤ R) (h : Bound x v R f a) (ab : a ≤ b) :
    Bound x v R f b :=
  ⟨h.diff,h.size.trans ab,h.rate.trans (mul_le_mul_of_nonneg_right ab hr)⟩

theorem step (hr : 0 ≤ R) (node : Node x v R g) (h : Bound x v (128*R) f a) :
    Bound x v (128*R) (fun y => g y * f y) (31/32*a) := by
  have p := h.nonneg
  refine ⟨node.1.diff.mul h.diff,?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul (node.2.trans (by norm_num)) h.size (abs_nonneg _) (by norm_num)
  rw [fderiv_fun_mul node.1.diff h.diff,_root_.add_apply,_root_.smul_apply,
    _root_.smul_apply,smul_eq_mul,smul_eq_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul node.2 h.rate (abs_nonneg _) (by norm_num))
    (mul_le_mul h.size node.1.rate (abs_nonneg _) p)).trans ?_
  linarith only [mul_nonneg p hr]

def envelope (n k : ℕ) (a : ℝ) := 256^n * a * (63/64:ℝ)^k

theorem growth (hr : 0 ≤ R) (pa : 0 ≤ a) (node : ∀ i ∈ s, Node x v R (u i))
    (start : ∀ k < s.card, Bound x v (128*R) (term s u c k) a) (k : ℕ) :
    Bound x v (128*R) (term s u c k) (envelope s.card k a) := by
  have pr : 0 ≤ 128*R := by positivity
  induction s using Finset.induction_on generalizing c a k with
  | empty =>
    unfold term
    simp only [sum_empty]
    exact fixed pr (by rw [abs_zero]; unfold envelope; positivity)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at start ⊢
    have ni := node i (mem_insert_self ..)
    have small (j : ℕ) :
        Bound x v (128*R) (term s u (drop i u c) j) (envelope s.card j (2*a)) := by
      apply ih (by positivity) (fun l hl => node l (mem_insert_of_mem hl))
      intro l hl
      rw [lower hi]
      exact relax pr ((start (l+1) (by omega)).sub (step hr ni (start l (by omega))))
        (by linarith)
    induction k with
    | zero =>
      apply relax pr (start 0 (by omega))
      rw [envelope,pow_zero,mul_one]
      exact le_mul_of_one_le_left pa (one_le_pow₀ (by norm_num))
    | succ k hk =>
      rw [higher hi]
      apply relax pr ((small k).add (step hr ni hk))
      simp only [envelope,pow_succ]
      linarith only [show 0 ≤ (256:ℝ)^s.card * a * (63/64:ℝ)^k by positivity]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesGrowth
