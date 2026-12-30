import Max.Hypotheses.PolyMax.Annulus.Probe.Moments
import Max.Hypotheses.PolyMax.Annulus.Probe.Frame

/-! # Uniform cost of a prescribed jet correction on a core -/

namespace Max.Hypotheses.PolyMax.Annulus.Probe

open Finset ComplexDegree

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {M δ : ℝ} {p : Fin n → Space} {o : Fin n}
  {t : Fin 10 → ℕ} {x : Space} {f : V} {h : ℂ}

private theorem target_bound (big : 8 ≤ M) (small : ‖x‖ ≤ 2*M)
    (force : ∀ j, ‖f j‖ ≤ δ) (pert : ‖h‖ ≤ δ) (d : ℕ) :
    ‖target (embed x) f h d‖ ≤ M^3 * δ := by
  have pos := (norm_nonneg h).trans pert
  have room : (2 + 8*M)*δ ≤ M^3*δ := by
    apply mul_le_mul_of_nonneg_right _ pos
    nlinarith [mul_nonneg (show 0 ≤ M-8 by linarith) (sq_nonneg M)]
  have X (j) : ‖embed x j‖ ≤ 2*M := (Distance.coord_le x j).trans small
  have term (j) : ‖embed x j * h‖ ≤ 2*M*δ := by
    rw [norm_mul]
    exact mul_le_mul (X j) pert (norm_nonneg _) (by positivity)
  have b := (norm_add_le _ _).trans (add_le_add (force 0) (term 0))
  apply le_trans _ room
  unfold target
  split
  · nlinarith
  split
  · nlinarith
  split
  · rw [sub_mul,one_mul]
    refine (norm_add_le _ _).trans ((add_le_add (force 1)
      ((norm_sub_le _ _).trans (add_le_add (term 1) pert))).trans ?_)
    nlinarith
  split
  · rw [mul_assoc]
    have third : ‖3 * (embed x 2 * h)‖ ≤ 3 * (2*M*δ) := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (term 2) (norm_nonneg (3:ℂ))).trans_eq
        (by norm_num)
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (force 2) third)) b).trans ?_)
    linarith
  rw [norm_zero]
  positivity

/-- Convert a cleared coefficient to an actual charge by restoring five
powers of physical distance. -/
def restore (x : Space) (t : Fin 10 → ℕ) (c : Fin 10 → ℂ) (i : Fin 10) : ℂ :=
  c i * (‖x - curve (t i)‖:ℂ)^5

theorem correction (big : 8 ≤ M) (frame : Frame p o M t) (small : ‖x‖ ≤ 2*M)
    (force : ∀ j, ‖f j‖ ≤ δ) (pert : ‖h‖ ≤ δ) :
    ∃ c : Fin 10 → ℂ, (∀ d, d < 10 → moment t c d = target (embed x) f h d) ∧
      ∀ i, ‖restore x t c i‖ ≤ M^14000 * δ := by
  have unit : 1 ≤ M := by linarith
  have pos := (norm_nonneg h).trans pert
  have high := big.trans (le_self_pow₀ unit (show 10 ≠ 0 by decide))
  obtain ⟨c,law,bd⟩ := interpolate high le_rfl frame.inj frame.cap
    (fun i => target (embed x) f h i.val) (fun _ => target_bound big small force pert _)
  refine ⟨c,fun d hd => law ⟨d,hd⟩,fun i => ?_⟩
  have dist : ‖x - curve (t i)‖ ≤ M^41 := by
    have y := curve_upper high (frame.cap i)
    rw [← pow_mul] at y
    calc
      _ ≤ ‖x‖ + ‖curve (t i)‖ := norm_sub_le _ _
      _ ≤ 2*M + M^40 := add_le_add small y
      _ ≤ 3*M^40 := by linarith [le_self_pow₀ unit (show 40 ≠ 0 by decide)]
      _ ≤ M*M^40 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = M^41 := (pow_succ' M 40).symm
  rw [restore,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  apply (mul_le_mul (bd i) (pow_le_pow_left₀ (norm_nonneg _) dist 5)
    (by positivity) ((norm_nonneg _).trans (bd i))).trans
  rw [← pow_mul,← pow_mul,← mul_assoc,mul_right_comm,← pow_add,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ unit (by decide)) pos

end
end Max.Hypotheses.PolyMax.Annulus.Probe
