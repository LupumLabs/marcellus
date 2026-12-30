import Max.Hypotheses.PolyMax.Annulus.Distance
import Max.Hypotheses.PolyMax.Annulus.Tensor

/-! # Keeping selected site and strength margins in a multiplicative box

A label off the path may have zero strength. An active label on it
only needs the four-column estimates containing that label. -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {m n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {u : Fin m ↪ Fin n} {M : ℝ}

/-- Quantitative assumptions at the original real array. -/
structure Controlled (p : Fin n → Space) (q : Fin n → ℝ) (u : Fin m ↪ Fin n) (M : ℝ) :
    Prop where
  two : 2 ≤ M
  size : (n:ℝ) ≤ M
  sites : ∀ i, ‖p i‖ ≤ M
  margin : ∀ j, Distance.Marked p M (u j)
  active : ∀ j, q (u j) ≠ 0
  spread : ∀ i j, |q i| ≤ M * |q (u j)|

namespace Controlled

theorem positive (h : Controlled p q u M) : 0 < M := by linarith [h.two]

theorem nearby (h : Controlled p q u M) :
    ∀ᶠ w in 𝓝 p, (∀ i, ‖w i‖ ≤ M^4) ∧ ∀ j, Distance.Marked w (M^4) (u j) := by
  have le : 2*M ≤ M^4 := calc
    2*M ≤ M^2 := by nlinarith [h.two]
    _ ≤ M^4 := pow_le_pow_right₀ (by linarith [h.two]) (by decide)
  apply Eventually.and
  · refine eventually_all.mpr fun i => ?_
    have lt : ‖p i‖ < M^4 := (h.sites i).trans_lt (by linarith [h.positive])
    have cont : ContinuousAt (fun w : Fin n → Space => w i) p := (continuous_apply i).continuousAt
    exact (cont.norm.eventually (gt_mem_nhds lt)).mono
      fun _ l => le_of_lt l
  refine eventually_all.mpr fun j => ?_
  exact ((h.margin j).eventually h.two).mono fun _ c => c.mono le

private theorem upper {a b : Fin n → ℂ} (box : Box n a b) (i : Fin n) :
    ‖b i‖ ≤ n * ‖a i‖ := by
  obtain ⟨z,hz,e⟩ := box i
  rw [e,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hz.2 (norm_nonneg _)

private theorem lower (hn : 0 < n) {a b : Fin n → ℂ} (box : Box n a b) (i : Fin n) :
    ‖a i‖ ≤ n * ‖b i‖ := by
  obtain ⟨z,hz,e⟩ := box i
  rw [e,norm_mul,mul_left_comm,mul_comm (n:ℝ)]
  exact le_mul_of_one_le_right (norm_nonneg _)
    ((inv_le_iff_one_le_mul₀ (by positivity : (0:ℝ) < n)).mp hz.1)

theorem strengths (h : Controlled p q u M) (hn : 0 < n) :
    ∀ᶠ a in 𝓝 (fun i => (q i : ℂ)), ∀ b, Box n a b →
      ∀ j, b (u j) ≠ 0 ∧ ∀ i, ‖b i‖ ≤ M^4 * ‖b (u j)‖ := by
  have near : ∀ᶠ a in 𝓝 (fun i => (q i : ℂ)),
      ∀ i j, ‖a i‖ < 2*M * ‖a (u j)‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have lt : ‖(q i : ℂ)‖ < 2*M * ‖(q (u j) : ℂ)‖ := by
      rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      linarith [h.spread i j,mul_pos h.positive (abs_pos.mpr (h.active j))]
    exact (isOpen_lt (continuous_apply i).norm
      (continuous_const.mul (continuous_apply (u j)).norm)).mem_nhds lt
  filter_upwards [near] with a ha b hb j
  have pos := h.positive
  constructor
  · by_contra he
    have zero : ‖a (u j)‖ = 0 :=
      le_antisymm (by simpa [he] using lower hn hb (u j)) (norm_nonneg _)
    simpa [zero] using ha (u j) j
  intro i
  calc
    ‖b i‖ ≤ n * ‖a i‖ := upper hb i
    _ ≤ M * (2*M * ‖a (u j)‖) :=
      mul_le_mul h.size (ha i j).le (norm_nonneg _) pos.le
    _ ≤ M * (M*M * (M * ‖b (u j)‖)) := by
      have le := (lower hn hb (u j)).trans (mul_le_mul_of_nonneg_right h.size (norm_nonneg _))
      have two := h.two
      gcongr
    _ = M^4 * ‖b (u j)‖ := by ring

end Controlled

end
end Max.Hypotheses.PolyMax.Annulus
