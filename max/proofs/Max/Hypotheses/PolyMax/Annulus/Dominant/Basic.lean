import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Recovery

/-! # Geometry with a single dominant source

The same comparison excludes the complement of the weak-site balls
and gives a positive lower bound for the background inside each ball.
No sign condition is used.
-/

namespace Max.Hypotheses.PolyMax.Annulus

open Electrostatics Finset Metric Conditioned.WeakSite

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- A common bound on the geometry and the number of sites, with a power gap
between the leading charge and every other charge. -/
structure Dominant (p : Fin n → Space) (q : Fin n → ℝ) (o : Fin n) (M : ℝ) : Prop where
  large : 4 ≤ M
  size : (n : ℝ) ≤ M
  sep : ∀ i j, i ≠ j → 4 ≤ M * dist (p i) (p j)
  diam : ∀ i j, dist (p i) (p j) ≤ M
  active : q o ≠ 0
  weak : ∀ i, i ≠ o → M^24 * |q i| ≤ |q o|

namespace Dominant

variable {p : Fin n → Space} {q : Fin n → ℝ} {o i : Fin n} {M : ℝ} {x : Space}
    (h : Dominant p q o M)

include h

theorem pos : 0 < M := by linarith [h.large]

theorem leading (i : Fin n) : |q i| ≤ |q o| := by
  by_cases hi : i = o
  · exact hi ▸ le_rfl
  exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith [h.large] : 1 ≤ M)
    (n := 24))).trans (h.weak i hi)

theorem separated (hx : x ∈ closedBall (p i) (1/M)) (j : Fin n) (hj : j ≠ i) :
    1/M < dist x (p j) := by
  have hm := h.pos
  rw [div_lt_iff₀ hm]
  have a := mul_le_mul_of_nonneg_left (dist_triangle (p i) x (p j)) hm.le
  rw [dist_comm (p i) x] at a
  linarith only [a, (le_div_iff₀ hm).mp (mem_closedBall.mp hx), h.sep i j hj.symm]

private theorem weak_norm (ho : 0 < dist x (p o)) (hi : i ≠ o)
    (hy : 1/M ≤ dist x (p i)) :
    ‖source (q i) (x - p i)‖ ≤ (|q o| / dist x (p o)^2) / (2 * M) := by
  have hm := h.pos
  have h₁ : 1 ≤ M := by linarith [h.large]
  have hd := lt_of_lt_of_le (by positivity) hy
  have ratio : dist x (p o) ≤ M^3 * dist x (p i) := by
    have e := mul_le_mul_of_nonneg_left ((div_le_iff₀ hm).mp hy) hm.le
    have f := mul_le_mul_of_nonneg_right
      (show 1 + M^2 ≤ M^3 by nlinarith [mul_le_mul_of_nonneg_right h.large (sq_nonneg M)])
      hd.le
    linarith only [dist_triangle x (p i) (p o), h.diam i o, e, f]
  rw [norm_source _ (sub_ne_zero.mpr (dist_pos.mp hd)), ← dist_eq_norm,
    div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ |q i| * ((M^3 * dist x (p i))^2 * (2 * M)) := by gcongr
    _ = (2 * M^7) * |q i| * dist x (p i)^2 := by ring
    _ ≤ M^24 * |q i| * dist x (p i)^2 := by
      have le : 2 * M^7 ≤ M^24 := by
        calc
          _ ≤ M * M^7 := by gcongr; linarith [h.large]
          _ = M^8 := by ring
          _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)
      gcongr
    _ ≤ _ := by gcongr; exact h.weak i hi

private theorem lower {s : Finset (Fin n)} (mem : o ∈ s) (ho : x ≠ p o)
    (far : ∀ j ∈ s, j ≠ o → 1/M ≤ dist x (p j)) :
    |q o| / dist x (p o)^2 ≤ 2 * ‖∑ j ∈ s, source (q j) (x - p j)‖ := by
  have hm := h.pos
  have hd := dist_pos.mpr ho
  let b := |q o| / dist x (p o)^2
  let f := fun j => source (q j) (x - p j)
  have small : ‖∑ j ∈ s.erase o, f j‖ ≤ b / 2 := by
    have card : ((s.erase o).card : ℝ) ≤ M := by
      exact le_trans (by exact_mod_cast (card_le_univ (s.erase o)).trans_eq (Fintype.card_fin n))
        h.size
    have be : 0 ≤ b := by unfold b; positivity
    apply (norm_sum_le _ _).trans
    apply le_trans (sum_le_sum (s := s.erase o) (g := fun _ => b / (2 * M))
      fun j hj => h.weak_norm hd (mem_erase.mp hj).1
        (far j (mem_erase.mp hj).2 (mem_erase.mp hj).1))
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ b / (2*M))).trans_eq
      (by field_simp)
  have triangle := norm_le_insert' (f o) (∑ j ∈ s, f j)
  rw [← add_sum_erase s f mem, sub_add_cancel_left, norm_neg] at triangle
  have main : ‖f o‖ = b := by
    rw [show f o = source _ _ from rfl, norm_source _ (sub_ne_zero.mpr ho), ← dist_eq_norm]
  rw [main, add_sum_erase s f mem] at triangle
  change b ≤ 2 * ‖∑ j ∈ s, f j‖
  linarith only [triangle, small]

theorem localize (root : Equilibrium p q x) :
    ∃ i, i ≠ o ∧ x ∈ closedBall (p i) (1/M) := by
  by_contra! miss
  have a := h.lower (mem_univ o) (root.1 o)
    (fun i _ hi => (lt_of_not_ge (fun e => miss i hi (mem_closedBall.mpr e))).le)
  have z : ∑ j, source (q j) (x - p j) = 0 := by
    simpa only [field, weight, source, dist_eq_norm] using root.2
  rw [z, norm_zero, mul_zero] at a
  exact (div_pos (abs_pos.mpr h.active) (pow_pos (dist_pos.mpr (root.1 o)) 2)).not_ge a

theorem target_lower (hi : i ≠ o) (hx : x ∈ closedBall (p i) (1/M)) :
    |q o| / M^4 ≤ ‖target p q i x‖ := by
  have hm := h.pos
  have far (j) (hj : j ∈ univ.erase i) := h.separated hx j (mem_erase.mp hj).1
  have mem := mem_erase.mpr ⟨hi.symm, mem_univ o⟩
  have hd := lt_trans (by positivity : 0 < 1/M) (far o mem)
  have b := h.lower mem (dist_pos.mp hd) (fun j hj _ => (far j hj).le)
  rw [target, norm_neg]
  have ub : dist x (p o) ≤ 2 * M := by
    have r : 1/M ≤ M := (div_le_iff₀ hm).mpr (by nlinarith [h.large])
    linarith only [dist_triangle x (p i) (p o), h.diam i o, mem_closedBall.mp hx, r]
  have e : 2 * (|q o| / M^4) ≤ |q o| / dist x (p o)^2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ 2 * |q o| * (2 * M)^2 := by gcongr
      _ = |q o| * (8 * M^2) := by ring
      _ ≤ |q o| * (M^2 * M^2) := by gcongr; nlinarith [h.large]
      _ = _ := by ring
  linarith only [b, e]

end Dominant
end
end Max.Hypotheses.PolyMax.Annulus
