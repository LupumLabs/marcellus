import Max.Hypotheses.PolyMax.Spatial.Nearest.Boundary
import Mathlib.Data.Nat.Sqrt

/-! # A quadratic weight bound at every nearest site

Rescale inversion by the clearance. The sites now lie in the closed
unit ball, with each nearest site on its boundary. No separation,
coplanarity or cosphericity hypothesis is needed.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Planar Finset EuclideanGeometry

set_option autoImplicit false

namespace Spatial

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {a : Fin n}

private theorem nearest_test (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i)
    (nearest : ∀ i, dist x (p a) ≤ dist x (p i))
    (zero : ∀ j < k, iteratedFDeriv ℝ j (field p q) x = 0) :
    (peakFactor k : ℝ) ≤ Kelvin.potential p q x * dist x (p a) / q a ∧
    ((peakFactor k : ℝ) = Kelvin.potential p q x * dist x (p a) / q a →
      ∀ i, dist x (p i) = dist x (p a)) := by
  let d := dist x (p a)
  let u i := d • invSite x (p i)
  let w i := q i / dist x (p i)
  have hd : 0 < d := dist_pos.mpr (away a)
  have wp (i) : 0 < w i := div_pos (pos i) (dist_pos.mpr (away i))
  have norm (i) : ‖u i‖ = d / dist x (p i) := by
    rw [show u i = _ from rfl, norm_smul, Real.norm_of_nonneg hd.le,
      ← dist_zero_right (invSite x (p i)), invSite, dist_inversion_center,
      dist_zero_right, ← dist_eq_norm, one_pow, mul_one_div]
  have inside (i) : ‖u i‖ ≤ 1 := by
    rw [norm, div_le_one (dist_pos.mpr (away i))]
    exact nearest i
  have unit : ‖u a‖ = 1 := (norm a).trans (div_self hd.ne')
  have rule : Rule u w 0 k := by
    simpa only [smul_zero, add_zero, Function.comp_apply] using (field_rule away zero).affine d 0
  have test := rule.boundary_weight wp inside unit
  have eq : Kelvin.potential p q x * dist x (p a) / q a = (∑ i, w i) / w a := by
    change (∑ i, w i) * d / q a = (∑ i, w i) / (q a / d)
    rw [div_div_eq_mul_div]
  rw [eq, le_div_iff₀ (wp a), eq_div_iff (wp a).ne', mul_comm _ (w a)]
  refine ⟨test.1, fun h i => ?_⟩
  have hi := test.2 h i
  rw [norm, div_eq_one_iff_eq (dist_ne_zero.mpr (away i))] at hi
  exact hi.symm

/-- Vanishing field jets through order k−1 bound the weight of every nearest site. -/
theorem nearest_order (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i)
    (nearest : ∀ i, dist x (p a) ≤ dist x (p i))
    (zero : ∀ j < k, iteratedFDeriv ℝ j (field p q) x = 0) :
    (peakFactor k : ℝ) ≤ Kelvin.potential p q x * dist x (p a) / q a :=
  (nearest_test pos away nearest zero).1

/-- Attaining the nearest-site bound forces every site onto the same sphere about x. -/
theorem nearest_rigidity (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i)
    (nearest : ∀ i, dist x (p a) ≤ dist x (p i))
    (zero : ∀ j < k, iteratedFDeriv ℝ j (field p q) x = 0)
    (sharp : (peakFactor k : ℝ) = Kelvin.potential p q x * dist x (p a) / q a) :
    ∀ i, dist x (p i) = dist x (p a) :=
  (nearest_test pos away nearest zero).2 sharp

/-- If a nearest site also has maximum strength, the factor is at most the site count. -/
theorem nearest_maximal (pos : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i)
    (nearest : ∀ i, dist x (p a) ≤ dist x (p i)) (largest : ∀ i, q i ≤ q a)
    (zero : ∀ j < k, iteratedFDeriv ℝ j (field p q) x = 0) :
    peakFactor k ≤ n := by
  have hd := dist_pos.mpr (away a)
  have le : Kelvin.potential p q x ≤ (n : ℝ) * (q a / dist x (p a)) := by
    calc
      _ ≤ ∑ _ : Fin n, q a / dist x (p a) :=
        sum_le_sum fun i _ => div_le_div₀ (pos a).le (largest i) hd (nearest i)
      _ = _ := by simp [nsmul_eq_mul]
  have h := (nearest_order pos away nearest zero).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right le hd.le) (pos a).le)
  rw [mul_assoc, div_mul_cancel₀ _ hd.ne', mul_div_cancel_right₀ _ (pos a).ne'] at h
  exact_mod_cast h

/-- The sharp integer estimate for positive equal charges at arbitrary sites. -/
theorem equal_bound [NeZero n] {b : ℝ} (pos : 0 < b) (away : ∀ i, x ≠ p i)
    (zero : ∀ j < k, iteratedFDeriv ℝ j (field p (fun _ => b)) x = 0) :
    peakFactor k ≤ n := by
  obtain ⟨a, _, ha⟩ := exists_min_image univ (fun i => dist x (p i)) univ_nonempty
  exact nearest_maximal (a := a) (fun _ => pos) away (fun i => ha i (mem_univ i))
    (fun _ => le_rfl) zero

/-- The field order for equal positive charges is strictly below twice the square root. -/
theorem equal_order [NeZero n] {b : ℝ} (pos : 0 < b) (away : ∀ i, x ≠ p i)
    (zero : ∀ j < k, iteratedFDeriv ℝ j (field p (fun _ => b)) x = 0) :
    (k : ℝ) < 2 * Real.sqrt n := by
  have bound := equal_bound pos away zero
  have sq : k^2 < 4 * n := calc
    _ < (2 * (k/2 + 1))^2 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ = 4 * ((k/2+1) * (k/2+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (by omega)).trans bound)
  have h : (k:ℝ)^2 < 4 * (n:ℝ) := by exact_mod_cast sq
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg (n:ℝ),
    Nat.cast_nonneg (α := ℝ) k]

end Spatial

/-- An equal positive configuration has a nonzero field jet before twice
the integer square root, and a corresponding nonzero potential jet. -/
theorem exists_equal_jet {n : ℕ} [NeZero n] {p : Fin n → Space} {x : Space}
    {b : ℝ} (pos : 0 < b) (away : ∀ i, x ≠ p i) :
    ∃ k < 2 * Nat.sqrt n, iteratedFDeriv ℝ k (field p (fun _ => b)) x ≠ 0 ∧
      iteratedFDeriv ℝ (k + 1) (Kelvin.potential p (fun _ => b)) x ≠ 0 := by
  have h : ¬ ∀ j < 2 * Nat.sqrt n, iteratedFDeriv ℝ j (field p (fun _ => b)) x = 0 := by
    intro zero
    have le := Spatial.equal_bound pos away zero
    rw [Spatial.peakFactor, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      show (2 * Nat.sqrt n + 1)/2 = Nat.sqrt n by omega, ← sq] at le
    exact (Nat.lt_succ_sqrt' n).not_ge le
  push Not at h
  obtain ⟨k, hk, hne⟩ := h
  exact ⟨k, hk, hne, (potential_jet_succ_eq_zero_iff away _ k).not.mpr hne⟩

end Max.Hypotheses.PolyMax
