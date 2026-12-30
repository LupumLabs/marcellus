import Max.Hypotheses.PolyMax.Doubling.Moments

/-! # The two families on a shell

The interior sites supply the singular radial powers. Their moments
use direct projected displacements. Two sampled radii separate these
from the regular powers, even for exact cancellation at one radius.
-/

namespace Max.Hypotheses.PolyMax

open Complex Electrostatics
set_option autoImplicit false
noncomputable section

namespace NullDirection

variable (z : NullDirection) {ι : Type*} [Fintype ι] {p : ι → Space} {x : Space} {t : ℝ}

/-- Angular moments from the inner sites, with center `x` and radius `t`.
Moving all sources by `b` is equivalent to moving the center by `-b`
while keeping the reference radius fixed. -/
def innerMoment (p : ι → Space) (q : ι → ℝ) (x b : Space) (t : ℝ) (k : ℕ) : ℂ :=
  fderiv ℝ (fun y => ∑ i, (q i / t : ℝ) * (z.coord (p i - y) / (t : ℂ)) ^ k) x (-b)

theorem inner_recurrence (unit : ‖z.u‖ = 1) (ht : 0 < t)
    (near : ∀ i, dist x (p i) ≤ t/8) (q : ι → ℝ) (b : Space) :
    Doubling.Recurrence (1/8) (2 * Fintype.card ι) (z.innerMoment p q x b t) := by
  refine Doubling.Recurrence.derivative_sum (a := fun i _ => (q i / t : ℝ))
    (w := fun i y => z.coord (p i - y) / (t : ℂ))
    (fun i => differentiableAt_const _) ?_ ?_ _
  · intro i
    simp only [div_eq_mul_inv]
    exact (z.coord.differentiableAt.comp x
      ((differentiableAt_const (p i)).sub differentiableAt_id)).mul_const _
  · intro i
    rw [norm_div, Complex.norm_of_nonneg ht.le, div_le_iff₀ ht]
    specialize near i
    rw [dist_comm, dist_eq_norm] at near
    exact (z.coord_norm_le unit _).trans (by linarith)

end NullDirection

namespace Doubling

/-- Radial combination at a relative radius `s`. -/
def layer (P Q : ℕ → ℂ) (s : ℝ) (j : ℕ) : ℂ :=
  (s : ℂ) ^ j * P j + Q j / (s : ℂ) ^ (j+1)

variable {P Q : ℕ → ℂ} {m n : ℕ} {B : ℝ}

/-- Stable separation of the two homogeneous powers at all orders. -/
theorem separate {j : ℕ} (one : ‖layer P Q 1 j‖ ≤ B) (two : ‖layer P Q 2 j‖ ≤ B) :
    ‖P j‖ ≤ 3 * B ∧ ‖Q j‖ ≤ 4 * B := by
  have hb := le_trans (norm_nonneg _) one
  have hx : ‖P j + Q j‖ ≤ B := by simpa [layer] using one
  have y : ‖(2 : ℂ) ^ j * P j + Q j / (2 : ℂ) ^ (j+1)‖ ≤ B := by simpa [layer] using two
  have a : ‖P j‖ ≤ B + ‖Q j‖ / 2 := by
    have p := norm_sub_le ((2 : ℂ) ^ j * P j + Q j / (2 : ℂ) ^ (j+1))
      (Q j / (2 : ℂ) ^ (j+1))
    rw [add_sub_cancel_right, norm_mul, norm_pow, norm_div, norm_pow, norm_ofNat] at p
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ≤ 2 ^ (j+1) := by rw [pow_succ]; linarith
    exact (le_mul_of_one_le_left (norm_nonneg _) h1).trans
      (p.trans (add_le_add y (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) h2)))
  have b : ‖Q j‖ ≤ B + ‖P j‖ := by
    have p := norm_sub_le (P j + Q j) (P j)
    rw [add_sub_cancel_left] at p
    exact p.trans (add_le_add_left hx _)
  constructor <;> linarith

/-- At every relative radius between one half and two, both families
are controlled by finitely many sampled combined moments. -/
theorem layer_decay (hp : Recurrence (1/8) m P) (hq : Recurrence (1/8) n Q)
    (hb : 0 ≤ B)
    (samples : ∀ j < max m n, ‖layer P Q 1 j‖ ≤ B ∧ ‖layer P Q 2 j‖ ≤ B)
    {s : ℝ} (lo : 1/2 ≤ s) (hi : s ≤ 2) (k : ℕ) :
    ‖layer P Q s k‖ ≤ 11 * 16 ^ max m n * B * (1/2) ^ k := by
  have h1 := hp.decay (B := 3*B) (by positivity) (fun j hj =>
    (separate (samples j (lt_max_of_lt_left hj)).1 (samples j (lt_max_of_lt_left hj)).2).1) k
  have h2 := hq.decay (B := 4*B) (by positivity) (fun j hj =>
    (separate (samples j (lt_max_of_lt_right hj)).1 (samples j (lt_max_of_lt_right hj)).2).2) k
  have hs : 0 < s := by linarith
  unfold layer
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_of_nonneg hs.le]
  have left : s ^ k * ‖P k‖ ≤ 2 ^ k * (16 ^ max m n * (3*B) * (1/4) ^ k) := by
    apply mul_le_mul (pow_le_pow_left₀ hs.le hi _) _ (norm_nonneg _) (by positivity)
    exact h1.trans (by gcongr <;> norm_num)
  have right : ‖Q k‖ / s ^ (k+1) ≤ (16 ^ max m n * (4*B) * (1/4) ^ k) * 2 ^ (k+1) := by
    rw [div_eq_mul_inv, ← inv_pow]
    apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) ((inv_le_iff_one_le_mul₀ hs).mpr
      (by linarith)) _) (by positivity) (by positivity)
    exact h2.trans (by gcongr <;> norm_num)
  refine (add_le_add left right).trans (le_of_eq ?_)
  rw [show (1/2 : ℝ) = 2 * (1/4) by norm_num, mul_pow, pow_succ]
  ring

end Doubling
end
end Max.Hypotheses.PolyMax
