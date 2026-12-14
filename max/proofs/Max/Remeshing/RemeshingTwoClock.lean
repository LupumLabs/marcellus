import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two-clock endpoint displacement in fixed orthogonal coordinates

The `L²` product supplies an exact sum of squared component norms. The argument applies to words
of every finite length in Hilbert spaces of arbitrary dimension. It requires
only the seminormed additive group structure on each component.
-/

namespace Max.RemeshingTwoClock

noncomputable section

open Finset
open scoped BigOperators

set_option autoImplicit false

variable {Y Z : Type*} [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z]

/-- The fixed product norm has square equal to the sum of the two component squared norms. -/
abbrev State (Y Z : Type*) := WithLp 2 (Y × Z)

def drop (u : ℕ → State Y Z) (j : ℕ) : ℝ := ‖u j‖ ^ 2 - ‖u (j+1)‖ ^ 2

def loss (u : ℕ → State Y Z) (m : ℕ) : ℝ := ‖u 0‖ ^ 2 - ‖u m‖ ^ 2

theorem sum_drop (u : ℕ → State Y Z) (m : ℕ) :
    (∑ j ∈ range m, drop u j) = loss u m :=
  Finset.sum_range_sub' (fun j => ‖u j‖ ^ 2) m

/-- Every local bound uses the incoming state in the same fixed pair of spaces. -/
structure Estimates (m : ℕ) (u : ℕ → State Y Z) (a b : ℕ → ℝ) (c C : ℝ) : Prop where
  c_pos : 0 < c
  C_nonneg : 0 ≤ C
  a_nonneg : ∀ j < m, 0 ≤ a j
  b_nonneg : ∀ j < m, 0 ≤ b j
  charge : ∀ j < m, c * (a j * ‖(u j).snd‖^2 + b j * ‖u j‖^2) ≤ drop u j
  slow : ∀ j < m, ‖(u (j+1)).fst - (u j).fst‖ ≤ C * b j * ‖u j‖
  fast : ∀ j < m, ‖(u (j+1)).snd - (u j).snd‖ ≤ C * (a j * ‖(u j).snd‖ + b j * ‖u j‖)

variable {m : ℕ} {u : ℕ → State Y Z} {a b : ℕ → ℝ} {c C : ℝ}

private theorem decreasing {f : ℕ → ℝ} (step : ∀ j < m, f (j+1) ≤ f j)
    {i j : ℕ} (hij : i ≤ j) (hjm : j ≤ m) : f j ≤ f i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (step j (by omega)).trans (ih (by omega))

theorem Estimates.drop_nonneg (h : Estimates m u a b c C) {j : ℕ} (hj : j < m) : 0 ≤ drop u j :=
  (mul_nonneg h.c_pos.le (add_nonneg (mul_nonneg (h.a_nonneg j hj) (sq_nonneg _))
    (mul_nonneg (h.b_nonneg j hj) (sq_nonneg _)))).trans (h.charge j hj)

theorem Estimates.energy_order (h : Estimates m u a b c C) {i j : ℕ} (hij : i ≤ j) (hjm : j ≤ m) :
    ‖u j‖^2 ≤ ‖u i‖^2 :=
  decreasing (f := fun k => ‖u k‖^2) (m := m)
    (fun _ hk => sub_nonneg.mp (h.drop_nonneg hk)) hij hjm

theorem Estimates.loss_nonneg (h : Estimates m u a b c C) : 0 ≤ loss u m :=
  sub_nonneg.mpr (h.energy_order (Nat.zero_le m) le_rfl)

private theorem norm_order (h : Estimates m u a b c C) {i j : ℕ} (hij : i ≤ j) (hjm : j ≤ m) :
    ‖u j‖ ≤ ‖u i‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h.energy_order hij hjm)

private theorem budgets (h : Estimates m u a b c C) :
    (∑ j ∈ range m, a j * ‖(u j).snd‖^2) ≤ loss u m / c ∧
    (∑ j ∈ range m, b j * ‖u j‖^2) ≤ loss u m / c := by
  have pooled := sum_le_sum (fun j hj => h.charge j (mem_range.mp hj))
  rw [← mul_sum, sum_add_distrib, sum_drop] at pooled
  have ha := sum_nonneg (s := range m) (fun j hj => mul_nonneg (h.a_nonneg j (mem_range.mp hj))
    (sq_nonneg ‖(u j).snd‖))
  have hb := sum_nonneg (s := range m) (fun j hj => mul_nonneg (h.b_nonneg j (mem_range.mp hj))
    (sq_nonneg ‖u j‖))
  have total := (le_div_iff₀ h.c_pos).mpr (by simpa [mul_comm c] using pooled)
  exact ⟨by linarith, by linarith⟩

/-- A slow increment controls the change of slow squared norm in units of the actual step loss. -/
private theorem slow_sq_step (h : Estimates m u a b c C) {j : ℕ} (hj : j < m) :
    |‖(u (j+1)).fst‖^2 - ‖(u j).fst‖^2| ≤ (2*C/c) * drop u j := by
  have mass : c * (b j * ‖u j‖^2) ≤ drop u j :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (mul_nonneg (h.a_nonneg j hj) (sq_nonneg _))) h.c_pos.le).trans (h.charge j hj)
  have norms : ‖(u (j+1)).fst‖ + ‖(u j).fst‖ ≤ 2 * ‖u j‖ := by
    have hx := (WithLp.norm_fst_le Y (u (j+1))).trans (norm_order h (Nat.le_succ j) hj)
    linarith only [hx, WithLp.norm_fst_le Y (u j)]
  calc
    _ = |‖(u (j+1)).fst‖ - ‖(u j).fst‖| * (‖(u (j+1)).fst‖ + ‖(u j).fst‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    _ ≤ (C * b j * ‖u j‖) * (2 * ‖u j‖) := mul_le_mul
      ((abs_norm_sub_norm_le _ _).trans (h.slow j hj)) norms
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (mul_nonneg h.C_nonneg (h.b_nonneg j hj)) (norm_nonneg _))
    _ = (2*C/c) * (c * (b j * ‖u j‖^2)) := by field_simp [h.c_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left mass (div_nonneg (by linarith [h.C_nonneg]) h.c_pos.le)

private theorem fast_sq_step (h : Estimates m u a b c C) {j : ℕ} (hj : j < m) :
    |‖(u (j+1)).snd‖^2 - ‖(u j).snd‖^2| ≤ (1+2*C/c) * drop u j := by
  have dec := h.drop_nonneg hj
  have hr := abs_le.mp (slow_sq_step h hj)
  have balance : (‖(u (j+1)).snd‖^2 - ‖(u j).snd‖^2) +
      (‖(u (j+1)).fst‖^2 - ‖(u j).fst‖^2) = -drop u j := by
    rw [drop, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    ring
  apply abs_le.mpr
  constructor <;> nlinarith only [dec, hr.1, hr.2, balance]

private theorem variation_on {f e : ℕ → ℝ} {B : ℝ}
    (step : ∀ j < m, |f (j+1) - f j| ≤ B * (e j - e (j+1)))
    {i j : ℕ} (hij : i ≤ j) (hjm : j ≤ m) :
    |f j - f i| ≤ B * (e i - e j) := by
  have upper := decreasing (f := fun k => f k + B * e k) (m := m)
    (fun k hk => by linarith only [(abs_le.mp (step k hk)).2]) hij hjm
  have lower := decreasing (f := fun k => -f k + B * e k) (m := m)
    (fun k hk => by linarith only [(abs_le.mp (step k hk)).1]) hij hjm
  apply abs_le.mpr
  constructor <;> linarith only [upper, lower]

/-- Every two reached fast energies are close on the scale of the total loss. -/
theorem Estimates.fast_energy_variation (h : Estimates m u a b c C)
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    |‖(u j).snd‖^2 - ‖(u i).snd‖^2| ≤ (1+2*C/c) * loss u m := by
  have cn := h.C_nonneg
  have cp := h.c_pos
  have coef : 0 ≤ 1+2*C/c := by positivity
  have ordered {s t : ℕ} (hst : s ≤ t) (ht : t ≤ m) :
      |‖(u t).snd‖^2 - ‖(u s).snd‖^2| ≤ (1+2*C/c) * loss u m := by
    apply (variation_on (f := fun k => ‖(u k).snd‖^2) (e := fun k => ‖u k‖^2)
      (fun k hk => fast_sq_step h hk) hst ht).trans
    exact mul_le_mul_of_nonneg_left (sub_le_sub (h.energy_order (Nat.zero_le _) (hst.trans ht))
      (h.energy_order ht le_rfl)) coef
  rcases le_total i j with hij | hji
  · exact ordered hij hj
  · rw [abs_sub_comm]; exact ordered hji hi

private theorem norm_endpoint {E : Type*} [SeminormedAddCommGroup E] (f : ℕ → E) (w : ℕ → ℝ)
    (step : ∀ j < m, ‖f (j+1) - f j‖ ≤ w j) : ‖f m - f 0‖ ≤ ∑ j ∈ range m, w j := by
  have h := dist_le_range_sum_of_dist_le (f := f) (d := w) m
    (fun {k} hk => by simpa only [dist_eq_norm, norm_sub_rev (f k)] using step k hk)
  simpa only [dist_eq_norm, norm_sub_rev (f 0)] using h

private theorem product_norm_le (x : State Y Z) : ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  apply Real.sqrt_le_iff.mpr
  exact ⟨add_nonneg (norm_nonneg _) (norm_nonneg _), by nlinarith only [mul_nonneg (norm_nonneg x.fst) (norm_nonneg x.snd)]⟩

/-- If the remaining energy exceeds the total loss, the incoming magnitudes
pay for the entire slow clock variation. -/
private theorem slow_clock (h : Estimates m u a b c C) (small : loss u m < ‖u m‖^2) :
    (∑ j ∈ range m, b j * ‖u j‖) ≤ Real.sqrt (loss u m) / c := by
  have pos : 0 < ‖u m‖ := by
    nlinarith only [h.loss_nonneg, small, norm_nonneg (u m)]
  have root := Real.sqrt_le_iff.mpr ⟨pos.le, small.le⟩
  apply (mul_le_mul_iff_left₀ pos).mp
  calc
    (∑ j ∈ range m, b j * ‖u j‖) * ‖u m‖
        = ∑ j ∈ range m, (b j * ‖u j‖) * ‖u m‖ := Finset.sum_mul ..
    _ ≤ ∑ j ∈ range m, b j * ‖u j‖^2 := by
      apply sum_le_sum
      intro j hj
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_order h (mem_range.mp hj).le le_rfl)
        (mul_nonneg (h.b_nonneg j (mem_range.mp hj)) (norm_nonneg _))
    _ ≤ loss u m / c := (budgets h).2
    _ ≤ Real.sqrt (loss u m) / c * ‖u m‖ := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ h.c_pos.le
      simpa only [← sq, Real.sq_sqrt h.loss_nonneg] using
        mul_le_mul_of_nonneg_left root (Real.sqrt_nonneg (loss u m))

private theorem short_clock (h : Estimates m u a b c C) (short : (∑ j ∈ range m, a j) ≤ 1) :
    (∑ j ∈ range m, a j * ‖(u j).snd‖) ≤ Real.sqrt (loss u m) / Real.sqrt c := by
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul (range m)
    (f := a) (g := fun j => a j * ‖(u j).snd‖^2) (r := fun j => a j * ‖(u j).snd‖)
    (fun j hj => h.a_nonneg j (mem_range.mp hj))
    (fun j hj => mul_nonneg (h.a_nonneg j (mem_range.mp hj)) (sq_nonneg _))
    (fun j _ => by ring_nf; rfl)
  have nonneg : 0 ≤ ∑ j ∈ range m, a j * ‖(u j).snd‖^2 :=
    sum_nonneg (fun j hj => mul_nonneg (h.a_nonneg j (mem_range.mp hj)) (sq_nonneg _))
  rw [← Real.sqrt_div h.loss_nonneg]
  apply Real.le_sqrt_of_sq_le
  exact cs.trans ((mul_le_of_le_one_left nonneg short).trans (budgets h).1)

/-- A long fast clock must visit at least one small incoming fast state. -/
theorem Estimates.small_incoming (h : Estimates m u a b c C)
    (long : 1 ≤ ∑ j ∈ range m, a j) : ∃ j < m, ‖(u j).snd‖^2 ≤ loss u m / c := by
  have nonempty : (range m).Nonempty := by
    by_contra! empty
    simp [empty] at long
    linarith
  obtain ⟨j, hj, least⟩ := (range m).exists_min_image (fun k => ‖(u k).snd‖^2) nonempty
  refine ⟨j, mem_range.mp hj, ?_⟩
  calc
    ‖(u j).snd‖^2 ≤ (∑ k ∈ range m, a k) * ‖(u j).snd‖^2 :=
      le_mul_of_one_le_left (sq_nonneg _) long
    _ = _ := sum_mul ..
    _ ≤ ∑ k ∈ range m, a k * ‖(u k).snd‖^2 :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (least k hk) (h.a_nonneg k (mem_range.mp hk))
    _ ≤ _ := (budgets h).1

/-- The three terms correspond to large total loss, a short fast clock, and a long fast clock. -/
def constant (c C : ℝ) : ℝ := max (2 * Real.sqrt 2)
  (max (C / Real.sqrt c + 2*C/c) (2 * Real.sqrt (1 + (2*C+1)/c) + C/c))

/-- Comparison with the original two-clock constant. -/
theorem constant_le_report (hc : 0 < c) (hC : 0 ≤ C) :
    constant c C ≤ max (2 * Real.sqrt 2)
      (max (C / Real.sqrt c + 2 * Real.sqrt 2 * C / c)
        (2 * Real.sqrt (1 + (4*C+1)/c) + Real.sqrt 2 * C / c)) := by
  have root : (1:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have scaled := mul_le_mul_of_nonneg_right root hC
  apply max_le_max le_rfl
  apply max_le_max
  · apply add_le_add_right
    apply div_le_div_of_nonneg_right _ hc.le
    linarith only [scaled]
  · apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.sqrt_le_sqrt
      apply add_le_add_right
      exact div_le_div_of_nonneg_right (by linarith) hc.le
    · exact div_le_div_of_nonneg_right (by simpa using scaled) hc.le

/-- All finite words in fixed coordinates, with their actual unnormalized endpoint energies. -/
theorem endpoint_bound (h : Estimates m u a b c C) :
    ‖u m - u 0‖ ≤ constant c C * Real.sqrt (loss u m) := by
  let D := loss u m
  have D0 : 0 ≤ D := h.loss_nonneg
  have root0 := Real.sqrt_nonneg D
  have cn := h.C_nonneg
  have cp := h.c_pos
  by_cases large : ‖u m‖^2 ≤ D
  · have initial : ‖u 0‖ ≤ Real.sqrt 2 * Real.sqrt D := by
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      apply Real.le_sqrt_of_sq_le
      dsimp [D, loss] at large ⊢
      linarith
    calc
      ‖u m - u 0‖ ≤ ‖u m‖ + ‖u 0‖ := norm_sub_le _ _
      _ ≤ (2 * Real.sqrt 2) * Real.sqrt D := by
        linarith only [norm_order h (Nat.zero_le m) le_rfl, initial]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) root0
  have pooled := slow_clock h (lt_of_not_ge large)
  have slow : ‖(u m).fst - (u 0).fst‖ ≤ C * (Real.sqrt D / c) := by
    apply (norm_endpoint (fun j => (u j).fst) (fun j => C * b j * ‖u j‖) h.slow).trans
    simp only [mul_assoc, ← mul_sum]
    exact mul_le_mul_of_nonneg_left pooled cn
  have splitNorm : ‖u m-u 0‖ ≤ ‖(u m).fst-(u 0).fst‖ + ‖(u m).snd-(u 0).snd‖ :=
    product_norm_le _
  by_cases short : (∑ j ∈ range m, a j) ≤ 1
  · have fast : ‖(u m).snd - (u 0).snd‖ ≤ C * (Real.sqrt D / Real.sqrt c + Real.sqrt D / c) := by
      apply (norm_endpoint (fun j => (u j).snd)
        (fun j => C * (a j * ‖(u j).snd‖ + b j * ‖u j‖)) h.fast).trans
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (short_clock h short) pooled) cn
    calc
      _ ≤ C * (Real.sqrt D / c) + C * (Real.sqrt D / Real.sqrt c + Real.sqrt D / c) :=
        splitNorm.trans (add_le_add slow fast)
      _ = (C / Real.sqrt c + 2*C/c) * Real.sqrt D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) root0
  · obtain ⟨j, hj, low⟩ := h.small_incoming (le_of_not_ge short)
    have mult : 0 ≤ 1+(2*C+1)/c := by positivity
    have bound (k : ℕ) (hk : k ≤ m) : ‖(u k).snd‖ ≤ Real.sqrt (1+(2*C+1)/c) * Real.sqrt D := by
      rw [← Real.sqrt_mul mult]
      apply Real.le_sqrt_of_sq_le
      have diff := (le_abs_self _).trans (h.fast_energy_variation hj.le hk)
      have algebra : D / c + (1+2*C/c)*D = (1+(2*C+1)/c)*D := by field_simp; ring
      rw [← algebra]
      linarith only [low, diff]
    calc
      _ ≤ C * (Real.sqrt D / c) + (‖(u m).snd‖ + ‖(u 0).snd‖) :=
        splitNorm.trans (add_le_add slow (norm_sub_le _ _))
      _ ≤ C * (Real.sqrt D / c) + 2 * (Real.sqrt (1+(2*C+1)/c) * Real.sqrt D) := by
        linarith only [bound m le_rfl, bound 0 (Nat.zero_le m)]
      _ = (2 * Real.sqrt (1+(2*C+1)/c) + C/c) * Real.sqrt D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) root0

theorem endpoint_bound_sum (h : Estimates m u a b c C) :
    ‖u m - u 0‖ ≤ constant c C * Real.sqrt (∑ j ∈ range m, drop u j) := by
  rw [sum_drop]
  exact endpoint_bound h

end
end Max.RemeshingTwoClock

/-- info: 'Max.RemeshingTwoClock.endpoint_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingTwoClock.endpoint_bound
