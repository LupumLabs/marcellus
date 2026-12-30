import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Exponential growth of sums with repeated characteristic roots

A first difference removes one characteristic root. Bounding the new
initial segment costs a factor of two. The bound is independent of how
close the roots are and admits repeated roots and arbitrary coefficients.
-/

namespace Max.Hypotheses.PolyMax.Doubling

set_option autoImplicit false
noncomputable section

/-- Shift minus multiplication by a characteristic root. -/
def diff (z : ℂ) (u : ℕ → ℂ) (j : ℕ) := u (j+1) - z * u j

/-- A product of `m` first differences with roots of norm at most `ρ`
annihilates the sequence. -/
inductive Recurrence (ρ : ℝ) : ℕ → (ℕ → ℂ) → Prop
  | zero : Recurrence ρ 0 0
  | step {u : ℕ → ℂ} {m : ℕ} (z : ℂ) (hz : ‖z‖ ≤ ρ)
      (rest : Recurrence ρ m (diff z u)) : Recurrence ρ (m+1) u

namespace Recurrence

variable {ρ B : ℝ} {m n : ℕ} {u v : ℕ → ℂ}

theorem difference (h : Recurrence ρ m u) (w : ℂ) : Recurrence ρ m (diff w u) := by
  induction h with
  | zero => simpa [show diff w 0 = 0 from by ext; simp [diff]] using (zero (ρ := ρ))
  | @step u m z hz _ ih =>
    refine step z hz ?_
    rw [show diff z (diff w u) = diff w (diff z u) by funext j; simp only [diff]; ring]
    exact ih

theorem add (hu : Recurrence ρ m u) (hv : Recurrence ρ n v) :
    Recurrence ρ (m+n) (u+v) := by
  induction hu generalizing v with
  | zero => simpa using hv
  | @step u m z hz _ ih =>
    rw [Nat.succ_add]
    refine step z hz ?_
    rw [show diff z (u+v) = diff z u + diff z v by funext j; simp only [diff, Pi.add_apply]; ring]
    exact ih (hv.difference z)

theorem sum {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℂ}
    (h : ∀ i ∈ s, Recurrence ρ m (a i)) :
    Recurrence ρ (m * s.card) (fun k => ∑ i ∈ s, a i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using! (zero (ρ := ρ))
  | @insert i s hi ih =>
    have hs := (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.card_insert_of_notMem hi, Nat.mul_succ, Nat.add_comm]
    simpa only [Finset.sum_insert hi] using! hs

theorem power (a : ℂ) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    Recurrence ρ 1 (fun j => a * z ^ j) := by
  refine step z hz ?_
  rw [show diff z (fun j => a * z ^ j) = 0 by
    funext j; simp only [diff, pow_succ, Pi.zero_apply]; ring]
  exact zero

/-- A single confluent term, including a possible zero node at which
the derivative of the first power is one. -/
theorem confluent (a b : ℂ) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    Recurrence ρ 2 (fun j => a * z ^ j + b * j * z ^ (j-1)) := by
  refine step z hz ?_
  rw [show diff z (fun j => a * z ^ j + b * j * z ^ (j-1)) = (fun j => b * z ^ j) by
    funext j
    cases j with
    | zero => simp [diff]; ring
    | succ j => simp [diff, pow_succ]; ring]
  exact power b hz

/-- A bound from the first `m` entries, valid at every order. -/
theorem growth (h : Recurrence ρ m u) (hr : 0 ≤ ρ) (hb : 0 ≤ B)
    (init : ∀ j < m, ‖u j‖ ≤ B * ρ ^ j) (k : ℕ) :
    ‖u k‖ ≤ 2 ^ (k+m) * B * ρ ^ k := by
  induction h generalizing B k with
  | zero => simp only [Pi.zero_apply, norm_zero]; positivity
  | @step u m z hz _ ih =>
    have start (j : ℕ) (hj : j < m) : ‖diff z u j‖ ≤ 2 * ρ * B * ρ ^ j := by
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      refine (add_le_add (init _ (Nat.succ_lt_succ hj))
        (mul_le_mul hz (init j (by omega)) (norm_nonneg _) hr)).trans ?_
      rw [pow_succ]
      exact le_of_eq (by ring)
    have tail := ih (B := 2 * ρ * B) (by positivity) start
    induction k with
    | zero =>
      refine (init 0 (Nat.succ_pos _)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb
        (one_le_pow₀ (by norm_num))) (by positivity)
    | succ k hk =>
      rw [show u (k+1) = diff z u k + z * u k by simp [diff]]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      refine (add_le_add (tail k) (mul_le_mul hz hk (norm_nonneg _) hr)).trans ?_
      simp only [pow_add, pow_one]
      exact le_of_eq (by ring)

variable {ι : Type*} [Fintype ι] {z : ι → ℂ}

theorem power_sum (a : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ ρ) :
    Recurrence ρ (Fintype.card ι) (fun j => ∑ i, a i * z i ^ j) := by
  simpa using sum (m := 1) Finset.univ (a := fun i j => a i * z i ^ j)
    (fun i _ => power (a i) (hz i))

theorem confluent_sum (a b : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ ρ) :
    Recurrence ρ (2 * Fintype.card ι)
      (fun j => ∑ i, (a i * z i ^ j + b i * j * z i ^ (j-1))) :=
  sum Finset.univ (a := fun i j => a i * z i ^ j + b i * j * z i ^ (j-1))
    (fun i _ => confluent (a i) (b i) (hz i))

/-- At one eighth of the convergence radius a uniform initial bound
controls the full sequence by a geometric progression. -/
theorem decay (h : Recurrence (1/8) m u) (hb : 0 ≤ B)
    (init : ∀ j < m, ‖u j‖ ≤ B) (k : ℕ) :
    ‖u k‖ ≤ 16 ^ m * B * (1/4) ^ k := by
  have start (j : ℕ) (hj : j < m) : ‖u j‖ ≤ 8 ^ m * B * (1/8) ^ j := by
    refine (init j hj).trans ?_
    have le : (8 : ℝ)^j ≤ 8^m := pow_le_pow_right₀ (by norm_num) hj.le
    refine le_trans (b := 8 ^ j * B * (1/8) ^ j) (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le hb) (by positivity))
    rw [mul_right_comm, ← mul_pow]
    norm_num
  apply (h.growth (by norm_num) (by positivity) start k).trans
  rw [pow_add, show (16 : ℝ) = 2 * 8 by norm_num,
    show (1/4 : ℝ) = 2 * (1/8) by norm_num, mul_pow, mul_pow]
  exact le_of_eq (by ring)

/-- Absolute tail at twice the reference radius. The majorant still
works after taking any layerwise averages with the same initial bound. -/
theorem tail (h : Recurrence (1/8) m u) (hb : 0 ≤ B)
    (init : ∀ j < m, ‖u j‖ ≤ B) (k : ℕ) :
    Summable (fun i => 2 ^ (k+i) * ‖u (k+i)‖) ∧
    ∑' i, 2 ^ (k+i) * ‖u (k+i)‖ ≤ 2 * 16 ^ m * B * (1/2) ^ k := by
  let C := 16 ^ m * B * (1/2) ^ k
  have bound (i : ℕ) : 2 ^ (k+i) * ‖u (k+i)‖ ≤ C * (1/2) ^ i := by
    apply (mul_le_mul_of_nonneg_left (h.decay hb init _) (by positivity : 0 ≤ (2 : ℝ)^(k+i))).trans
    dsimp only [C]
    rw [show (1/2 : ℝ) = 2 * (1/4) by norm_num]
    simp only [pow_add, mul_pow]
    exact le_of_eq (by ring)
  have geom := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_left C
  have hs := Summable.of_nonneg_of_le (fun i => by positivity) bound geom.summable
  refine ⟨hs,(hs.tsum_le_tsum bound geom.summable).trans ?_⟩
  rw [geom.tsum_eq]
  dsimp only [C]
  exact le_of_eq (by ring)

end Recurrence
end
end Max.Hypotheses.PolyMax.Doubling
