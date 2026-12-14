import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Changes of the midpoint resonance word

Each half turn contributes one change. At a zero of the sine, the tie belongs
to the positive half, including when the phase wraps through a full turn.
The exact change count gives a squared norm bound of `32 m / N` for the
diagonal potential restricted to the complex cosine and sine carrier.
-/

noncomputable section

namespace Mhd.HallLayer.ResonantWord

open Finset

def plus (N m i : ℕ) : Bool := decide (2 * (m * (2 * i + 1) % N) ≤ N)

def sign (N m i : ℕ) : ℝ := if plus N m i then 1 else -1

private theorem full_turn (N m i : ℕ) (hN : 0 < N) :
    m * (2 * (i + N) + 1) % N = m * (2 * i + 1) % N ∧
    m * (2 * (i + N) + 1) / N = m * (2 * i + 1) / N + 2 * m := by
  rw [show m * (2 * (i + N) + 1) = m * (2 * i + 1) + N * (2 * m) by ring,
    Nat.add_mul_div_left _ _ hN, Nat.add_mul_mod_self_left]
  exact ⟨rfl, rfl⟩

theorem sign_period (N m i : ℕ) (hN : 0 < N) : sign N m (i + N) = sign N m i := by
  simp [sign, plus, (full_turn N m i hN).1]

theorem sign_sq (N m i : ℕ) : sign N m i ^ 2 = 1 := by
  unfold sign
  split <;> norm_num

/-- Complete turns contribute two changes. The unfinished turn contributes one
exactly when its residue lies strictly past the midpoint. -/
private def halfTurns (N m i : ℕ) : ℕ :=
  2 * (m * (2 * i + 1) / N) + if plus N m i then 0 else 1

private theorem step (N m i : ℕ) (h : 4 * m < N) :
    halfTurns N m (i + 1) = halfTurns N m i +
      if plus N m (i + 1) ≠ plus N m i then 1 else 0 := by
  let x := m * (2 * i + 1)
  have advance : m * (2 * (i + 1) + 1) = x % N + 2 * m + N * (x / N) := by
    rw [add_right_comm, Nat.mod_add_div]
    unfold x
    ring
  have hN : 0 < N := by omega
  have hr := Nat.mod_lt x hN
  unfold halfTurns plus
  rw [show m * (2 * i + 1) = x from rfl]
  by_cases hw : x % N + 2 * m < N
  · rw [advance, Nat.add_mul_div_left _ _ hN, Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt hw, Nat.mod_eq_of_lt hw]
    simp only [decide_eq_true_eq, ne_eq, decide_eq_decide]
    split_ifs <;> omega
  · have hw' : x % N + 2 * m - N < N := by omega
    have wrap : m * (2 * (i + 1) + 1) = (x % N + 2 * m - N) + N * (x / N + 1) := by
      rw [advance, mul_add, mul_one]
      omega
    rw [wrap, Nat.add_mul_div_left _ _ hN, Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt hw', Nat.mod_eq_of_lt hw']
    simp only [decide_eq_true_eq, ne_eq, decide_eq_decide]
    split_ifs <;> omega

variable {N m : ℕ}

/-- The last bond is counted by periodicity. No coprimality or parity
assumption is needed, and the formula also holds for the constant word. -/
theorem change_count (h : 4 * m < N) :
    #{i ∈ range N | plus N m (i + 1) ≠ plus N m i} = 4 * m := by
  have tally (n : ℕ) : halfTurns N m n = halfTurns N m 0 +
      ∑ i ∈ range n, if plus N m (i + 1) ≠ plus N m i then 1 else 0 := by
    induction n with
    | zero => simp
    | succ i ih => rw [step N m i h, ih, sum_range_succ, add_assoc]
  have ht := tally N
  rw [sum_boole, Nat.cast_id] at ht
  have hfull : halfTurns N m N = halfTurns N m 0 + 4 * m := by
    obtain ⟨hr, hq⟩ := full_turn N m 0 (by omega)
    rw [zero_add] at hr hq
    unfold halfTurns plus
    rw [hr, hq]
    omega
  exact Nat.add_left_cancel (ht.symm.trans hfull)

theorem sum_sign_sub_sq (h : 4 * m < N) :
    ∑ i ∈ range N, (sign N m (i + 1) - sign N m i) ^ 2 = 16 * (m : ℝ) := by
  have bond (i : ℕ) : (sign N m (i + 1) - sign N m i) ^ 2 =
      4 * (if plus N m (i + 1) ≠ plus N m i then 1 else 0) := by
    unfold sign
    cases plus N m (i + 1) <;> cases plus N m i <;> norm_num
  simp_rw [bond]
  rw [← mul_sum, sum_boole, change_count h]
  push_cast
  ring

theorem abs_sign_sub_le (N m i : ℕ) : |sign N m (i + 1) - sign N m i| ≤ 2 := by
  unfold sign
  split_ifs <;> norm_num

/-- Index the potential by bonds, so its value on bond `i` multiplies the
endpoint sample at `i + 1`. -/
def potential (N m : ℕ) (v : ℕ → ℂ) (i : ℕ) : ℂ :=
  (sign N m (i + 1) - sign N m i) • v (i + 1)

/-- The full diagonal operator has norm at most two. -/
theorem sum_potential_sq_le (m : ℕ) (v : ℕ → ℂ) (hv : v N = v 0) :
    ∑ i ∈ range N, ‖potential N m v i‖ ^ 2 ≤ 4 * ∑ i ∈ range N, ‖v i‖ ^ 2 := by
  have ht := sum_range_sub (fun i ↦ ‖v i‖ ^ 2) N
  rw [hv, sub_self, sum_sub_distrib, sub_eq_zero] at ht
  rw [← ht, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [potential, norm_smul, mul_pow, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sign_sub_le N m i) 2).trans (by norm_num)

theorem sparse_coupling (h : 4 * m < N) (v : ℕ → ℂ) {C : ℝ}
    (hv : ∀ i ∈ range N, ‖v (i + 1)‖ ^ 2 ≤ C) :
    (∑ i ∈ range N, ‖potential N m v i‖ ^ 2) ≤ 16 * m * C := by
  rw [← sum_sign_sub_sq h, sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  rw [potential, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_left (hv i hi) (sq_nonneg _)

open Real

/-- A complex combination of the two normalized real waves. -/
def twoWave (θ : ℝ) (a b : ℂ) (i : ℕ) : ℂ :=
  √2 • (cos (i * θ) • a + sin (i * θ) • b)

theorem twoWave_period {θ : ℝ} (hp : N * θ = m * (2 * π)) (a b : ℂ) (i : ℕ) :
    twoWave θ a b (i + N) = twoWave θ a b i := by
  simp only [twoWave, Nat.cast_add, add_mul, hp, cos_add_nat_mul_two_pi,
    sin_add_nat_mul_two_pi]

private theorem wave_sq (θ : ℝ) (a b : ℂ) (i : ℕ) :
    ‖twoWave θ a b i‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 +
      (‖a‖ ^ 2 - ‖b‖ ^ 2) * cos (2 * (i * θ)) +
      2 * (a.re * b.re + a.im * b.im) * sin (2 * (i * θ)) := by
  rw [twoWave, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by norm_num), cos_two_mul', sin_two_mul]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) *
    (sin_sq_add_cos_sq (i * θ))

theorem twoWave_sq_le (θ : ℝ) (a b : ℂ) (i : ℕ) :
    ‖twoWave θ a b i‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := sq_nonneg ‖twoWave θ b (-a) i‖
  rw [wave_sq, norm_neg, Complex.neg_re, Complex.neg_im] at h
  rw [wave_sq]
  linarith

private theorem cos_sum {θ : ℝ} (hθ : 0 < sin θ) (hp : N * θ = m * (2 * π)) (φ : ℝ) :
    ∑ i ∈ range N, cos (2 * (i * θ) - φ) = 0 := by
  let f (i : ℕ) := sin (2 * (i * θ) - φ - θ)
  have hf : f N = f 0 := by
    unfold f
    rw [hp, show 2 * ((m : ℝ) * (2 * π)) - φ - θ =
      (2 * ((0 : ℕ) * θ) - φ - θ) + ((2 * m : ℕ) : ℝ) * (2 * π) by
        push_cast
        ring, sin_add_nat_mul_two_pi]
  have diff (i : ℕ) : f (i + 1) - f i = (2 * sin θ) * cos (2 * (i * θ) - φ) := by
    unfold f
    push_cast
    rw [sin_sub_sin,
      show (2 * ((i + 1) * θ) - φ - θ - (2 * (i * θ) - φ - θ)) / 2 = θ by ring,
      show (2 * ((i + 1) * θ) - φ - θ + (2 * (i * θ) - φ - θ)) / 2 =
        2 * (i * θ) - φ by ring]
  have ht := sum_range_sub f N
  simp_rw [diff] at ht
  rw [hf, sub_self, ← mul_sum] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by positivity)

/-- Orthogonality for complex coefficients in the cosine and sine basis. -/
theorem sum_twoWave_sq {θ : ℝ} (hθ : 0 < sin θ) (hp : N * θ = m * (2 * π)) (a b : ℂ) :
    ∑ i ∈ range N, ‖twoWave θ a b i‖ ^ 2 = N * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hc := cos_sum hθ hp 0
  have hs := cos_sum hθ hp (π / 2)
  simp only [sub_zero] at hc
  simp only [cos_sub_pi_div_two] at hs
  simp_rw [wave_sq]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hs, hc]
  simp [mul_add]

/-- On the entire complex two-wave space, the squared operator norm is
at most `32 m / N`. The same estimate holds with both sums divided by `N`. -/
theorem carrier_coupling (hm : 0 < m) (h : 4 * m < N) (a b : ℂ) :
    let v := twoWave (2 * π * m / N) a b
    ∑ i ∈ range N, ‖potential N m v i‖ ^ 2 ≤
      32 * m / N * ∑ i ∈ range N, ‖v i‖ ^ 2 := by
  let θ := 2 * π * m / N
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hθ : 0 < sin θ := by
    apply sin_pos_of_pos_of_lt_pi (by unfold θ; positivity)
    apply (div_lt_iff₀ hN).mpr
    have h' : 2 * (m : ℝ) < N := by exact_mod_cast (show 2 * m < N by omega)
    linarith [mul_lt_mul_of_pos_left h' pi_pos]
  have hp : (N : ℝ) * θ = m * (2 * π) := by
    unfold θ
    field_simp
  dsimp only
  rw [sum_twoWave_sq hθ hp]
  refine (sparse_coupling h (twoWave θ a b) (fun i _ ↦ twoWave_sq_le θ a b (i + 1))).trans ?_
  apply le_of_eq
  field_simp
  ring

end Mhd.HallLayer.ResonantWord
