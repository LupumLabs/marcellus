import Navier.Semantics.UnitSign.Heredity
import Navier.Semantics.UnitSign.DepthLower.Basic

/-! The extended control functional of the elevation theorem (report section 3).

`control D J F = ∑_{n ≤ J} F_n C(D - n, J - n)` is defined for every polynomial; for `J ≤ D` and
`natDegree F ≤ D` it is `C(D, J)` times the `J`-th degree-`D` Bernstein coefficient of `F` on
`[0, 1]` (`bernstein_eq_control`, which holds for every `F` and `J ≤ D`: `bernstein D` truncates
`F` to its first `D + 1` coefficients, and `control D J` reads only the first `J + 1`). It is
linear, and `control (D + 1) (J + 1) (X F) = control D J F`.

Positivity on restricted basis functions: for `s, μ ≥ 0` and `m μ ≤ α`,
`control D J ((s + μ X)^k (α - μ X)^m) ≥ 0` whenever `J ≤ D`. For `k = 0` the sum is alternating
with magnitudes `μ^n α^(m - n) C(m, n) C(D - n, J - n)`, which decrease in `n`: Pascal's rule
lowers the last factor and `μ C(m, n + 1) ≤ α C(m, n)` the first ones. The factor `s + μ X`
splits into `s` times the same functional and `μ` times the functional one step down. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

noncomputable section

namespace ElevationBound

/-- Cleared control functional: `∑_{n ≤ J} F_n C(D - n, J - n)`, for any polynomial `F`. -/
def control (D J : ℕ) (F : ℝ[X]) : ℝ :=
  ∑ n ∈ range (J + 1), F.coeff n * ((D - n).choose (J - n) : ℝ)

theorem control_add (D J : ℕ) (F G : ℝ[X]) :
    control D J (F + G) = control D J F + control D J G := by
  simp only [control, coeff_add, add_mul, sum_add_distrib]

theorem control_smul (D J : ℕ) (c : ℝ) (F : ℝ[X]) :
    control D J (c • F) = c * control D J F := by
  simp only [control, coeff_smul, smul_eq_mul, mul_sum, mul_assoc]

theorem control_C_mul (D J : ℕ) (c : ℝ) (F : ℝ[X]) :
    control D J (C c * F) = c * control D J F := by
  rw [← smul_eq_C_mul, control_smul]

theorem control_sum {ι : Type*} (D J : ℕ) (s : Finset ι) (f : ι → ℝ[X]) :
    control D J (∑ i ∈ s, f i) = ∑ i ∈ s, control D J (f i) := by
  simp only [control, finsetSum_coeff, sum_mul]
  rw [sum_comm]

theorem control_X_mul_zero (D : ℕ) (F : ℝ[X]) : control D 0 (X * F) = 0 := by
  simp [control]

theorem control_X_mul_succ (D J : ℕ) (F : ℝ[X]) :
    control (D + 1) (J + 1) (X * F) = control D J F := by
  rw [control, sum_range_succ', coeff_X_mul_zero, zero_mul, add_zero, control]
  refine sum_congr rfl fun n _ => ?_
  rw [coeff_X_mul, Nat.add_sub_add_right, Nat.add_sub_add_right]

/-- `control D J` is `C(D, J)` times the `J`-th degree-`D` Bernstein coefficient, for every `F`
(`bernstein` truncates `F` at degree `D`). -/
theorem bernstein_eq_control {D : ℕ} (F : ℝ[X]) (j : Fin (D + 1)) :
    (D.choose j : ℝ) * bernstein D F j = control D j F := by
  have hj : (j : ℕ) ≤ D := Nat.le_of_lt_succ j.isLt
  unfold bernstein controls powers control
  rw [mul_sum, Fin.sum_univ_eq_sum_range
    (fun i => (D.choose j : ℝ) * (F.coeff i * (((j : ℕ).choose i : ℝ) / D.choose i)))]
  symm
  rw [← sum_subset (range_mono (Nat.succ_le_succ hj)) fun i _ hi => by
    rw [mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega : (j : ℕ) < i)]
    simp]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ (j : ℕ) := Nat.le_of_lt_succ (mem_range.mp hi)
  have hD : (D.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hi'.trans hj)).ne'
  have key : (D.choose j : ℝ) * ((j : ℕ).choose i) = D.choose i * ((D - i).choose (j - i)) := by
    exact_mod_cast Nat.choose_mul hi'
  rw [show (D.choose j : ℝ) * (F.coeff i * (((j : ℕ).choose i : ℝ) / D.choose i)) =
      F.coeff i * ((D.choose j : ℝ) * ((j : ℕ).choose i)) / D.choose i by ring, key]
  field_simp

/-- Alternating sums with nonincreasing nonnegative magnitudes lie in `[0, a 0]`. -/
theorem alternating_bounds (n : ℕ) (a : ℕ → ℝ) (hmono : ∀ v < n, a (v + 1) ≤ a v)
    (hlast : 0 ≤ a n) :
    0 ≤ ∑ v ∈ range (n + 1), (-1) ^ v * a v ∧ ∑ v ∈ range (n + 1), (-1) ^ v * a v ≤ a 0 := by
  induction n generalizing a with
  | zero => simpa using hlast
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun v => a (v + 1)) (fun v hv => hmono (v + 1) (by omega)) hlast
    have h01 := hmono 0 (by omega)
    rw [sum_range_succ']
    simp only [pow_succ, pow_zero, one_mul, mul_neg_one, neg_mul] at h1 h2 ⊢
    rw [sum_neg_distrib]
    constructor <;> linarith

theorem coeff_affine_pow (α μ : ℝ) (m n : ℕ) :
    ((C α - C μ * X) ^ m).coeff n = (-μ) ^ n * α ^ (m - n) * (m.choose n : ℝ) := by
  rw [show C α - C μ * X = C (-μ) * X + C α by rw [C_neg]; ring, add_pow, finsetSum_coeff]
  simp_rw [mul_pow, ← C_pow, mul_assoc, ← map_natCast C, mul_comm (X ^ _),
    ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · ring
  · rw [mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- The case `k = 0`: an alternating sum with decreasing magnitudes. -/
theorem control_affine_pow_nonneg {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) {m : ℕ}
    (hm : m * μ ≤ α) {D J : ℕ} (hJ : J ≤ D) : 0 ≤ control D J ((C α - C μ * X) ^ m) := by
  set a : ℕ → ℝ := fun n => μ ^ n * α ^ (m - n) * (m.choose n : ℝ) * ((D - n).choose (J - n) : ℝ)
  have heq : control D J ((C α - C μ * X) ^ m) = ∑ n ∈ range (J + 1), (-1) ^ n * a n := by
    refine sum_congr rfl fun n _ => ?_
    rw [coeff_affine_pow, neg_pow]
    ring
  rw [heq]
  refine (alternating_bounds J a (fun n hn => ?_) (by positivity)).1
  have hpascal : ((D - (n + 1)).choose (J - (n + 1)) : ℝ) ≤ ((D - n).choose (J - n) : ℝ) := by
    have h1 : D - n = (D - (n + 1)) + 1 := by omega
    have h2 : J - n = (J - (n + 1)) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ]
    exact_mod_cast Nat.le_add_right _ _
  have hfirst : μ * α ^ (m - (n + 1)) * (m.choose (n + 1) : ℝ) ≤
      α ^ (m - n) * (m.choose n : ℝ) := by
    rcases lt_or_ge n m with hnm | hnm
    · have hid : (m.choose (n + 1) : ℝ) * (n + 1) = m.choose n * (m - n) := by
        have := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq m n)
        push_cast [Nat.cast_sub hnm.le] at this
        exact this
      have hpow : α ^ (m - n) = α ^ (m - (n + 1)) * α := by
        rw [← pow_succ]
        congr 1
        omega
      have hmn : (m : ℝ) - n ≤ m := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hc : μ * (m.choose (n + 1) : ℝ) ≤ α * m.choose n := by
        have h0 : (0 : ℝ) ≤ m.choose (n + 1) := Nat.cast_nonneg _
        have h0' : (0 : ℝ) ≤ m.choose n := Nat.cast_nonneg _
        have hn1 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        calc μ * (m.choose (n + 1) : ℝ) ≤ μ * ((m.choose (n + 1) : ℝ) * (n + 1)) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h0 hn1) hμ
          _ = m.choose n * ((m - n) * μ) := by rw [hid]; ring
          _ ≤ m.choose n * (m * μ) := by
              apply mul_le_mul_of_nonneg_left _ h0'
              exact mul_le_mul_of_nonneg_right hmn hμ
          _ ≤ α * m.choose n := by nlinarith
      rw [hpow]
      have hαp : 0 ≤ α ^ (m - (n + 1)) := pow_nonneg hα _
      nlinarith
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < n + 1), Nat.cast_zero, mul_zero]
      positivity
  have hμn : 0 ≤ μ ^ n := pow_nonneg hμ n
  calc a (n + 1) = μ ^ n * (μ * α ^ (m - (n + 1)) * (m.choose (n + 1) : ℝ)) *
        ((D - (n + 1)).choose (J - (n + 1)) : ℝ) := by simp only [a]; ring
    _ ≤ μ ^ n * (α ^ (m - n) * (m.choose n : ℝ)) * ((D - n).choose (J - n) : ℝ) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hfirst hμn) hpascal (Nat.cast_nonneg _)
        positivity
    _ = a n := by simp only [a]; ring

/-- Positivity of `control` on `(s + μ X)^k (α - μ X)^m`, by induction on `k`. -/
theorem control_mul_nonneg {s α μ : ℝ} (hs : 0 ≤ s) (hα : 0 ≤ α) (hμ : 0 ≤ μ) {m : ℕ}
    (hm : m * μ ≤ α) (k : ℕ) :
    ∀ D J : ℕ, J ≤ D → 0 ≤ control D J ((C s + C μ * X) ^ k * (C α - C μ * X) ^ m) := by
  induction k with
  | zero =>
    intro D J hJ
    rw [pow_zero, one_mul]
    exact control_affine_pow_nonneg hα hμ hm hJ
  | succ k ih =>
    intro D J hJ
    set H := (C s + C μ * X) ^ k * (C α - C μ * X) ^ m
    rw [show (C s + C μ * X) ^ (k + 1) * (C α - C μ * X) ^ m = C s * H + C μ * (X * H) by
      simp only [H]; ring, control_add, control_C_mul, control_C_mul]
    refine add_nonneg (mul_nonneg hs (ih D J hJ)) (mul_nonneg hμ ?_)
    rcases J with _ | J
    · rw [control_X_mul_zero]
    · obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      rw [control_X_mul_succ]
      exact ih D J (by omega)

/-- A degree-`R` Bernstein basis polynomial restricted to `[s, s + μ]` with `R μ ≤ 1 - s` has
every extended control nonnegative. -/
theorem control_basis_nonneg {R : ℕ} (k : Fin (R + 1)) {s μ : ℝ} (hs : 0 ≤ s) (hμ : 0 ≤ μ)
    (hsμ : R * μ ≤ 1 - s) {D J : ℕ} (hJ : J ≤ D) :
    0 ≤ control D J ((bernsteinPolynomial ℝ R k).comp (C s + C μ * X)) := by
  have hk : (k : ℕ) ≤ R := Nat.le_of_lt_succ k.isLt
  have hcomp : (bernsteinPolynomial ℝ R k).comp (C s + C μ * X) =
      (R.choose k : ℝ) • ((C s + C μ * X) ^ (k : ℕ) * (C (1 - s) - C μ * X) ^ (R - k)) := by
    simp only [bernsteinPolynomial, ← map_natCast C, mul_comp, C_comp, pow_comp, X_comp,
      sub_comp, one_comp, smul_eq_C_mul, C_sub, C_1]
    ring
  have hRμ : 0 ≤ (R : ℝ) * μ := mul_nonneg (Nat.cast_nonneg R) hμ
  have hm : ((R - k : ℕ) : ℝ) * μ ≤ 1 - s := by
    rw [Nat.cast_sub hk]
    nlinarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ k)]
  rw [hcomp, control_smul]
  exact mul_nonneg (Nat.cast_nonneg _) (control_mul_nonneg hs (by linarith) hμ hm k D J hJ)

end ElevationBound

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.ElevationBound.bernstein_eq_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.ElevationBound.bernstein_eq_control

/-- info: 'Navier.Semantics.UnitSign.ElevationBound.control_basis_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.ElevationBound.control_basis_nonneg
