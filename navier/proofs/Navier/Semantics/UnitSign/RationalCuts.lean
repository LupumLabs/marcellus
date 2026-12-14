import Navier.Semantics.UnitSign.Heredity

/-! A lower bound for arbitrary real cuts (report 4.3).

For `b ≥ 1` let `P = ∏_{i=1}^b (3b X - (3i - 1))` and `F = 4^b P^2 + 1`, of degree `2b` and
positive on `ℝ`. On the window of radius `1/(3b)` about `x_i = (3i - 1)/(3b)` the polynomial
`F` is `1` at the centre and at least `4^b + 1` at both ends, where `P` is a nonzero integer.
The midpoint inequality of a passing interval at degree `2b` then fails, so no window passes;
by heredity no passing interval contains a window. The `b` windows are disjoint and each needs
a cut in its interior, so every chain of passing intervals from `0` to `1` has at least `b + 1`
intervals. The cuts are arbitrary reals; they need not even increase. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

noncomputable section

/-- Midpoint inequality: on a passing interval the value at `l + w t` dominates the two end
contributions. Needs `N ≥ 1`; at `N = 0` the first and last coefficients coincide and the
inequality fails for every positive constant. -/
theorem passes_midpoint {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (hN1 : 1 ≤ N) {l w t : ℝ}
    (h : Passes N p l w) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    p.eval (l + w * t) ≥ p.eval l * (1 - t) ^ N + p.eval (l + w) * t ^ N := by
  have hne : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro h0
    have := congrArg Fin.val h0
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  rw [restricted_value hN, ← restricted_first hN l w, ← restricted_last hN l w]
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {0, Fin.last N})
    (f := fun k => restricted N p l w k * weight N k t)
    (fun k _ _ => mul_nonneg (h.1 k) (weight_nonneg N k ht))
  rw [Finset.sum_pair hne] at hsub
  simpa [weight_zero, weight_last] using hsub

namespace RationalCuts

/-- `∏_{i=1}^b (3b X - (3i - 1))`, with roots at the window centres `(3i - 1)/(3b)`. -/
def P (b : ℕ) : ℝ[X] := ∏ i ∈ Icc 1 b, (C (3 * b : ℝ) * X - C (3 * i - 1 : ℝ))

/-- `4^b P^2 + 1`. -/
def F (b : ℕ) : ℝ[X] := C ((4 : ℝ) ^ b) * P b ^ 2 + 1

theorem P_eval (b : ℕ) (u : ℝ) :
    (P b).eval u = ∏ i ∈ Icc 1 b, (3 * b * u - (3 * i - 1)) := by
  simp [P, eval_prod]

theorem F_eval (b : ℕ) (u : ℝ) : (F b).eval u = 4 ^ b * (P b).eval u ^ 2 + 1 := by
  simp [F]

theorem F_pos (b : ℕ) (u : ℝ) : 0 < (F b).eval u := by
  rw [F_eval]
  positivity

theorem P_natDegree (b : ℕ) : (P b).natDegree ≤ b := by
  unfold P
  have hfac (i : ℕ) : (C (3 * b : ℝ) * X - C (3 * i - 1 : ℝ)).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      ((natDegree_C _).le.trans zero_le_one))
  refine (natDegree_prod_le _ _).trans ((sum_le_sum fun i _ => hfac i).trans ?_)
  simp

theorem F_natDegree (b : ℕ) : (F b).natDegree ≤ 2 * b := by
  unfold F
  refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
  have := P_natDegree b
  omega

/-- `F b` has actual degree `2b`, so the formal degree `2b` below is the native one. -/
theorem F_natDegree_eq {b : ℕ} (hb : 1 ≤ b) : (F b).natDegree = 2 * b := by
  have h3 : (3 * b : ℝ) ≠ 0 := by positivity
  have hfac (i : ℕ) : (C (3 * b : ℝ) * X - C (3 * i - 1 : ℝ)).natDegree = 1 := by
    rw [natDegree_sub_C, natDegree_C_mul_X _ h3]
  have hne (i : ℕ) : C (3 * b : ℝ) * X - C (3 * i - 1 : ℝ) ≠ 0 := fun h => by
    have := hfac i
    rw [h, natDegree_zero] at this
    exact zero_ne_one this
  have hP : (P b).natDegree = b := by
    unfold P
    rw [natDegree_prod _ _ fun i _ => hne i, Finset.sum_congr rfl fun i _ => hfac i]
    simp
  have h4 : ((4 : ℝ) ^ b) ≠ 0 := by positivity
  unfold F
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul h4, natDegree_pow, hP, mul_comm]
  rw [natDegree_C_mul h4, natDegree_pow, hP, natDegree_one]
  omega

theorem one_le_abs_int (n : ℤ) (h : n ≠ 0) : (1 : ℝ) ≤ |(n : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h

theorem one_le_sq_of_factors {b : ℕ} {u : ℝ}
    (h : ∀ j ∈ Icc 1 b, (1 : ℝ) ≤ |3 * b * u - (3 * j - 1)|) : 1 ≤ (P b).eval u ^ 2 := by
  rw [one_le_sq_iff_one_le_abs, P_eval, Finset.abs_prod]
  calc (1 : ℝ) = ∏ _j ∈ Icc 1 b, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) h

/-- No window passes: `F b` at degree `2b` fails on `[(3i - 2)/(3b), 3i/(3b)]`, the window of
radius `1/(3b)` about `(3i - 1)/(3b)`. -/
theorem window_rejects {b i : ℕ} (hb : 1 ≤ b) (hi : i ∈ Icc 1 b) :
    ¬ Passes (2 * b) (F b) ((3 * i - 2) / (3 * b)) (2 / (3 * b)) := by
  intro h
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hmid := passes_midpoint (F_natDegree b) (by omega) h
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hc : (3 * i - 2) / (3 * b) + 2 / (3 * b) * (1 / 2) = ((3 * i - 1 : ℝ)) / (3 * b) := by
    field_simp
    ring
  have hr : (3 * i - 2) / (3 * b) + 2 / (3 * b) = ((3 * i : ℝ)) / (3 * b) := by
    field_simp
    ring
  rw [hc, hr] at hmid
  have hcen : (P b).eval ((3 * i - 1 : ℝ) / (3 * b)) = 0 := by
    rw [P_eval]
    refine Finset.prod_eq_zero hi ?_
    field_simp
    ring
  have hleft : 1 ≤ (P b).eval ((3 * i - 2 : ℝ) / (3 * b)) ^ 2 := by
    refine one_le_sq_of_factors fun j _ => ?_
    have : 3 * b * ((3 * i - 2 : ℝ) / (3 * b)) - (3 * j - 1) = ((3 * i - 3 * j - 1 : ℤ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [this]
    exact one_le_abs_int _ (by omega)
  have hright : 1 ≤ (P b).eval ((3 * i : ℝ) / (3 * b)) ^ 2 := by
    refine one_le_sq_of_factors fun j _ => ?_
    have : 3 * b * ((3 * i : ℝ) / (3 * b)) - (3 * j - 1) = ((3 * i - 3 * j + 1 : ℤ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [this]
    exact one_le_abs_int _ (by omega)
  rw [F_eval, F_eval, F_eval, hcen] at hmid
  have hq : ((1 : ℝ) - 1 / 2) ^ (2 * b) * 4 ^ b = 1 := by
    rw [pow_mul, ← mul_pow]
    norm_num
  have hq0 : (0 : ℝ) < (1 - 1 / 2) ^ (2 * b) := by positivity
  have hq1 : ((1 : ℝ) / 2) ^ (2 * b) = (1 - 1 / 2) ^ (2 * b) := by norm_num
  rw [hq1] at hmid
  have h4 : (0 : ℝ) < 4 ^ b := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hleft h4.le, mul_le_mul_of_nonneg_left hright h4.le]

end RationalCuts

open RationalCuts in
/-- Lower bound for arbitrary real cuts: a chain `0 = x 0, x 1, ..., x L = 1` whose
consecutive intervals all pass for `F b` at its native degree `2b` has `L ≥ b + 1`. -/
theorem rationalCuts_lower {b L : ℕ} (hb : 1 ≤ b) (x : ℕ → ℝ) (h0 : x 0 = 0) (hL : x L = 1)
    (hpass : ∀ k < L, Passes (2 * b) (F b) (x k) (x (k + 1) - x k)) : b + 1 ≤ L := by
  classical
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · rw [h0] at hL
      exact absurd hL zero_ne_one
    · exact h
  have hcut : ∀ i ∈ Icc 1 b, ∃ j, (1 ≤ j ∧ j < L) ∧
      (3 * i - 2 : ℝ) / (3 * b) < x j ∧ x j < (3 * i : ℝ) / (3 * b) := by
    intro i hi
    obtain ⟨hi1, hib⟩ := Finset.mem_Icc.mp hi
    have hi1' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hib' : (i : ℝ) ≤ b := by exact_mod_cast hib
    set u : ℝ := (3 * i - 2) / (3 * b)
    set v : ℝ := (3 * i) / (3 * b)
    have hu0 : 0 ≤ u := div_nonneg (by linarith) (by positivity)
    have huv : u < v := div_lt_div_of_pos_right (by linarith) (by positivity)
    have hv1 : v ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hex : ∃ k, u < x (k + 1) := ⟨L - 1, by rw [Nat.sub_add_cancel hL1, hL]; linarith⟩
    set k := Nat.find hex
    have hk : u < x (k + 1) := Nat.find_spec hex
    have hkL : k < L := by
      have := Nat.find_min' hex (show u < x (L - 1 + 1) by
        rw [Nat.sub_add_cancel hL1, hL]; linarith)
      omega
    have hxk : x k ≤ u := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · rw [hk0, h0]
        exact hu0
      · have := Nat.find_min hex (show k - 1 < k by omega)
        rw [Nat.sub_add_cancel hk0] at this
        exact not_lt.mp this
    by_cases hcont : v ≤ x (k + 1)
    · exfalso
      have hw : 0 < x (k + 1) - x k := by linarith
      have hvw : v - x k ≤ x (k + 1) - x k := by linarith
      have hp := passes_sub (F_natDegree b) (hpass k hkL) (s := (u - x k) / (x (k + 1) - x k))
        (t := (v - x k) / (x (k + 1) - x k)) (div_nonneg (by linarith) hw.le)
        (div_lt_div_of_pos_right (by linarith) hw) ((div_le_one hw).mpr hvw)
      apply window_rejects hb hi
      have e1 : x k + (x (k + 1) - x k) * ((u - x k) / (x (k + 1) - x k)) = u := by
        field_simp
        ring
      have e2 : (x (k + 1) - x k) * ((v - x k) / (x (k + 1) - x k) -
          (u - x k) / (x (k + 1) - x k)) = 2 / (3 * b) := by
        field_simp
        simp only [u, v]
        field_simp
        ring
      rw [e1, e2] at hp
      exact hp
    · refine ⟨k + 1, ⟨by omega, ?_⟩, hk, not_le.mp hcont⟩
      rcases Nat.lt_or_ge (k + 1) L with h | h
      · exact h
      · have : k + 1 = L := by omega
        rw [this, hL] at hcont
        exact absurd hv1 hcont
  choose! j hj using hcut
  have hinj : Set.InjOn j (Icc 1 b : Set ℕ) := by
    intro i hi i' hi' hii
    obtain ⟨-, h1, h2⟩ := hj i hi
    obtain ⟨-, h3, h4⟩ := hj i' hi'
    rw [hii] at h1 h2
    have hp : (0 : ℝ) < 3 * b := by positivity
    rw [div_lt_iff₀ hp] at h1 h3
    rw [lt_div_iff₀ hp] at h2 h4
    have e1 : (3 * i : ℝ) < 3 * i' + 2 := by nlinarith
    have e2 : (3 * i' : ℝ) < 3 * i + 2 := by nlinarith
    have n1 : 3 * i < 3 * i' + 2 := by exact_mod_cast e1
    have n2 : 3 * i' < 3 * i + 2 := by exact_mod_cast e2
    omega
  have hcard := Finset.card_le_card_of_injOn j (s := Icc 1 b) (t := Ico 1 L)
    (fun i hi => Finset.mem_Ico.mpr (hj i hi).1) hinj
  simp only [Nat.card_Icc, Nat.card_Ico] at hcard
  omega

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.passes_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.passes_midpoint

/-- info: 'Navier.Semantics.UnitSign.RationalCuts.F_natDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RationalCuts.F_natDegree_eq

/-- info: 'Navier.Semantics.UnitSign.RationalCuts.window_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RationalCuts.window_rejects

/-- info: 'Navier.Semantics.UnitSign.rationalCuts_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.rationalCuts_lower
