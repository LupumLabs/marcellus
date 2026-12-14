import Navier.Semantics.UnitSign.Coefficients
import Mathlib.Tactic.LinearCombination

/-! Heredity of the leaf test: if `p` passes on `[low, low + width]`, it passes on every
subinterval `[low + width * s, low + width * t]` with `s, t ∈ [0, 1]`, at the same formal
degree.

Substituting `v = s (1 - τ) + t τ` and `1 - v = (1 - s) (1 - τ) + (1 - t) τ` into a Bernstein
monomial `v^k (1 - v)^(N - k)` gives a combination of degree-`N` Bernstein monomials in `τ`
with nonnegative weights. So the new coefficients are nonnegative combinations of the old
ones; the end coefficients are values of `p` inside the old interval, hence positive. The
sign of `width` plays no role. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

noncomputable section

namespace Heredity

/-- Polynomials with nonnegative Bernstein coefficients at degree `n` on `[0, 1]`. -/
def Cone (n : ℕ) (q : ℝ[X]) : Prop :=
  ∃ c : Fin (n + 1) → ℝ, (∀ j, 0 ≤ c j) ∧ q = ∑ j, c j • bernsteinPolynomial ℝ n j

theorem cone_zero (n : ℕ) : Cone n 0 := ⟨0, fun _ => le_rfl, by simp⟩

theorem cone_add {n : ℕ} {q r : ℝ[X]} (hq : Cone n q) (hr : Cone n r) : Cone n (q + r) := by
  obtain ⟨c, hc, rfl⟩ := hq
  obtain ⟨d, hd, rfl⟩ := hr
  exact ⟨c + d, fun j => add_nonneg (hc j) (hd j), by simp [add_smul, sum_add_distrib]⟩

theorem cone_smul {n : ℕ} {q : ℝ[X]} {a : ℝ} (ha : 0 ≤ a) (hq : Cone n q) :
    Cone n (a • q) := by
  obtain ⟨c, hc, rfl⟩ := hq
  exact ⟨a • c, fun j => mul_nonneg ha (hc j), by simp [smul_sum, smul_smul]⟩

theorem cone_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (h : ∀ i ∈ s, Cone n (f i)) : Cone n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Cone n) (fun _ _ => cone_add) (cone_zero n) h

theorem cone_basis (n : ℕ) (k : Fin (n + 1)) : Cone n (bernsteinPolynomial ℝ n k) := by
  refine ⟨fun j => if j = k then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [ite_smul]

theorem cone_one : Cone 0 1 :=
  ⟨fun _ => 1, fun _ => zero_le_one, by simp [bernsteinPolynomial]⟩

/-- Product of two Bernstein monomials. -/
theorem bernstein_mul {m n i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    bernsteinPolynomial ℝ m i * bernsteinPolynomial ℝ n j =
      ((m.choose i * n.choose j : ℝ) / (m + n).choose (i + j)) •
        bernsteinPolynomial ℝ (m + n) (i + j) := by
  have hne : ((m + n).choose (i + j) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hr : (m.choose i * n.choose j : ℝ) / (m + n).choose (i + j) * (m + n).choose (i + j) =
      m.choose i * n.choose j := div_mul_cancel₀ _ hne
  have key : C ((m.choose i * n.choose j : ℝ) / (m + n).choose (i + j)) *
      C ((m + n).choose (i + j) : ℝ) = C (m.choose i : ℝ) * C (n.choose j : ℝ) := by
    rw [← C_mul, hr, C_mul]
  simp only [bernsteinPolynomial, smul_eq_C_mul, show m + n - (i + j) = (m - i) + (n - j) by
    omega, pow_add, ← map_natCast C]
  linear_combination (-(X ^ i * X ^ j * ((1 - X) ^ (m - i) * (1 - X) ^ (n - j)))) * key

theorem cone_mul {m n : ℕ} {q r : ℝ[X]} (hq : Cone m q) (hr : Cone n r) :
    Cone (m + n) (q * r) := by
  obtain ⟨c, hc, rfl⟩ := hq
  obtain ⟨d, hd, rfl⟩ := hr
  rw [sum_mul_sum]
  refine cone_sum _ _ fun i _ => cone_sum _ _ fun j _ => ?_
  rw [smul_mul_smul_comm, bernstein_mul (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt),
    smul_smul]
  refine cone_smul (mul_nonneg (mul_nonneg (hc i) (hd j)) (by positivity)) ?_
  exact cone_basis (m + n) ⟨i.val + j.val, by omega⟩

/-- An affine factor with nonnegative values at `0` and `1`. -/
theorem cone_affine {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Cone 1 (C a * (1 - X) + C b * X) := by
  refine ⟨![a, b], fun j => by fin_cases j <;> simpa, ?_⟩
  simp [Fin.sum_univ_two, bernsteinPolynomial, smul_eq_C_mul]

theorem cone_pow {q : ℝ[X]} (hq : Cone 1 q) (m : ℕ) : Cone m (q ^ m) := by
  induction m with
  | zero => simpa using cone_one
  | succ m ih => simpa [pow_succ] using cone_mul ih hq

/-- A Bernstein monomial composed with the affine map onto `[s, t] ⊆ [0, 1]`. -/
theorem cone_comp {N : ℕ} (k : Fin (N + 1)) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Cone N ((bernsteinPolynomial ℝ N k).comp (C s + C (t - s) * X)) := by
  have hv : C s + C (t - s) * X = C s * (1 - X) + C t * X := by
    rw [C_sub]
    ring
  have hw : 1 - (C s + C (t - s) * X) = C (1 - s) * (1 - X) + C (1 - t) * X := by
    simp only [C_sub, C_1]
    ring
  have hcomp : (bernsteinPolynomial ℝ N k).comp (C s + C (t - s) * X) =
      (N.choose k : ℝ) • ((C s + C (t - s) * X) ^ k.val *
        (1 - (C s + C (t - s) * X)) ^ (N - k.val)) := by
    simp only [bernsteinPolynomial, ← map_natCast C, mul_comp, C_comp, pow_comp, X_comp,
      sub_comp, one_comp, smul_eq_C_mul]
    ring
  rw [hcomp]
  refine cone_smul (Nat.cast_nonneg _) ?_
  have h := cone_mul (cone_pow (hv ▸ cone_affine hs.1 ht.1) k.val)
    (cone_pow (hw ▸ cone_affine (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht.2)) (N - k.val))
  rwa [Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt)] at h

/-- The Bernstein polynomials of degree `n` are linearly independent over `ℝ`. Local copy of
Mathlib's `bernsteinPolynomial.linearIndependent`, which is stated over `ℚ` only. -/
theorem linearIndependent_aux (n k : ℕ) (h : k ≤ n + 1) :
    LinearIndependent ℝ fun ν : Fin k => bernsteinPolynomial ℝ n ν := by
  induction k with
  | zero => apply linearIndependent_empty_type
  | succ k ih =>
    apply linearIndependent_finSucc'.mpr
    refine ⟨ih (le_of_lt h), ?_⟩
    replace h : k ≤ n := by omega
    apply Submodule.notMem_span_of_apply_notMem_span_image
      (@Polynomial.derivative ℝ _ ^ (n - k))
    simp only [not_exists, not_and, Submodule.mem_map, Submodule.span_image _]
    intro p m
    apply_fun Polynomial.eval (1 : ℝ)
    simp only [Module.End.pow_apply]
    suffices (Polynomial.derivative^[n - k] p).eval 1 = 0 by
      rw [this]
      exact (bernsteinPolynomial.iterate_derivative_at_1_ne_zero ℝ n k h).symm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ m
    · simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
      rintro ⟨a, w⟩
      change eval 1 (Polynomial.derivative^[n - k] (bernsteinPolynomial ℝ n a)) = 0
      rw [bernsteinPolynomial.iterate_derivative_at_1_eq_zero_of_lt ℝ n
        ((tsub_lt_tsub_iff_left_of_le h).mpr w)]
    · simp
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro a x _ h
      simp [h]

theorem coefficients_unique {n : ℕ} {c d : Fin (n + 1) → ℝ}
    (h : ∑ j, c j • bernsteinPolynomial ℝ n j = ∑ j, d j • bernsteinPolynomial ℝ n j) :
    c = d := by
  have hli := linearIndependent_aux n (n + 1) le_rfl
  funext j
  have := Fintype.linearIndependent_iff.mp hli (c - d)
    (by simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp (this j)

/-- `restricted` is the Bernstein vector of the affinely substituted polynomial. -/
theorem comp_eq_restricted {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (l w : ℝ) :
    p.comp (C l + C w * X) = ∑ k, restricted N p l w k • bernsteinPolynomial ℝ N k := by
  apply Polynomial.funext
  intro x
  simp only [eval_comp, eval_add, eval_C, eval_mul, eval_X, eval_finsetSum, eval_smul,
    smul_eq_mul]
  exact restricted_value hN l w x

/-- Values at points of `[0, 1]` in the leaf coordinate are positive. -/
theorem pos_of_passes {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {l w x : ℝ}
    (h : Passes N p l w) (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < p.eval (l + w * x) := by
  rw [restricted_value hN]
  have hterm (k : Fin (N + 1)) : 0 ≤ restricted N p l w k * weight N k x :=
    mul_nonneg (h.1 k) (weight_nonneg N k hx)
  rcases eq_or_lt_of_le hx.2 with hx1 | hx1
  · refine Finset.sum_pos' (fun k _ => hterm k) ⟨Fin.last N, mem_univ _, ?_⟩
    rw [Fin.val_last, weight_last, hx1, one_pow, mul_one]
    exact h.2.2
  · refine Finset.sum_pos' (fun k _ => hterm k) ⟨0, mem_univ _, ?_⟩
    rw [Fin.val_zero, weight_zero]
    exact mul_pos h.2.1 (pow_pos (sub_pos.mpr hx1) N)

end Heredity

open Heredity in
/-- Heredity, general form: for all `s, t ∈ [0, 1]` the leaf test passes on
`[l + w s, l + w t]` read from `l + w s` with width `w (t - s)`. No condition on the sign of
`w` or on the order of `s` and `t`. -/
theorem passes_affine {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {l w s t : ℝ}
    (h : Passes N p l w) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Passes N p (l + w * s) (w * (t - s)) := by
  have hcomp : p.comp (C (l + w * s) + C (w * (t - s)) * X) =
      (p.comp (C l + C w * X)).comp (C s + C (t - s) * X) := by
    apply Polynomial.funext
    intro x
    simp only [eval_comp, eval_add, eval_C, eval_mul, eval_X]
    ring_nf
  rw [comp_eq_restricted hN, comp_eq_restricted hN, Polynomial.sum_comp] at hcomp
  simp only [smul_comp] at hcomp
  obtain ⟨c, hc, hceq⟩ := cone_sum univ _ fun k _ =>
    cone_smul (h.1 k) (cone_comp (N := N) k hs ht)
  rw [← hcomp] at hceq
  have hcoef := coefficients_unique hceq
  refine ⟨fun k => hcoef ▸ hc k, ?_, ?_⟩
  · rw [restricted_first hN]
    exact pos_of_passes hN h hs
  · rw [restricted_last hN, show l + w * s + w * (t - s) = l + w * t by ring]
    exact pos_of_passes hN h ht

/-- Heredity (report 3.2, 5.1): a passing interval passes on every subinterval. -/
theorem passes_sub {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {l w s t : ℝ}
    (h : Passes N p l w) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    Passes N p (l + w * s) (w * (t - s)) :=
  passes_affine hN h ⟨hs, by linarith⟩ ⟨by linarith, ht⟩

/-- Heredity on dyadic leaves: a leaf inside an accepted leaf is accepted. -/
theorem leafPositive_sub {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {c d : Leaf}
    (h : LeafPositive N p d) (hlow : d.low ≤ c.low) (hhigh : c.high ≤ d.high) :
    LeafPositive N p c := by
  have hw := d.width_pos
  have hcw := c.width_pos
  unfold Leaf.high at hhigh
  have hp := passes_sub hN h (s := (c.low - d.low) / d.width) (t := (c.high - d.low) / d.width)
    (div_nonneg (by linarith) hw.le)
    (div_lt_div_of_pos_right (by unfold Leaf.high; linarith) hw)
    ((div_le_one hw).mpr (by unfold Leaf.high; linarith))
  unfold LeafPositive
  convert hp using 2
  · field_simp
    ring
  · unfold Leaf.high
    field_simp
    ring

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.passes_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.passes_affine

/-- info: 'Navier.Semantics.UnitSign.passes_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.passes_sub

/-- info: 'Navier.Semantics.UnitSign.leafPositive_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.leafPositive_sub
