import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Real denotation and interval hulls for the finite barrier polynomial basis.

The coefficient formula is separate from the Rust conversion recurrence.
-/

namespace Navier.Semantics.BernsteinEnclosure

open Finset

noncomputable section

def weight (n k : ℕ) (x : ℝ) : ℝ := (bernsteinPolynomial ℝ n k).eval x

theorem weight_formula (n k : ℕ) (x : ℝ) :
    weight n k x = n.choose k * x ^ k * (1 - x) ^ (n - k) := by
  simp [weight, bernsteinPolynomial]

theorem weight_nonneg (n k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ weight n k x := by
  rw [weight_formula]
  have h0 := hx.1
  have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  positivity

theorem weight_sum (n : ℕ) (x : ℝ) : (∑ k ∈ range (n + 1), weight n k x) = 1 := by
  have h := congrArg (Polynomial.evalRingHom x) (bernsteinPolynomial.sum ℝ n)
  simpa [weight] using h

theorem monomial_expansion (n i : ℕ) (hi : i ≤ n) (x : ℝ) :
    (∑ k ∈ range (n + 1), (k.choose i : ℝ) / n.choose i * weight n k x) = x ^ i := by
  have hn : (n.choose i : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hi
  have vanishing : (∑ k ∈ range i, (k.choose i : ℝ) / n.choose i * weight n k x) = 0 := by
    apply sum_eq_zero
    intro k hk
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hk)]
  have shifted (k : ℕ) :
      ((i + k).choose i : ℝ) / n.choose i * weight n (i + k) x =
        x ^ i * weight (n - i) k x := by
    have hc : (n.choose (i + k) : ℝ) * (i + k).choose i =
        (n.choose i : ℝ) * (n - i).choose k := by
      have h := Nat.choose_mul (n := n) (Nat.le_add_right i k)
      rw [Nat.add_sub_cancel_left] at h
      exact_mod_cast h
    have coefficient : ((i + k).choose i : ℝ) / n.choose i * n.choose (i + k) =
        (n - i).choose k := by
      field_simp
      nlinarith [hc]
    rw [weight_formula, weight_formula, pow_add, Nat.sub_add_eq]
    calc
      _ = (((i + k).choose i : ℝ) / n.choose i * n.choose (i + k)) *
          (x ^ i * x ^ k) * (1 - x) ^ (n - i - k) := by ring
      _ = _ := by rw [coefficient]; ring
  rw [show n + 1 = i + (n - i + 1) by omega, sum_range_add, vanishing, zero_add]
  simp_rw [shifted]
  rw [← mul_sum, weight_sum, mul_one]

def controls {n : ℕ} (a : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ i, a i * ((k.val.choose i.val : ℝ) / n.choose i.val)

theorem controls_value {n : ℕ} (a : Fin (n + 1) → ℝ) (x : ℝ) :
    (∑ k, controls a k * weight n k x) = ∑ i, a i * x ^ i.val := by
  simp only [controls, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [show (∑ k : Fin (n + 1), a i * ((k.val.choose i.val : ℝ) / n.choose i.val) *
      weight n k x) = a i * ∑ k : Fin (n + 1),
        (k.val.choose i.val : ℝ) / n.choose i.val * weight n k x by
    rw [mul_sum]; apply sum_congr rfl; intro k _; ring]
  congr 1
  simpa [sum_range] using monomial_expansion n i.val (Nat.le_of_lt_succ i.isLt) x

theorem curve_hull {n : ℕ} (b : Fin (n + 1) → ℝ) (low high x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k, b k ∈ Set.Icc low high) :
    (∑ k, b k * weight n k x) ∈ Set.Icc low high := by
  have hs : (∑ k : Fin (n + 1), weight n k x) = 1 := by
    simpa [sum_range] using weight_sum n x
  constructor
  · calc
      low = ∑ k : Fin (n + 1), low * weight n k x := by rw [← mul_sum, hs, mul_one]
      _ ≤ _ := sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hb k).1 (weight_nonneg n k hx)
  · calc
      _ ≤ ∑ k : Fin (n + 1), high * weight n k x :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hb k).2 (weight_nonneg n k hx)
      _ = high := by rw [← mul_sum, hs, mul_one]

abbrev Grid (n m : ℕ) := Fin (n + 1) → Fin (m + 1) → ℝ

def powerValue {n m : ℕ} (a : Grid n m) (z eta : ℝ) : ℝ :=
  ∑ i, ∑ j, a i j * z ^ i.val * eta ^ j.val

def tensorControls {n m : ℕ} (a : Grid n m) (k : Fin (n + 1)) (l : Fin (m + 1)) : ℝ :=
  controls (fun j => controls (fun i => a i j) k) l

def tensorValue {n m : ℕ} (b : Grid n m) (z eta : ℝ) : ℝ :=
  ∑ k, (∑ l, b k l * weight m l eta) * weight n k z

theorem tensor_controls_value {n m : ℕ} (a : Grid n m) (z eta : ℝ) :
    tensorValue (tensorControls a) z eta = powerValue a z eta := by
  unfold tensorValue tensorControls
  simp_rw [controls_value]
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ j, (∑ k, controls (fun i => a i j) k * weight n k z) * eta ^ j.val := by
      apply sum_congr rfl
      intro j _
      rw [sum_mul]
      apply sum_congr rfl
      intro k _
      ring
    _ = ∑ j, (∑ i, a i j * z ^ i.val) * eta ^ j.val := by simp_rw [controls_value]
    _ = powerValue a z eta := by simp only [powerValue, sum_mul]; rw [sum_comm]

theorem tensor_hull {n m : ℕ} (b : Grid n m) (low high z eta : ℝ)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (he : eta ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i j, b i j ∈ Set.Icc low high) :
    tensorValue b z eta ∈ Set.Icc low high := by
  apply curve_hull _ low high z hz
  intro i
  exact curve_hull (b i) low high eta he (hb i)

theorem power_hull {n m : ℕ} (a : Grid n m) (low high z eta : ℝ)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (he : eta ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i j, tensorControls a i j ∈ Set.Icc low high) :
    powerValue a z eta ∈ Set.Icc low high := by
  rw [← tensor_controls_value]
  exact tensor_hull _ low high z eta hz he hb

theorem residual_between_endpoints (f g lower upper coefficient low high : ℝ)
    (hc : coefficient ∈ Set.Icc lower upper)
    (hl : f - lower * g ∈ Set.Icc low high)
    (hu : f - upper * g ∈ Set.Icc low high) :
    f - coefficient * g ∈ Set.Icc low high := by
  rcases le_total 0 g with hg | hg
  · have a := mul_nonneg (sub_nonneg.mpr hc.1) hg
    have b := mul_nonneg (sub_nonneg.mpr hc.2) hg
    constructor <;> nlinarith [hl.1, hl.2, hu.1, hu.2]
  · have a := mul_nonneg (sub_nonneg.mpr hc.1) (neg_nonneg.mpr hg)
    have b := mul_nonneg (sub_nonneg.mpr hc.2) (neg_nonneg.mpr hg)
    constructor <;> nlinarith [hl.1, hl.2, hu.1, hu.2]

end
end Navier.Semantics.BernsteinEnclosure

/-- info: 'Navier.Semantics.BernsteinEnclosure.monomial_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BernsteinEnclosure.monomial_expansion

/-- info: 'Navier.Semantics.BernsteinEnclosure.tensor_controls_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BernsteinEnclosure.tensor_controls_value

/-- info: 'Navier.Semantics.BernsteinEnclosure.power_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BernsteinEnclosure.power_hull

/-- info: 'Navier.Semantics.BernsteinEnclosure.residual_between_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.BernsteinEnclosure.residual_between_endpoints
