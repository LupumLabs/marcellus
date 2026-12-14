import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-! Finite exact obstructions to polynomial transfers of homogeneous sextics. -/

namespace Max.TraceTransferSeparation

open scoped BigOperators NNReal Topology

set_option autoImplicit false

/-- The weight is nonnegative and the sample uses the common oriented trace. -/
structure Sample (X : Type*) where
  state : X
  s : ℝ
  t : ℝ
  weight : ℝ≥0

noncomputable def pairing {I X : Type*} [Fintype I]
    (samples : I → Sample X) (f : X → ℝ → ℝ → ℝ) : ℝ :=
  ∑ i, (samples i).weight * f (samples i).state (samples i).s (samples i).t

/-- Seven exact cancellations, in the order `s^(6-r) * t^r`. -/
def MatchedMoments {I J X Y : Type*} [Fintype I] [Fintype J]
    (left : I → Sample X) (right : J → Sample Y) : Prop :=
  ∀ r : Fin 7,
    pairing left (fun _ s t => s ^ (6 - r.val) * t ^ r.val) =
      pairing right (fun _ s t => s ^ (6 - r.val) * t ^ r.val)

open Polynomial in
private noncomputable def restrictToRay (p : MvPolynomial (Fin 2) ℝ) (s t : ℝ) : ℝ[X] :=
  ∑ d ∈ p.support, C (p.coeff d * (s ^ d 0 * t ^ d 1)) * X ^ (d 0 + d 1)

open Polynomial in
private theorem eval_restrictToRay (p : MvPolynomial (Fin 2) ℝ) (s t a : ℝ) :
    (restrictToRay p s t).eval a = MvPolynomial.eval ![a * s, a * t] p := by
  calc
    _ = ∑ d ∈ p.support, p.coeff d * (s ^ d 0 * t ^ d 1) * a ^ (d 0 + d 1) := by
      simp [restrictToRay, Polynomial.eval_finsetSum]
    _ = ∑ d ∈ p.support, MvPolynomial.eval ![a * s, a * t] (MvPolynomial.monomial d (p.coeff d)) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_add, mul_pow]
        ring
      · intro i
        exact pow_zero _
    _ = _ := by rw [← map_sum, MvPolynomial.support_sum_monomial_coeff]

open Polynomial in
private theorem coeff_six_restrictToRay (p : MvPolynomial (Fin 2) ℝ) (s t : ℝ) :
    (restrictToRay p s t).coeff 6 =
      ∑ d ∈ p.support.filter (fun d => d 0 + d 1 = 6), p.coeff d * (s ^ d 0 * t ^ d 1) := by
  classical
  rw [restrictToRay, finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : d 0 + d 1 = 6 <;> simp only [coeff_C_mul_X_pow, eq_comm (a := 6), h, if_true,
    if_false]

open Polynomial Filter in
private theorem coeff_of_ray_bounds {lo hi : ℝ} (p : ℝ[X]) (n : ℕ)
    (bounds : ∀ a : ℝ, 0 < a → lo * a ^ n ≤ p.eval a ∧ p.eval a ≤ hi * a ^ n) :
    lo ≤ p.coeff n ∧ p.coeff n ≤ hi := by
  have atZero (q : ℝ[X]) (k : ℕ)
      (h : ∀ a : ℝ, 0 < a → lo * a ^ k ≤ q.eval a ∧ q.eval a ≤ hi * a ^ k) :
      lo * 0 ^ k ≤ q.eval 0 ∧ q.eval 0 ≤ hi * 0 ^ k := by
    have pos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
    have lim (c : ℝ) : Tendsto (fun a : ℝ => c * a ^ k) (𝓝[>] 0) (𝓝 (c * 0 ^ k)) :=
      (continuous_const.mul (continuous_id.pow k)).continuousAt.continuousWithinAt
    have evalLim : Tendsto q.eval (𝓝[>] 0) (𝓝 (q.eval 0)) :=
      q.continuous.continuousAt.continuousWithinAt
    exact ⟨le_of_tendsto_of_tendsto (lim lo) evalLim (pos.mono fun a ha => (h a ha).1),
      le_of_tendsto_of_tendsto evalLim (lim hi) (pos.mono fun a ha => (h a ha).2)⟩
  induction n generalizing p with
  | zero => simpa only [pow_zero, mul_one, ← coeff_zero_eq_eval_zero] using atZero p 0 bounds
  | succ n ih =>
    have coeffZero : p.coeff 0 = 0 := by
      have h := atZero p (n + 1) bounds
      simp only [zero_pow (Nat.succ_ne_zero n), mul_zero, ← coeff_zero_eq_eval_zero] at h
      exact le_antisymm h.2 h.1
    have hMul : X * p.divX = p := by simpa [coeffZero] using p.X_mul_divX_add
    rw [← coeff_divX]
    apply ih
    intro a ha
    have hEval := congrArg (fun q : ℝ[X] => q.eval a) hMul
    simp only [eval_mul, eval_X] at hEval
    have h := bounds a ha
    rw [← hEval, pow_succ, ← mul_assoc, ← mul_assoc, mul_comm (lo * a ^ n),
      mul_comm (hi * a ^ n)] at h
    exact ⟨(mul_le_mul_iff_right₀ ha).mp h.1, (mul_le_mul_iff_right₀ ha).mp h.2⟩

open Polynomial in
private theorem matched_ray_coeffs {I J X Y : Type*} [Fintype I] [Fintype J]
    {left : I → Sample X} {right : J → Sample Y} (matched : MatchedMoments left right)
    (p : MvPolynomial (Fin 2) ℝ) :
    pairing left (fun _ s t => (restrictToRay p s t).coeff 6) =
      pairing right (fun _ s t => (restrictToRay p s t).coeff 6) := by
  classical
  let terms := p.support.filter (fun d => d 0 + d 1 = 6)
  unfold pairing
  simp_rw [coeff_six_restrictToRay, Finset.mul_sum]
  change (∑ i, ∑ d ∈ terms, (left i).weight * (p.coeff d * ((left i).s ^ d 0 * (left i).t ^ d 1))) =
    ∑ j, ∑ d ∈ terms, (right j).weight * (p.coeff d * ((right j).s ^ d 0 * (right j).t ^ d 1))
  rw [Finset.sum_comm (t := terms), Finset.sum_comm (t := terms)]
  apply Finset.sum_congr rfl
  intro d hd
  have hd := (Finset.mem_filter.mp hd).2
  let r : Fin 7 := ⟨d 1, by omega⟩
  have hs : 6 - r.val = d 0 := by dsimp [r]; omega
  have h := matched r
  rw [hs] at h
  dsimp only [pairing, r] at h
  simp_rw [mul_left_comm _ (p.coeff d), ← Finset.mul_sum]
  exact congrArg (p.coeff d * ·) h

/-- Matching the seven trace moments and a strictly negative pairing forbid
every polynomial transfer. On each positive ray the degree-six coefficient
of a candidate inherits the two local bounds, so higher degrees cannot help. -/
theorem no_polynomial_transfer {I J X Y : Type*} [Fintype I] [Fintype J]
    [SMul ℝ X] [SMul ℝ Y] [Nonempty X] [Nonempty Y]
    {left : I → Sample X} {right : J → Sample Y}
    {f : X → ℝ → ℝ → ℝ} {g : Y → ℝ → ℝ → ℝ}
    (matched : MatchedMoments left right) (negative : pairing left f + pairing right g < 0)
    (hf : ∀ (a : ℝ) x s t, f (a • x) (a * s) (a * t) = a ^ 6 * f x s t)
    (hg : ∀ (a : ℝ) y s t, g (a • y) (a * s) (a * t) = a ^ 6 * g y s t)
    (p : MvPolynomial (Fin 2) ℝ) :
    ¬ ((∀ x s t, 0 ≤ f x s t + MvPolynomial.eval ![s, t] p) ∧
       (∀ y s t, 0 ≤ g y s t - MvPolynomial.eval ![s, t] p)) := by
  rintro ⟨leftBound, rightBound⟩
  let h (s t : ℝ) := (restrictToRay p s t).coeff 6
  have bound (x y s t) : -f x s t ≤ h s t ∧ h s t ≤ g y s t := by
    apply coeff_of_ray_bounds
    intro a _
    rw [eval_restrictToRay]
    have l := leftBound (a • x) (a * s) (a * t)
    have r := rightBound (a • y) (a * s) (a * t)
    rw [hf] at l
    rw [hg] at r
    constructor <;> linarith only [l, r]
  have matchedCoeffs := matched_ray_coeffs matched p
  have hl : 0 ≤ pairing left f + pairing left (fun _ => h) := by
    unfold pairing
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro k _
    have hk := (bound (left k).state (Classical.arbitrary Y) (left k).s (left k).t).1
    rw [← mul_add]
    exact mul_nonneg (left k).weight.coe_nonneg (by linarith)
  have hr : 0 ≤ pairing right g - pairing right (fun _ => h) := by
    unfold pairing
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro k _
    have hk := (bound (Classical.arbitrary X) (right k).state (right k).s (right k).t).2
    rw [← mul_sub]
    exact mul_nonneg (right k).weight.coe_nonneg (sub_nonneg.mpr hk)
  change pairing left (fun _ => h) = pairing right (fun _ => h) at matchedCoeffs
  linarith only [negative, matchedCoeffs, hl, hr]

end Max.TraceTransferSeparation
