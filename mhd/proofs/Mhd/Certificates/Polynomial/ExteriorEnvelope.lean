import Mhd.Certificates.Polynomial.LagrangeExchange
import Mathlib.Algebra.Polynomial.Taylor

/-!
# A simultaneous exterior envelope from one signed moment certificate

To the right of the sample grid, a single weighted profile maximizes
the absolute value of every derivative, at every exterior point. The proof
uses nonnegative Taylor coefficients of products of shifted linear factors.
-/

namespace Mhd.Certificates.Polynomial.SignedMoments.Exchange
noncomputable section

open Finset _root_.Polynomial

variable {ι : Type*} [DecidableEq ι] {x c : ι → ℝ} {s : Finset ι} {i : ι} {z : ℝ}

private theorem taylor_product_nonneg (hz : ∀ k ∈ s, x k ≤ z) (n : ℕ) :
    0 ≤ (taylor z (∏ k ∈ s, (X - C (x k)))).coeff n := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [prod_empty, taylor_one, coeff_C]
    split <;> simp
  | @insert a t ha ih =>
    have hza := hz a (mem_insert_self _ _)
    have ht : ∀ k ∈ t, x k ≤ z := fun k hk => hz k (mem_insert_of_mem hk)
    rw [prod_insert ha, taylor_mul, map_sub, taylor_X, taylor_C, add_sub_assoc,
      ← map_sub, add_mul, coeff_add, coeff_C_mul]
    refine add_nonneg ?_ (mul_nonneg (sub_nonneg.mpr hza) (ih ht n))
    cases n with
    | zero => rw [coeff_X_mul_zero]
    | succ n => rw [coeff_X_mul]; exact ih ht n

/-- The orientation picked at 1 simultaneously orients every Taylor
coefficient of each cardinal polynomial on the exterior ray. -/
theorem oriented_cardinal (h1 : ∀ k ∈ s, x k < 1)
    (hz : ∀ k ∈ s, x k ≤ z) (n : ℕ) :
    orient (weight x s i) * (taylor z (Lagrange.basis s x i)).coeff n =
      |(taylor z (Lagrange.basis s x i)).coeff n| := by
  let a : ℝ := ∏ k ∈ s.erase i, (x i - x k)⁻¹
  let p : ℝ[X] := ∏ k ∈ s.erase i, (X - C (x k))
  have he : Lagrange.basis s x i = C a * p := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, prod_mul_distrib, a, p, map_prod]
  have hp : 0 < p.eval 1 := by
    unfold p
    rw [eval_prod]
    refine prod_pos fun k hk => ?_
    rw [eval_sub, eval_X, eval_C]
    exact sub_pos.mpr (h1 k (mem_erase.mp hk).2)
  have ha : orient (weight x s i) * a = |a| := by
    apply mul_right_cancel₀ hp.ne'
    rw [mul_assoc, ← abs_of_pos hp, ← abs_mul]
    rw [abs_of_pos hp, show weight x s i = a * p.eval 1 by rw [weight, he, eval_mul, eval_C]]
    exact orient_mul _
  have hn : 0 ≤ (taylor z p).coeff n :=
    taylor_product_nonneg (fun k hk => hz k (mem_erase.mp hk).2) n
  rw [he, taylor_mul, taylor_C, coeff_C_mul, ← mul_assoc, ha, abs_mul, abs_of_nonneg hn]

/-- All orders of Taylor coefficients on a half-line are controlled
by the same profile, using only the samples in the support. -/
theorem taylor_envelope (hx : Function.Injective x)
    (h1 : ∀ k ∈ s, x k < 1) (hz : ∀ k ∈ s, x k ≤ z)
    {p : ℝ[X]} (hd : p.degree < s.card) (hf : ∀ k ∈ s, |p.eval (x k)| ≤ c k)
    (n : ℕ) :
    |(taylor z p).coeff n| ≤ (taylor z (profile x c s)).coeff n := by
  conv_lhs => arg 1; rw [Lagrange.eq_interpolate hx.injOn hd]
  unfold profile
  simp only [Lagrange.interpolate_apply, map_sum, finsetSum_coeff, taylor_mul, taylor_C,
    coeff_C_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun k hk => ?_
  rw [abs_mul, mul_comm (orient _) (c k), mul_assoc, oriented_cardinal h1 hz]
  exact mul_le_mul_of_nonneg_right (hf k hk) (abs_nonneg _)

theorem derivative_envelope (hx : Function.Injective x)
    (h1 : ∀ k ∈ s, x k < 1) (hz : ∀ k ∈ s, x k ≤ z)
    {p : ℝ[X]} (hd : p.degree < s.card) (hf : ∀ k ∈ s, |p.eval (x k)| ≤ c k)
    (n : ℕ) :
    |(derivative^[n] p).eval z| ≤ (derivative^[n] (profile x c s)).eval z := by
  have he : ∀ q : ℝ[X], (derivative^[n] q).eval z =
      (n.factorial : ℝ) * (taylor z q).coeff n := by
    intro q
    rw [← factorial_smul_hasseDeriv, taylor_coeff]
    simp [nsmul_eq_mul]
  rw [he, he, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (taylor_envelope hx h1 hz hd hf n) (Nat.cast_nonneg _)

/-- One admissible polynomial simultaneously optimizes every exterior
derivative problem. Order zero includes every exterior evaluation.
The support, the polynomial, and all the contact signs are independent
of both the evaluation point and the order. -/
theorem simultaneous_extremizer [Fintype ι] (hx : Function.Injective x)
    (h1 : ∀ i, x i < 1) (hc : ∀ i, 0 ≤ c i) {d : ℕ} (hd : d < Fintype.card ι) :
    ∃ s : Finset ι, s.card = d + 1 ∧ (profile x c s).degree < ↑(d + 1) ∧
      (∀ i, |(profile x c s).eval (x i)| ≤ c i) ∧
      (∀ i ∈ s, |(profile x c s).eval (x i)| = c i) ∧
      ∀ (z : ℝ), (∀ i, x i ≤ z) → ∀ (n : ℕ) (p : ℝ[X]), p.degree < ↑(d + 1) →
        (∀ i, |p.eval (x i)| ≤ c i) →
        |(derivative^[n] p).eval z| ≤ (derivative^[n] (profile x c s)).eval z := by
  obtain ⟨s, _, hs, hf⟩ := minimum_on_subset hx (fun i => (h1 i).ne) hc
    (show d + 1 ≤ (univ : Finset ι).card by simpa using hd)
  refine ⟨s, hs, ?_, fun i => hf i (mem_univ _),
    fun _ hi => profile_contact hx hc hi, fun z hz n p hp hb => ?_⟩
  · rw [← hs]
    exact profile_degree hx
  exact derivative_envelope hx (fun i _ => h1 i) (fun i _ => hz i)
    (by rw [hs]; exact hp) (fun i _ => hb i) n

end
end Mhd.Certificates.Polynomial.SignedMoments.Exchange

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Exchange.derivative_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Exchange.derivative_envelope

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Exchange.simultaneous_extremizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Exchange.simultaneous_extremizer
