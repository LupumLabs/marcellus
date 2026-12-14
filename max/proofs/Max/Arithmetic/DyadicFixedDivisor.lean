import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Transfer a fixed divisor on the natural grid to a dyadic disc by falling factorials. -/

namespace Max.Arithmetic.DyadicRadius

open Polynomial Finset

set_option autoImplicit false

variable {R : Type*} [CommRing R] {b k : ℕ}

private lemma strip {m : ℕ} (hm : m ≠ 0) (hl : m < 2 ^ (b + 1)) (x : R) :
    ∃ a : R, IsCoprime 2 a ∧ (m : R) ∣ a * (2 ^ b * x) := by
  obtain ⟨e, u, hu, he⟩ := Nat.exists_eq_two_pow_mul_odd hm
  have h : e ≤ b := by
    by_contra! hn
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    have h₂ := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (show 2 ^ e ∣ m from ⟨u, he⟩)
    omega
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hu
    exact ⟨-(w : R), 1, by rw [hw]; push_cast; ring⟩
  · rw [he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (2 ^ e : R)]
    exact mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)

private lemma tail (n : ℕ) (hl : n < 2 ^ (b + 1)) (x : R) :
    ∃ a : R, IsCoprime 2 a ∧ (n.factorial : R) ∣
      a * ∏ i ∈ range n, (2 ^ b * x - ((i + 1 : ℕ) : R)) := by
  induction n with
  | zero => exact ⟨1, ⟨0, 1, by simp⟩, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, hd⟩ := ih (by omega)
    obtain ⟨u, hu, he⟩ := strip (by omega : n + 1 ≠ 0) hl x
    refine ⟨u*a, hu.mul_right ha, ?_⟩
    rw [prod_range_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm (∏ _ ∈ _, _), mul_mul_mul_comm]
    apply mul_dvd_mul _ hd
    rw [mul_sub]
    exact dvd_sub he (dvd_mul_left _ _)

private lemma falling (n : ℕ) (hl : n < 2 ^ (b + 1)) (x c : R)
    (h : (2 : R) ^ k ∣ c * n.factorial) :
    (2 : R) ^ k ∣ c * eval (2 ^ b * x) (descPochhammer R n) := by
  have prod_form (m : ℕ) : eval (2 ^ b * x) (descPochhammer R m) =
      ∏ i ∈ range m, (2 ^ b * x - i) := by
    induction m with
    | zero => simp
    | succ m ih => rw [descPochhammer_succ_right, eval_mul, ih, eval_sub, eval_X,
        eval_natCast, prod_range_succ]
  rw [prod_form]
  cases n with
  | zero => simpa using h
  | succ n =>
    obtain ⟨a, ha, hd⟩ := tail n (by omega : n < 2 ^ (b + 1)) x
    obtain ⟨u, hu, he⟩ := strip (by omega : n + 1 ≠ 0) hl x
    apply (ha.mul_right hu).pow_left.dvd_of_dvd_mul_left
    rw [prod_range_succ', Nat.cast_zero, sub_zero, mul_left_comm (a * u) c,
      mul_mul_mul_comm]
    apply h.trans
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : R)]
    exact mul_dvd_mul dvd_rfl (mul_dvd_mul hd he)

/-- The radius is controlled by degree, even when the coefficients themselves are
polynomials in parameters already lifted from the natural grid. -/
theorem lift [IsDomain R] (f : R[X]) (hl : f.natDegree < 2 ^ (b + 1))
    (h : ∀ m : ℕ, (2 : R) ^ k ∣ f.eval (m : R)) (x : R) :
    (2 : R) ^ k ∣ f.eval (2 ^ b * x) := by
  induction f using WellFounded.induction (InvImage.wf (fun f : R[X] => f.degree) wellFounded_lt) with
  | h f ih =>
    by_cases hf : f = 0
    · simp [hf]
    have hc : (2 : R) ^ k ∣ f.leadingCoeff * (f.natDegree.factorial : R) := by
      have eq := congrFun f.fwdDiff_iter_degree_eq_factorial (0 : R)
      rw [fwdDiff_iter_eq_sum_shift] at eq
      simp only [Pi.smul_apply, Pi.natCast_apply, smul_eq_mul] at eq
      rw [← eq]
      apply dvd_sum
      intro i _
      rw [zsmul_eq_mul, zero_add, nsmul_eq_mul, mul_one]
      exact dvd_mul_of_dvd_right (h i) _
    let q := C f.leadingCoeff * descPochhammer R f.natDegree
    have hq : (f - q).degree < f.degree := by
      apply degree_sub_lt _ hf
      · simp [q, leadingCoeff_mul, (monic_descPochhammer R f.natDegree).leadingCoeff]
      · have hmon := monic_descPochhammer R f.natDegree
        unfold q
        rw [degree_C_mul (leadingCoeff_ne_zero.mpr hf),
          degree_eq_natDegree hmon.ne_zero, descPochhammer_natDegree, degree_eq_natDegree hf]
    have hn : (f - q).natDegree ≤ f.natDegree := natDegree_le_natDegree hq.le
    have hr (m : ℕ) : (2 : R) ^ k ∣ eval (m:R) (f - q) := by
      rw [eval_sub]
      apply dvd_sub (h m)
      simp only [q, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc]
      exact dvd_mul_of_dvd_left hc _
    have hr' := ih (f - q) hq (hn.trans_lt hl) hr
    rw [eval_sub] at hr'
    have hq' := falling _ hl x _ hc
    rw [← sub_add_cancel (eval _ f) (eval (2 ^ b*x) q)]
    exact dvd_add hr' (by simpa [q] using hq')

end Max.Arithmetic.DyadicRadius
