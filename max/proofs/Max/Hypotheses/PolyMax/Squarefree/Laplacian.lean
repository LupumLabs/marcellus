import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! # Algebraic Laplacian and degree

We work with formal partial derivatives. A nonconstant polynomial has a
partial derivative attaining the sharp degree bound, even when the polynomial
is inhomogeneous.
-/

namespace Max.Hypotheses.PolyMax.HarmonicForm

open MvPolynomial Finset

set_option autoImplicit false
noncomputable section

variable {σ : Type*}

/-- Differentiation shifts the support down by one in the chosen variable,
discarding the terms independent of that variable. -/
theorem mem_partial_support (f : MvPolynomial σ ℝ) (i : σ) (m : σ →₀ ℕ) :
    m ∈ (pderiv i f).support ↔ m + Finsupp.single i 1 ∈ f.support := by
  classical
  let v := Finsupp.single i (1 : ℕ)
  have eq : coeff m (pderiv i f) = coeff (m + v) f * ↑(m i + 1) := by
    conv => lhs; rw [f.as_sum, map_sum, coeff_sum]
    rw [sum_eq_single (m + v)]
    · simp [pderiv_monomial, coeff_monomial, v]
    · intro n _ hne
      rw [pderiv_monomial, coeff_monomial]
      by_cases hn : n i = 0
      · simp [hn]
      refine if_neg fun he => hne ?_
      rw [← he, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hn))]
    · intro h
      simp [notMem_support_iff.mp h]
  rw [mem_support_iff, eq, mem_support_iff, mul_ne_zero_iff]
  exact and_iff_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

theorem partial_comm (i j : σ) (f : MvPolynomial σ ℝ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f k hf =>
    simp only [pderiv_mul, map_add, hf, pderiv_X, Pi.single_apply]
    split_ifs <;> simp
    ring

variable [Fintype σ]

private theorem top_term {f : MvPolynomial σ ℝ} (hf : f ≠ 0) :
    ∃ m ∈ f.support, f.totalDegree = ∑ i, m i := by
  obtain ⟨m, hm, eq⟩ := exists_mem_eq_sup _ (support_nonempty.mpr hf)
    (fun m => m.sum fun _ n => n)
  rw [Finsupp.sum_fintype m _ (by simp)] at eq
  exact ⟨m, hm, eq⟩

theorem partial_degree {f : MvPolynomial σ ℝ} {i : σ} (h : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree + 1 ≤ f.totalDegree := by
  classical
  obtain ⟨m, hm, eq⟩ := top_term h
  have le := le_totalDegree ((mem_partial_support _ _ _).mp hm)
  rw [Finsupp.sum_fintype _ _ (by simp)] at le
  simpa [eq, sum_add_distrib, Finsupp.single_apply] using le

theorem exists_partial {f : MvPolynomial σ ℝ} (h : 0 < f.totalDegree) :
    ∃ i, pderiv i f ≠ 0 ∧ (pderiv i f).totalDegree + 1 = f.totalDegree := by
  classical
  obtain ⟨m, hm, eq⟩ := top_term (f := f) (by rintro rfl; simp at h)
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! hzero
    simp [eq, hzero] at h
  have split : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi))
  have mem : m - Finsupp.single i 1 ∈ (pderiv i f).support :=
    (mem_partial_support _ _ _).mpr (by rwa [split])
  have nz := support_nonempty.mp ⟨_, mem⟩
  refine ⟨i, nz, le_antisymm (partial_degree nz) ?_⟩
  have le := le_totalDegree mem
  rw [Finsupp.sum_fintype _ _ (by simp)] at le
  rw [eq, ← split]
  simpa [sum_add_distrib, Finsupp.single_apply] using Nat.add_le_add_right le 1

/-- The algebraic Laplacian in the given variables. -/
def lap : Module.End ℝ (MvPolynomial σ ℝ) where
  toFun f := ∑ i, pderiv i (pderiv i f)
  map_add' f g := by simp [sum_add_distrib]
  map_smul' r f := by simp [smul_sum]

theorem lap_apply (f : MvPolynomial σ ℝ) :
    lap f = ∑ i, pderiv i (pderiv i f) := rfl

theorem partial_lap (i : σ) (f : MvPolynomial σ ℝ) :
    pderiv i (lap f) = lap (pderiv i f) := by
  rw [lap_apply, lap_apply, map_sum]
  exact sum_congr rfl fun j _ => by rw [partial_comm i j, partial_comm i j]

theorem partial_lap_pow (i : σ) (f : MvPolynomial σ ℝ) (n : ℕ) :
    pderiv i ((lap ^ n) f) = (lap ^ n) (pderiv i f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Module.End.mul_apply, partial_lap, ih, Module.End.mul_apply]

theorem lap_mul (f g : MvPolynomial σ ℝ) :
    lap (f * g) = lap f * g + f * lap g +
      ∑ i, (pderiv i f * pderiv i g + pderiv i f * pderiv i g) := by
  simp only [lap_apply, map_add, pderiv_mul, sum_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem lap_degree {f : MvPolynomial σ ℝ} (h : lap f ≠ 0) :
    (lap f).totalDegree + 2 ≤ f.totalDegree := by
  obtain ⟨m, hm, eq⟩ := top_term h
  rw [lap_apply, mem_support_iff, coeff_sum] at hm
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hm
  have mem := mem_support_iff.mpr hi
  have le := le_totalDegree mem
  rw [Finsupp.sum_fintype _ _ (by simp)] at le
  have nz := support_nonempty.mp ⟨_, mem⟩
  have l₁ := partial_degree nz
  have l₂ := partial_degree (f := f) (i := i) (by intro e; simp [e] at nz)
  omega

theorem lap_pow_degree {f : MvPolynomial σ ℝ} {a : ℕ} (h : (lap ^ a) f ≠ 0) :
    ((lap ^ a) f).totalDegree + 2 * a ≤ f.totalDegree := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply] at h ⊢
    have l₁ := lap_degree h
    have l₂ := ih (by intro e; simp [e] at h)
    omega

end
end Max.Hypotheses.PolyMax.HarmonicForm
