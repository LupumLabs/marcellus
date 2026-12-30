import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Cancellation of powers on a set of comparable distances

If exactly the factors in A vanish at comparable rates, the quotient
of two monomials has a finite limit provided the numerator has at
least as many factors there, counted with multiplicity.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Freezing

open Finset Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι]

def monomial (m : ι → ℕ) (g : ι → ℂ) : ℂ := ∏ i, g i ^ m i

theorem monomial_scale (m : ι → ℕ) (g : ι → ℂ) (t : ℂ) :
    monomial m (fun i => t * g i) = t ^ (∑ i, m i) * monomial m g := by
  simp only [monomial,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]

theorem monomial_ne (m : ι → ℕ) {g : ι → ℂ} (ne : ∀ i, g i ≠ 0) :
    monomial m g ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ne i)

private theorem factor [DecidableEq ι] (m : ι → ℕ) (g : ι → ℂ) (A : Finset ι)
    {t : ℂ} (nt : t ≠ 0) :
    monomial m g = t ^ (∑ i ∈ A, m i) *
      monomial m (fun i => if i ∈ A then g i / t else g i) := by
  have eq : (∑ i, if i ∈ A then m i else 0) = ∑ i ∈ A, m i := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [← eq,← prod_pow_eq_pow_sum,monomial,monomial,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ A
  · rw [if_pos hi,if_pos hi,← mul_pow,mul_div_cancel₀ _ nt]
  simp [hi]

theorem quotient_limit {G : ℕ → ι → ℂ} {A : Finset ι} (α β : ι → ℕ)
    (enough : ∑ i ∈ A, β i ≤ ∑ i ∈ A, α i)
    (outside : ∀ i ∉ A, ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun n => G n i) atTop (𝓝 c))
    {t : ℕ → ℂ} {a : ℂ} (ht : Tendsto t atTop (𝓝 a)) (nt : ∀ n, t n ≠ 0)
    (inside : ∀ i ∈ A, ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun n => G n i / t n) atTop (𝓝 c)) :
    ∃ c, Tendsto (fun n => monomial α (G n) / monomial β (G n)) atTop (𝓝 c) := by
  classical
  let U (n) (i) := if i ∈ A then G n i / t n else G n i
  have conv (i) : ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun n => U n i) atTop (𝓝 c) := by
    by_cases hi : i ∈ A
    · simpa only [U,if_pos hi] using inside i hi
    simpa only [U,if_neg hi] using outside i hi
  choose v nv hv using conv
  have lim (m) : Tendsto (fun n => monomial m (U n)) atTop (𝓝 (monomial m v)) :=
    tendsto_finsetProd (f := fun i n => U n i ^ m i) univ fun i _ => (hv i).pow _
  refine ⟨_,((ht.pow ((∑ i ∈ A, α i) - ∑ i ∈ A, β i)).mul
    ((lim α).div (lim β) (monomial_ne _ nv))).congr' (Eventually.of_forall fun n => ?_)⟩
  simp only [Pi.div_apply]
  rw [factor α (G n) A (nt n),factor β (G n) A (nt n),pow_sub₀ _ (nt n) enough,mul_div_mul_comm]
  rfl

end
end Max.Hypotheses.PolyMax.MarkedSite.Freezing
