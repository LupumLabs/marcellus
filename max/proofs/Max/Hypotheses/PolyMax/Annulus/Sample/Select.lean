import Max.Hypotheses.PolyMax.Annulus.Sample.Halve
import Max.Hypotheses.PolyMax.Annulus.Rate

/-! # A bounded sample for all distance cuts simultaneously -/

namespace Max.Hypotheses.PolyMax.Annulus.Sample

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n m k K : ℕ}

private def root (n : ℕ) := (n:ℝ)^((1:ℝ)/3)

private theorem root_pos (hn : 0 < n) : 0 < root n := by unfold root; positivity

private theorem cube (n : ℕ) : root n ^ 3 = n := by
  unfold root
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

private theorem decay (hn : 2 ≤ n) : 6 * root (n/2) ≤ 5 * root n := by
  have pos := root_pos (by omega : 0 < n/2)
  have h : (2:ℝ) * ((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  apply (pow_le_pow_iff_left₀ (by positivity)
    (mul_nonneg (by norm_num) (root_pos (by omega)).le) (by decide : 3 ≠ 0)).mp
  rw [mul_pow,mul_pow,cube,cube]
  linarith [Nat.cast_nonneg (α := ℝ) (n/2)]

private theorem cost (hn : 2 ≤ n) (le : k^3 ≤ K*n^2) :
    ((k:ℝ)+2)/n ≤ 5*(K+3:ℝ)/root (n/2) - 5*(K+3:ℝ)/root n := by
  have pn : 0 < n := by omega
  have pos := root_pos pn
  have halfpos := root_pos (by omega : 0 < n/2)
  have one : (1:ℝ) ≤ (n:ℝ)^((2:ℝ)/3) :=
    Real.one_le_rpow (by exact_mod_cast pn) (by norm_num)
  have eq : (n:ℝ)^((2:ℝ)/3) * root n = n := by
    unfold root
    rw [← Real.rpow_add (by positivity : 0 < (n:ℝ))]
    norm_num
  refine le_trans (b := (K+3:ℝ)/root n) ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) pos]
    have h : (k:ℝ)+2 ≤ (K+3:ℝ)*(n:ℝ)^((2:ℝ)/3) := by linarith only [cube_bound le,one]
    simpa only [mul_assoc,eq] using mul_le_mul_of_nonneg_right h pos.le
  rw [le_sub_iff_add_le,← add_div,div_le_div_iff₀ pos halfpos]
  linarith only [mul_le_mul_of_nonneg_left (decay hn) (by positivity : (0:ℝ) ≤ K+3)]

private theorem thin (cross : ∀ s : ℕ, ∀ p : Fin s → Space,
    ∃ (e : Equiv.Perm (Fin s)) (k : ℕ), k^3 ≤ K*s^2 ∧ Ordered p e k)
    (hm : 0 < m) (mn : m ≤ n) (p : Fin n → Space) :
    ∃ l, m ≤ l ∧ l < 2*m ∧ ∃ u : Fin l ↪ Fin n,
      Tracks p u (5*(K+3:ℝ)/root l - 5*(K+3:ℝ)/root n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 2*m
    · refine ⟨n,mn,small,Function.Embedding.refl _,fun x t => ?_⟩
      simp [Function.comp_def]
    obtain ⟨e,k,le,ord⟩ := cross n p
    have two : 2 ≤ n := by omega
    obtain ⟨u,first⟩ := half two ord
    obtain ⟨l,ml,lm,v,last⟩ := ih (n/2) (by omega) (by omega) (p ∘ u)
    refine ⟨l,ml,lm,v.trans u,((first.comp last).mono ?_)⟩
    linarith only [cost two le]

/-- The error is uniform over every complex observation point and cutoff.
The choice depends only on the geometry and the requested sample size. -/
theorem select :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ} (p : Fin n → Space), 0 < m → m ≤ n →
      ∃ l, m ≤ l ∧ l < 2*m ∧ ∃ u : Fin l ↪ Fin n,
        Tracks p u (C / (m:ℝ)^((1:ℝ)/3)) := by
  obtain ⟨K,cross⟩ := ordering
  refine ⟨5*(K+3:ℝ),by positivity,?_⟩
  intro n m p hm mn
  obtain ⟨l,ml,lm,u,h⟩ := thin cross hm mn p
  refine ⟨l,ml,lm,u,h.mono ((sub_le_self _ ?_).trans ?_)⟩
  · exact div_nonneg (by positivity) (root_pos (hm.trans_le mn)).le
  have le : root m ≤ root l :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr ml) (by norm_num)
  exact div_le_div_of_nonneg_left (by positivity) (root_pos hm) le

end
end Max.Hypotheses.PolyMax.Annulus.Sample
