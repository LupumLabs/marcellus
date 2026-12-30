import Max.Hypotheses.PolyMax.Bidegree.Interpolation

/-! # Polynomial samples of bounded degree

A span of coordinate samples and the constant function defines a degree
filtration by its powers. A box of monomials bounds the dimension. In
one coordinate this is the usual d+1 estimate.
-/

namespace Max.Hypotheses.PolyMax.Sheet.GraphRank

open Bidegree Set

set_option autoImplicit false
noncomputable section

variable {J : Type} {ι : Type} {L : Submodule ℝ (J → ℝ)} {a b : ℕ}

theorem grow (one : 1 ∈ L) (le : a ≤ b) : L^a ≤ L^b := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add]
  intro f hf
  simpa only [one_pow,mul_one] using Submodule.mul_mem_mul hf (L.pow_mem_pow one c)

theorem times {f g : J → ℝ} (hf : f ∈ L^a) (hg : g ∈ L^b) : f*g ∈ L^(a+b) := by
  rw [pow_add]
  exact Submodule.mul_mem_mul hf hg

theorem constant_mem (one : 1 ∈ L) (c : ℝ) (a : ℕ) : (fun _ : J => c) ∈ L^a := by
  have h := L.pow_mem_pow one a
  rw [one_pow] at h
  simpa only [Pi.smul_def,Pi.one_def,smul_eq_mul,mul_one] using (L^a).smul_mem c h

theorem prod_mem {δ : Type} {f : δ → J → ℝ} (s : Finset δ)
    (hf : ∀ i, f i ∈ L^a) : (∏ i ∈ s, f i) ∈ L^(a*s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Submodule.one_le.mp (le_refl (1 : Submodule ℝ (J → ℝ)))]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.mul_succ,add_comm]
    exact times (hf i) ih

variable [Fintype ι] (u : ι → J → ℝ)

def monomial (e : ι → Fin (a+1)) : J → ℝ := ∏ i, u i ^ (e i).val

/-- Bounding each exponent separately suffices in fixed dimension. -/
theorem monomials (a : ℕ) :
    (linear u)^a ≤ Submodule.span ℝ (range (monomial (a := a) u)) := by
  classical
  induction a with
  | zero =>
    rw [pow_zero,Submodule.one_le]
    exact Submodule.subset_span ⟨fun _ => 0,by simp [monomial]⟩
  | succ a ih =>
    let T := Submodule.span ℝ (range (monomial (a := a+1) u))
    rw [pow_succ,Submodule.mul_le]
    intro f hf g hg
    have one (e : ι → Fin (a+1)) : monomial u e ∈ T := by
      exact Submodule.subset_span ⟨fun i => (e i).castSucc,by simp [monomial]⟩
    have next (e : ι → Fin (a+1)) (j : ι) : monomial u e * u j ∈ T := by
      let v (i : ι) : Fin (a+2) := if i = j then (e i).succ else (e i).castSucc
      have eq (i : ι) : u i ^ (v i).val = u i ^ (e i).val * (if i = j then u i else 1) := by
        by_cases h : i = j <;> simp [v,h,pow_succ]
      refine Submodule.subset_span ⟨v,?_⟩
      unfold monomial
      simp_rw [eq]
      rw [Finset.prod_mul_distrib,Fintype.prod_ite_eq']
    have left : Submodule.span ℝ (range (monomial (a := a) u)) ≤
        T.comap (LinearMap.mulRight ℝ g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨e,rfl⟩
      have right : linear u ≤ T.comap (LinearMap.mulLeft ℝ (monomial u e)) := by
        refine sup_le (Submodule.one_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · change monomial u e * 1 ∈ T
          rw [mul_one]
          exact one e
        rintro _ ⟨j,rfl⟩
        exact next e j
      exact right hg
    exact left (ih hf)

end
end Max.Hypotheses.PolyMax.Sheet.GraphRank
