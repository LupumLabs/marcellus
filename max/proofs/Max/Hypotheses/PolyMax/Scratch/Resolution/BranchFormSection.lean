import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormComplex

/-! # Slicing a form by a chosen exponent

Retain exactly the coefficients with prescribed exponents on S.
This operation does not increase degree. Its one-coordinate instance
is a coefficient extraction on a polynomial parametrizing the circle
in that coordinate of the input torus.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormSection

open MvPolynomial Finset BranchFormGaussian

set_option autoImplicit false
noncomputable section

variable {σ : Type}

def clip (S : Finset σ) (s : σ →₀ ℕ) (P : Poly σ) : Poly σ := by
  classical
  exact Finsupp.filter (fun t => ∀ i ∈ S, t i = s i) P

theorem read (S : Finset σ) (s t : σ →₀ ℕ) (P : Poly σ) :
    coeff t (clip S s P) = if ∀ i ∈ S, t i = s i then coeff t P else 0 := by
  classical
  exact Finsupp.filter_apply _ P t

theorem degree (S : Finset σ) (s : σ →₀ ℕ) (P : Poly σ) :
    (clip S s P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_le_of_support_subset
  intro t ht
  rw [mem_support_iff,read] at ht
  split at ht
  · exact mem_support_iff.mpr ht
  simp at ht

theorem start (s : σ →₀ ℕ) (P : Poly σ) : clip ∅ s P = P := by
  ext t
  simp [read]

theorem add [DecidableEq σ] (S : Finset σ) (i : σ) (s : σ →₀ ℕ) (P : Poly σ) :
    clip (insert i S) s P = clip {i} s (clip S s P) := by
  ext t
  simp [read,ite_and]

private theorem pos (i : σ) (s t : σ →₀ ℕ) (a : ℝ) (h : s i = t i) :
    clip {i} s (monomial t a) = monomial t a :=
  Finsupp.filter_single_of_pos _ (by simpa using h.symm)

private theorem neg (i : σ) (s t : σ →₀ ℕ) (a : ℝ) (h : s i ≠ t i) :
    clip {i} s (monomial t a) = 0 :=
  Finsupp.filter_single_of_neg _ (by simpa using Ne.symm h)

private theorem dist (i : σ) (s : σ →₀ ℕ) (P Q : Poly σ) :
    clip {i} s (P+Q) = clip {i} s P + clip {i} s Q := Finsupp.filter_add

variable [Fintype σ]

theorem final (s : σ →₀ ℕ) (P : Poly σ) :
    clip univ s P = monomial s (coeff s P) := by
  classical
  ext t
  by_cases e : t = s
  · simp [e,read]
  have n : ¬∀ i, t i = s i := fun h => e (Finsupp.ext h)
  simp [read,n,coeff_monomial,Ne.symm e]

omit [Fintype σ] in
def value (x : σ → ℂ) := eval₂Hom Complex.ofRealHom x

omit [Fintype σ] in
def circle [DecidableEq σ] (i : σ) (x : σ → ℂ) : Poly σ →+* Polynomial ℂ :=
  eval₂Hom (Polynomial.C.comp Complex.ofRealHom)
    (fun j => Polynomial.C (x j) * Polynomial.X ^ (if i = j then 1 else 0 : ℕ))

variable [DecidableEq σ]

theorem single (i : σ) (x : σ → ℂ) (s : σ →₀ ℕ) (a : ℝ) :
    circle i x (monomial s a) =
      Polynomial.C (value x (monomial s a)) * Polynomial.X ^ (s i) := by
  rw [circle,value,eval₂Hom_monomial,eval₂Hom_monomial,RingHom.comp_apply,
    Finsupp.prod_fintype _ _ (by simp),Finsupp.prod_fintype _ _ (by simp)]
  simp only [mul_pow,prod_mul_distrib,map_mul,map_prod,map_pow,← pow_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.prod_pow_eq_pow_sum,Finset.sum_ite_eq,if_pos (mem_univ _)]
  ring

theorem extract (i : σ) (x : σ → ℂ) (s : σ →₀ ℕ) (P : Poly σ) :
    (circle i x P).coeff (s i) = value x (clip {i} s P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial t a =>
    rw [single,Polynomial.coeff_C_mul_X_pow]
    by_cases h : s i = t i
    · rw [if_pos h,pos i s t a h]
    rw [if_neg h,neg i s t a h,map_zero]
  | add P Q h k =>
    rw [map_add,Polynomial.coeff_add,h,k,dist,map_add]

theorem degree_circle (i : σ) (x : σ → ℂ) (P : Poly σ) :
    (circle i x P).natDegree ≤ P.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  let s := Finsupp.single i n
  have f : s i = n := Finsupp.single_eq_same
  have zero : clip {i} s P = 0 := by
    ext t
    rw [read,coeff_zero]
    split
    · rename_i h
      by_contra nz
      have le := (le_degreeOf_of_mem_support i (mem_support_iff.mpr nz)).trans
        (degreeOf_le_totalDegree P i)
      rw [h i (mem_singleton_self _),f] at le
      exact hn.not_ge le
    rfl
  rw [← f,extract,zero,map_zero]

omit [Fintype σ] in
theorem phase (i : σ) (x : σ → ℂ) (z : ℂ) (P : Poly σ) :
    (circle i x P).eval z = value (fun j => x j * z^(if i = j then 1 else 0 : ℕ)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [circle,value]
  | add P Q h k => rw [map_add,Polynomial.eval_add,h,k,map_add]
  | mul_X P j h =>
    rw [map_mul,Polynomial.eval_mul,h,map_mul]
    congr 1
    by_cases eq : i = j <;> simp [circle,value,eq]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormSection
